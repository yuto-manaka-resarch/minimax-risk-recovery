module

public import RiskModel
public import EventRisk
public import Rectangles
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! ## MarkBounds -/
section
open Finset
namespace MarkBounds
/-- The symmetry and ratio laws of beta-binomial weights. -/
structure Weights (n : ℕ) (a : ℝ) (W : ℕ → ℝ) : Prop where
  positive : ∀ j, j ≤ n → 0 < W j
  mirror : ∀ j, j ≤ n → W (n-j) = W j
  recurrence : ∀ j : ℕ, j < n →
     W (j+1) * ((j:ℝ)+1)*(a+(n:ℝ)-j-1) = W j * (n-j:ℝ)*(a+j)

variable {n : ℕ} {a : ℝ} {W : ℕ → ℝ}

theorem grow (h : Weights n a W) (ha : 1 ≤ a) (i : ℕ) (hi : 2*i+1 ≤ n) :
    W i ≤ W (i+1) := by
  have h' : 2*(i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have hg := h.positive i (by omega)
  have he := h.recurrence i (by omega)
  have hp : 0 < ((i:ℝ)+1)*(a+(n:ℝ)-i-1) :=
    mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hd := mul_nonneg hg.le (mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ (n:ℝ)-2*i-1 by linarith))
  exact le_of_mul_le_mul_right (by linarith only [he,hd]) hp

theorem toMiddle (h : Weights n a W) (ha : 1 ≤ a) (i j : ℕ)
    (hl : i ≤ j) (hr : 2*j ≤ n) : W i ≤ W j := by
  induction j with
  | zero =>
    have h0 : i = 0 := by omega
    rw [h0]
  | succ j ih =>
    by_cases hij : i = j+1
    · rw [hij]
    exact le_trans (ih (by omega) (by omega)) (grow h ha j (by omega))

theorem edge (h : Weights n a W) (ha : 1 ≤ a) (i j : ℕ)
    (hl : i ≤ j) (hr : j+i ≤ n) : W i ≤ W j := by
  by_cases t : 2*j ≤ n
  · exact toMiddle h ha i j hl t
  · rw [← h.mirror j (by omega)]
    exact toMiddle h ha i (n-j) (by omega) (by omega)

/-- Weighted average of nonnegative values controls their whole unweighted sum. -/
theorem allShort (h : Weights n a W) (ha : 1 ≤ a)
    (d : ℕ → ℝ) (hn : ∀ j, j ≤ n → 0 ≤ d j)
    (U : ℝ) (hb : ∑ j ∈ range (n+1), W j * d j ≤ U) :
    (∑ j ∈ range (n+1), d j) ≤ U / W 0 := by
  rw [le_div_iff₀ (h.positive 0 (by omega)),sum_mul]
  refine le_trans (sum_le_sum ?_) hb
  intro i hi
  have hu : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (edge h ha 0 i (by omega) (by omega)) (hn i hu)

theorem longInterior (h : Weights n a W) (ha : 1 ≤ a)
    (M : ℝ) (hM : 0 < M) (hM1 : W 1 * (2*a+n-1) = n*a*M)
    (s : ℕ → ℝ) (hs : ∀ j, j ≤ n → 0 ≤ s j)
    (U : ℝ) (hb : ∑ j ∈ range (n+1), W j * s j ≤ U)
    (j : ℕ) (hl : 0 < j) (hr : j < n) :
    (n:ℝ)*s j ≤ (n+1:ℝ)*(U/M) := by
  have hw := edge h ha 1 j hl (by omega)
  have hu := single_le_sum (f:=fun i => W i * s i) (s:=range (n+1))
    (fun i hi => mul_nonneg (h.positive i (by simp at hi; omega)).le
      (hs i (by simp at hi; omega))) (show j ∈ range (n+1) by simp;omega)
  have hw1 := le_trans (mul_le_mul_of_nonneg_right hw (hs j hr.le)) (le_trans hu hb)
  have hw2 := h.positive 1 (by omega)
  have he : 2*a+n-1 ≤ (n+1:ℝ)*a := by
    have hnn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hx : (n:ℝ)*M ≤ (n+1:ℝ)*W 1 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < a)
    linarith only [hM1,mul_le_mul_of_nonneg_left he hw2.le]
  rw [← mul_div_assoc, le_div_iff₀ hM]
  linarith only [mul_le_mul_of_nonneg_right hx (hs j hr.le),
    mul_le_mul_of_nonneg_left hw1 (by positivity : (0:ℝ) ≤ n+1)]
end MarkBounds

end

/-! ## Transport -/
section

/-! Positive polynomial transfer from the right endpoint to any point.
    The geometric input is the law of a one-dimensional projection. -/
open MeasureTheory Polynomial Finset
noncomputable section
namespace Ultra

def OnUnit (μ : Measure ℝ) := ∀ᵐ t ∂μ, |t| ≤ 1

def Good (r : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ r ∧ ∀ x : ℝ, |x| ≤ 1 → 0 ≤ p.eval x

def mean (μ : Measure ℝ) (p : ℝ[X]) := ∫ y, p.eval y ∂μ

def rad (x : ℝ) := Real.sqrt (1-x^2)
def project (x : ℝ) (a : ℝ × ℝ) := a.2 * (rad x * rad a.1) + x * a.1

theorem rad_sq {x : ℝ} (hx : |x| ≤ 1) : (rad x)^2 = 1 - x^2 :=
  Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hx))

theorem project_unit {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |project x (y,z)| ≤ 1 := by
  have h : y^2+(z*rad y)^2 ≤ 1 := by
    rw [mul_pow]
    have e := mul_le_mul_of_nonneg_right ((sq_le_one_iff_abs_le_one _).mpr hz) (sq_nonneg (rad y))
    linarith only [e,rad_sq hy]
  apply (sq_le_one_iff_abs_le_one _).mp
  change (z*(rad x*rad y)+x*y)^2 ≤ 1
  have he : x^2+(rad x)^2=1 := by rw [rad_sq hx];ring
  calc
    _ ≤ (x^2+(rad x)^2)*(y^2+(z*rad y)^2) := by
      nlinarith only [sq_nonneg (x*z*rad y-rad x*y)]
    _ ≤ 1 := by rw [he,one_mul]; exact h

theorem poly_meas (p : ℝ[X]) : Measurable (fun y => p.eval y) := by
  simp_rw [eval_eq_sum_range]
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_id.pow_const _)

variable {μ τ : Measure ℝ}

theorem pow_int [IsFiniteMeasure μ] (hu : OnUnit μ) (m : ℕ) :
    Integrable (fun y : ℝ => y^m) μ := by
  refine (integrable_const (1:ℝ)).mono' (measurable_id.pow_const m).aestronglyMeasurable ?_
  refine hu.mono fun y hy => ?_
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg y) hy

theorem poly_int [IsFiniteMeasure μ] (hu : OnUnit μ) (p : ℝ[X]) :
    Integrable (fun y => p.eval y) μ := by
  simp_rw [eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ => (pow_int hu i).const_mul _

def mom (τ : Measure ℝ) (m : ℕ) := ∫ z, z^m ∂τ

theorem odd_zero (hs : τ.map Neg.neg = τ) {m : ℕ} (hm : m % 2 ≠ 0) :
    mom τ m = 0 := by
  have ho : Odd m := ⟨m/2,by omega⟩
  have e := integral_map (μ:=τ) (show Measurable (fun z : ℝ => -z) from
    measurable_id.neg).aemeasurable (measurable_id.pow_const m).aestronglyMeasurable
  change (∫ z : ℝ, z^m ∂τ.map Neg.neg) = ∫ z : ℝ, (-z)^m ∂τ at e
  rw [hs] at e
  simp_rw [ho.neg_pow, integral_neg] at e
  unfold mom
  linarith only [e]

def atom (τ : Measure ℝ) (x : ℝ) (n m : ℕ) : ℝ[X] :=
  C (mom τ m * rad x^m * x^(n-m) * (n.choose m : ℝ)) *
  ((1-X^2)^(m/2) * X^(n-m))

theorem atom_degree (τ : Measure ℝ) (x : ℝ) {n m : ℕ} (hm : m ≤ n) :
    (atom τ x n m).natDegree ≤ n := by
  have h : (1-X^2 : ℝ[X]).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    simp
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have h' : ((1-X^2 : ℝ[X])^(m/2)).natDegree ≤ m/2 * 2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ h)
  omega

theorem atom_eval (hs : τ.map Neg.neg = τ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (n m : ℕ) :
    (atom τ x n m).eval y =
      (rad x*rad y)^m * (x*y)^(n-m) * (n.choose m : ℝ) * mom τ m := by
  simp only [atom,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X]
  by_cases hm : m % 2 = 0
  · have h : (1-y^2)^(m/2) = rad y^m := by
      rw [← rad_sq hy,← pow_mul,show 2*(m/2)=m by omega]
    rw [h,mul_pow,mul_pow]
    ring
  · rw [odd_zero hs hm]
    ring


def monoPoly (τ : Measure ℝ) (x : ℝ) (n : ℕ) :=
  ∑ m ∈ range (n+1), atom τ x n m

def transform (τ : Measure ℝ) (x : ℝ) (p : ℝ[X]) :=
  ∑ n ∈ range (p.natDegree+1), C (p.coeff n) * monoPoly τ x n

theorem degree_transform (τ : Measure ℝ) (x : ℝ) (p : ℝ[X]) :
    (transform τ x p).natDegree ≤ p.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro n hn
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply le_trans _ (Nat.le_of_lt_succ (mem_range.mp hn))
  exact natDegree_sum_le_of_forall_le _ _ fun _ hm =>
    atom_degree _ _ (Nat.le_of_lt_succ (mem_range.mp hm))

def term (x y : ℝ) (n m : ℕ) (z : ℝ) :=
  ((rad x*rad y)^m * (x*y)^(n-m) * (n.choose m : ℝ)) * z^m

theorem pow_exp (x y : ℝ) (n : ℕ) (z : ℝ) :
    project x (y,z)^n = ∑ m ∈ range (n+1), term x y n m z := by
  unfold project
  rw [add_pow]
  refine sum_congr rfl fun m _ => ?_
  simp only [term, mul_pow]
  ring

theorem proj_pow_int [IsFiniteMeasure τ] (hτ : OnUnit τ) (x y : ℝ) (n : ℕ) :
    Integrable (fun z => project x (y,z)^n) τ := by
  simp_rw [pow_exp x y n]
  exact integrable_finsetSum _ fun m _ => (pow_int hτ m).const_mul _

theorem mono_eval [IsFiniteMeasure τ] (hτ : OnUnit τ) (hs : τ.map Neg.neg = τ)
    (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) :
    (monoPoly τ x n).eval y = ∫ z, project x (y,z)^n ∂τ := by
  simp_rw [pow_exp x y n]
  rw [monoPoly, eval_finsetSum, integral_finsetSum _ (f:=term x y n)
    (fun m _ => (pow_int hτ m).const_mul _)]
  refine sum_congr rfl fun m _ => ?_
  rw [atom_eval hs x hy]
  exact (integral_const_mul _ _).symm

theorem transform_eval [IsFiniteMeasure τ] (hτ : OnUnit τ) (hs : τ.map Neg.neg = τ)
    (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (p : ℝ[X]) :
    (transform τ x p).eval y = ∫ z, p.eval (project x (y,z)) ∂τ := by
  simp_rw [eval_eq_sum_range (p:=p)]
  rw [transform, eval_finsetSum, integral_finsetSum _
    (f:=fun n z => p.coeff n * project x (y,z)^n)
    (fun n _ => (proj_pow_int hτ x y n).const_mul _)]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, mono_eval hτ hs x hy, integral_const_mul]

theorem transform_good [IsFiniteMeasure τ] (hτ : OnUnit τ) (hs : τ.map Neg.neg = τ)
    {x : ℝ} (hx : |x| ≤ 1) {r : ℕ} {p : ℝ[X]} (hp : Good r p) :
    Good r (transform τ x p) := by
  refine ⟨(degree_transform _ _ _).trans hp.1,?_⟩
  intro y hy
  rw [transform_eval hτ hs x hy]
  exact integral_nonneg_of_ae (hτ.mono fun z hz => hp.2 _ (project_unit hx hy hz))

theorem transform_endpoint [IsProbabilityMeasure τ] (hτ : OnUnit τ) (hs : τ.map Neg.neg = τ)
    (x : ℝ) (p : ℝ[X]) : (transform τ x p).eval 1 = p.eval x := by
  rw [transform_eval hτ hs x (by simp : |(1:ℝ)| ≤ 1)]
  simp [project,rad,Measure.real]

theorem transform_mean [IsFiniteMeasure μ] [IsProbabilityMeasure τ]
    (hμ : OnUnit μ) (hτ : OnUnit τ) (hs : τ.map Neg.neg = τ)
    {x : ℝ} (hproj : MeasurePreserving (project x) (μ.prod τ) μ) (p : ℝ[X]) :
    mean μ (transform τ x p) = mean μ p := by
  have hi : Integrable (fun y => p.eval y) ((μ.prod τ).map (project x)) := by
    rw [hproj.map_eq]
    exact poly_int hμ p
  have hm := integral_map (μ:=μ.prod τ) hproj.measurable.aemeasurable
    (poly_meas p).aestronglyMeasurable
  rw [hproj.map_eq, integral_prod (fun z => p.eval (project x z)) (hi.comp_measurable hproj.measurable)] at hm
  unfold mean
  rw [hm]
  exact integral_congr_ae (hμ.mono fun _ hy => transform_eval hτ hs x hy p)

structure Projection (μ τ : Measure ℝ) : Prop where
  unitμ : OnUnit μ
  unitτ : OnUnit τ
  refl : τ.map Neg.neg = τ
  law : ∀ x : ℝ, |x| ≤ 1 → MeasurePreserving (project x) (μ.prod τ) μ

def Bound (μ : Measure ℝ) (r : ℕ) (K : ℝ) :=
  ∀ p : ℝ[X], Good r p → ∀ x : ℝ, |x| ≤ 1 → p.eval x ≤ K * mean μ p

theorem transfer [IsFiniteMeasure μ] [IsProbabilityMeasure τ]
    (proj : Projection μ τ) {r : ℕ} {K : ℝ}
    (endpoint : ∀ p, Good r p → p.eval 1 ≤ K * mean μ p) : Bound μ r K := by
  intro p hp x hx
  have h := endpoint _ (transform_good proj.unitτ proj.refl hx hp)
  rw [transform_endpoint proj.unitτ proj.refl,
    transform_mean proj.unitμ proj.unitτ proj.refl (proj.law x hx)] at h
  exact h

end Ultra
end


end

/-! ## MarkEnd -/
section
namespace MarkBounds
open Finset

theorem shortPair (n j : ℕ) (hj : 0 < j) (hn : j < n) (d : ℕ → ℝ)
    (hd : ∀ i, i < n → 0 ≤ d i) :
    d (j-1) + d j ≤ ∑ i ∈ range n, d i := by
  have hsub : ({j-1,j} : Finset ℕ) ⊆ range n := by
    intro i hi
    simp at hi ⊢
    omega
  have a := sum_le_sum_of_subset_of_nonneg (f:=d) hsub
    (fun i hi _ => hd i (mem_range.mp hi))
  rw [sum_pair (by omega : j-1 ≠ j)] at a
  exact a

/-- A beta-binomial likelihood inequality for arbitrary integer budgets.
    The assumptions are the two risk integrals, the pointwise short-path
    deficit and endpoint budget comparisons. -/
theorem marked (r : ℕ) (a U : ℝ) (V W d h s : ℕ → ℝ)
    (ha : 1 ≤ a) (hv : Weights r a V) (hw : Weights (r+1) a W)
    (cross : W 1 * (2*a+((r+1:ℕ):ℝ)-1) = ((r+1:ℕ):ℝ)*a*V 0)
    (hd : ∀ i, i ≤ r → 0 ≤ d i)
    (hdh : ∀ i, i ≤ r → d i ≤ h i)
    (hs : ∀ i, i ≤ r+1 → 0 ≤ s i)
    (budget0 : s 0 ≤ h 0) (budget1 : s (r+1) ≤ h r)
    (riskD : ∑ i ∈ range (r+1), V i * h i ≤ U)
    (riskS : ∑ i ∈ range (r+1+1), W i * s i ≤ U)
    (j : ℕ) (hj : j ≤ r+1) :
    let m := (r:ℝ)+1
    let avg := ((j:ℝ)*d (j-1)+(m-j)*d j)/m
    avg ≤ U / V 0 ∧ avg + s j ≤ 2 * (U / V 0) := by
  have hm : (0:ℝ) < (r:ℝ)+1 := by positivity
  have hv0 := hv.positive 0 (by omega)
  have hnn : ∀ i, i ≤ r → 0 ≤ h i := fun i hi => le_trans (hd i hi) (hdh i hi)
  have b := allShort hv ha h hnn U riskD
  have leB : ∀ i, i ≤ r → h i ≤ U / V 0 := by
    intro i hi
    exact le_trans (single_le_sum (f:=h) (s:=range (r+1))
      (fun l hl => hnn l (Nat.lt_succ_iff.mp (mem_range.mp hl)))
      (mem_range.mpr (by omega))) b
  have hu : 0 ≤ U / V 0 := le_trans (hnn 0 (by omega)) (leB 0 (by omega))
  dsimp only
  by_cases hl : j = 0
  · subst j
    have hh := leB 0 (by omega)
    have hh' := hdh 0 (by omega)
    have eq : (((0:ℕ):ℝ)*d (0-1)+((r:ℝ)+1-((0:ℕ):ℝ))*d 0)/((r:ℝ)+1) = d 0 := by
      rw [Nat.cast_zero, zero_mul, zero_add, sub_zero, mul_div_cancel_left₀ _ hm.ne']
    rw [eq]
    constructor <;> linarith
  by_cases hr : j = r+1
  · subst j
    have hh := leB r (by omega)
    have hh' := hdh r (by omega)
    rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,sub_self,zero_mul,add_zero,
      mul_div_cancel_left₀ _ hm.ne']
    constructor <;> linarith
  have hi := longInterior hw ha (V 0) hv0 cross s hs U riskS j (by omega) (by omega)
  push_cast at hi
  have pair := shortPair (r+1) j (by omega) (by omega) h (fun i hh => hnn i (by omega))
  have p := le_trans pair b
  have h1 := hdh (j-1) (by omega)
  have h2 := hdh j (by omega)
  have h3 := hd (j-1) (by omega)
  have h4 := hd j (by omega)
  have lo : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have up : (j:ℝ) ≤ r := by exact_mod_cast (show j ≤ r by omega)
  have sum : d (j-1)+d j ≤ U / V 0 := by linarith
  have q : (j:ℝ)*d (j-1)+((r:ℝ)+1-j)*d j ≤ (r:ℝ)*(U/V 0) := by
    linarith only [mul_le_mul_of_nonneg_right up h3,mul_le_mul_of_nonneg_right lo h4,
      mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α:=ℝ) r)]
  constructor
  · rw [div_le_iff₀ hm]
    linarith only [q,hu]
  · rw [← le_sub_iff_add_le,div_le_iff₀ hm]
    linarith only [q,hi]
end MarkBounds

end

/-! ## BetaWeights -/
section

/-! Symmetric beta-binomial masses and the marked bound, with no axioms
    on an abstract array of weights. -/
namespace MarkBounds
open Finset
noncomputable section



/-- Symmetric beta-binomial mass, including zero outside the support. -/
def betaWeight (n : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * rising a j * rising a (n-j) / rising (2*a) n

theorem rising_pos (a : ℝ) (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    rw [rising]
    exact mul_pos ih (by positivity)

theorem beta_edge (n : ℕ) (a : ℝ) :
    betaWeight n a 0 = rising a n / rising (2*a) n := by
  simp only [betaWeight, Nat.choose_zero_right, Nat.cast_one, rising, one_mul, Nat.sub_zero]

theorem beta_weights (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Weights n a (betaWeight n a) := by
  constructor
  · intro j hj
    have hc : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
    exact div_pos (mul_pos (mul_pos hc (rising_pos a ha j)) (rising_pos a ha _))
      (rising_pos _ (by positivity) _)
  · intro j hj
    unfold betaWeight
    rw [Nat.choose_symm hj, Nat.sub_sub_self hj]
    ring
  · intro j hj
    have hc := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at hc
    have hh : rising a (n-j) = rising a (n-(j+1)) * (a+(n:ℝ)-j-1) := by
      have hu : n-j = (n-(j+1))+1 := by omega
      rw [hu, rising, Nat.cast_sub hj, Nat.cast_succ]
      ring
    unfold betaWeight
    rw [hh, rising, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_mul_eq_mul_div]
    congr 1
    linarith only [congrArg (fun x : ℝ =>
      x * rising a j * (a+j) * rising a (n-(j+1)) * (a+(n:ℝ)-j-1)) hc]

theorem beta_cross (r : ℕ) (a : ℝ) (ha : 0 < a) :
    betaWeight (r+1) a 1 * (2*a+((r+1:ℕ):ℝ)-1)
      = ((r+1:ℕ):ℝ)*a*betaWeight r a 0 := by
  have hp := rising_pos (2*a) (by positivity) r
  have hq : 0 < 2*a+r := by positivity
  rw [beta_edge]
  simp only [betaWeight, Nat.choose_one_right, Nat.add_sub_cancel, rising, Nat.cast_add,
    Nat.cast_one, Nat.cast_zero, add_zero, one_mul]
  field_simp
  ring

/-- The marked bound specialized to explicit beta-binomial coefficients. -/
theorem marked_beta (r : ℕ) (a U : ℝ) (d h s : ℕ → ℝ)
    (ha : 1 ≤ a)
    (hd : ∀ i, i ≤ r → 0 ≤ d i)
    (hdh : ∀ i, i ≤ r → d i ≤ h i)
    (hs : ∀ i, i ≤ r+1 → 0 ≤ s i)
    (budget0 : s 0 ≤ h 0) (budget1 : s (r+1) ≤ h r)
    (riskD : ∑ i ∈ range (r+1), betaWeight r a i * h i ≤ U)
    (riskS : ∑ i ∈ range (r+1+1), betaWeight (r+1) a i * s i ≤ U)
    (j : ℕ) (hj : j ≤ r+1) :
    let m := (r:ℝ)+1
    let avg := ((j:ℝ)*d (j-1)+(m-j)*d j)/m
    avg ≤ U / betaWeight r a 0 ∧ avg + s j ≤ 2 * (U / betaWeight r a 0) := by
  have hp : 0 < a := by linarith
  exact marked r a U (betaWeight r a) (betaWeight (r+1) a) d h s ha
    (beta_weights _ a hp) (beta_weights _ a hp) (beta_cross r a hp)
    hd hdh hs budget0 budget1 riskD riskS j hj


/-- Unnormalized beta-binomial mass. -/
def betaNum (n : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * rising a j * rising a (n-j)

/-- A direct finite normalization, via the two Pascal contributions. -/
theorem beta_sum_num (n : ℕ) (a : ℝ) :
    (∑ j ∈ range (n+1), betaNum n a j) = rising (2*a) n := by
  induction n with
  | zero => simp [betaNum,rising]
  | succ n ih =>
    let f (j : ℕ) := betaNum n a j * (a+(j:ℝ))
    let g (j : ℕ) := betaNum n a j * (a+(n:ℝ)-j)
    have hz : betaNum (n+1) a 0 = g 0 := by
      simp [betaNum,g,rising]
    have ht : g (n+1) = 0 := by
      simp [g,betaNum]
    have split (j : ℕ) (hj : j ≤ n) :
        betaNum (n+1) a (j+1) = f j + g (j+1) := by
      by_cases he : j = n
      · subst j
        simp [betaNum,f,g,rising]
      have hl : j < n := by omega
      have hs : rising a (n-j) = rising a (n-(j+1)) * (a+(n:ℝ)-((j+1:ℕ):ℝ)) := by
        have u : n-j = (n-(j+1))+1 := by omega
        rw [u,rising,Nat.cast_sub hl]
        ring
      dsimp only [betaNum, f, g]
      rw [Nat.choose_succ_succ',Nat.cast_add, Nat.add_sub_add_right, rising, hs]
      ring
    have summed : (∑ j ∈ range (n+1), betaNum (n+1) a (j+1)) =
        ∑ j ∈ range (n+1), (f j + g (j+1)) :=
      sum_congr rfl (fun j hj => split j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    change (∑ j ∈ range (n+1+1), betaNum (n+1) a j) = rising (2*a) (n+1)
    rw [sum_range_succ', summed, sum_add_distrib, hz, add_assoc, ← sum_range_succ',
      sum_range_succ g, ht, add_zero, ← sum_add_distrib, rising, ← ih, sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only [f,g]
    ring

theorem beta_normalized (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∑ j ∈ range (n+1), betaWeight n a j) = 1 := by
  change (∑ j ∈ range (n+1), betaNum n a j / rising (2*a) n) = 1
  rw [← Finset.sum_div, beta_sum_num, div_self (rising_pos _ (by positivity) _).ne']

end
end MarkBounds

end

/-! ## KernelConstants -/
section

/-! Closed even and odd endpoint kernel masses. -/
noncomputable section
open MarkBounds Finset
namespace Ultra

def A (c : ℝ) (j : ℕ) := ((j:ℝ)+c+1) / (2*j+c+1)
def d (c ρ : ℝ) (j : ℕ) := (2*(j:ℝ)+c+1)/(ρ*(c+1)) * rise (c+1) j
def w (c ρ : ℝ) (j : ℕ) := A c j * d c ρ j

theorem rise_zero (a : ℝ) : rise a 0 = 1 := by simp [rise,rising]

theorem rise_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < rise a j :=
  div_pos (rising_pos a ha j) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem rise_succ (a : ℝ) (j : ℕ) :
    rise a (j+1) = rise a j * (a+j) / (j+1) := by
  rw [rise,rise,rising,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [div_mul_eq_div_div]
  ring

theorem rise_shift {a : ℝ} (ha : 0 < a) (j : ℕ) :
    rise (a+1) j = (a+j)/a * rise a j := by
  induction j with
  | zero => simp [rise_zero,ha.ne']
  | succ j ih =>
    rw [rise_succ,ih,rise_succ,Nat.cast_succ]
    ring

variable {c ρ : ℝ}

theorem d_pos (hc : 0 < c) (hr : 0 < ρ) (j : ℕ) : 0 < d c ρ j :=
  mul_pos (by positivity) (rise_pos (by positivity) j)

theorem w_pos (hc : 0 < c) (hr : 0 < ρ) (j : ℕ) : 0 < w c ρ j :=
  mul_pos (by unfold A; positivity) (d_pos hc hr j)

theorem w_formula (hc : 0 < c) (hr : 0 < ρ) (j : ℕ) :
    w c ρ j = rise (c+2) j / ρ := by
  have h : (0:ℝ) < 2*j+c+1 := by positivity
  have h' : (0:ℝ) < c+1 := by positivity
  rw [w,A,d,show c+2=c+1+1 by ring, rise_shift h']
  field_simp
  ring

theorem d_succ (hc : 0 < c) (hr : 0 < ρ) (j : ℕ) :
    d c ρ (j+1) = (2*(j:ℝ)+c+3)/(ρ*(j+1)) * rise (c+2) j := by
  have h : 0 < c+1 := by positivity
  rw [d, rise_succ, Nat.cast_succ, show c+2=c+1+1 by ring, rise_shift h]
  field_simp
  ring

theorem d_ratio (hc : 0 < c) (hr : 0 < ρ) (j : ℕ) :
    (1 - A c (j+1)) * d c ρ (j+1) = w c ρ j := by
  rw [d_succ hc hr, w_formula hc hr, A, Nat.cast_succ]
  have h : (0:ℝ) < 2*((j:ℝ)+1)+c+1 := by positivity
  have h' : (0:ℝ) < 2*j+c+3 := by positivity
  field_simp
  ring

theorem even_sum (hc : 0 < c) (hr : 0 < ρ) (s : ℕ) :
    ∑ j ∈ range (s+1), d c ρ j = evenK c ρ s := by
  induction s with
  | zero =>
    simp [d,evenK,rise_zero]
    have h : 0 < c+1 := by positivity
    field_simp
  | succ s ih =>
    rw [sum_range_succ,ih,d_succ hc hr,evenK,evenK,rise_succ,Nat.cast_succ]
    have h : 0 < c+2 := by positivity
    field_simp
    ring

theorem odd_sum (hc : 0 < c) (hr : 0 < ρ) (s : ℕ) :
    ∑ j ∈ range (s+1), w c ρ j = oddK c ρ s / 2 := by
  induction s with
  | zero =>
    rw [sum_range_one,w_formula hc hr,oddK,rise_zero,rise_zero]
    ring
  | succ s ih =>
    have h : 0 < c+2 := by positivity
    rw [sum_range_succ,ih,w_formula hc hr,oddK,oddK,rise_succ,rise_succ,
      show c+3=c+2+1 by ring,rise_shift h]
    field_simp
    ring

end Ultra
end


end

/-! ## KernelProof -/
section

/-! Polynomial reproduction from the separate orthogonality data, evaluation
    and degree of each basis element. -/
open MeasureTheory Polynomial Finset
noncomputable section
namespace Ultra

variable {μ : Measure ℝ} {V : ℝ[X]} {q : ℕ → ℝ[X]} {D : ℕ → ℝ} {s : ℕ}

structure Frame (μ : Measure ℝ) (V : ℝ[X]) (q : ℕ → ℝ[X]) (D : ℕ → ℝ) : Prop where
  degree : ∀ j, (q j).natDegree = j
  first : q 0 = 1
  norm : ∀ j, (q j).eval 1 = 1
  positive : ∀ j, 0 < D j
  nonneg : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ V.eval x
  orth : ∀ i j, mean μ (V * q i * q j) = if i = j then (D j)⁻¹ else 0

def kernel (q : ℕ → ℝ[X]) (D : ℕ → ℝ) (s : ℕ) (x : ℝ) : ℝ[X] :=
  ∑ i ∈ range (s+1), C (D i * (q i).eval x) * q i

theorem kernel_degree (h : Frame μ V q D) (s : ℕ) (x : ℝ) :
    (kernel q D s x).natDegree ≤ s := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_C_mul_le _ _).trans ((h.degree i).le.trans (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem kernel_diag (q : ℕ → ℝ[X]) (D : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    (kernel q D s x).eval x = ∑ i ∈ range (s+1), D i * (q i).eval x ^ 2 := by
  rw [kernel, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,mul_assoc,sq]

theorem kernel_one (h : Frame μ V q D) (s : ℕ) :
    (kernel q D s 1).eval 1 = ∑ i ∈ range (s+1), D i := by
  simp [kernel_diag,h.norm]

theorem kernel_pos (h : Frame μ V q D) (s : ℕ) (x : ℝ) :
    0 < (kernel q D s x).eval x := by
  rw [kernel_diag]
  have ht : 0 < D 0 * (q 0).eval x ^ 2 := by simpa [h.first] using h.positive 0
  exact ht.trans_le (Finset.single_le_sum (f:=fun i => D i * (q i).eval x ^ 2)
    (fun i _ => mul_nonneg (h.positive i).le (sq_nonneg _)) (by simp))

/-- Triangular induction from the exact degrees, including the constant case. -/
theorem triangular (h : Frame μ V q D) (P : ℝ[X] → Prop)
    (hz : P 0) (step : ∀ j ≤ s, ∀ u : ℝ, ∀ a : ℝ[X], P a → P (C u*q j+a))
    (p : ℝ[X]) (hp : p.natDegree ≤ s) : P p := by
  suffices H : ∀ k ≤ s, ∀ b : ℝ[X], b.natDegree ≤ k → P b from H s le_rfl p hp
  intro k
  induction k with
  | zero =>
    intro _ b hb
    obtain ⟨u,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
    simpa [h.first] using step 0 (Nat.zero_le _) u 0 hz
  | succ k ih =>
    intro hk b hb
    have hq := h.degree (k+1)
    have nz : q (k+1) ≠ 0 := by
      intro he
      rw [he,natDegree_zero] at hq
      omega
    have lc : (q (k+1)).coeff (k+1) ≠ 0 := by
      simpa only [hq] using (show (q (k+1)).coeff (q (k+1)).natDegree ≠ 0 from
        leadingCoeff_ne_zero.mpr nz)
    let u := b.coeff (k+1) / (q (k+1)).coeff (k+1)
    let a := b-C u*q (k+1)
    have hdeg : a.natDegree ≤ k := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [show a = _ from rfl,coeff_sub,coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hJ|hJ
      · subst j
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ lc).symm
      · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt hJ),
          coeff_eq_zero_of_natDegree_lt (hq.le.trans_lt hJ),mul_zero,sub_zero]
    have hb' := step _ hk u a (ih (Nat.le_of_succ_le hk) a hdeg)
    simpa only [a,add_sub_cancel] using hb'

variable [IsFiniteMeasure μ]

theorem mean_sum (hμ : OnUnit μ) (F : ℕ → ℝ[X]) (I : Finset ℕ) :
    mean μ (∑ j ∈ I, F j) = ∑ j ∈ I, mean μ (F j) := by
  unfold mean
  simp_rw [eval_finsetSum]
  exact integral_finsetSum _ (fun j _ => poly_int hμ (F j))

theorem mean_lin (hμ : OnUnit μ) (u : ℝ) (a b : ℝ[X]) :
    mean μ (C u * a + b) = u * mean μ a + mean μ b := by
  simp only [mean,eval_add,eval_mul,eval_C]
  rw [integral_add ((poly_int hμ a).const_mul u) (poly_int hμ b), integral_const_mul]

theorem mean_scale (μ : Measure ℝ) (u : ℝ) (a : ℝ[X]) :
    mean μ (C u * a) = u * mean μ a := by
  simp [mean, integral_const_mul]

theorem reproduce_basis (hμ : OnUnit μ) (h : Frame μ V q D) (s : ℕ) (x : ℝ)
    (j : ℕ) (hj : j ≤ s) : mean μ (V * kernel q D s x * q j) = (q j).eval x := by
  rw [kernel,Finset.mul_sum,Finset.sum_mul,mean_sum hμ]
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [show V * (C (D j * (q j).eval x) * q j) * q j =
        C (D j * (q j).eval x) * (V * q j * q j) by ring,
      mean_scale,h.orth,ite_eq_left rfl]
    have hh := h.positive j
    field_simp
  · intro i _ hij
    rw [show V * (C (D i * (q i).eval x) * q i) * q j =
        C (D i * (q i).eval x) * (V * q i * q j) by ring,
      mean_scale,h.orth,ite_eq_right hij,mul_zero]

theorem reproduce (hμ : OnUnit μ) (h : Frame μ V q D) (s : ℕ) (x : ℝ)
    (a : ℝ[X]) (ha : a.natDegree ≤ s) : mean μ (V * kernel q D s x * a) = a.eval x := by
  apply triangular h (fun p => mean μ (V * kernel q D s x * p) = p.eval x) _ _ a ha
  · simp [mean]
  · intro j hj u b hb
    rw [show V * kernel q D s x * (C u*q j + b) =
        C u * (V * kernel q D s x * q j) + V * kernel q D s x * b by ring,
      mean_lin hμ,reproduce_basis hμ h s x j hj,hb,eval_add,eval_mul,eval_C]


omit [IsFiniteMeasure μ] in
theorem square_nonneg (hμ : OnUnit μ) (h : Frame μ V q D) (a : ℝ[X]) :
    0 ≤ mean μ (V*a*a) := by
  apply integral_nonneg_of_ae
  refine hμ.mono fun y hy => ?_
  simp only [Pi.zero_apply, eval_mul, mul_assoc, ← sq, eval_pow]
  exact mul_nonneg (h.nonneg _ hy) (sq_nonneg _)

theorem sq_bound (hμ : OnUnit μ) (h : Frame μ V q D) (s : ℕ) (x : ℝ)
    (a : ℝ[X]) (ha : a.natDegree ≤ s) :
    a.eval x ^ 2 ≤ (kernel q D s x).eval x * mean μ (V*a*a) := by
  let k := kernel q D s x
  let M := k.eval x
  let b := C M * a - C (a.eval x) * k
  have e : V*b*b = C (M^2)*(V*a*a) +
      (C (-2*M*a.eval x)*(V*k*a) + C (a.eval x ^ 2)*(V*k*k)) := by
    simp only [b,map_mul,map_neg,map_pow,map_ofNat]
    ring
  have hn := square_nonneg hμ h b
  rw [e,mean_lin hμ,mean_lin hμ,mean_scale,reproduce hμ h s x a ha,
    reproduce hμ h s x k (kernel_degree h s x)] at hn
  have hm : 0 < M := kernel_pos h s x
  apply le_of_mul_le_mul_left _ hm
  change 0 ≤ M^2 * mean μ (V*a*a) + (-2*M*a.eval x*a.eval x + a.eval x^2*M) at hn
  change M * a.eval x^2 ≤ M * (M * mean μ (V*a*a))
  nlinarith only [hn]

theorem endpoint_majorant (hμ : OnUnit μ) (h : Frame μ V q D) (s : ℕ)
    (p a : ℝ[X]) (ha : a.natDegree ≤ s) (he : p.eval 1 = V.eval 1 * a.eval 1 ^ 2)
    (hle : ∀ y : ℝ, |y| ≤ 1 → V.eval y * a.eval y ^ 2 ≤ p.eval y) :
    p.eval 1 ≤ (V.eval 1 * ∑ i ∈ range (s+1), D i) * mean μ p := by
  have hi : mean μ (V*a*a) ≤ mean μ p := by
    refine integral_mono_ae (poly_int hμ _) (poly_int hμ p) (hμ.mono fun y hy => ?_)
    simp only [eval_mul, mul_assoc, ← sq, eval_pow]
    exact hle y hy
  rw [he,mul_assoc,← kernel_one h s]
  exact mul_le_mul_of_nonneg_left
    ((sq_bound hμ h s 1 a ha).trans (mul_le_mul_of_nonneg_left hi (kernel_pos h s 1).le))
    (h.nonneg 1 (by simp))

def witness (V : ℝ[X]) (q : ℕ → ℝ[X]) (D : ℕ → ℝ) (s : ℕ) :=
  V * kernel q D s 1 * kernel q D s 1

def Sharp (μ : Measure ℝ) (r : ℕ) (K : ℝ) : Prop :=
  ∃ p : ℝ[X], Good r p ∧ 0 < mean μ p ∧ p.eval 1 = K * mean μ p

theorem sharp_kernel (hμ : OnUnit μ) (h : Frame μ V q D) (s r : ℕ)
    (hd : V.natDegree + s + s ≤ r) :
    Sharp μ r (V.eval 1 * ∑ i ∈ range (s+1), D i) := by
  let k := kernel q D s 1
  have hi : mean μ (witness V q D s) = k.eval 1 :=
    reproduce hμ h s 1 k (kernel_degree h s 1)
  have hk : k.natDegree ≤ s := kernel_degree h s 1
  refine ⟨witness V q D s,⟨?_,?_⟩,hi.symm ▸ kernel_pos h s 1,?_⟩
  · apply natDegree_mul_le.trans
    exact (add_le_add (natDegree_mul_le.trans (add_le_add le_rfl hk)) hk).trans hd
  · intro y hy
    rw [witness, eval_mul,eval_mul,mul_assoc, ← sq]
    exact mul_nonneg (h.nonneg y hy) (sq_nonneg _)
  · rw [hi,witness,eval_mul,eval_mul,←kernel_one h s]

omit [IsFiniteMeasure μ] in
theorem sharp_le {r : ℕ} {K L : ℝ} (hK : Sharp μ r K) (hL : Bound μ r L) : K ≤ L := by
  obtain ⟨p,hp,hpos,he⟩ := hK
  exact le_of_mul_le_mul_right (he.symm.le.trans (hL p hp 1 (by simp))) hpos

end Ultra
end


end

/-! ## Optimal -/
section

/-! The endpoint argument needs only the displayed representations of
    nonnegative polynomials. The projection step uses a separate measure law. -/
open MeasureTheory Polynomial Finset
noncomputable section
namespace Ultra

def EvenSquares (s : ℕ) : Prop :=
  ∀ p, Good (2*s) p →
    ∃ a b : ℝ[X], a.natDegree ≤ s ∧ p = a^2 + (1-X^2) * b^2

def OddSquares (s : ℕ) : Prop :=
  ∀ p, Good (2*s+1) p →
    ∃ a b : ℝ[X], a.natDegree ≤ s ∧ p = (1+X)*a^2 + (1-X) * b^2

def Optimal (μ : Measure ℝ) (r : ℕ) (K : ℝ) : Prop :=
  Bound μ r K ∧ Sharp μ r K ∧ ∀ L, Bound μ r L → K ≤ L

variable {μ τ : Measure ℝ} [IsFiniteMeasure μ] {q : ℕ → ℝ[X]} {c ρ : ℝ} {s : ℕ}

theorem even_endpoint (hμ : OnUnit μ) (h : Frame μ 1 q (d c ρ))
    (hc : 0 < c) (hr : 0 < ρ) (rep : EvenSquares s) {p : ℝ[X]} (hp : Good (2*s) p) :
    p.eval 1 ≤ evenK c ρ s * mean μ p := by
  obtain ⟨a,b,ha,he⟩ := rep p hp
  rw [← even_sum hc hr s]
  have h1 : p.eval 1 = (1:ℝ[X]).eval 1 * a.eval 1^2 := by simp [he]
  have hle : ∀ y : ℝ, |y| ≤ 1 → (1:ℝ[X]).eval y * a.eval y ^ 2 ≤ p.eval y := by
    intro y hy
    simp only [he,eval_add,eval_mul,eval_pow,eval_sub,eval_one,eval_X,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hy)) (sq_nonneg _))
  simpa using endpoint_majorant hμ h s p a ha h1 hle

theorem odd_endpoint (hμ : OnUnit μ) (h : Frame μ (1+X) q (w c ρ))
    (hc : 0 < c) (hr : 0 < ρ) (rep : OddSquares s) {p : ℝ[X]} (hp : Good (2*s+1) p) :
    p.eval 1 ≤ oddK c ρ s * mean μ p := by
  obtain ⟨a,b,ha,he⟩ := rep p hp
  have h1 : p.eval 1 = (1+X:ℝ[X]).eval 1 * a.eval 1^2 := by simp [he]
  have hle : ∀ y : ℝ, |y| ≤ 1 → (1+X:ℝ[X]).eval y * a.eval y ^ 2 ≤ p.eval y := by
    intro y hy
    simp only [he,eval_add,eval_mul,eval_pow,eval_sub,eval_one,eval_X]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (abs_le.mp hy).2) (sq_nonneg _))
  have H := endpoint_majorant hμ h s p a ha h1 hle
  rw [odd_sum hc hr,eval_add,eval_one,eval_X,show (1+1)*(oddK c ρ s /2) = oddK c ρ s by ring] at H
  exact H

theorem even_sharp (hμ : OnUnit μ) (h : Frame μ 1 q (d c ρ)) (hc : 0 < c) (hr : 0 < ρ)
    (s : ℕ) : Sharp μ (2*s) (evenK c ρ s) := by
  have H := sharp_kernel hμ h s (2*s) (by rw [natDegree_one]; omega)
  rw [even_sum hc hr,eval_one,one_mul] at H
  exact H

theorem odd_sharp (hμ : OnUnit μ) (h : Frame μ (1+X) q (w c ρ)) (hc : 0 < c) (hr : 0 < ρ)
    (s : ℕ) : Sharp μ (2*s+1) (oddK c ρ s) := by
  have H := sharp_kernel hμ h s (2*s+1) (by
    have hv : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    omega)
  rw [odd_sum hc hr,eval_add,eval_one,eval_X,show (1+1)*(oddK c ρ s /2) = oddK c ρ s by ring] at H
  exact H

variable [IsProbabilityMeasure τ]

theorem even_optimal (proj : Projection μ τ) (h : Frame μ 1 q (d c ρ))
    (hc : 0 < c) (hr : 0 < ρ) (rep : EvenSquares s) :
    Optimal μ (2*s) (evenK c ρ s) := by
  have H := even_sharp proj.unitμ h hc hr s
  exact ⟨transfer proj (fun _ => even_endpoint proj.unitμ h hc hr rep),H,fun _ => sharp_le H⟩

theorem odd_optimal (proj : Projection μ τ) (h : Frame μ (1+X) q (w c ρ))
    (hc : 0 < c) (hr : 0 < ρ) (rep : OddSquares s) :
    Optimal μ (2*s+1) (oddK c ρ s) := by
  have H := odd_sharp proj.unitμ h hc hr s
  exact ⟨transfer proj (fun _ => odd_endpoint proj.unitμ h hc hr rep),H,fun _ => sharp_le H⟩

end Ultra
end


end
