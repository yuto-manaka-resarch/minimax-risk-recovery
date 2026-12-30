module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section


/- Core -/
namespace EventRisk
noncomputable def remTerm (r : ℕ) (c : ℝ) (l : ℕ) : ℝ :=
  ((l:ℝ)-r) * ((l:ℝ)-(r+1:ℝ)) / ((l:ℝ)+c)

theorem chord (r l : ℕ) (c : ℝ) (hc : 0 < c) :
    ((r:ℝ)+c) * ((r:ℝ)+1+c) / ((l:ℝ)+c) =
    ((r:ℝ)+(r+1:ℝ)+c)-(l:ℝ) + remTerm r c l := by
  unfold remTerm
  have hl : 0 < (l:ℝ)+c := by positivity
  field_simp
  ring

theorem rem_nonneg (r l : ℕ) (c : ℝ) (hc : 0 < c) :
    0 ≤ remTerm r c l := by
  apply div_nonneg _ (by positivity)
  rcases le_or_gt l r with h|h
  · have h' : (l:ℝ) ≤ r := Nat.cast_le.mpr h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : ((r+1:ℕ):ℝ) ≤ l := Nat.cast_le.mpr h
    push_cast at h'
    exact mul_nonneg (by linarith) (by linarith)

theorem rem_zero_iff (r l : ℕ) (c : ℝ) (hc : 0 < c) :
    remTerm r c l = 0 ↔ l = r ∨ l = r+1 := by
  have hl : 0 < (l:ℝ)+c := by positivity
  unfold remTerm
  rw [div_eq_zero_iff, or_iff_left hl.ne', mul_eq_zero,
      sub_eq_zero, sub_eq_zero, ← Nat.cast_one (R := ℝ),
      ← Nat.cast_add, Nat.cast_inj, Nat.cast_inj]

theorem posterior_variance (x m a : ℝ) (ha : 0 < a)
    (hv : x = (1-m^2)/(a+1)) : x = (1-m^2-x)/a := by
  have h := (eq_div_iff (by linarith : a+1 ≠ 0)).mp hv
  apply (eq_div_iff ha.ne').mpr
  linarith

theorem risk_algebra (l c y : ℝ) :
    l*(1-y^2)+(c*y)^2 = l+(c^2-l)*y^2 := by ring

theorem small_root (B : ℝ) (hb : 1/2 < B) :
    (1-B)+B*((2*B-1)^2-1)/(1+(2*B-1))^2 = 0 := by
  have hd : 0 < 1+(2*B-1) := by linarith
  field_simp
  ring

theorem originToTwo (c : ℝ) (hc : 0 < c) :
    1/c - 2/(1+c) + 1/(2+c) = 2/(c*(1+c)*(2+c)) := by
  field_simp
  ring

theorem sharpSlope (B : ℝ) (hb : 1/2 < B) :
    (2*B-1)/(1+(2*B-1)) / 4 *
      (2/((2*B-1)*(1+(2*B-1))*(2+(2*B-1)))) =
       1/(8*B^2*(1+2*B)) := by
  have h : 0 < 2*B-1 := by linarith
  have hb' : 0 < B := by linarith
  field_simp
  ring

/-- For the small budget envelope, interpolate discrete lengths 1 and 2
    on the positive branch. The length 0 branch is valued separately. -/
theorem positiveChord (l : ℕ) (c : ℝ) (hc : 0 < c) (_hl : 1 ≤ l) :
    1/((l:ℝ)+c) ≥ (3+c-(l:ℝ))/((1+c)*(2+c)) := by
  have h := chord 1 l c hc
  have g := rem_nonneg 1 l c hc
  norm_num at h
  rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : 0 < (l:ℝ)+c := by positivity
  have eq := (div_eq_iff hd.ne').mp h
  nlinarith [mul_nonneg g hd.le]

/-- Work with a positive cell and its complement, including aliases of
    repeated observations. No evaluation of the Bernoulli prior is assumed. -/
theorem recoverProduct (b omega t : ℝ) (hb : 0 < b) :
    ((1-t)*omega/b) * b = (1-t)*omega := by
  exact div_mul_cancel₀ _ hb.ne'

theorem extractBound (a B t : ℝ) (hb : 0 < B)
    (tv : (1-t)*B ≤ a) : (B-a)/B ≤ t := by
  rw [div_le_iff₀ hb]
  linarith

theorem extThin (a B : ℝ) (hb : 0 < B) (hb1 : B ≤ 1)
    (ha : 0 ≤ a) (haB : a ≤ B) :
    0 ≤ (a/B)*(1-B) ∧ (a/B)*(1-B) ≤ 1-a ∧
    (a/B)*(1-B)+a = a/B := by
  have he : a/B*B=a := div_mul_cancel₀ _ hb.ne'
  constructor
  · exact mul_nonneg (div_nonneg ha hb.le) (sub_nonneg.mpr hb1)
  constructor
  · have hh : a/B ≤ 1 := (div_le_one hb).mpr haB
    linarith
  · linarith

theorem zeroBranchCost (a B e : ℝ) (hb : 0 < B)
    (h : (1-a)/4 ≤ (1-B)/4+e) : (B-a)/B ≤ (4/B)*e := by
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb]
  linarith

theorem sharpBound (a B e : ℝ) (hb : 0 < B)
    (h : (B-a)/(8*B^2*(1+2*B)) ≤ e) :
    (B-a)/B ≤ 8*B*(1+2*B)*e := by
  rw [div_le_iff₀ hb]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

end EventRisk

/- Length -/
namespace EventRisk
/-- Countably supported stopping-length law; no upper cutoff. -/
theorem gapSum (p : ℕ → ℝ) (r : ℕ) (c M F : ℝ) (hc : 0 < c)
    (prob : HasSum p 1) (mean : HasSum (fun n => p n * (n:ℝ)) M)
    (den : HasSum (fun n => p n / ((n:ℝ)+c)) F) :
    HasSum (fun n => p n * remTerm r c n)
      (((r:ℝ)+c)*(r+1+c)*F-(((r:ℝ)+(r+1:ℝ)+c)-M)) := by
  let a := ((r:ℝ)+c)*(r+1+c)
  let b := ((r:ℝ)+(r+1:ℝ)+c)
  have h := (den.mul_left a).sub ((prob.mul_left b).sub mean)
  rw [mul_one] at h
  apply h.congr_fun
  intro n
  dsimp [a,b]
  have hC := chord r n c hc
  rw [show remTerm r c n = _ from (eq_sub_of_add_eq' hC.symm)]
  ring

theorem sharpLower (p : ℕ → ℝ) (r : ℕ) (c M B F : ℝ) (hc : 0 < c)
    (pos : ∀ n, 0 ≤ p n) (prob : HasSum p 1)
    (mean : HasSum (fun n => p n * (n:ℝ)) M) (budget : M ≤ B)
    (den : HasSum (fun n => p n / ((n:ℝ)+c)) F) :
    ((r:ℝ)+(r+1:ℝ)+c)-B ≤ ((r:ℝ)+c)*(r+1+c)*F := by
  have g := gapSum p r c M F hc prob mean den
  have h := g.nonneg (fun i => mul_nonneg (pos i) (rem_nonneg r i c hc))
  linarith

/-- All equality cases force both masses, even with countably many possible lengths. -/
theorem sharpEquality (p : ℕ → ℝ) (r : ℕ) (c M B F : ℝ) (hc : 0 < c)
    (pos : ∀ n, 0 ≤ p n) (prob : HasSum p 1)
    (mean : HasSum (fun n => p n * (n:ℝ)) M) (budget : M ≤ B)
    (den : HasSum (fun n => p n / ((n:ℝ)+c)) F)
    (hit : ((r:ℝ)+c)*(r+1+c)*F ≤ ((r:ℝ)+(r+1:ℝ)+c)-B) :
    M = B ∧ p r = (r:ℝ)+1-B ∧ p (r+1) = B-r ∧
    ∀ n, n ≠ r → n ≠ r+1 → p n = 0 := by
  have g := gapSum p r c M F hc prob mean den
  have hpos : ∀ i, 0 ≤ p i * remTerm r c i :=
    fun i => mul_nonneg (pos i) (rem_nonneg r i c hc)
  have ge := g.nonneg hpos
  have hM : M = B := by linarith
  have zero : ∀ n, n ≠ r → n ≠ r+1 → p n = 0 := by
    intro n hr hm
    have le := le_hasSum g n (fun i _ => hpos i)
    have eq : p n * remTerm r c n = 0 := by linarith [hpos n]
    rcases mul_eq_zero.mp eq with h|h
    · exact h
    · exact False.elim (((rem_zero_iff r n c hc).mp h).elim hr hm)
  have two : ∀ (f : ℕ → ℝ), HasSum (fun n => p n*f n)
      (p r*f r + p (r+1)*f (r+1)) := by
    intro f
    apply ((hasSum_ite_eq r (p r*f r)).add
      (hasSum_ite_eq (r+1) (p (r+1)*f (r+1)))).congr_fun
    intro n
    by_cases a : n = r
    · subst n
      simp
    by_cases b : n = r+1
    · subst n
      simp
    simp [a,b,zero n a b]
  have h1 : HasSum p (p r + p (r+1)) := by simpa using two (fun _ => 1)
  have mass := h1.unique prob
  have wt := (two (fun n => (n:ℝ))).unique mean
  push_cast at wt
  have aux := congrArg (fun x : ℝ => x * (r:ℝ)) mass
  exact ⟨hM, by linarith, by linarith, zero⟩

/-- Summability of the inverse length follows just from total mass. -/
theorem reciprocalSummable (p : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (pos : ∀ n, 0 ≤ p n) (prob : HasSum p 1) :
    Summable (fun n => p n/((n:ℝ)+c)) := by
  apply Summable.of_nonneg_of_le (fun i => div_nonneg (pos i) (by positivity))
    _ (prob.mul_left (1/c)).summable
  intro i
  have hh := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le hc (le_add_of_nonneg_left (Nat.cast_nonneg i))) (pos i)
  simpa [div_eq_mul_inv, mul_comm] using hh

end EventRisk

/- Stability -/
namespace EventRisk

/-- For a law with a genuine 0 branch, one more adjacent chord isolates
    the exact coefficient of that branch. No bound on L is assumed. -/
theorem sharpenZero (p : ℕ → ℝ) (c M B F : ℝ) (hc : 0 < c)
    (pos : ∀ n, 0 ≤ p n) (prob : HasSum p 1)
    (mean : HasSum (fun n => p n * (n:ℝ)) M) (budget : M ≤ B)
    (den : HasSum (fun n => p n / ((n:ℝ)+c)) F) :
    2*(p 0-(1-B)) ≤ (1+c)*(2+c)*(c*F) - (2+c)*(1+c-B) := by
  have h := gapSum p 1 c M F hc prob mean den
  have q := le_hasSum h 0 (fun i _ => mul_nonneg (pos i) (rem_nonneg 1 i c hc))
  have h0 : remTerm 1 c 0 = 2/c := by
    unfold remTerm
    norm_num
  rw [h0, ← mul_div_assoc, div_le_iff₀ hc] at q
  push_cast at q
  nlinarith [mul_le_mul_of_nonneg_right budget hc.le]

/-- Input bayes is the analytical Bayes upper bound for the normalized
    tilted-prior length law, after clearing its positive denominators. -/
theorem smallBudgetLinear (p : ℕ → ℝ) (M B F e : ℝ) (hb : 1/2 < B)
    (_hb1 : B ≤ 1) (pos : ∀ n, 0 ≤ p n) (prob : HasSum p 1)
    (mean : HasSum (fun n => p n * (n:ℝ)) M) (budget : M ≤ B)
    (den : HasSum (fun n => p n / ((n:ℝ)+(2*B-1))) F)
    (bayes : (2*B-1)*F ≤ 1/2+8*B*e) :
    (B-(1-p 0))/B ≤ 8*B*(1+2*B)*e := by
  have hB : 0 < B := by linarith
  have main := sharpenZero p (2*B-1) M B F (by linarith) pos prob mean budget den
  have h := mul_le_mul_of_nonneg_left bayes
    (show 0 ≤ (1+(2*B-1))*(2+(2*B-1)) from
      mul_nonneg (by linarith) (by linarith))
  rw [div_le_iff₀ hB]
  linarith

/-- Formula for the independent length design supported on 0,1,2. -/
theorem envelope (a B c : ℝ) (hc : 0 < c) :
    (1-a)/c+(2*a-B)/(1+c)+(B-a)/(2+c)
      = (1-B)/c+B/(1+c) + (B-a)*(2/(c*(1+c)*(2+c))) := by
  rw [← originToTwo c hc]
  ring

theorem threeMass (a B : ℝ) (ha : 1/2 ≤ a) (hb : a ≤ B) (hb1 : B ≤ 1) :
    0 ≤ 1-a ∧ 0 ≤ 2*a-B ∧ 0 ≤ B-a ∧
    1-a+(2*a-B)+(B-a) = 1 ∧ (2*a-B)+2*(B-a) = B := by
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith, by ring, by ring⟩

/-- A finite certificate: the conditional cross-term cancels exactly. -/
theorem sixPointDistances : (1:ℝ)-(1/2+1/4)/2=5/8 ∧
    (5/8-1/2)/2=(1:ℝ)/16 ∧ (1/8-1/16)/2=(1:ℝ)/32 := by norm_num

theorem sixPointCap (a : ℝ) (h : a*(1/2+1/4) ≤ 1/2) : a ≤ 2/3 := by
  linarith

theorem reverseCap (a : ℝ) (h : a/4 ≤ 1/8) : a ≤ 1/2 := by
  linarith

theorem signalGate (b : ℝ) (r : ℕ) (f d : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (h : d*f < 0) :
    0 < d*b^r*(b-1)*f := by
  calc
    0 < (-(d*f))*b^r*(1-b) :=
      mul_pos (mul_pos (neg_pos.mpr h) (pow_pos hb r)) (by linarith)
    _ = _ := by ring

end EventRisk

/- Measure -/
open MeasureTheory Filter
namespace EventRisk
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Arbitrary probability space, no upper bound on the integer random variable. -/
theorem lawOfEquality (L : Ω → ℕ) (r : ℕ) (c B : ℝ) (hc : 0 < c)
    (hL : Integrable (fun x => (L x:ℝ)) μ)
    (hD : Integrable (fun x => 1 / ((L x:ℝ)+c)) μ)
    (budget : (∫ x, (L x:ℝ) ∂μ) ≤ B)
    (hit : ((r:ℝ)+c)*(r+1+c)*(∫ x, 1 / ((L x:ℝ)+c) ∂μ)
       ≤ ((r:ℝ)+(r+1:ℝ)+c)-B) :
    (∫ x, (L x:ℝ) ∂μ) = B ∧ ∀ᵐ x ∂μ, L x = r ∨ L x = r+1 := by
  let a := ((r:ℝ)+c)*(r+1+c)
  let b := (r:ℝ)+(r+1:ℝ)+c
  let f := fun x : Ω => a*(1/((L x:ℝ)+c)) - (b-(L x:ℝ))
  have hfi : Integrable f μ := (hD.const_mul a).sub ((integrable_const b).sub hL)
  have hfun : ∀ x, f x = remTerm r c (L x) := by
    intro x
    have h := chord r (L x) c hc
    dsimp [f,a,b]
    rw [← mul_div_assoc, mul_one, h]
    ring
  have hp : 0 ≤ f := by
    intro x
    change 0 ≤ f x
    rw [hfun]
    exact rem_nonneg r (L x) c hc
  have hint : (∫ x, f x ∂μ) =
      a*(∫ x, 1/((L x:ℝ)+c) ∂μ) - (b - ∫ x, (L x:ℝ) ∂μ) := by
    unfold f
    have hfsub : Integrable (fun x => b - (L x:ℝ)) μ := (integrable_const b).sub hL
    rw [integral_sub (hD.const_mul a) hfsub,
      integral_const_mul, integral_sub (integrable_const b) hL, integral_const]
    simp
  have hn := integral_nonneg (μ := μ) hp
  change a*(∫ x, 1 / ((L x:ℝ)+c) ∂μ) ≤ b-B at hit
  have hz : (∫ x, f x ∂μ) = 0 := by linarith
  refine ⟨by linarith, ?_⟩
  have he := (integral_eq_zero_iff_of_nonneg hp hfi).mp hz
  filter_upwards [he] with x hx
  apply (rem_zero_iff r (L x) c hc).mp
  exact (hfun x).symm.trans hx

omit [IsProbabilityMeasure μ] in
/-- Orthogonal decomposition conditional on the vanishing of the cross term. -/
theorem squaredDecomp (p T m : Ω → ℝ)
    (ha : Integrable (fun x => (T x - m x)^2) μ)
    (hb : Integrable (fun x => (m x - p x)^2) μ)
    (hd : Integrable (fun x => (T x-m x)*(m x-p x)) μ)
    (h : (∫ x, (T x-m x)*(m x-p x) ∂μ) = 0) :
    (∫ x, (T x-p x)^2 ∂μ) =
    (∫ x, (T x-m x)^2 ∂μ) + (∫ x, (m x-p x)^2 ∂μ) := by
  have hf : (fun x => (T x - p x)^2) =
      (fun x => ((T x - m x)^2 + (m x - p x)^2) + 2*((T x-m x)*(m x-p x))) := by
    funext x
    ring
  have hs : Integrable (fun x => (T x-m x)^2+(m x-p x)^2) μ := ha.add hb
  rw [hf, integral_add hs (hd.const_mul 2), integral_add ha hb,
      integral_const_mul, h, mul_zero, add_zero]
end EventRisk

/- Tail -/
namespace EventRisk

theorem powBound (n : ℕ) (h : 2 ≤ n) : (n:ℝ)+5 ≤ (2:ℝ)^(n+1) := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The integer inequality (H), l = n + 4. -/
theorem longPath (n : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    4/(4+c)*((n:ℝ)+1/(2:ℝ)^(n+1)) ≤
      ((n:ℝ)+1)*(n+2)/((n:ℝ)+4+c) := by
  have nh : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  let t := 1/(2:ℝ)^(n+1)
  have h12 : (0 ≤ (n:ℝ)^2-n+2-4*t) ∧
      (0 ≤ (n:ℝ)^2-5*n+10-4*((n:ℝ)+5)*t) := by
    by_cases hx : n = 0
    · subst n
      norm_num [t]
    by_cases hy : n = 1
    · subst n
      norm_num [t]
    have h2 : 2 ≤ n := by omega
    have h2' : (2:ℝ) ≤ n := by exact_mod_cast h2
    have hgt : (n:ℝ)+5 ≤ 2^(n+1) := powBound n h2
    have hpow : 0 < (2:ℝ)^(n+1) := by positivity
    have ht : ((n:ℝ)+5)*t ≤ 1 := by
      dsimp [t]
      rw [← mul_div_assoc, mul_one, div_le_one hpow]
      exact hgt
    have ht' : t ≤ 1 := (div_le_one hpow).mpr (by linarith)
    have ha : 0 ≤ ((n:ℝ)-2)*(n-3) := by
      by_cases h3 : n=2
      · subst n
        norm_num
      have : 3 ≤ n := by omega
      have hh : (3:ℝ) ≤ n := by exact_mod_cast this
      exact mul_nonneg (by linarith) (by linarith)
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2') nh]
    · linarith
  have h4 : 0 < 4+c := by linarith
  have h5 : 0 < (n:ℝ)+4+c := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ h4 h5]
  have h := mul_nonneg (sub_nonneg.mpr hc) h12.1
  change 4 * ((n:ℝ)+t) * ((n:ℝ)+4+c) ≤ _
  linarith [h12.2]

theorem remSplit (x c : ℝ) (hc : 1 ≤ c) (hx : 3 ≤ x) :
    (x-1)*(x-2)/(x+c)-(x-2) =
      (1-2/(3+c))*(-1-(2+c)*(x-3)/(x+c)) := by
  have h₁ : 0 < 3+c := by linarith
  have h₂ : 0 < x+c := by linarith
  field_simp
  ring

theorem tailWeight (c : ℝ) (hc : 1 ≤ c) :
    2/(3+c)/4 ≤ (1-2/(3+c))*(4/(4+c))*((c+4)/(4*(c+3))) := by
  have hp : 0 < c := by linarith
  have eq : (1-2/(3+c))*(4/(4+c))*((c+4)/(4*(c+3))) =
      (1+c)/((3+c)*(3+c)) := by
    field_simp
    ring
  have hh : 2/(3+c)/4 = 2/((3+c)*4) := by field_simp
  rw [eq, hh, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hp.le]

theorem sameSide (d e z Z K : ℝ) (hK : 0 < K)
    (hd : d ≤ 2*Z) (hz : 0 ≤ z)
    (h : 0 < e → K*d/2 + K*e/4 ≤ K*Z) :
    2*d+e-z ≤ 4*Z := by
  rcases le_or_gt e 0 with he|he
  · linarith
  · have hh : K*(2*d+e) ≤ K*(4*Z) := by linarith [h he]
    linarith [le_of_mul_le_mul_left hh hK]

/-- Final implication after summing the positive path comparison (F). -/
theorem longPathGain (avG midG avT avJ G H e m k : ℝ)
    (hk : 0 ≤ k) (hav : avG-midG=m*(G-H)) (hh : 2*H=G-e)
    (hG : 2*avT ≤ midG+m*H) (hJ : k*(avG-2*avT) ≤ avJ) :
    k*m*e ≤ avJ := by
  have h1 : m*e ≤ avG-2*avT := by linarith [congrArg (fun y => m*y) hh]
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left h1 hk) hJ
end EventRisk

/- Sharp -/
namespace EventRisk
noncomputable def poly15 (x : ℝ) := x^4+3*x^3+x^2-4*x-3
noncomputable def coef15 (x : ℝ) := 16*(1+x)^2*(2+x)*(3+x)/x

theorem orderedQuartic (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    poly15 x ≤ poly15 y := by
  have h2 : 1 ≤ x^2 := by nlinarith
  have h3 : 1 ≤ y^2 := by nlinarith
  have h4 : 0 ≤ (x+y)*(x^2+y^2) := mul_nonneg (by linarith) (by positivity)
  have h5 : 0 ≤ x*y := mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ (x+y)*(x^2+y^2)+3*(x^2+x*y+y^2)+(x+y)-4 := by linarith
  unfold poly15
  linarith [mul_nonneg (sub_nonneg.mpr hxy) h6]

theorem root15 (c : ℝ) (hc : 1 ≤ c) (hz : poly15 c = 0) :
    1.14789903570 < c ∧ c < 1.14789903571 := by
  constructor
  · by_contra! h
    have hh := orderedQuartic c _ hc h
    rw [hz] at hh
    norm_num [poly15] at hh
  · by_contra! h
    have hh := orderedQuartic _ c (by norm_num) h
    rw [hz] at hh
    norm_num [poly15] at hh

theorem coefBracket (c : ℝ) (hc : 1 ≤ c) (hz : poly15 c = 0) :
    839.6397465 < coef15 c ∧ coef15 c < 839.6397466 := by
  have bounds := root15 c hc hz
  have hc0 : 0 < c := by linarith
  let N := fun x : ℝ => 16*(1+x)^2*(2+x)*(3+x)
  have lo : N 1.14789903570 ≤ N c := by
    dsimp [N]
    gcongr <;> linarith
  have hi : N c ≤ N 1.14789903571 := by
    dsimp [N]
    gcongr <;> linarith
  change 839.6397465 < N c / c ∧ N c / c < 839.6397466
  rw [lt_div_iff₀ hc0, div_lt_iff₀ hc0]
  norm_num [N] at lo hi
  unfold N
  constructor <;> linarith

theorem initialGap (B a : ℝ) (hb : 0 < B) :
    (B-a)/B = 1-a/B := by field_simp

theorem disjointBranch (mass0 mass1 mass2 a B : ℝ)
    (h0 : mass0 = 1-a) (h1 : mass1 = 2*a-B) (h2 : mass2 = B-a) :
    mass0+mass1+mass2 = 1 ∧ mass1+2*mass2 = B ∧ mass0-(mass1+mass2/2) =
    (2+B-5*a)/2 := by
  exact ⟨by linarith,by linarith,by linarith⟩
end EventRisk

/- Additional -/
namespace EventRisk

/-- At three signal frequencies 0,x,2x the exact same success mass is
    impossible unless it is zero. The model only needs these frequencies. -/
theorem rareThree (x a b s : ℝ) (hx : 0 < x)
    (h0 : a = s)
    (h1 : (1-x)*((1-x)*a+x*b) = s)
    (h2 : (1-2*x)*((1-2*x)*a+2*x*b) = s) :
    s = 0 := by
  have h : x^2 * (a-b) = 0 := by linarith
  have eq : a-b = 0 := (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [← sub_eq_zero.mp eq] at h1
  have h' : x*s = 0 := by
    rw [h0] at h1
    linarith
  exact (mul_eq_zero.mp h').resolve_left hx.ne'

/-- A nonnegative one-observation contribution to a target that vanishes
    quadratically at the endpoint must vanish identically. -/
theorem zeroAtBoundary (b k : ℝ) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (h : ∀ x : ℝ, 0 < x → x ≤ 1 → x*b ≤ k*x^2) : b = 0 := by
  by_contra hn
  have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hn)
  have hden : 0 < b+k := by linarith
  have hx : 0 < b/(b+k) := by positivity
  have hx1 : b/(b+k) ≤ 1 := by rw [div_le_iff₀ hden]; linarith
  have ht := h _ hx hx1
  have : b ≤ k*(b/(b+k)) := by
    apply le_of_mul_le_mul_left _ hx
    linarith
  rw [← mul_div_assoc, le_div_iff₀ hden] at this
  nlinarith [sq_pos_of_pos hp]

/-- Existence on the relevant branch, together with explicit coefficient
    bounds for both reconstruction criteria. -/
theorem exists15 : ∃ c : ℝ, 1 ≤ c ∧ poly15 c = 0 ∧
    839.6397465 < coef15 c ∧ coef15 c < 839.6397466 ∧
    419.81987325 < coef15 c / 2 ∧ coef15 c / 2 < 419.81987330 := by
  have hc : Continuous poly15 := by
    unfold poly15
    exact (((((continuous_id.pow 4).add
      (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_id.pow 2)).sub (continuous_const.mul continuous_id)).sub continuous_const)
  obtain ⟨c,hc',hz⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (poly15 1) (poly15 2) by
      norm_num [Set.mem_Icc, poly15])
  obtain ⟨hl,hu⟩ := coefBracket c hc'.1 hz
  exact ⟨c,hc'.1,hz,hl,hu,by linarith,by linarith⟩

end EventRisk

#print axioms EventRisk.chord
#print axioms EventRisk.rem_nonneg
#print axioms EventRisk.rem_zero_iff
#print axioms EventRisk.posterior_variance
#print axioms EventRisk.risk_algebra
#print axioms EventRisk.small_root
#print axioms EventRisk.originToTwo
#print axioms EventRisk.sharpSlope
#print axioms EventRisk.positiveChord
#print axioms EventRisk.recoverProduct
#print axioms EventRisk.extractBound
#print axioms EventRisk.extThin
#print axioms EventRisk.zeroBranchCost
#print axioms EventRisk.sharpBound
#print axioms EventRisk.gapSum
#print axioms EventRisk.sharpLower
#print axioms EventRisk.sharpEquality
#print axioms EventRisk.reciprocalSummable
#print axioms EventRisk.sharpenZero
#print axioms EventRisk.smallBudgetLinear
#print axioms EventRisk.envelope
#print axioms EventRisk.threeMass
#print axioms EventRisk.sixPointDistances
#print axioms EventRisk.sixPointCap
#print axioms EventRisk.reverseCap
#print axioms EventRisk.signalGate
#print axioms EventRisk.lawOfEquality
#print axioms EventRisk.squaredDecomp
#print axioms EventRisk.powBound
#print axioms EventRisk.longPath
#print axioms EventRisk.remSplit
#print axioms EventRisk.tailWeight
#print axioms EventRisk.sameSide
#print axioms EventRisk.longPathGain
#print axioms EventRisk.orderedQuartic
#print axioms EventRisk.root15
#print axioms EventRisk.coefBracket
#print axioms EventRisk.initialGap
#print axioms EventRisk.disjointBranch
#print axioms EventRisk.rareThree
#print axioms EventRisk.zeroAtBoundary
#print axioms EventRisk.exists15

/- A finite record is either one observation or an ordered pair. The masks
   none, some false, some true stand for *, 0, 1. We encode each successful
   subkernel by its action on an arbitrary real test function. Failure
   contributes zero. Identities hold algebraically, hence in particular for
   every p, t0, t1 in [0,1]. -/
namespace Six
noncomputable section

abbrev Obs := Bool × Option Bool
inductive Rec where
  | one (x : Obs)
  | two (x y : Obs)
  deriving DecidableEq

abbrev Test := Rec → ℝ

def given (z : Bool) (t : ℝ) (g : Obs → ℝ) : ℝ :=
  (g (z, none) + (1-t) * g (z, some false) + t * g (z, some true)) / 2

def law (p t0 t1 : ℝ) (g : Obs → ℝ) : ℝ :=
  (1-p) * given false t0 g + p * given true t1 g

def adaptAt (p t0 t1 : ℝ) (z : Bool) (t : ℝ) (f : Test) : ℝ :=
  given z t (fun x => match x.2 with
    | none => f (.one x)
    | some _ => law p t0 t1 (fun y => f (.two x y)))

def baseAt (p t0 t1 : ℝ) (z : Bool) (t : ℝ) (f : Test) : ℝ :=
  given z t (fun x => (f (.one x) + law p t0 t1 (fun y => f (.two x y))) / 2)

def adapt (p t0 t1 : ℝ) (f : Test) : ℝ :=
  (1-p) * adaptAt p t0 t1 false t0 f + p * adaptAt p t0 t1 true t1 f

def base (p t0 t1 : ℝ) (f : Test) : ℝ :=
  (1-p) * baseAt p t0 t1 false t0 f + p * baseAt p t0 t1 true t1 f

def forward (f : Test) : Test
  | .one x => f (.one x) / 3
  | .two x y => (f (.one x) + f (.two x y) + f (.two (x.1, none) y)) / 3

def backward (f : Test) : Test
  | .one x => match x.2 with
    | none => f (.one x)
    | some _ => 0
  | .two x y => match x.2 with
    | none => 0
    | some _ => f (.two x y)

theorem law_const (p t0 t1 a : ℝ) : law p t0 t1 (fun _ => a) = a := by
  unfold law given
  ring

theorem law_mix (p t0 t1 a : ℝ) (g h : Obs → ℝ) :
    law p t0 t1 (fun y => (a + g y + h y) / 3) =
      (a + law p t0 t1 g + law p t0 t1 h) / 3 := by
  unfold law given
  ring

theorem forward_given (p t0 t1 : ℝ) (z : Bool) (t : ℝ) (f : Test) :
    adaptAt p t0 t1 z t (forward f) = (2/3) * baseAt p t0 t1 z t f := by
  simp only [adaptAt, baseAt, given, forward, law_mix]
  ring

theorem backward_given (p t0 t1 : ℝ) (z : Bool) (t : ℝ) (f : Test) :
    baseAt p t0 t1 z t (backward f) = (1/2) * adaptAt p t0 t1 z t f := by
  simp only [adaptAt, baseAt, given, backward, law_const]
  ring

theorem forward_exact (p t0 t1 : ℝ) (f : Test) :
    adapt p t0 t1 (forward f) = (2/3) * base p t0 t1 f := by
  simp only [adapt, base, forward_given]
  ring

theorem backward_exact (p t0 t1 : ℝ) (f : Test) :
    base p t0 t1 (backward f) = (1/2) * adapt p t0 t1 f := by
  simp only [adapt, base, backward_given]
  ring

def atom (outcome : Rec) : Test := fun x => if x = outcome then 1 else 0

theorem forward_atom (p t0 t1 : ℝ) (outcome : Rec) :
    adapt p t0 t1 (forward (atom outcome)) = (2/3) * base p t0 t1 (atom outcome) :=
  forward_exact p t0 t1 (atom outcome)

theorem backward_atom (p t0 t1 : ℝ) (outcome : Rec) :
    base p t0 t1 (backward (atom outcome)) = (1/2) * adapt p t0 t1 (atom outcome) :=
  backward_exact p t0 t1 (atom outcome)

theorem normalize (p t0 t1 : ℝ) :
    adapt p t0 t1 (fun _ => 1) = 1 ∧ base p t0 t1 (fun _ => 1) = 1 := by
  constructor <;> simp only [adapt, base, baseAt, adaptAt, given, law_const] <;> ring

theorem success (p t0 t1 : ℝ) :
    adapt p t0 t1 (forward (fun _ => 1)) = 2/3 ∧
    base p t0 t1 (backward (fun _ => 1)) = 1/2 := by
  rw [forward_exact, backward_exact, (normalize p t0 t1).1, (normalize p t0 t1).2]
  simp

/-- Both subkernels send every [0,1]-valued test to a [0,1]-valued test.
    The unused row mass is the failure probability. -/
theorem forward_valid (f : Test) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (r : Rec) :
    0 ≤ forward f r ∧ forward f r ≤ 1 := by
  cases r with
  | one x =>
    rw [forward]
    have h := hf (.one x)
    constructor <;> linarith [h.1, h.2]
  | two x y =>
    rw [forward]
    have h := hf (.one x)
    have k := hf (.two x y)
    have m := hf (.two (x.1, none) y)
    constructor <;> linarith [h.1, h.2, k.1, k.2, m.1, m.2]

theorem backward_valid (f : Test) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (r : Rec) :
    0 ≤ backward f r ∧ backward f r ≤ 1 := by
  cases r with
  | one x =>
    rcases x with ⟨z, _ | h⟩
    · exact hf (.one (z, none))
    · exact ⟨le_rfl, zero_le_one⟩
  | two x y =>
    rcases x with ⟨z, _ | h⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hf (.two (z, some h) y)


end
end Six

#print axioms Six.law_const
#print axioms Six.law_mix
#print axioms Six.forward_given
#print axioms Six.backward_given
#print axioms Six.forward_exact
#print axioms Six.backward_exact
#print axioms Six.forward_atom
#print axioms Six.backward_atom
#print axioms Six.normalize
#print axioms Six.success
#print axioms Six.forward_valid
#print axioms Six.backward_valid
