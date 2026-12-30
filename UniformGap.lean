module

public import BayesSum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! A computable moment-matrix bound for the shortfall in §4.
    The measure is the *normalized* tilted prior on the unit interval. -/
namespace UniformGap
open MeasureTheory Finset Matrix BayesSum
noncomputable section

abbrev I := Set.Icc (0:ℝ) 1

def poly {m : ℕ} (b : Fin m → ℝ) (x : ℝ) := ∑ i, b i * x ^ (i:ℕ)

theorem poly_cont {m : ℕ} (b : Fin m → ℝ) : Continuous (poly b) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)

theorem poly_succ {m : ℕ} (b : Fin (m+1) → ℝ) (x : ℝ) :
    poly b x = b 0 + x * poly (fun i : Fin m => b i.succ) x := by
  unfold poly
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_sum]
  apply congrArg (b 0 + ·)
  exact sum_congr rfl (fun i _ => by ring)

theorem poly_unique {m : ℕ} (b : Fin m → ℝ) (hz : ∀ x : I, poly b x = 0) : b = 0 := by
  induction m with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ m ih =>
    have he : b 0 = 0 := by
      have h := hz ⟨0,le_rfl,zero_le_one⟩
      rw [poly_succ] at h
      simpa using h
    let d : Fin m → ℝ := fun i => b i.succ
    have hI : Set.EqOn (poly d) (fun _ => (0:ℝ)) (Set.Ioo (0:ℝ) 1) := by
      intro x hx
      have ht := hz ⟨x,hx.1.le,hx.2.le⟩
      rw [poly_succ, he, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_left hx.1.ne'
    have hC := hI.closure (poly_cont d) continuous_const
    rw [closure_Ioo zero_ne_one] at hC
    have hZ := ih d (fun x => hC x.2)
    funext i
    refine Fin.cases he (fun j => ?_) i
    exact congrFun hZ j

def gram (m : ℕ) (μ : Measure I) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∫ x : I, ((x:ℝ) ^ (i:ℕ)) * ((x:ℝ) ^ (j:ℕ)) ∂μ

def cap (m : ℕ) (μ : Measure I) := ∑ i, ∑ j, |(gram m μ)⁻¹ i j|

section
variable {m : ℕ} (μ : Measure I) [IsFiniteMeasure μ]

theorem compact_integrable {f : I → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hh : (Set.univ : Set I).Nonempty := ⟨⟨0,le_rfl,zero_le_one⟩,Set.mem_univ _⟩
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn hh hf.norm.continuousOn
  exact (integrable_const ‖f x‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hm (Set.mem_univ y))

theorem gram_vec (b : Fin m → ℝ) (i : Fin m) :
    (gram m μ *ᵥ b) i = ∫ x : I, (x:ℝ) ^ (i:ℕ) * poly b x ∂μ := by
  have h (j : Fin m) (x : I) :
      (x:ℝ)^(i:ℕ) * (b j * (x:ℝ)^(j:ℕ)) = ((x:ℝ)^(i:ℕ)*(x:ℝ)^(j:ℕ)) * b j := by ring
  simp only [poly, mul_sum, h]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, mulVec, dotProduct, gram, Matrix.of_apply]
  · intro j _
    apply compact_integrable μ
    exact ((continuous_subtype_val.pow _).mul (continuous_subtype_val.pow _)).mul continuous_const

theorem gram_energy (b : Fin m → ℝ) :
    (∫ x : I, (poly b x)^2 ∂μ) = ∑ i, b i * (gram m μ *ᵥ b) i := by
  have h (x : I) : (poly b x)^2 = ∑ i, b i * ((x:ℝ)^(i:ℕ) * poly b x) := by
    rw [sq]
    conv_lhs => lhs; unfold poly
    simp only [sum_mul, mul_assoc]
  simp_rw [h]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,gram_vec]
  · intro i _
    apply compact_integrable μ
    exact continuous_const.mul ((continuous_subtype_val.pow _).mul
      ((poly_cont b).comp continuous_subtype_val))

variable [Measure.IsOpenPosMeasure μ]

theorem gram_ker (b : Fin m → ℝ) (hb : gram m μ *ᵥ b = 0) : b = 0 := by
  have hz : (∫ x : I, (poly b x)^2 ∂μ) = 0 := by rw [gram_energy,hb]; simp
  have hc : Continuous (fun x : I => (poly b x)^2) :=
    ((poly_cont b).comp continuous_subtype_val).pow _
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (compact_integrable μ hc)).mp hz
  have he := Measure.eq_of_ae_eq hae hc continuous_const
  exact poly_unique b (fun x => sq_eq_zero_iff.mp (congrFun he x))

theorem gram_unit (m : ℕ) : IsUnit (gram m μ).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro b d h
  apply sub_eq_zero.mp
  apply gram_ker μ
  rw [mulVec_sub, h,sub_self]

omit [Measure.IsOpenPosMeasure μ] in
theorem moments_bound (b : Fin m → ℝ) (hb : ∀ x : I, 0 ≤ poly b x) (i : Fin m) :
    |(gram m μ *ᵥ b) i| ≤ ∫ x : I, poly b x ∂μ := by
  have hc : Continuous (fun x : I => poly b x) := (poly_cont b).comp continuous_subtype_val
  have hp : Continuous (fun x : I => (x:ℝ) ^ (i:ℕ)) := continuous_subtype_val.pow _
  rw [gram_vec,abs_of_nonneg]
  · exact integral_mono (compact_integrable μ (hp.mul hc)) (compact_integrable μ hc)
      (fun x => mul_le_of_le_one_left (hb x) (pow_le_one₀ x.2.1 x.2.2))
  · exact integral_nonneg (fun x => mul_nonneg (pow_nonneg x.2.1 _) (hb x))

omit [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] in
theorem cap_nonneg (m : ℕ) : 0 ≤ cap m μ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_bound (b : Fin m → ℝ) (hb : ∀ x : I, 0 ≤ poly b x) (i : Fin m) :
    |b i| ≤ (∑ j, |(gram m μ)⁻¹ i j|) * ∫ x : I, poly b x ∂μ := by
  have id : (gram m μ)⁻¹ *ᵥ (gram m μ *ᵥ b) = b := by
    rw [mulVec_mulVec,nonsing_inv_mul _ (gram_unit μ m),one_mulVec]
  have hi : |b i| = |∑ j, (gram m μ)⁻¹ i j * (gram m μ *ᵥ b) j| :=
    congrArg (fun v : Fin m → ℝ => |v i|) id.symm
  rw [hi, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (moments_bound μ b hb j) (abs_nonneg _)

theorem uniform_bound (b : Fin m → ℝ) (hb : ∀ x : I, 0 ≤ poly b x) (x : I) :
    poly b x ≤ cap m μ * ∫ y : I, poly b y ∂μ := by
  unfold cap
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  refine le_trans (le_abs_self _) (le_trans ?_ (coeff_bound μ b hb i))
  rw [abs_mul,abs_of_nonneg (pow_nonneg x.2.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ x.2.1 x.2.2)

/-- Uniform nonnegative-polynomial transfer after §4's tilted-prior bound.
    No minimum over estimators is required to be attained. -/
theorem transfer {ι Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {r : ℕ} {c B M ε : ℝ} (v : ClassRisk ι Ω Θ c B M) (i : ι)
    (hc : 0 < c) (hr : rootEquation r B c)
    (near : v.optimal ≤ value r B c + 4*ε)
    (h : I → ℝ) (hn : ∀ x, 0 ≤ h x)
    (hp : ∃ b : Fin (r+1) → ℝ, ∀ x : I, h x = poly b x)
    (havg : (∫ x, h x ∂μ) = B-M+(v.data i).distance r)
    (x : I) :
    h x ≤ cap (r+1) μ * (4*ε/(rho c * factor r c / a r c)) := by
  obtain ⟨b,hb⟩ := hp
  have hnon : ∀ t : I, 0 ≤ poly b t := fun t => (hb t) ▸ hn t
  have hu := uniform_bound μ b hnon x
  simp_rw [← hb] at hu
  rw [havg] at hu
  have hf := div_pos (mul_pos (rhopos hc) (factor_bounds r hc).1) (apos r hc)
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hf).mpr (v.minimax_stability i hc hr ε near)) (cap_nonneg μ _))

end

def early (r n : ℕ) : ℝ := if n ≤ r then 2 * ((r:ℝ)-n) + 1 else 0

/-- D_r + D_{r+1}, using only probabilities of stopping at or before r. -/
def short (r : ℕ) (B : ℝ) (q : ℕ → ℝ) :=
  B-((r:ℝ)+1) + ∑ n ∈ range (r+1), q n * early r n

theorem away_formula (r n : ℕ) :
    away r n = early r n - ((r:ℝ)+1) + n := by
  unfold away early
  by_cases hn : n ≤ r
  · rw [if_pos hn,Nat.cast_sub hn,Nat.sub_eq_zero_of_le (show n ≤ r+1 by omega), Nat.cast_zero]
    ring
  · rw [if_neg hn,Nat.cast_sub (show r+1 ≤ n by omega),
        Nat.sub_eq_zero_of_le (show r ≤ n by omega), Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    ring

theorem short_hasSum {r : ℕ} {B M : ℝ} {q : ℕ → ℝ}
    (h1 : HasSum q 1) (hm : HasSum (fun n => q n * (n:ℝ)) M) :
    HasSum (fun n => q n * away r n) (short r B q - B + M) := by
  have hq : HasSum (fun n => q n * early r n) (∑ n ∈ range (r+1), q n * early r n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [mem_range] at hn
    rw [early,if_neg (show ¬ n ≤ r by omega),mul_zero]
  rw [show short r B q - B + M =
    ((∑ n ∈ range (r+1), q n * early r n) - 1*((r:ℝ)+1)) + M by unfold short; ring]
  apply ((hq.sub (h1.mul_right ((r:ℝ)+1))).add hm).congr_fun
  intro n
  rw [away_formula]
  ring

theorem short_nonneg {r : ℕ} {B M : ℝ} {q : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ q n) (h1 : HasSum q 1)
    (hm : HasSum (fun n => q n * (n:ℝ)) M) (hM : M ≤ B) :
    0 ≤ short r B q := by
  have h := (short_hasSum (r:=r) (B:=B) h1 hm).nonneg
    (fun i => mul_nonneg (hn i) (by unfold away; positivity))
  linarith only [h,hM]

theorem short_distance {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {B M c R : ℝ} (u : Rows Ω Θ c B M R) (r : ℕ) :
    short r B u.q = B-M+u.distance r := by
  rw [Rows.distance, (short_hasSum (r:=r) (B:=B) u.total u.mean).tsum_eq]
  ring

theorem poly_constant (r : ℕ) (C x : ℝ) :
    poly (fun i : Fin (r+1) => if i=0 then C else 0) x = C := by
  rw [poly_succ]
  simp [poly]

/-- Polynomiality descends to D_r+D_{r+1}, without a bound on the late paths. -/
theorem short_polynomial {r : ℕ} (B : ℝ) {q : I → ℕ → ℝ}
    (hp : ∀ n ≤ r, ∃ b : Fin (r+1) → ℝ, ∀ x : I, q x n = poly b x) :
    ∃ b : Fin (r+1) → ℝ, ∀ x : I, short r B (q x) = poly b x := by
  let c : Fin (r+1) → ℝ := fun i => if i=0 then B-((r:ℝ)+1) else 0
  let b : ℕ → Fin (r+1) → ℝ := fun n =>
    if p : n ≤ r then Classical.choose (hp n p) else 0
  refine ⟨fun i => c i + ∑ n ∈ range (r+1), (b n i) * early r n, ?_⟩
  intro x
  unfold short poly
  simp only [add_mul, sum_add_distrib]
  rw [← poly_constant r (B-((r:ℝ)+1)) (x:ℝ)]
  apply congrArg (poly c x + ·)
  simp only [sum_mul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro n hn
  have hnr := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have hx : q x n = poly (b n) x := by
    rw [show b n = Classical.choose (hp n hnr) by simp [b,hnr]]
    exact Classical.choose_spec (hp n hnr) x
  rw [hx, poly, sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem short_integral (μ : Measure I) [IsProbabilityMeasure μ]
    {r : ℕ} (B : ℝ) {q : I → ℕ → ℝ} {p : ℕ → ℝ}
    (hp : ∀ n ≤ r, ∃ b : Fin (r+1) → ℝ, ∀ x : I, q x n = poly b x)
    (ht : ∀ n ≤ r, (∫ x, q x n ∂μ) = p n) :
    (∫ x, short r B (q x) ∂μ) = short r B p := by
  have hi : ∀ n ∈ range (r+1), Integrable (fun x => q x n * early r n) μ := by
    intro n hn
    obtain ⟨b,hb⟩ := hp n (Nat.lt_succ_iff.mp (mem_range.mp hn))
    simp_rw [hb]
    exact (compact_integrable μ ((poly_cont b).comp continuous_subtype_val)).mul_const _
  unfold short
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi),integral_finsetSum _ hi,
    integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  apply congrArg (B-((r:ℝ)+1) + ·)
  apply sum_congr rfl
  intro n hn
  rw [integral_mul_const, ht n (Nat.lt_succ_iff.mp (mem_range.mp hn))]

/-- Uniform shortfall estimate. Only the short-record components n ≤ r
    are required to admit degree-r expressions or an integral link. -/
theorem uniform_stability (μ : Measure I) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {ι Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {r : ℕ} {c B M ε : ℝ} (v : ClassRisk ι Ω Θ c B M) (i : ι)
    (hc : 0 < c) (hr : rootEquation r B c)
    (near : v.optimal ≤ value r B c + 4*ε)
    (q : I → ℕ → ℝ)
    (hn : ∀ x n, 0 ≤ q x n) (h1 : ∀ x, HasSum (q x) 1)
    (hm : ∀ x, ∃ y ≤ B, HasSum (fun n => q x n * (n:ℝ)) y)
    (hp : ∀ n ≤ r, ∃ b : Fin (r+1) → ℝ, ∀ x : I, q x n = poly b x)
    (ht : ∀ n ≤ r, (∫ x, q x n ∂μ) = (v.data i).q n)
    (x : I) :
    short r B (q x) ≤ cap (r+1) μ * (4*ε/(rho c * factor r c / a r c)) := by
  refine transfer μ v i hc hr near (fun y => short r B (q y)) ?_
    (short_polynomial B hp) ((short_integral μ B hp ht).trans (short_distance (v.data i) r)) x
  intro y
  obtain ⟨z,hz,hs⟩ := hm y
  exact short_nonneg (hn y) (h1 y) hs hz


/-- Multiply by a power of p and a power of (1-p). A direct proof by
    descending the second exponent also handles zero exponents. -/
theorem monomial (r j k : ℕ) (h : j+k ≤ r) (c : ℝ) :
    ∃ b : Fin (r+1) → ℝ, ∀ x : ℝ, c * x^j * (1-x)^k = poly b x := by
  induction k generalizing j with
  | zero =>
    let w : Fin (r+1) := ⟨j, by omega⟩
    refine ⟨fun i => if i = w then c else 0,?_⟩
    intro x
    unfold poly
    rw [sum_eq_single w]
    · simp [w]
    · intro i _ hi
      simp [hi]
    · simp
  | succ k ih =>
    obtain ⟨d,hd⟩ := ih j (by omega)
    obtain ⟨e,he⟩ := ih (j+1) (by omega)
    refine ⟨fun i => d i - e i,?_⟩
    intro x
    have hs : poly (fun i => d i - e i) x = poly d x - poly e x := by
      simp only [poly,sub_mul,sum_sub_distrib]
    rw [hs,← hd,← he, pow_succ, pow_succ]
    ring

/-- Each stopped-length probability is a nonnegative-coefficient sum of
    these monomials. The coefficient need not be the binomial mass. -/
theorem bernstein (r n : ℕ) (hn : n ≤ r) (C : ℕ → ℝ) :
    ∃ b : Fin (r+1) → ℝ, ∀ x : ℝ,
    (∑ j ∈ range (n+1), C j * x^j * (1-x)^(n-j)) = poly b x := by
  have he (j : ℕ) (hj : j ≤ n) :=
    monomial r j (n-j) (by omega) (C j)
  let b : ℕ → Fin (r+1) → ℝ := fun j =>
    if hj : j ≤ n then Classical.choose (he j hj) else 0
  refine ⟨fun i => ∑ j ∈ range (n+1), b j i,?_⟩
  intro x
  simp only [poly, sum_mul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro j hj
  have hjn := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show b j = Classical.choose (he j hjn) by simp [b,hjn]]
  exact Classical.choose_spec (he j hjn) x

theorem stopped_polynomials {r : ℕ} {q : I → ℕ → ℝ}
    (hq : ∀ n ≤ r, ∃ C : ℕ → ℝ, ∀ x : I,
      q x n = ∑ j ∈ range (n+1), C j * (x:ℝ)^j * (1-(x:ℝ))^(n-j)) :
    ∀ n ≤ r, ∃ b : Fin (r+1) → ℝ, ∀ x : I, q x n = poly b x := by
  intro n hn
  obtain ⟨C,hC⟩ := hq n hn
  obtain ⟨b,hb⟩ := bernstein r n hn C
  exact ⟨b,fun x => (hC x).trans (hb x)⟩



end
end UniformGap
