module

public import RiskModel
public import EventRisk

@[expose] public section

/-!
# Posterior rows, arbitrary observation spaces, and unbounded lengths

All risks in this file use the signed scale θ = 2p-1 and T = 2T_p-1,
so they are FOUR times the squared risks on the probability scale.
The posterior may be a measure on any measurable space. The analytic
inputs are its first two moments and the normalization and first moment
of the tilted length law. No posterior orthogonality, risk separation,
minimum attainment, or bounded horizon is assumed.
-/

namespace BayesSum
open MeasureTheory EventRisk
noncomputable section

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

def b (r : ℕ) (c : ℝ) := ((r:ℝ)+(r+1:ℝ)+c)

theorem apos (r : ℕ) {c : ℝ} (hc : 0 < c) : 0 < a r c := by
  unfold a
  positivity

theorem rhopos {c : ℝ} (hc : 0 < c) : 0 < rho c := by
  unfold rho
  positivity

theorem weighted_cost (l c : ℝ) (hl : 0 ≤ l) (hc : 0 < c) :
    cost l c + score l c/(1+c) = rho c / (l+c) := by
  have hh : 0 < l+c := by positivity
  have hp : 0 < 1+c := by positivity
  unfold cost score rho
  field_simp
  ring

/-- Identifies the chord lower bound with four times (3.2), using
only the root condition, not an assumed equality of the two risks. -/
theorem reference {r : ℕ} {B c : ℝ} (hc : 0 < c) (hr : rootEquation r B c) :
    a r c * value r B c = rho c * (b r c - B) := by
  have h0 := weighted_cost r c (Nat.cast_nonneg _) hc
  have h1 := weighted_cost ((r:ℝ)+1) c (by positivity) hc
  have hval : value r B c = ((r:ℝ)+1-B)*(rho c/(r+c)) +
      (B-r)*(rho c/(r+1+c)) := by
    unfold value
    rw [← h0, ← h1]
    unfold rootEquation at hr
    rw [mul_add, mul_add (B-(r:ℝ)), ← mul_div_assoc, ← mul_div_assoc]
    have hh := congrArg (fun x : ℝ => x/(1+c)) hr
    rw [add_div, zero_div] at hh
    linarith only [hh]
  rw [hval]
  unfold a b
  have h2 : 0 < (r:ℝ)+c := by positivity
  have h3 : 0 < (r:ℝ)+1+c := by positivity
  field_simp
  ring

/-- Here the variance formula for the posterior mean m, equivalently its
second raw moment, is an input. No cross-term assumption is needed. -/
structure Moment (μ : Measure Θ) (θ : Θ → ℝ) (m d : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  first : Integrable θ μ
  second : Integrable (fun y => (θ y)^2) μ
  mean : (∫ y, θ y ∂μ) = m
  beta : (∫ y, (θ y)^2 ∂μ) = m^2+(1-m^2)/(d+1)

/-- Posterior orthogonality derived by integration; the tilt term is
the posterior expectation of 1-θ², not a deterministic prior weight. -/
theorem posterior {μ : Measure Θ} {θ : Θ → ℝ} {m d : ℝ}
    (h : Moment μ θ m d) (hd : 0 < d) (T : ℝ) :
    (∫ y, (T-θ y)^2 ∂μ) =
      (T-m)^2 + (∫ y, (1-(θ y)^2) ∂μ)/d := by
  letI := h.prob
  have hs : (fun y => (T-θ y)^2) = (fun y => (T^2-2*T*θ y)+(θ y)^2) := by
    funext y
    ring
  have hi : Integrable (fun y => T^2-2*T*θ y) μ :=
    (integrable_const _).sub (h.first.const_mul _)
  rw [hs,integral_add hi h.second,
      integral_sub (integrable_const _) (h.first.const_mul _),
      integral_const_mul,h.mean,integral_sub (integrable_const _) h.second,
      h.beta,integral_const,integral_const]
  simp
  have hv := posterior_variance ((1-m^2)/(d+1)) m d hd rfl
  rw [show 1-(m^2+(1-m^2)/(d+1)) = 1-m^2-(1-m^2)/(d+1) by ring,
      ← hv]
  ring


/-- μ n is the finite submeasure of observed records of length n, including
the mass of that length. π n x is the posterior given that record.
q n is the normalized tilted mass at n. The integral identity defining
q is a disintegration input; it takes the tilt 1-θ² through conditioning.
M is the tilted mean. R is the actual integrated signed risk. -/
structure Rows (Ω Θ : Type*) [MeasurableSpace Ω] [MeasurableSpace Θ]
    (c B M R : ℝ) where
  μ : ℕ → Measure Ω
  π : ℕ → Ω → Measure Θ
  θ : Θ → ℝ
  T : ℕ → Ω → ℝ
  m : ℕ → Ω → ℝ
  q : ℕ → ℝ
  moments : ∀ n x, Moment (π n x) θ (m n x) ((n:ℝ)+c)
  integrable_error : ∀ n, Integrable (fun x => (T n x-m n x)^2) (μ n)
  integrable_tilt : ∀ n, Integrable (fun x => ∫ y, 1-(θ y)^2 ∂π n x) (μ n)
  tilt : ∀ n, (∫ x, ∫ y, 1-(θ y)^2 ∂π n x ∂μ n) = rho c * q n
  nonneg : ∀ n, 0 ≤ q n
  total : HasSum q 1
  mean : HasSum (fun n => q n * (n:ℝ)) M
  budget : M ≤ B
  risk : HasSum (fun n => ∫ x, ∫ y, (T n x-θ y)^2 ∂π n x ∂μ n) R

variable {r : ℕ} {c B M R : ℝ}
def Rows.err (u : Rows Ω Θ c B M R) (n : ℕ) :=
  ∫ x, (u.T n x-u.m n x)^2 ∂u.μ n
def Rows.reciprocal (u : Rows Ω Θ c B M R) :=
  ∑' n, u.q n/((n:ℝ)+c)
def Rows.regret (u : Rows Ω Θ c B M R) :=
  ∑' n, u.err n
def Rows.residual (u : Rows Ω Θ c B M R) (r : ℕ) :=
  ∑' n, u.q n * remTerm r c n

theorem Rows.error_nonneg (u : Rows Ω Θ c B M R) (n : ℕ) : 0 ≤ u.err n :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem Rows.inverse_sum (u : Rows Ω Θ c B M R) (hc : 0 < c) :
    HasSum (fun n => u.q n/((n:ℝ)+c)) u.reciprocal :=
  (reciprocalSummable u.q c hc u.nonneg u.total).hasSum

theorem Rows.by_length (u : Rows Ω Θ c B M R) (hc : 0 < c) (n : ℕ) :
    (∫ x, ∫ y, (u.T n x-u.θ y)^2 ∂u.π n x ∂u.μ n) =
      u.err n + rho c * (u.q n / ((n:ℝ)+c)) := by
  have hp : 0 < (n:ℝ)+c := by positivity
  have h := fun x => posterior (u.moments n x) hp (u.T n x)
  simp_rw [h]
  rw [integral_add (u.integrable_error n) ((u.integrable_tilt n).div_const _),
      integral_div, u.tilt n, mul_div_assoc]
  rfl

/-- Equation (3.3) with all lengths, obtained by summing the separated
posteriors and invoking convergence only for the observed risk. -/
theorem Rows.decompose (u : Rows Ω Θ c B M R) (hc : 0 < c) :
    HasSum u.err (R - rho c * u.reciprocal) := by
  apply (u.risk.sub ((u.inverse_sum hc).mul_left (rho c))).congr_fun
  intro n
  rw [u.by_length hc n]
  ring

theorem Rows.remainder_sum (u : Rows Ω Θ c B M R) (hc : 0 < c) (r : ℕ) :
    HasSum (fun n => u.q n * remTerm r c n)
      (a r c * u.reciprocal - (b r c - M)) :=
  gapSum u.q r c M u.reciprocal hc u.total u.mean (u.inverse_sum hc)

/-- The exact formula (3.4); the weighted mean deficit and the integer
remainder are separated, not replaced by their nonnegative lower bound. -/
theorem Rows.identity (u : Rows Ω Θ c B M R) (hc : 0 < c) (hr : rootEquation r B c) :
    a r c * (R-value r B c) =
      a r c * u.regret + rho c * (B-M+u.residual r) := by
  have he : u.regret = R-rho c*u.reciprocal := (u.decompose hc).tsum_eq
  have hs : u.residual r = a r c * u.reciprocal - (b r c - M) :=
    (u.remainder_sum hc r).tsum_eq
  rw [he,hs,mul_sub (a r c) R (value r B c),reference hc hr]
  ring

theorem Rows.bounds (u : Rows Ω Θ c B M R) (hc : 0 < c) (r : ℕ) :
    0 ≤ u.regret ∧ 0 ≤ u.residual r ∧ 0 ≤ B-M+u.residual r :=
  ⟨tsum_nonneg u.error_nonneg,
    tsum_nonneg (fun n => mul_nonneg (u.nonneg n) (rem_nonneg r n c hc)),
    add_nonneg (sub_nonneg.mpr u.budget)
      (tsum_nonneg (fun n => mul_nonneg (u.nonneg n) (rem_nonneg r n c hc)))⟩

theorem Rows.lower (u : Rows Ω Θ c B M R) (hc : 0 < c) (hr : rootEquation r B c) :
    value r B c ≤ R := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (apos r hc)
  rw [u.identity hc hr]
  exact add_nonneg (mul_nonneg (apos r hc).le (u.bounds hc r).1)
    (mul_nonneg (rhopos hc).le (u.bounds hc r).2.2)

/-- A sharp integrated lower bound forces both the exact tilted masses
and equality with the posterior mean on every row, almost everywhere
with respect to the prior-predictive record law. -/
theorem Rows.equality (u : Rows Ω Θ c B M R) (hc : 0 < c) (hr : rootEquation r B c)
    (hit : R ≤ value r B c) :
    R = value r B c ∧ M = B ∧ u.q r = (r:ℝ)+1-B ∧ u.q (r+1) = B-r ∧
    (∀ n, n ≠ r → n ≠ r+1 → u.q n = 0) ∧
    (∀ n, ∀ᵐ x ∂u.μ n, u.T n x = u.m n x) := by
  have eq := le_antisymm hit (u.lower hc hr)
  have hde := u.decompose hc
  have hpos := hde.nonneg u.error_nonneg
  have a0 := apos r hc
  have ρ0 := rhopos hc
  have hu : a r c * u.reciprocal ≤ b r c - B := by
    apply le_of_mul_le_mul_left _ ρ0
    rw [← reference hc hr]
    linarith only [mul_nonneg a0.le hpos, mul_le_mul_of_nonneg_left hit a0.le]
  have hl : b r c-B ≤ a r c*u.reciprocal :=
    sharpLower u.q r c M B u.reciprocal hc u.nonneg u.total u.mean u.budget (u.inverse_sum hc)
  obtain ⟨hM,hm,hw,hrest⟩ :=
    sharpEquality u.q r c M B u.reciprocal hc u.nonneg u.total u.mean u.budget
      (u.inverse_sum hc) hu
  refine ⟨eq,hM,hm,hw,hrest,?_⟩
  have hreg : R-rho c*u.reciprocal = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left a0.ne'
    rw [mul_sub, congrArg (fun x => a r c * x) eq, reference hc hr, ← le_antisymm hu hl]
    ring
  rw [hreg] at hde
  intro n
  have he : u.err n = 0 := le_antisymm
    (le_hasSum hde n (fun i _ => u.error_nonneg i)) (u.error_nonneg n)
  have hv := (integral_eq_zero_iff_of_nonneg (f := fun x => (u.T n x-u.m n x)^2)
    (fun _ => sq_nonneg _) (u.integrable_error n)).mp he
  filter_upwards [hv] with x hx
  change (u.T n x-u.m n x)^2 = 0 at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Integer distance to {r,r+1}, on the real scale (the missing counts
below r and the excess above r+1). -/
def away (r n : ℕ) : ℝ :=
  ((r-n:ℕ):ℝ) + ((n-(r+1):ℕ):ℝ)


theorem factor_bounds (r : ℕ) (hc : 0 < c) :
    0 < factor r c ∧ factor r c ≤ 1 := by
  have hp : 0 < (r:ℝ)+2+c := by positivity
  unfold factor
  exact ⟨by positivity, (div_le_one hp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])⟩

theorem distance_bound (r n : ℕ) (hc : 0 < c) :
    factor r c * away r n ≤ remTerm r c n := by
  have h0 := Nat.cast_nonneg (α := ℝ) r
  have hp : 0 < (n:ℝ)+c := by positivity
  have hq : 0 < (r:ℝ)+2+c := by positivity
  unfold away remTerm factor
  rcases lt_trichotomy n r with h|h|h
  · have hx : (n:ℝ)+1 ≤ r := by exact_mod_cast h
    rw [Nat.cast_sub h.le, Nat.sub_eq_zero_of_le (show n ≤ r+1 by omega),
      Nat.cast_zero,add_zero,div_mul_eq_mul_div,div_le_div_iff₀ hq hp]
    have hl : 2*((n:ℝ)+c) ≤ ((r:ℝ)+1-n)*((r:ℝ)+2+c) := by
      linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ (r:ℝ)+1-n by linarith) hq.le,hx]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (r:ℝ)-n by linarith)]
  · subst n
    simp
  · have hn : r+1 ≤ n := h
    rw [Nat.cast_sub hn, Nat.sub_eq_zero_of_le h.le,Nat.cast_zero,zero_add,Nat.cast_add,
      Nat.cast_one,div_mul_eq_mul_div, div_le_div_iff₀ hq hp]
    by_cases ha : n = r+1
    · subst n
      simp
    have hx : (r:ℝ)+2 ≤ n := by exact_mod_cast (show r+2 ≤ n by omega)
    have hl : 2*((n:ℝ)+c) ≤ ((n:ℝ)-r)*((r:ℝ)+2+c) := by
      linarith only [mul_nonneg (show 0 ≤ (n:ℝ)-r-2 by linarith)
        (show 0 ≤ (r:ℝ)+c by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (n:ℝ)-(r+1:ℝ) by linarith)]

def Rows.distance (u : Rows Ω Θ c B M R) (r : ℕ) :=
  ∑' n, u.q n * away r n

/-- The mean-distance estimate, including convergence, follows from
the previously established absolutely summable nonnegative remainder. -/
theorem Rows.distance_bound (u : Rows Ω Θ c B M R) (hc : 0 < c) (r : ℕ) :
    HasSum (fun n => u.q n * away r n) (u.distance r) ∧
    factor r c * (B-M+u.distance r) ≤ B-M+u.residual r := by
  obtain ⟨hf,hf'⟩ := factor_bounds r hc
  have h : ∀ n, factor r c * (u.q n * away r n) ≤ u.q n * remTerm r c n := by
    intro n
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (BayesSum.distance_bound r n hc) (u.nonneg n)
  have hs : HasSum (fun n => u.q n * remTerm r c n) (u.residual r) :=
    (u.remainder_sum hc r).summable.hasSum
  have ht : Summable (fun n => factor r c * (u.q n * away r n)) := by
    apply Summable.of_nonneg_of_le _ h hs.summable
    intro n
    exact mul_nonneg hf.le (mul_nonneg (u.nonneg n) (by unfold away; positivity))
  have hk : Summable (fun n => u.q n * away r n) := by
    apply (ht.mul_left (factor r c)⁻¹).congr
    intro n
    exact inv_mul_cancel_left₀ hf.ne' _
  refine ⟨hk.hasSum,?_⟩
  rw [mul_add]
  exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr u.budget) hf')
    (hasSum_le h (hk.hasSum.mul_left _) hs)

/-- This is the normalized-prior version of (4.3), retaining the error
of the estimator as an extra nonnegative term. -/
theorem Rows.stability (u : Rows Ω Θ c B M R) (hc : 0 < c) (hr : rootEquation r B c)
    (ε : ℝ) (risk_upper : R ≤ value r B c + 4*ε) :
    u.regret + rho c * factor r c / a r c * (B-M+u.distance r) ≤ 4*ε := by
  have h := mul_le_mul_of_nonneg_left (u.distance_bound hc r).2 (rhopos hc).le
  have hcost := mul_le_mul_of_nonneg_left risk_upper (apos r hc).le
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ (apos r hc)]
  linarith only [u.identity hc hr,h,hcost]

/-- Shared tilted law for an arbitrary nonempty class of estimators.
The family U may use a different integrated upper bound for each
estimator. W is the uniform or worst-case risk dominating that average.
The infimum need not be attained. -/
structure ClassRisk (ι Ω Θ : Type*) [MeasurableSpace Ω] [MeasurableSpace Θ]
    (c B M : ℝ) where
  integrated : ι → ℝ
  worst : ι → ℝ
  data : ∀ i, Rows Ω Θ c B M (integrated i)
  domination : ∀ i, integrated i ≤ worst i
  common : ∀ i j, (data i).q = (data j).q

variable {ι : Type*}

def ClassRisk.optimal (v : ClassRisk ι Ω Θ c B M) := ⨅ i, v.worst i

theorem ClassRisk.bayes_inf (v : ClassRisk ι Ω Θ c B M) (hc : 0 < c) (i : ι) :
    rho c * (v.data i).reciprocal ≤ v.optimal := by
  letI : Nonempty ι := ⟨i⟩
  apply le_ciInf
  intro j
  unfold Rows.reciprocal
  rw [v.common i j]
  exact (sub_nonneg.mp (((v.data j).decompose hc).nonneg (v.data j).error_nonneg)).trans
    (v.domination j)

theorem ClassRisk.minimax_lower [Nonempty ι] (v : ClassRisk ι Ω Θ c B M)
    (hc : 0 < c) (hr : rootEquation r B c) : value r B c ≤ v.optimal := by
  apply le_ciInf
  intro i
  exact ((v.data i).lower hc hr).trans (v.domination i)

theorem ClassRisk.minimax_equality (v : ClassRisk ι Ω Θ c B M) (i : ι)
    (hc : 0 < c) (hr : rootEquation r B c) (hit : v.optimal ≤ value r B c) :
    M = B ∧ (v.data i).q r = (r:ℝ)+1-B ∧ (v.data i).q (r+1) = B-r ∧
    (∀ n, n ≠ r → n ≠ r+1 → (v.data i).q n = 0) := by
  let u := v.data i
  apply sharpEquality u.q r c M B u.reciprocal hc u.nonneg u.total u.mean u.budget
    (u.inverse_sum hc)
  change a r c * (v.data i).reciprocal ≤ b r c-B
  apply le_of_mul_le_mul_left _ (rhopos hc)
  rw [← reference hc hr,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((v.bayes_inf hc i).trans hit) (apos r hc).le

/-- A bound at the level of the infimum, without choosing any optimal
estimator. The left side is u_B times the tilted integral of D_r+D_m. -/
theorem ClassRisk.minimax_stability (v : ClassRisk ι Ω Θ c B M) (i : ι)
    (hc : 0 < c) (hr : rootEquation r B c) (ε : ℝ)
    (near : v.optimal ≤ value r B c + 4*ε) :
    rho c * factor r c / a r c * (B-M+(v.data i).distance r) ≤ 4*ε := by
  let u := v.data i
  have h := mul_le_mul_of_nonneg_left (u.distance_bound hc r).2 (rhopos hc).le
  have hcost := mul_le_mul_of_nonneg_left ((v.bayes_inf hc i).trans near) (apos r hc).le
  have hs : u.residual r = a r c * u.reciprocal - (b r c - M) :=
    (u.remainder_sum hc r).tsum_eq
  rw [hs] at h
  change a r c * (rho c * u.reciprocal) ≤ a r c * (value r B c+4*ε) at hcost
  change rho c * factor r c / a r c * (B-M+u.distance r) ≤ 4*ε
  rw [div_mul_eq_mul_div, div_le_iff₀ (apos r hc)]
  linarith only [reference hc hr,h,hcost]

/-- The central and endpoint risks agree for the reference experiment
whenever the root condition holds. The two signed risks of a fixed
length enter here after the elementary variance calculation. -/
theorem reference_equalizer {y : ℝ} (hr : rootEquation r B c) :
    ((r:ℝ)+1-B)*(((r:ℝ)+(c^2-r)*y^2)/(r+c:ℝ)^2) +
      (B-r)*(((r:ℝ)+1+(c^2-(r+1:ℝ))*y^2)/(r+1+c:ℝ)^2) = value r B c := by
  have h : ((r:ℝ)+1-B)*((r:ℝ)+(c^2-r)*y^2) / (r+c:ℝ)^2 +
      (B-r)*((r:ℝ)+1+(c^2-(r+1:ℝ))*y^2)/(r+1+c:ℝ)^2 =
      value r B c + (((r:ℝ)+1-B)*score r c + (B-r)*score (r+1:ℝ) c)*y^2 := by
    unfold value cost score
    simp only [div_eq_mul_inv]
    ring
  unfold rootEquation at hr
  rw [hr,zero_mul,add_zero] at h
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact h

/-- The small-budget endpoint prior. On the no-record branch T is
independent of the endpoint; the contribution above one is exactly
its integrated squared displacement from the midpoint (signed scale). -/
theorem endpoint_prior (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℝ)
    (hi : Integrable (fun x => (T x)^2) μ) :
    (∫ x, ((T x-1)^2+(T x+1)^2)/2 ∂μ) = 1 + ∫ x, (T x)^2 ∂μ := by
  have h : (fun x => ((T x-1)^2+(T x+1)^2)/2) = (fun x => 1+(T x)^2) := by
    funext x
    ring
  rw [h,integral_add (integrable_const _) hi,integral_const]
  simp

theorem zero_budget_deficit (q : ℕ → ℝ) (hn : ∀ n, 0 ≤ q n) (hq : HasSum q 1)
    (hme : HasSum (fun n => q n*(n:ℝ)) M) :
    0 ≤ M-1+q 0 ∧ ∀ n : ℕ, 2 ≤ n → q n ≤ M-1+q 0 := by
  have hs := (hme.sub hq).add (hasSum_ite_eq 0 (q 0))
  have hp : ∀ n : ℕ, 0 ≤ q n*(n:ℝ)-q n+(if n=0 then q 0 else 0) := by
    intro n
    by_cases h : n=0
    · subst n
      simp
    · rw [if_neg h]
      have hx : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith only [mul_le_mul_of_nonneg_left hx (hn n)]
  refine ⟨hs.nonneg hp,?_⟩
  intro n h
  have hle := le_hasSum hs n (fun i _ => hp i)
  have e : n ≠ 0 := by omega
  rw [if_neg e] at hle
  have hx : (2:ℝ) ≤ n := by exact_mod_cast h
  linarith only [hle,mul_le_mul_of_nonneg_left hx (hn n)]

/-- No upper bound on length is required in the endpoint regime. W
dominates the endpoint average from length zero alone. -/
theorem endpoint_lower (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℝ)
    (hi : Integrable (fun x => (T x)^2) μ)
    (q : ℕ → ℝ) (hn : ∀ n, 0 ≤ q n) (hq : HasSum q 1)
    (hme : HasSum (fun n => q n*(n:ℝ)) M) (bud : M ≤ B)
    (W : ℝ) (hu : q 0 * (∫ x, ((T x-1)^2+(T x+1)^2)/2 ∂μ) ≤ W) :
    1-B ≤ W ∧ q 0-(1-B) ≤ W-(1-B) ∧
    (W ≤ 1-B → M=B ∧ q 0=1-B ∧ q 1=B ∧ ∀ n, 2 ≤ n → q n=0) := by
  rw [endpoint_prior μ T hi] at hu
  have hp : 0 ≤ ∫ x, (T x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hw : q 0 ≤ W := by linarith only [hu,mul_nonneg (hn 0) hp]
  obtain ⟨hg,ht⟩ := zero_budget_deficit q hn hq hme
  refine ⟨by linarith only [hg,bud,hw],by linarith only [hw],?_⟩
  intro hit
  have hz : ∀ n, 2 ≤ n → q n = 0 := by
    intro n h
    linarith only [ht n h,hn n,hit,hw,bud]
  have h01 : HasSum q (q 0+q 1) := by
    apply ((hasSum_ite_eq 0 (q 0)).add (hasSum_ite_eq 1 (q 1))).congr_fun
    intro n
    by_cases h : n=0
    · subst n
      simp
    by_cases h' : n=1
    · subst n
      simp
    simp [h,h',hz n (by omega)]
  have hm := h01.unique hq
  exact ⟨by linarith only [bud,hg,hit,hw],by linarith only [bud,hg,hit,hw],
    by linarith only [bud,hg,hit,hw,hm],hz⟩


/-- The positive branch of the root equation has no flat interval. -/
theorem score_strict {x y l : ℝ} (hl : 0 < l) (hx : 0 < x) (hxy : x < y) :
    score l x < score l y := by
  have hy := hx.trans hxy
  have hd : 0 < l*(y-x)*((x+y)*l + 2*x*y + 2*l + x+y) :=
    mul_pos (mul_pos hl (sub_pos.mpr hxy)) (by positivity)
  unfold score
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hd]

theorem root_unique {x y : ℝ} (lo : (r:ℝ) < B) (hi : B ≤ (r:ℝ)+1)
    (hx : 0 < x) (hy : 0 < y) (ex : rootEquation r B x) (ey : rootEquation r B y) :
    x = y := by
  have no {u v : ℝ} (hu : 0 < u) (huv : u < v)
      (e : rootEquation r B u) (f : rootEquation r B v) : False := by
    have ht : score r u ≤ score r v := by
      rcases (Nat.cast_nonneg (α := ℝ) r).eq_or_lt with hr|hr
      · have hv := hu.trans huv
        rw [← hr]
        simp [score,hu.ne',hv.ne']
      · exact (score_strict hr hu huv).le
    have h1 := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hi)
    have h2 := mul_lt_mul_of_pos_left (score_strict (show 0 < (r:ℝ)+1 by positivity) hu huv)
      (sub_pos.mpr lo)
    unfold rootEquation at e f
    linarith only [h1,h2,e,f]
  exact le_antisymm (le_of_not_gt (fun h => no hy h ey ex))
    (le_of_not_gt (fun h => no hx h ex ey))

theorem score_cont (l : ℝ) (hl : 0 ≤ l) (m : ℝ) :
    ContinuousOn (score l) (Set.Icc 1 m) := by
  have h1 : Continuous (fun x : ℝ => x^2-l) :=
    (continuous_id.pow 2).sub continuous_const
  have h2 : Continuous (fun x : ℝ => (l+x)^2) :=
    (continuous_const.add continuous_id).pow 2
  exact h1.continuousOn.div h2.continuousOn (fun x hx =>
    (sq_pos_of_pos (show 0 < l+x by linarith only [hl,hx.1])).ne')

/-- Existence and uniqueness for any B > 1/2 including integer budgets
represented with r=B-1. For r≥1 the IVT bracket [1,r+1] suffices. -/
theorem root_exists (hb : 1/2 < B) (lo : (r:ℝ) < B) (hi : B ≤ (r:ℝ)+1) :
    ∃! x : ℝ, 0 < x ∧ rootEquation r B x := by
  suffices h : ∃ x : ℝ, 0 < x ∧ rootEquation r B x by
    obtain ⟨x,hx,ex⟩ := h
    exact ⟨x,⟨hx,ex⟩,fun y hy => root_unique lo hi hy.1 hx hy.2 ex⟩
  by_cases h0 : r = 0
  · subst r
    have hp : 0 < 2*B-1 := by linarith
    refine ⟨2*B-1,hp,?_⟩
    simpa [rootEquation, score, hp.ne', mul_div_assoc] using small_root B hb
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  let m := (r:ℝ)+1
  have hm : 1 ≤ m := by unfold m; linarith
  have hleft : 0 ≤ m-B := sub_nonneg.mpr hi
  have hright : 0 ≤ B-r := sub_nonneg.mpr lo.le
  let f := fun t : ℝ => (m-B)*score r t + (B-r)*score m t
  have hf : ContinuousOn f (Set.Icc 1 m) :=
    (continuousOn_const.mul (score_cont r (by linarith) m)).add
      (continuousOn_const.mul (score_cont m (by linarith) m))
  have hs : f 1 ≤ 0 := by
    have hn {l : ℝ} (h : 1 ≤ l) : score l 1 ≤ 0 := by
      unfold score
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hleft (hn hr))
      (mul_nonpos_of_nonneg_of_nonpos hright (hn hm))
  have ht : 0 ≤ f m := by
    have hq : m ≤ m^2 := by nlinarith
    have hn {l : ℝ} (h : l ≤ m) : 0 ≤ score l m :=
      div_nonneg (sub_nonneg.mpr (h.trans hq)) (sq_nonneg _)
    exact add_nonneg (mul_nonneg hleft (hn (show (r:ℝ) ≤ m by unfold m; linarith)))
      (mul_nonneg hright (hn le_rfl))
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hm hf (show (0:ℝ) ∈ Set.Icc (f 1) (f m) from ⟨hs,ht⟩)
  exact ⟨x,lt_of_lt_of_le zero_lt_one hx.1,eq⟩

end
end BayesSum
