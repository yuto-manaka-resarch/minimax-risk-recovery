module

public import RiskModel
public import EventRisk
public import Mathlib.Data.Nat.Choose.Basic
public import BayesSum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TreePlan
public import UniformGap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-! ## BinRisk -/
section

/-! Fixed-length risk under the count law proved in §5.
    The signed target is 2p-1, so the risk here is four times the
    risk on the probability scale. -/
namespace BinRisk
open Finset
noncomputable section

def avg (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :=
  ∑ j ∈ range (n+1), ((n.choose j:ℝ)*(p^j*(1-p)^(n-j)))* f j

theorem recur (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    avg (n+1) p f = p * avg n p (fun j => f (j+1)) + (1-p)*avg n p f := by
  let a (j : ℕ) := p * (((n.choose j:ℝ)*(p^j*(1-p)^(n-j)))* f (j+1))
  let b (j : ℕ) := (1-p) * (((n.choose j:ℝ)*(p^j*(1-p)^(n-j)))* f j)
  have h0 : (((n+1).choose 0:ℝ)*(p^0*(1-p)^(n+1-0)))* f 0 = b 0 := by
    simp [b,pow_succ]
    ring
  have hb : b (n+1) = 0 := by simp [b]
  have hstep (j : ℕ) (hj : j ≤ n) :
      (((n+1).choose (j+1):ℝ)*(p^(j+1)*(1-p)^(n+1-(j+1))))* f (j+1) =
      a j + b (j+1) := by
    by_cases h : j = n
    · subst j
      simp [a,b,pow_succ]
      ring
    have hu : n-j = (n-(j+1))+1 := by omega
    simp only [a,b,Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,hu,pow_succ]
    ring
  unfold avg
  rw [mul_sum,mul_sum, sum_range_succ',h0]
  have ht : (∑ j ∈ range (n+1), (((n+1).choose (j+1):ℝ)*(p^(j+1)*(1-p)^(n+1-(j+1))))* f (j+1)) =
      ∑ j ∈ range (n+1), (a j + b (j+1)) :=
    sum_congr rfl fun j h => hstep j (Nat.lt_succ_iff.mp (mem_range.mp h))
  rw [ht, sum_add_distrib,add_assoc, ← sum_range_succ',sum_range_succ b, hb,add_zero]

theorem quadratic (n : ℕ) (p a b : ℝ) :
    avg n p (fun j => (a*(j:ℝ)+b)^2) =
      a^2*n*p*(1-p) + (a*n*p+b)^2 := by
  induction n generalizing b with
  | zero => simp [avg]
  | succ n ih =>
    rw [recur,show (fun j : ℕ => (a*((j+1:ℕ):ℝ)+b)^2) =
        (fun j : ℕ => (a*(j:ℝ)+(a+b))^2) by funext j; push_cast; ring,
        ih (a+b),ih b]
    push_cast
    ring

theorem bin_risk (n : ℕ) (p c : ℝ) (hc : 0 < c) :
    (∑ j ∈ Finset.range (n+1), ((n.choose j:ℝ)*(p^j*(1-p)^(n-j))) *
       (((2*(j:ℝ)-n)/(n+c))-(2*p-1))^2) =
    ((n:ℝ)+(c^2-n)*(2*p-1)^2)/(n+c)^2 := by
  have h : (n:ℝ)+c ≠ 0 := by positivity
  change avg n p (fun j => (((2*(j:ℝ)-n)/(n+c))-(2*p-1))^2) = _
  rw [show (fun j : ℕ => (((2*(j:ℝ)-n)/(n+c))-(2*p-1))^2) =
      (fun j : ℕ => ((2/(n+c))*(j:ℝ)+(-(n:ℝ)/(n+c)-(2*p-1)))^2) by
      funext j; field_simp; ring, quadratic]
  field_simp
  ring

end
end BinRisk

end

/-! ## PosteriorBeta -/
section

/-! Beta priors on the open unit interval.  The integration variable is the
success probability.  The parameter used for risk is its signed transform.
A stopped record contributes a coefficient independent of p and one
Bernoulli likelihood monomial, without a conditional-binomial assumption. -/
namespace PosteriorBeta
open MeasureTheory Set
noncomputable section

def base : Measure ℝ := volume.restrict (Ioo 0 1)
def raw (a b x : ℝ) := x^(a-1) * (1-x)^(b-1)
def normB (a b : ℝ) := Real.Gamma a * Real.Gamma b / Real.Gamma (a+b)
def density (a b x : ℝ) := raw a b x / normB a b
def law (a b : ℝ) := base.withDensity (fun x => ENNReal.ofReal (density a b x))
def prior (c : ℝ) := law (c/2) (c/2)

theorem base_support : ∀ᵐ x ∂base, x ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem norm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < normB a b :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

theorem raw_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, raw a b x ∂base) = normB a b := by
  have hz : Complex.betaIntegral (a:ℂ) (b:ℂ) = ((∫ x, raw a b x ∂base : ℝ) : ℂ) := by
    rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [base_support] with x hx
    unfold raw
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  have eq := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(a:ℂ)) (t:=(b:ℂ)) ha hb
  rw [hz,← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
    Complex.Gamma_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj] at eq
  exact (eq_div_iff (Real.Gamma_pos_of_pos (add_pos ha hb)).ne').mpr
    ((mul_comm _ _).trans eq.symm)

theorem density_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ x ∂base, 0 < density a b x := by
  filter_upwards [base_support] with x hx
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)) (norm_pos ha hb)

theorem raw_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (raw a b) base := by
  by_contra hn
  exact (norm_pos ha hb).ne' ((raw_integral ha hb).symm.trans (integral_undef hn))

theorem probability {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (law a b) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (f:=density a b)
      ((raw_integrable ha hb).div_const _) ((density_pos ha hb).mono fun _ h => h.le)]
  simp only [density,integral_div,raw_integral ha hb,div_self (norm_pos ha hb).ne',
    ENNReal.ofReal_one]


theorem support (a b : ℝ) : ∀ᵐ x ∂law a b, x ∈ Ioo (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le base_support

theorem prior_prob {c : ℝ} (hc : 0 < c) : IsProbabilityMeasure (prior c) :=
  probability (half_pos hc) (half_pos hc)

theorem prior_support (c : ℝ) : ∀ᵐ x ∂prior c, x ∈ Ioo (0:ℝ) 1 := support _ _

theorem density_meas {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AEMeasurable (fun x => ENNReal.ofReal (density a b x)) base :=
  ((raw_integrable ha hb).div_const (normB a b)).aemeasurable.ennreal_ofReal

theorem prior_open {c : ℝ} (hc : 0 < c) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1)
    (U : Set ℝ) (hU : IsOpen U) (hm : x ∈ U) : 0 < prior c U := by
  have ac : base ≪ prior c := withDensity_absolutelyContinuous'
    (density_meas (half_pos hc) (half_pos hc))
    ((density_pos (half_pos hc) (half_pos hc)).mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  have hu : 0 < base U := by
    rw [base,Measure.restrict_apply hU.measurableSet]
    exact IsOpen.measure_pos volume (hU.inter isOpen_Ioo) ⟨x,hm,hx⟩
  exact pos_iff_ne_zero.mpr (fun h => hu.ne' (ac h))

theorem continuous_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (law a b) := by
  letI := probability ha hb
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const (μ:=law a b) C).mono' hf.aestronglyMeasurable
  filter_upwards [support a b] with x hx
  exact hC x ⟨hx.1.le,hx.2.le⟩

theorem expectation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂law a b) = ∫ x, density a b x * f x ∂base := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ (density_meas ha hb)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [density_pos ha hb] with x hx
  rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul]

theorem raw_update (a b : ℝ) (k l : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    raw (a+k) (b+l) x = raw a b x * (x^k * (1-x)^l) := by
  unfold raw
  rw [add_sub_right_comm a,add_sub_right_comm b,Real.rpow_add_natCast hx.1.ne',
    Real.rpow_add_natCast (sub_pos.mpr hx.2).ne']
  ring

/-- A record with k successes and l failures, including any
nonnegative stopping factor independent of the parameter. -/
theorem update {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) (f : ℝ → ℝ) :
    (∫ x, x^k * (1-x)^l * f x ∂law a b) =
    normB (a+k) (b+l) / normB a b * ∫ x, f x ∂law (a+k) (b+l) := by
  have ha' : 0 < a+(k:ℝ) := by positivity
  have hb' : 0 < b+(l:ℝ) := by positivity
  rw [expectation ha hb,expectation ha' hb',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [base_support] with x hx
  unfold density
  rw [raw_update a b k l hx]
  have hn := (norm_pos ha' hb').ne'
  have hd := (norm_pos ha hb).ne'
  field_simp

theorem mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    (∫ x, x^k * (1-x)^l ∂law a b) = normB (a+k) (b+l) / normB a b := by
  letI := probability (a:=a+k) (b:=b+l) (by positivity) (by positivity)
  simpa using update ha hb k l (fun _ => 1)


theorem norm_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    normB (a+1) b = a/(a+b)*normB a b := by
  unfold normB
  rw [Real.Gamma_add_one ha.ne',add_right_comm a,Real.Gamma_add_one (add_pos ha hb).ne']
  have hg := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  field_simp

theorem mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ p, p ∂law a b) = a/(a+b) := by
  have h := mass ha hb 1 0
  simp only [pow_one,pow_zero,mul_one,Nat.cast_one,Nat.cast_zero,add_zero,
    norm_succ ha hb,mul_div_cancel_right₀ _ (norm_pos ha hb).ne'] at h
  exact h

theorem second {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ p, p^2 ∂law a b) = (a+1)/(a+b+1)*(a/(a+b)) := by
  have h := mass ha hb 2 0
  simp only [pow_zero,mul_one,Nat.cast_ofNat,Nat.cast_zero,add_zero] at h
  rw [h,show a+2=a+1+1 by ring,norm_succ (by positivity : 0 < a+1) hb,
    norm_succ ha hb,← mul_assoc,mul_div_cancel_right₀ _ (norm_pos ha hb).ne',add_right_comm a]

theorem moments {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    BayesSum.Moment (law a b) (fun x => 2*x-1) ((a-b)/(a+b)) (a+b) := by
  letI := probability ha hb
  have hx : Integrable (fun p => p) (law a b) := continuous_integrable ha hb continuous_id
  have hxx : Integrable (fun p => p^2) (law a b) := continuous_integrable ha hb (by fun_prop)
  have h1 := (integrable_const (μ:=law a b) (1:ℝ))
  have hab : 0 < a+b := add_pos ha hb
  have hab' : 0 < a+b+1 := by positivity
  refine ⟨inferInstance, (hx.const_mul 2).sub h1,
    continuous_integrable ha hb (by fun_prop), ?_, ?_⟩
  · rw [integral_sub (hx.const_mul 2) h1,integral_const_mul,mean ha hb,integral_const]
    simp
    field_simp
    ring
  · simp_rw [show ∀ x : ℝ, (2*x-1)^2 = 4*x^2-4*x+1 by intro x;ring]
    have hdiff : Integrable (fun p : ℝ => 4*p^2 - 4*p) (law a b) := (hxx.const_mul 4).sub (hx.const_mul 4)
    rw [integral_add hdiff h1,
      integral_sub (hxx.const_mul 4) (hx.const_mul 4),integral_const_mul,
      integral_const_mul,second ha hb,mean ha hb,integral_const]
    simp
    field_simp
    ring


theorem prior_tilt {c : ℝ} (hc : 0 < c) :
    (∫ p, 1-(2*p-1)^2 ∂prior c) = BayesSum.rho c := by
  unfold prior
  letI := probability (half_pos hc) (half_pos hc)
  have h := moments (half_pos hc) (half_pos hc)
  rw [integral_sub (integrable_const _) h.second,integral_const,h.beta]
  simp [add_halves,BayesSum.rho]
  have hne : 0 < c + 1 := by positivity
  rw [add_comm 1 c]
  field_simp
  ring

theorem stopped_moments (k l : ℕ) {c : ℝ} (hc : 0 < c) :
    BayesSum.Moment (law (c/2+k) (c/2+l)) (fun p => 2*p-1)
      (((k:ℝ)-l)/(k+l+c)) ((k:ℝ)+l+c) := by
  have h := moments (show 0 < c/2+(k:ℝ) by positivity) (show 0 < c/2+(l:ℝ) by positivity)
  rw [show c/2+(k:ℝ)-(c/2+l) = k-l by ring,
      show c/2+(k:ℝ)+(c/2+l) = k+l+c by ring] at h
  exact h

/-- Exact conditional Bayes decomposition on a record, before
integrating the coefficient for stopping or ancillary observations. -/
theorem leaf_identity (k l : ℕ) (t c : ℝ) (hc : 0 < c) :
    (∫ p, p^k * (1-p)^l * (t-(2*p-1))^2 ∂prior c) =
    (∫ p, p^k * (1-p)^l ∂prior c) * (t-((k:ℝ)-l)/(k+l+c))^2 +
    (∫ p, p^k * (1-p)^l * (1-(2*p-1)^2) ∂prior c) / ((k:ℝ)+l+c) := by
  unfold prior
  rw [update (half_pos hc) (half_pos hc),mass (half_pos hc) (half_pos hc),
    update (half_pos hc) (half_pos hc),BayesSum.posterior (stopped_moments k l hc) (by positivity)]
  ring

theorem leaf_bound (k l : ℕ) (t c : ℝ) (hc : 0 < c) :
    (∫ p, p^k * (1-p)^l * (1-(2*p-1)^2) ∂prior c) / ((k:ℝ)+l+c) ≤
    ∫ p, p^k * (1-p)^l * (t-(2*p-1))^2 ∂prior c := by
  rw [leaf_identity k l t c hc]
  apply le_add_of_nonneg_left
  refine mul_nonneg ?_ (sq_nonneg _)
  rw [prior,mass (half_pos hc) (half_pos hc)]
  exact (div_pos (norm_pos (by positivity) (by positivity))
    (norm_pos (half_pos hc) (half_pos hc))).le

end
end PosteriorBeta


end

/-! ## Benchmark -/
section
/- Realize the adjacent length law by a nonanticipating rule. -/
namespace Benchmark
open BernoulliTree Finset
noncomputable section


variable (u : Budget)

def delay (n : ℕ) : ℝ :=
  if n < u.r then 1 else if n = u.r then u.B-u.r else 0

def policy : Rule where
  go := fun n _ => delay u n
  legal := by
    intro n _
    unfold delay
    split
    · simp
    split
    · exact ⟨sub_nonneg.mpr u.low.le,by linarith [u.high]⟩
    simp

theorem split (p : ℝ) (n : ℕ) :
    alive (policy u) p (n+1) = alive (policy u) p n * delay u n := by
  have g : exits (policy u) p n = alive (policy u) p n * (1-delay u n) := by
    unfold exits alive
    rw [Finset.sum_mul]
    refine sum_congr rfl (fun x _ => ?_)
    simp only [wt,coeff,node,policy]
    ring
  linarith only [split_level (policy u) p n, g]

theorem through (p : ℝ) (n : ℕ) (hn : n ≤ u.r) :
    alive (policy u) p n = 1 := by
  induction n with
  | zero => exact alive_zero _ _
  | succ n h =>
    rw [split,h (by omega)]
    simp only [delay, if_pos (show n < u.r by omega),mul_one]

theorem survive (p : ℝ) (n : ℕ) : alive (policy u) p (n+1) = delay u n := by
  rw [split]
  by_cases h : n ≤ u.r
  · rw [through u p n h,one_mul]
  · simp [delay,not_lt.mpr (lt_of_not_ge h).le,ne_of_gt (lt_of_not_ge h)]

theorem exact_cost (p : ℝ) :
    cost (policy u) p (u.r+1) = u.B := by
  unfold cost
  rw [sum_range_succ,survive]
  have h : ∑ n ∈ range u.r, alive (policy u) p (n+1) = (u.r:ℝ) := by
    calc
      _ = ∑ _ ∈ range u.r, (1:ℝ) :=
        sum_congr rfl (fun n hn => through u p _ (mem_range.mp hn))
      _ = _ := by simp
  rw [h]
  simp [delay]

theorem feasible : Within (policy u) u.B := by
  intro p hp N
  rw [← exact_cost u p]
  unfold cost
  rcases le_total N (u.r+1) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => alive_nonneg _ hp _)
  · apply le_of_eq
    symm
    apply sum_subset (range_mono h)
    intro i _ hi
    rw [mem_range] at hi
    rw [survive,delay]
    split_ifs <;> first | rfl | omega

theorem exact_law (p : ℝ) :
    exits (policy u) p u.r = (u.r:ℝ)+1-u.B ∧
    exits (policy u) p (u.r+1) = u.B-u.r ∧
    ∀ n, n ≠ u.r → n ≠ u.r+1 → exits (policy u) p n = 0 := by
  have eq (n : ℕ) := split_level (policy u) p n
  have ha : alive (policy u) p (u.r+1) = u.B-u.r := by simp [survive,delay]
  have hz : ∀ i > u.r+1, alive (policy u) p i = 0 := by
    rintro (_|i) hi
    · omega
    rw [survive,delay]
    split_ifs <;> first | rfl | omega
  refine ⟨by linarith [eq u.r,through u p u.r le_rfl],
     by linarith [eq (u.r+1),hz (u.r+1+1) (by omega)],?_⟩
  intro n h1 h2
  by_cases h : n < u.r
  · linarith only [eq n,through u p n h.le, through u p (n+1) h]
  · linarith only [eq n,hz n (by omega),hz (n+1) (by omega)]
end
end Benchmark

end

/-! ## CountGroups -/
section
namespace CountGroups
open RecordRisk
noncomputable section
variable {D : Plan} {B p : ℝ}

abbrev At (D : Plan) (n : ℕ) := ↥(D.len ⁻¹' {n})
def hits (D : Plan) (n : ℕ) (i : At D n) := D.yes i
def C (D : Plan) (n j : ℕ) :=
  ∑' i : (hits D n) ⁻¹' {j}, D.coeff i.val.val

theorem weighted (D : Plan) (n : ℕ) (p : ℝ) (f : ℕ → ℝ)
    (hs : Summable (fun i : At D n => D.w p i * f (hits D n i))) :
    (∑' i : At D n, D.w p i * f (hits D n i)) =
    ∑ j ∈ Finset.range (n+1), C D n j * (p^j*(1-p)^(n-j)) * f j := by
  have aux := hs.hasSum.tsum_fiberwise (hits D n)
  rw [← aux.tsum_eq]
  rw [tsum_eq_sum (s:=Finset.range (n+1))]
  · refine Finset.sum_congr rfl ?_
    intro j _
    unfold C
    rw [← tsum_mul_right,← tsum_mul_right]
    apply tsum_congr
    intro i
    have hj : hits D n i.val = j := i.property
    have hj' : D.yes i.val.val = j := hj
    have hn : D.yes i.val.val + D.no i.val.val = n := i.val.property
    have he : D.no i.val.val = n-j := by omega
    simp only [Plan.w, hj,hj',he]
  · intro j hj
    have hz : IsEmpty ↥((hits D n) ⁻¹' {j}) := by
      constructor
      intro i
      have a : D.yes i.val.val = j := i.property
      have b : D.yes i.val.val + D.no i.val.val = n := i.val.property
      rw [Finset.mem_range] at hj
      omega
    exact tsum_empty

theorem count_eq (H : Feasible D B) (hp : p ∈ unit) (n : ℕ) :
    D.count p n = ∑ j ∈ Finset.range (n+1), C D n j * (p^j*(1-p)^(n-j)) := by
  have s : Summable (fun i : At D n => D.w p i) :=
    (H.prob p hp).summable.subtype _
  simpa only [Plan.count,mul_one] using
    weighted D n p (fun _ => 1) (by simpa only [mul_one] using s)

theorem representation (H : Feasible D B) (n : ℕ) :
    ∃ C : ℕ → ℝ, ∀ p ∈ unit, D.count p n =
       ∑ j ∈ Finset.range (n+1), C j * (p^j*(1-p)^(n-j)) :=
  ⟨C D n,fun _ hp => count_eq H hp n⟩
end
end CountGroups

end

/-! ## LowerComplete -/
section
namespace LowerComplete
open RecordRisk BayesSum PosteriorBeta
noncomputable section
variable {D : Plan} {B c R : ℝ} {r : ℕ}

theorem concrete (hc : 0 < c) : Prior c (prior c) where
  prob := prior_prob hc
  inside := prior_support c
  full := prior_open hc
  mass := prior_tilt hc
  leaf := fun k l t => leaf_bound k l t c hc

def Counts (D : Plan) (r : ℕ) (B : ℝ) :=
  ∀ p ∈ unit, D.count p r = (r:ℝ)+1-B ∧ D.count p (r+1) = B-r ∧
      ∀ n, n ≠ r → n ≠ r+1 → D.count p n = 0

theorem lower_and_rigidity (H : Feasible D B) (hc : 0 < c)
    (hr : rootEquation r B c) (upper : Approaches D R) :
    value r B c ≤ R ∧ (R ≤ value r B c → Counts D r B) := by
  refine ⟨minimax H hc (concrete hc) hr upper, ?_⟩
  intro h p hp
  apply length_rigidity H hc (concrete hc) hr _ hp
  intro δ hδ
  obtain ⟨T,hT⟩ := upper δ hδ
  exact ⟨T,fun x hx n => le_trans (hT x hx n) (add_le_add h (le_refl δ))⟩

theorem full_range (H : Feasible D B) (hb : 1/2 < B) (lo : (r:ℝ) < B)
    (hi : B ≤ (r:ℝ)+1) :
    ∃ c, 0 < c ∧ rootEquation r B c ∧
      (∀ y : ℝ, 0 < y → rootEquation r B y → y = c) ∧
      (∀ R : ℝ, Approaches D R → value r B c ≤ R) ∧
      (Approaches D (value r B c) → Counts D r B) := by
  obtain ⟨c, ⟨hc,he⟩, uniq⟩ := root_exists hb lo hi
  exact ⟨c,hc,he,fun y hy hr => uniq y ⟨hy,hr⟩,
    fun _ hu => (lower_and_rigidity H hc he hu).1,
    fun hu => (lower_and_rigidity H hc he hu).2 le_rfl⟩
end
end LowerComplete

end

/-! ## BernsteinIdentify -/
section

/-! §5. Identify each count coefficient from a length law constant
    across the mixing segment. No conditional binomiality is assumed. -/
namespace BernsteinIdentify
open Finset UniformGap

theorem odds_term {x : ℝ} (hx : 0 ≤ x) (n j : ℕ) (hj : j ≤ n) :
    (x/(x+1))^j * (1-x/(x+1))^(n-j) = x^j / (x+1)^n := by
  have hp : 0 < x+1 := by positivity
  have h : 1-x/(x+1) = 1/(x+1) := by field_simp; ring
  rw [h,div_pow,div_pow,one_pow,div_mul_div_comm,mul_one,
    ← pow_add,Nat.add_sub_of_le hj]

theorem zero (n : ℕ) (C : ℕ → ℝ)
    (h : ∀ p ∈ Set.Icc (0:ℝ) 1, (∑ j ∈ range (n+1), C j * (p^j*(1-p)^(n-j))) = 0) :
    ∀ j ≤ n, C j = 0 := by
  have hi : ∀ x : I, poly (fun j : Fin (n+1) => C j) x = 0 := by
    intro x
    have hx := x.2.1
    have hp : 0 < (x:ℝ)+1 := by linarith
    have ha := h ((x:ℝ)/((x:ℝ)+1))
      ⟨div_nonneg hx hp.le,(div_le_one hp).mpr (by linarith)⟩
    have e : (∑ j ∈ range (n+1), C j * (x:ℝ)^j) / ((x:ℝ)+1)^n = 0 := by
      rw [sum_div, ← ha]
      apply sum_congr rfl
      intro j hj
      rw [odds_term hx n j (Nat.lt_succ_iff.mp (mem_range.mp hj)),mul_div_assoc]
    have hz : (∑ j ∈ range (n+1), C j * (x:ℝ)^j) = 0 :=
      (div_eq_zero_iff.mp e).resolve_right (pow_ne_zero _ hp.ne')
    exact (Fin.sum_univ_eq_sum_range (fun j => C j * (x:ℝ)^j) (n+1)).trans hz
  have hC := poly_unique _ hi
  intro j hj
  exact congrFun hC ⟨j,Nat.lt_succ_of_le hj⟩

theorem binomial (n : ℕ) (p m : ℝ) :
    (∑ j ∈ range (n+1), m*(n.choose j : ℝ) * (p^j*(1-p)^(n-j))) = m := by
  calc
    _ = m*(p+(1-p))^n := by
      rw [add_pow,mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = m := by rw [show p+(1-p)=1 by ring,one_pow,mul_one]

theorem identify (n : ℕ) (C : ℕ → ℝ) (m : ℝ)
    (h : ∀ p ∈ Set.Icc (0:ℝ) 1, (∑ j ∈ range (n+1), C j * (p^j*(1-p)^(n-j))) = m) :
    ∀ j ≤ n, C j = m*(n.choose j : ℝ) := by
  have he : ∀ p ∈ Set.Icc (0:ℝ) 1,
      (∑ j ∈ range (n+1), (C j - m*(n.choose j : ℝ)) * (p^j*(1-p)^(n-j))) = 0 := by
    intro p hp
    simp only [sub_mul,sum_sub_distrib,h p hp,binomial,sub_self]
  intro j hj
  exact sub_eq_zero.mp (zero n (fun i => C i - m*(n.choose i : ℝ)) he j hj)

end BernsteinIdentify

end

/-! ## MassControl -/
section
namespace MassControl
open BayesSum UniformGap
noncomputable section

def line (top : Bool) (r : ℕ) (x : ℝ) : ℝ :=
  if top then x-r else (r:ℝ)+1-x
def atom (top : Bool) (r : ℕ) := if top then r+1 else r

theorem envelope (r n : ℕ) (t : Bool) :
    |(if n = atom t r then (1:ℝ) else 0) - line t r n| ≤ 2 * away r n := by
  unfold away
  rcases lt_trichotomy n r with hn|hn|hn
  · rw [Nat.cast_sub hn.le, Nat.sub_eq_zero_of_le (by omega : n ≤ r+1), Nat.cast_zero]
    have h : (n:ℝ)+1 ≤ r := by exact_mod_cast hn
    cases t <;> simp only [atom,line, Bool.false_eq_true, if_true, if_false,
      if_neg (show n ≠ r+1 by omega), if_neg hn.ne, abs_le] <;> constructor <;> linarith
  · subst n
    cases t <;> simp [line,atom]
  · rw [Nat.sub_eq_zero_of_le hn.le,Nat.cast_zero,Nat.cast_sub hn, Nat.cast_succ]
    by_cases he : n = r+1
    · subst n
      cases t <;> simp [line,atom]
    have h : (r:ℝ)+1+1 ≤ n := by exact_mod_cast (show r+1+1 ≤ n by omega)
    cases t <;> simp only [atom,line, Bool.false_eq_true, if_true, if_false,
      if_neg he, if_neg hn.ne', abs_le] <;> constructor <;> linarith

theorem both {r : ℕ} {B M : ℝ} {q : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ q n) (h1 : HasSum q 1)
    (hm : HasSum (fun n => q n * (n:ℝ)) M) (hM : M ≤ B) (t : Bool) :
    |q (atom t r) - line t r B| ≤ 2 * short r B q := by
  have aff : HasSum (fun n => q n * line t r n) (line t r M) := by
    cases t
    · simpa only [line, Bool.false_eq_true, if_false,mul_sub,one_mul] using
        (h1.mul_right ((r:ℝ)+1)).sub hm
    · simpa only [line, if_true,mul_sub,one_mul] using hm.sub (h1.mul_right (r:ℝ))
  have ind : HasSum (fun n => q n * (if n = atom t r then (1:ℝ) else 0))
      (q (atom t r)) := by
    apply (hasSum_ite_eq (atom t r) (q (atom t r))).congr_fun
    intro i
    split <;> simp_all only [mul_one,mul_zero]
  have diff := ind.sub aff
  have away2 := (short_hasSum (r:=r) (B:=B) h1 hm).mul_left 2
  have step : ∀ n, |q n * (if n = atom t r then (1:ℝ) else 0) -
      q n * line t r n| ≤ 2 * (q n * away r n) := by
    intro n
    rw [← mul_sub, abs_mul,abs_of_nonneg (hn n),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (envelope r n t) (hn n)
  have h := hasSum_le (fun n => (abs_le.mp (step n)).2) diff away2
  have g := hasSum_le (fun n => (abs_le.mp (step n)).1) away2.neg diff
  rw [abs_le]
  cases t <;> simp only [line,Bool.false_eq_true,if_false,if_true] at h g ⊢ <;>
    constructor <;> linarith

theorem transfer_mass {r : ℕ} {B M u : ℝ} {q : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ q n) (h1 : HasSum q 1)
    (hm : HasSum (fun n => q n * (n:ℝ)) M) (hM : M ≤ B)
    (hu : short r B q ≤ u) :
    |q r - ((r:ℝ)+1-B)| ≤ 2*u ∧ |q (r+1) - (B-r)| ≤ 2*u :=
  ⟨(both (r:=r) hn h1 hm hM false).trans (by linarith),
    (both (r:=r) hn h1 hm hM true).trans (by linarith)⟩
end
end MassControl

end

/-! ## UpperComplete -/
section

/- Sufficiency of the count law. The conditional binomial law is derived. -/
namespace UpperComplete
open RecordRisk BayesSum CountGroups LowerComplete
noncomputable section
variable {D : Plan} {B c p : ℝ} {r : ℕ}

def est (D : Plan) (c : ℝ) (i : ℕ) : ℝ :=
  (2*(D.yes i:ℝ)-D.len i)/(D.len i+c)
def piece (D : Plan) (c p : ℝ) (i : ℕ) :=
  D.w p i * (est D c i - (2*p-1))^2
def fixed (c p : ℝ) (n : ℕ) :=
  ((n:ℝ)+(c^2-n)*(2*p-1)^2)/(n+c)^2

theorem summable (H : Feasible D B) (hc : 0 < c) (hp : p ∈ unit) :
    Summable (piece D c p) := by
  have hn : ∀ i, 0 ≤ piece D c p i := fun i =>
    mul_nonneg (w_nonneg D hp i) (sq_nonneg _)
  apply Summable.of_nonneg_of_le hn _ ((H.prob p hp).mul_right 4).summable
  intro i
  have ht : |est D c i| ≤ 1 := by
    have h : 0 < (D.len i:ℝ)+c := by positivity
    have hl : (D.yes i:ℝ) ≤ D.len i := by
      exact_mod_cast (show D.yes i ≤ D.len i by unfold Plan.len; omega)
    unfold est
    rw [abs_le,le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (D.yes i)]
  have hl : -2 ≤ est D c i - (2*p-1) := by linarith [(abs_le.mp ht).1,hp.2]
  have hu : est D c i - (2*p-1) ≤ 2 := by linarith [(abs_le.mp ht).2,hp.1]
  have sq : (est D c i - (2*p-1))^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  exact mul_le_mul_of_nonneg_left sq (w_nonneg D hp i)

theorem exact_piece (H : Feasible D B) (hc : 0 < c) (hp : p ∈ unit)
    (n : ℕ) (u : ℝ) (const : ∀ x ∈ unit, D.count x n = u) :
    (∑' i : At D n, piece D c p i) = u * fixed c p n := by
  have idC := BernsteinIdentify.identify n (C D n) u
    (fun x hx => (count_eq H hx n).symm.trans (const x hx))
  let f := fun j : ℕ => ((2*(j:ℝ)-n)/(n+c)-(2*p-1))^2
  have e : (fun i : At D n => piece D c p i) =
      (fun i : At D n => D.w p i * f (hits D n i)) := by
    funext i
    have hi : D.len i = n := i.property
    simp only [piece,est,hi,f,hits]
  have s : Summable (fun i : At D n => piece D c p i) :=
    (summable H hc hp).subtype _
  rw [e, weighted D n p f (e ▸ s)]
  unfold fixed
  rw [← BinRisk.bin_risk n p c hc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [idC j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  simp only [f,mul_assoc]

theorem exact_risk (H : Feasible D B) (hc : 0 < c) (hr : rootEquation r B c)
    (law : Counts D r B) (hp : p ∈ unit) : HasSum (piece D c p) (value r B c) := by
  have s := summable H hc hp
  have hy := s.hasSum.tsum_fiberwise D.len
  let u := ((r:ℝ)+1-B) * fixed c p r
  let v := (B-r) * fixed c p (r+1)
  have h : HasSum (fun n => ∑' i : At D n, piece D c p i) (u+v) := by
    apply ((hasSum_ite_eq r u).add (hasSum_ite_eq (r+1) v)).congr_fun
    intro n
    by_cases h0 : n = r
    · subst n
      simpa [u] using (exact_piece H hc hp r ((r:ℝ)+1-B) (fun x hx => (law x hx).1))
    by_cases h1 : n = r+1
    · subst n
      simpa [v] using (exact_piece H hc hp (r+1) (B-r) (fun x hx => (law x hx).2.1))
    simpa [h0,h1] using (exact_piece H hc hp n 0
      (fun x hx => (law x hx).2.2 n h0 h1))
  have e : u+v = value r B c := by
    simp only [u,v,fixed,Nat.cast_add,Nat.cast_one]
    exact reference_equalizer (y:=2*p-1) hr
  exact s.hasSum_iff.mpr ((hy.unique h).trans e)

theorem achieve (H : Feasible D B) (hc : 0 < c) (hr : rootEquation r B c)
    (law : Counts D r B) : Achieves D (est D c) (value r B c) := by
  intro p hp n
  exact sum_le_hasSum _ (fun i _ => mul_nonneg (w_nonneg D hp i) (sq_nonneg _))
    (exact_risk H hc hr law hp)

theorem equivalence (H : Feasible D B) (hc : 0 < c) (hr : rootEquation r B c) :
    Approaches D (value r B c) ↔ Counts D r B := by
  constructor
  · exact fun hu => (lower_and_rigidity H hc hr hu).2 le_rfl
  · intro law δ hδ
    exact ⟨est D c,fun p hp n => (achieve H hc hr law p hp n).trans (le_add_of_nonneg_right hδ.le)⟩
end
end UpperComplete

end

/-! ## RecordGap -/
section

/-! Direct connection from a countable terminal experiment to §4.
    No polynomial, tilted-mass or integral upper bound is an input. -/
namespace RecordGap
open MeasureTheory UniformGap RecordRisk BayesSum EventRisk
open scoped ENNReal
noncomputable section

def clip : ℝ → I := Set.projIcc 0 1 zero_le_one
def tilted (μ : Measure ℝ) : Measure I :=
  (μ.withDensity (fun p => ENNReal.ofReal (tilt p))).map clip

theorem clip_cont : Continuous clip := continuous_projIcc
theorem clip_id {p : ℝ} (hp : p ∈ unit) : (clip p : ℝ) = p := by
  unfold clip
  rw [Set.projIcc_of_mem zero_le_one hp]

variable {D : Plan} {μ : Measure ℝ} {c B p R : ℝ} {r : ℕ}

theorem finite (P : Prior c μ) : IsFiniteMeasure (tilted μ) := by
  constructor
  rw [tilted, Measure.map_apply clip_cont.measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (prior_integrable P tilt_cont) _]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [P.inside] with x hx
    exact (tilt_pos hx).le

theorem full (P : Prior c μ) : (tilted μ).IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩
  rw [tilted, Measure.map_apply clip_cont.measurable hU.measurableSet]
  have hx' : (x:ℝ) ∈ clip ⁻¹' U := by
    change Set.projIcc 0 1 zero_le_one (x:ℝ) ∈ U
    rwa [Set.projIcc_val]
  have hh : (x:ℝ) ∈ closure (Set.Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact x.2
  have ho := hU.preimage clip_cont
  obtain ⟨p,hp,hpo⟩ := mem_closure_iff.mp hh _ ho hx'
  have absC : μ ≪ μ.withDensity (fun p => ENNReal.ofReal (tilt p)) := by
    apply withDensity_absolutelyContinuous' tilt_cont.measurable.ennreal_ofReal.aemeasurable
    filter_upwards [P.inside] with y hy
    exact (ENNReal.ofReal_pos.mpr (tilt_pos hy)).ne'
  intro he
  exact (P.full _ hpo _ ho hp).ne' (absC he)

theorem tilt_integral (P : Prior c μ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : I, f x ∂tilted μ) = ∫ x, tilt x * f x ∂μ := by
  rw [tilted, integral_map (f:=fun z : I => f z) clip_cont.measurable.aemeasurable
    (hf.comp continuous_subtype_val).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ tilt_cont.measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [P.inside] with x hx
  rw [clip_id (Set.Ioo_subset_Icc_self hx),ENNReal.toReal_ofReal (tilt_pos hx).le,smul_eq_mul]

theorem count_poly (H : Feasible D B) (r : ℕ) :
    ∀ n ≤ r, ∃ b : Fin (r+1) → ℝ, ∀ x : I, D.count x n = poly b x := by
  apply stopped_polynomials (q:=fun x => D.count x)
  intro n _
  obtain ⟨C,hC⟩ := CountGroups.representation H n
  refine ⟨C,fun x => ?_⟩
  rw [hC x x.2]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem pointwise (H : Feasible D B) (hp : p ∈ unit) (r : ℕ) (hc : 0 < c) :
    0 ≤ short r B (D.count p) ∧
    factor r c * short r B (D.count p) ≤ a r c * D.invCost c p - (b r c - B) := by
  obtain ⟨M,hM,hm⟩ := H.budget p hp
  have avg := by_length D (p:=p) (f:=fun n => (n:ℝ)) hm
  have h1 := normalized H hp
  have hn := count_nonneg D hp
  have den : HasSum (fun n => D.count p n / ((n:ℝ)+c)) (D.invCost c p) := by
    simp only [div_eq_mul_inv]
    apply by_length D (f:=fun n => ((n:ℝ)+c)⁻¹)
    simpa only [div_eq_mul_inv] using (inv_sum H hp hc).1
  have hs := (short_hasSum (r:=r) (B:=B) h1 avg).mul_left (factor r c)
  have hg := gapSum _ r _ _ _ hc h1 avg den
  have hi : ∀ n, factor r c * (D.count p n * away r n) ≤
      D.count p n * remTerm r c n := by
    intro n
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (distance_bound r n hc) (hn n)
  have bound := hasSum_le hi hs hg
  have budget := mul_le_of_le_one_left (sub_nonneg.mpr hM) (factor_bounds r hc).2
  refine ⟨short_nonneg hn h1 avg hM,?_⟩
  unfold a b
  linarith only [bound,budget]

theorem short_poly (H : Feasible D B) (r : ℕ) :
    ∃ b : Fin (r+1) → ℝ, ∀ x : I, short r B (D.count x) = poly b x :=
  short_polynomial B (q:=fun x => D.count x) (count_poly H r)

theorem poly_integral (H : Feasible D B) (hc : 0 < c) (P : Prior c μ)
    (hr : rootEquation r B c) (upper : Approaches D R)
    (v : Fin (r+1) → ℝ) (hv : ∀ x : I, short r B (D.count x) = poly v x) :
    factor r c * (∫ x : I, poly v x ∂tilted μ) ≤ a r c * (R-value r B c) := by
  obtain ⟨hi,_,hu⟩ := gap_integral H hc P hr upper
  rw [tilt_integral P _ (poly_cont v), ← integral_const_mul]
  have hci := prior_integrable P (continuous_const.mul (tilt_cont.mul (poly_cont v)))
    (f:=fun p => factor r c * (tilt p * poly v p))
  apply le_trans (integral_mono_ae hci hi _) hu
  filter_upwards [P.inside] with x hx
  have hunit : x ∈ unit := Set.Ioo_subset_Icc_self hx
  have hh : short r B (D.count x) = poly v x := hv ⟨x,hunit⟩
  change factor r c * (tilt x * poly v x) ≤ a r c * (D.invCost c x * tilt x) - (b r c-B)*tilt x
  rw [← hh,mul_comm (tilt x),← mul_assoc,← mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right (pointwise H hunit r hc).2 (tilt_pos hx).le

/-- Direct counterpart of the uniform conclusion in §4. The measure
    tilted μ is deliberately not normalized: it has mass rho c. -/
theorem uniform (H : Feasible D B) (hc : 0 < c) (P : Prior c μ)
    (hr : rootEquation r B c) (upper : Approaches D R) (hp : p ∈ unit) :
    short r B (D.count p) ≤ cap (r+1) (tilted μ) *
      (a r c * (R-value r B c) / factor r c) := by
  letI := finite P
  letI := full P
  obtain ⟨v,hv⟩ := short_poly H r
  have hm : ∀ x : I, 0 ≤ poly v x := by
    intro x
    rw [← hv]
    exact (pointwise H x.2 r hc).1
  rw [show short r B (D.count p) = poly v p from hv ⟨p,hp⟩]
  exact (uniform_bound (tilted μ) v hm ⟨p,hp⟩).trans
    (mul_le_mul_of_nonneg_left
      ((le_div_iff₀' (factor_bounds r hc).1).mpr (poly_integral H hc P hr upper v hv))
      (cap_nonneg _ _))


def K (r : ℕ) (c : ℝ) :=
  cap (r+1) (tilted (PosteriorBeta.prior c)) * (a r c / factor r c)

/-- Effective constant without a spectral decomposition. The matrix
    entries are the beta ratios of Section 4, including the factor 4. -/
theorem gram_formula (m : ℕ) (i j : Fin m) (hc : 0 < c) :
    gram m (tilted (PosteriorBeta.prior c)) i j =
      4 * (PosteriorBeta.normB (c/2+((i:ℕ)+(j:ℕ)+1:ℕ)) (c/2+(1:ℕ)) /
        PosteriorBeta.normB (c/2) (c/2)) := by
  let P := LowerComplete.concrete hc
  unfold gram
  rw [Matrix.of_apply, tilt_integral P (fun x : ℝ => x^(i:ℕ) * x^(j:ℕ)) (by fun_prop)]
  rw [← PosteriorBeta.mass (half_pos hc) (half_pos hc) _ _, ← integral_const_mul]
  unfold PosteriorBeta.prior
  apply integral_congr_ae
  filter_upwards with x
  unfold tilt
  rw [pow_succ, pow_add, pow_one]
  ring

theorem K_nonneg (r : ℕ) (hc : 0 < c) : 0 ≤ K r c :=
  mul_nonneg (cap_nonneg _ _) (div_pos (apos r hc) (factor_bounds r hc).1).le

/-- A uniform linear bound using only feasibility, the root and the
    risk promise on the original countable Plan. No estimator attainment,
    no deterministic upper bound on the number of observations. -/
theorem near {ε : ℝ} (H : Feasible D B) (hc : 0 < c)
    (hr : rootEquation r B c) (upper : Approaches D (value r B c + 4*ε)) (hp : p ∈ unit) :
    short r B (D.count p) ≤ 4 * K r c * ε := by
  apply (uniform H hc (LowerComplete.concrete hc) hr upper hp).trans
  unfold K
  exact le_of_eq (by ring)


/-- Section 4 on all Bernoulli mixtures of the given Plan. The coefficient K
    uses the entrywise sum of absolute values of the inverse moment matrix. -/
theorem mass_control {ε : ℝ} (H : Feasible D B) (hc : 0 < c)
    (hr : rootEquation r B c) (upper : Approaches D (value r B c + 4*ε)) :
    ∀ p ∈ unit, short r B (D.count p) ≤ 4*K r c*ε ∧
      |D.count p r - ((r:ℝ)+1-B)| ≤ 8*K r c*ε ∧
      |D.count p (r+1) - (B-r)| ≤ 8*K r c*ε := by
  intro x hx
  obtain ⟨M,hM,hm⟩ := H.budget x hx
  have avg := by_length D (p:=x) (f:=fun n => (n:ℝ)) hm
  have h := near H hc hr upper hx
  have both := MassControl.transfer_mass (count_nonneg D hx) (normalized H hx) avg hM h
  rw [show 2*(4*K r c*ε) = 8*K r c*ε by ring] at both
  exact ⟨h,both⟩

/-- The constant is finite and depends only on the budget, through
    the unique positive root. This version even eliminates c as an input. -/
theorem full_range (r : ℕ) (hb : 1/2 < B) (lo : (r:ℝ) < B)
    (hi : B ≤ (r:ℝ)+1) :
    ∃ c, 0 < c ∧ rootEquation r B c ∧
      (∀ y : ℝ, 0 < y → rootEquation r B y → y = c) ∧ 0 ≤ K r c ∧
      ∀ D : Plan, Feasible D B → ∀ ε : ℝ,
        Approaches D (value r B c + 4*ε) →
        ∀ p ∈ unit, short r B (D.count p) ≤ 4*K r c*ε ∧
          |D.count p r - ((r:ℝ)+1-B)| ≤ 8*K r c*ε ∧
          |D.count p (r+1) - (B-r)| ≤ 8*K r c*ε := by
  obtain ⟨c,⟨hc,hr⟩,hu⟩ := root_exists hb lo hi
  exact ⟨c,hc,hr,fun y hy he => hu y ⟨hy,he⟩,K_nonneg r hc,
    fun _ H _ upper => mass_control H hc hr upper⟩

end
end RecordGap

end

/-! ## MatchRecords -/
section

/-! Exact parameter-independent reconstruction of countable records.
    The common length law can depend on the parameter. -/
namespace MatchRecords
open RecordRisk CountGroups LowerComplete BayesSum
noncomputable section
variable {D E : Plan} {B F c : ℝ} {r : ℕ}

def sameLaw (D E : Plan) : Prop :=
  ∀ p ∈ unit, ∀ n, D.count p n = E.count p n

theorem sameLaw.symm (h : sameLaw D E) : sameLaw E D :=
  fun p hp n => (h p hp n).symm

/-- Equality at every parameter determines all observable cells, even when neither
    of the two length laws is constant. -/
theorem cell_eq (HD : Feasible D B) (HE : Feasible E F) (h : sameLaw D E)
    (n k : ℕ) (hk : k ≤ n) : C D n k = C E n k := by
  apply sub_eq_zero.mp
  apply BernsteinIdentify.zero n (fun l => C D n l - C E n l) _ k hk
  intro p hp
  simp only [sub_mul, Finset.sum_sub_distrib, ← count_eq HD hp, ← count_eq HE hp,
    h p hp, sub_self]

def slice (D : Plan) (n k i : ℕ) :=
  if D.len i = n ∧ D.yes i = k then D.coeff i else 0

theorem slice_nonneg (D : Plan) (n k i : ℕ) : 0 ≤ slice D n k i := by
  unfold slice
  split
  · exact D.nonneg i
  · exact le_rfl

/-- The raw coefficients themselves are summable at any fixed length. -/
theorem raw_sum (HD : Feasible D B) (n : ℕ) :
    Summable (fun i : At D n => D.coeff i) := by
  have H : Summable (fun i : At D n => D.w (1/2) i) :=
    (HD.prob (1/2) (by constructor <;> norm_num)).summable.subtype _
  apply (H.div_const ((1/2:ℝ)^n)).congr
  intro i
  have hi : D.yes i.val + D.no i.val = n := i.property
  change D.w (1/2) i / (1/2:ℝ)^n = D.coeff i
  rw [Plan.w,show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,hi,mul_div_cancel_right₀]
  positivity

theorem slice_sum (HD : Feasible D B) (n k : ℕ) : HasSum (slice D n k) (C D n k) := by
  have hs : Function.support (slice D n k) ⊆ D.len ⁻¹' {n} := by
    intro i hi
    change D.len i = n
    by_contra h
    exact hi (by simp [slice,h])
  have ht : Function.support (fun i : At D n => slice D n k i) ⊆ (hits D n) ⁻¹' {k} := by
    intro i hi
    change D.yes i = k
    by_contra h
    exact hi (by simp [slice,h])
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  apply (hasSum_subtype_iff_of_support_subset ht).mp
  apply ((raw_sum HD n).subtype ((hits D n) ⁻¹' {k})).hasSum.congr_fun
  intro i
  have a : D.len i.val.val = n := i.val.property
  have b : D.yes i.val.val = k := i.property
  simp only [Function.comp_apply,slice,a,b,and_self,ite_true]

theorem coeff_le (HD : Feasible D B) (i : ℕ) :
    D.coeff i ≤ C D (D.len i) (D.yes i) := by
  have h := le_hasSum (slice_sum HD (D.len i) (D.yes i)) i
    (fun j _ => slice_nonneg D _ _ j)
  simpa [slice] using h

/-- A valid stochastic row is supplied even at impossible source cells. -/
def K (D E : Plan) (i j : ℕ) : ℝ :=
  if C E (D.len i) (D.yes i) = 0 then (if j = 0 then 1 else 0)
  else slice E (D.len i) (D.yes i) j / C E (D.len i) (D.yes i)

theorem nonneg (D E : Plan) (i j : ℕ) : 0 ≤ K D E i j := by
  unfold K
  split
  · split <;> norm_num
  exact div_nonneg (slice_nonneg _ _ _ _) (tsum_nonneg fun _ => E.nonneg _)

theorem row (D : Plan) (HE : Feasible E F) (i : ℕ) : HasSum (K D E i) 1 := by
  by_cases h : C E (D.len i) (D.yes i) = 0
  · exact (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun (fun j => by simp [K,h])
  have a := (slice_sum HE (D.len i) (D.yes i)).div_const (C E (D.len i) (D.yes i))
  rw [div_self h] at a
  exact a.congr_fun (fun j => by simp [K,h])

theorem zero_w (HD : Feasible D B) (i : ℕ) (hz : C D (D.len i) (D.yes i) = 0)
    (p : ℝ) : D.w p i = 0 := by
  have h := le_antisymm ((coeff_le HD i).trans hz.le) (D.nonneg i)
  rw [Plan.w,h,zero_mul]

theorem cell_at (D : Plan) (i : ℕ) : D.yes i ≤ D.len i := by
  exact Nat.le_add_right _ _

theorem transport_term (HD : Feasible D B) (HE : Feasible E F) (h : sameLaw D E)
    (p : ℝ) (i j : ℕ) :
    D.w p i * K D E i j =
      slice D (E.len j) (E.yes j) i * (E.w p j / C E (E.len j) (E.yes j)) := by
  by_cases hz : C E (D.len i) (D.yes i) = 0
  · have hi := zero_w HD i ((cell_eq HD HE h _ _ (cell_at D i)).trans hz) p
    have z := le_antisymm ((coeff_le HD i).trans
      ((cell_eq HD HE h _ _ (cell_at D i)).trans hz).le) (D.nonneg i)
    simp [hi,slice,z]
  rw [K,if_neg hz]
  by_cases ha : D.len i = E.len j
  · by_cases hb : D.yes i = E.yes j
    · have hc : D.no i = E.no j := by unfold Plan.len at ha; omega
      simp only [slice,ha,hb,hc,Plan.w,and_self,ite_true]
      ring
    · simp [slice,hb,Ne.symm hb]
  · simp [slice,ha,Ne.symm ha]

/-- Positive rows only select records having the same two statistics. -/
theorem preserves (HD : Feasible D B) (HE : Feasible E F) (h : sameLaw D E)
    {i j : ℕ} (hi : 0 < D.coeff i) (hij : 0 < K D E i j) :
    D.len i = E.len j ∧ D.yes i = E.yes j := by
  have hz := (hi.trans_le ((coeff_le HD i).trans
    (cell_eq HD HE h _ _ (cell_at D i)).le)).ne'
  rw [K,if_neg hz,slice] at hij
  split at hij
  · rename_i hx
    exact ⟨hx.1.symm,hx.2.symm⟩
  · simp at hij

/-- Both reconstructions come from the same coupling, even on null cells. -/
theorem balance (HD : Feasible D B) (HE : Feasible E F) (h : sameLaw D E)
    (p : ℝ) (i j : ℕ) : D.w p i * K D E i j = E.w p j * K E D j i := by
  rw [transport_term HD HE h, K,cell_eq HD HE h _ _ (cell_at E j)]
  by_cases hz : C E (E.len j) (E.yes j) = 0
  · rw [zero_w HE j hz p,zero_div,mul_zero,zero_mul]
  rw [if_neg hz]
  ring

theorem push (HD : Feasible D B) (HE : Feasible E F) (h : sameLaw D E)
    (p : ℝ) (j : ℕ) : HasSum (fun i => D.w p i * K D E i j) (E.w p j) := by
  have t := (slice_sum HD (E.len j) (E.yes j)).mul_right
    (E.w p j / C E (E.len j) (E.yes j))
  rw [cell_eq HD HE h _ _ (cell_at E j)] at t
  have q : C E (E.len j) (E.yes j) * (E.w p j / C E (E.len j) (E.yes j)) =
      E.w p j := by
    by_cases hz : C E (E.len j) (E.yes j) = 0
    · rw [zero_w HE j hz p,zero_div,mul_zero]
    exact mul_div_cancel₀ _ hz
  rw [q] at t
  exact t.congr_fun (fun i => transport_term HD HE h p i j)

/-- Equality of probability measures for each parameter, with all rows
    stochastic, including the ones at null source records. -/
structure Recovers (D E : Plan) (M : ℕ → ℕ → ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ M i j
  stochastic : ∀ i, HasSum (M i) 1
  transport : ∀ p ∈ unit, ∀ j, HasSum (fun i => D.w p i * M i j) (E.w p j)

theorem Recovers.row_sum {M : ℕ → ℕ → ℝ} (H : Recovers D E M) (i : ℕ) :
    (∑' j, M i j) = 1 := (H.stochastic i).tsum_eq

theorem Recovers.transport_sum {M : ℕ → ℕ → ℝ} (H : Recovers D E M)
    {p : ℝ} (hp : p ∈ unit) (j : ℕ) :
    (∑' i, D.w p i * M i j) = E.w p j := (H.transport p hp j).tsum_eq

theorem recovers (HD : Feasible D B) (HE : Feasible E F) (h : sameLaw D E) :
    Recovers D E (K D E) :=
  ⟨nonneg D E,row D HE,fun p _ j => push HD HE h p j⟩

theorem two_way (HD : Feasible D B) (HE : Feasible E F) (h : sameLaw D E) :
    Recovers D E (K D E) ∧ Recovers E D (K E D) :=
  ⟨recovers HD HE h,recovers HE HD h.symm⟩

theorem of_counts (HD : Feasible D B) (HE : Feasible E B)
    (hD : Counts D r B) (hE : Counts E r B) :
    Recovers D E (K D E) ∧ Recovers E D (K E D) := by
  apply two_way HD HE
  intro p hp n
  by_cases a : n = r
  · subst n
    exact (hD p hp).1.trans (hE p hp).1.symm
  by_cases b : n = r+1
  · subst n
    exact (hD p hp).2.1.trans (hE p hp).2.1.symm
  exact ((hD p hp).2.2 n a b).trans ((hE p hp).2.2 n a b).symm

theorem optimal (HD : Feasible D B) (HE : Feasible E B)
    (hc : 0 < c) (hr : rootEquation r B c)
    (hD : Approaches D (value r B c)) (hE : Approaches E (value r B c)) :
    Recovers D E (K D E) ∧ Recovers E D (K E D) :=
  of_counts HD HE ((UpperComplete.equivalence HD hc hr).mp hD)
    ((UpperComplete.equivalence HE hc hr).mp hE)
end
end MatchRecords

end

/-! ## SmallBudget -/
section

namespace SmallBudget
open RecordRisk CountGroups LowerComplete UpperComplete BayesSum Filter
noncomputable section
variable {D : Plan} {B R p : ℝ}

theorem empty_le (H : Feasible D B) (hp : p ∈ unit) (upper : Approaches D R) :
    D.count p 0 ≤ R := by
  let s : Set ℕ := D.len ⁻¹' {0}
  have h0 : (0:ℝ) ∈ unit := by constructor <;> norm_num
  have h1 : (1:ℝ) ∈ unit := by constructor <;> norm_num
  change (∑' i : s, D.w p i) ≤ R
  rw [tsum_subtype]
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨T, ht⟩ := upper δ hδ
  apply le_of_tendsto (((H.prob p hp).summable.indicator s).hasSum.tendsto_sum_nat)
  apply Eventually.of_forall
  intro N
  have step : ∀ i : ℕ, 2 * s.indicator (D.w p) i ≤
      D.w 0 i * (T i-(2*0-1))^2 + D.w 1 i * (T i-(2*1-1))^2 := by
    intro i
    by_cases hi : i ∈ s
    · have he : D.yes i + D.no i = 0 := hi
      have hy : D.yes i = 0 := by omega
      have hn : D.no i = 0 := by omega
      rw [Set.indicator_of_mem hi]
      simp only [Plan.w,hy,hn,pow_zero,mul_one]
      linarith only [mul_nonneg (D.nonneg i) (sq_nonneg (T i))]
    · rw [Set.indicator_of_notMem hi, mul_zero]
      exact add_nonneg (mul_nonneg (w_nonneg D h0 i) (sq_nonneg _))
        (mul_nonneg (w_nonneg D h1 i) (sq_nonneg _))
  have he := Finset.sum_le_sum (s:=Finset.range N) (fun i _ => step i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
  linarith only [he, ht 0 h0 N, ht 1 h1 N]

theorem endpoint (H : Feasible D B) (upper : Approaches D R) :
    1-B ≤ R ∧ (R ≤ 1-B → Counts D 0 B) := by
  have per : ∀ p ∈ unit, 1-B ≤ R ∧ (R ≤ 1-B → D.count p 0 = 1-B ∧
      D.count p 1 = B ∧ ∀ n : ℕ, 2 ≤ n → D.count p n = 0) := by
    intro p hp
    obtain ⟨M,hM,hm⟩ := H.budget p hp
    have avg := by_length D (p:=p) (f:=fun n => (n:ℝ)) hm
    have h1 := normalized H hp
    have bound := empty_le H hp upper
    obtain ⟨lo,hi⟩ := zero_budget_deficit _ (count_nonneg D hp) h1 avg
    refine ⟨by linarith, fun hit => ?_⟩
    have hz : ∀ n : ℕ, 2 ≤ n → D.count p n = 0 := by
      intro n hn
      exact le_antisymm (by linarith [hi n hn]) (count_nonneg D hp n)
    have he : HasSum (D.count p) (D.count p 0+D.count p 1) := by
      apply ((hasSum_ite_eq 0 (D.count p 0)).add (hasSum_ite_eq 1 (D.count p 1))).congr_fun
      intro n
      by_cases h : n=0
      · subst n
        simp
      by_cases g : n=1
      · subst n
        simp
      simp [g,h,hz n (by omega)]
    exact ⟨by linarith, by linarith [he.unique h1],hz⟩
  refine ⟨(per 0 (by constructor <;> norm_num)).1,?_⟩
  intro h p hp
  obtain ⟨h0,h1,rest⟩ := (per p hp).2 h
  simp only [Nat.cast_zero,zero_add,Nat.zero_add,sub_zero]
  exact ⟨h0,h1,fun n hn hn' => rest n (by omega)⟩


def pick (n j : ℕ) : ℝ := if n=0 then 0 else if j=0 then -1 else 1
def decide (D : Plan) (i : ℕ) := pick (D.len i) (D.yes i)

theorem achieve (H : Feasible D B) (law : Counts D 0 B) (hi : B ≤ 1/2) :
    Achieves D (decide D) (1-B) := by
  intro p hp N
  let g := fun i => D.w p i * (decide D i-(2*p-1))^2
  have pos : ∀ i, 0 ≤ g i := fun i => mul_nonneg (w_nonneg D hp i) (sq_nonneg _)
  have s : Summable g := by
    apply Summable.of_nonneg_of_le pos _ ((H.prob p hp).mul_right 4).summable
    intro i
    apply mul_le_mul_of_nonneg_left _ (w_nonneg D hp i)
    have hl : 0 ≤ p := hp.1
    have hu : p ≤ 1 := hp.2
    have h : 0 ≤ p*(1-p) := mul_nonneg hl (sub_nonneg.mpr hu)
    unfold decide pick
    split
    · nlinarith
    split <;> nlinarith
  have per : ∀ n : ℕ, ∀ u : ℝ, (∀ x ∈ unit, D.count x n = u) →
      (∑' i : At D n, g i) =
      ∑ j ∈ Finset.range (n+1), (u*(n.choose j:ℝ)) * (p^j*(1-p)^(n-j)) *
        (pick n j - (2*p-1))^2 := by
    intro n u const
    have idC := BernsteinIdentify.identify n (C D n) u
      (fun x hx => (count_eq H hx n).symm.trans (const x hx))
    let f := fun j : ℕ => (pick n j - (2*p-1))^2
    have eq : (fun i : At D n => g i) =
        (fun i : At D n => D.w p i * f (hits D n i)) := by
      funext i
      have hi : D.len i = n := i.property
      simp only [g,decide,hi,f,hits]
    have sc : Summable (fun i : At D n => g i) := s.subtype _
    rw [eq, weighted D n p f (eq ▸ sc)]
    exact Finset.sum_congr rfl (fun j hj => by rw [idC j (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj))])
  have htotal := s.hasSum.tsum_fiberwise D.len
  have val : HasSum (fun n => ∑' i : At D n, g i)
      ((1-B)*(2*p-1)^2 + B*(1-(2*p-1)^2)) := by
    apply ((hasSum_ite_eq 0 ((1-B)*(2*p-1)^2)).add
      (hasSum_ite_eq 1 (B*(1-(2*p-1)^2)))).congr_fun
    intro n
    by_cases hn : n = 0
    · subst n
      rw [per 0 (1-B) (fun x hx => by simpa using (law x hx).1)]
      norm_num [Finset.sum_range_succ, pick]
      left
      ring
    by_cases hm : n = 1
    · subst n
      rw [per 1 B (fun x hx => by simpa using (law x hx).2.1)]
      norm_num [Finset.sum_range_succ, pick]
      ring
    rw [per n 0 (fun x hx => (law x hx).2.2 n hn hm)]
    simp [hn,hm]
  have a := sum_le_hasSum (Finset.range N) (fun i _ => pos i) s.hasSum
  rw [htotal.unique val] at a
  change ∑ i ∈ Finset.range N, g i ≤ _
  have h0 := mul_nonneg (show 0 ≤ 1-2*B by linarith) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  linarith only [h0,a]

theorem equivalence (H : Feasible D B) (hi : B ≤ 1/2) :
    Approaches D (1-B) ↔ Counts D 0 B := by
  constructor
  · exact fun h => (endpoint H h).2 le_rfl
  · intro law δ hδ
    exact ⟨decide D, fun p hp n => (achieve H law hi p hp n).trans (le_add_of_nonneg_right hδ.le)⟩
end
end SmallBudget

end

/-! ## CorePaper -/
section
/- The formal core of §§2–5, including a benchmark implemented as an actual
   tree. The risk variable V below is in probability units, not signed units. -/
namespace CorePaper
open RecordRisk LowerComplete Benchmark
noncomputable section

def result (u : Budget) (V K : ℝ) : Prop :=
  0 ≤ K ∧
  ∀ D : Plan, Feasible D u.B →
    (∀ R : ℝ, Approaches D (4*R) → V ≤ R) ∧
    (Approaches D (4*V) ↔ Counts D u.r u.B) ∧
    (Counts D u.r u.B → ∃ T, Achieves D T (4*V)) ∧
    (∀ ε : ℝ, Approaches D (4*(V+ε)) → ∀ p ∈ unit,
      |D.count p u.r - ((u.r:ℝ)+1-u.B)| ≤ 8*K*ε ∧
      |D.count p (u.r+1) - (u.B-u.r)| ≤ 8*K*ε)

theorem large (u : Budget) {c : ℝ} (hc : 0 < c) (he : BayesSum.rootEquation u.r u.B c) :
    result u (BayesSum.value u.r u.B c/4) (RecordGap.K u.r c) := by
  refine ⟨RecordGap.K_nonneg u.r hc,?_⟩
  intro D H
  have eq : 4*(BayesSum.value u.r u.B c/4) = BayesSum.value u.r u.B c := by ring
  refine ⟨fun R hr => ?_,?_,?_,?_⟩
  · linarith only [(lower_and_rigidity H hc he hr).1]
  · rw [eq]
    exact UpperComplete.equivalence H hc he
  · intro law
    rw [eq]
    exact ⟨_, UpperComplete.achieve H hc he law⟩
  · intro ε upper p hp
    rw [mul_add,eq] at upper
    exact (RecordGap.mass_control H hc he upper p hp).2

theorem small (u : Budget) (hi : u.B ≤ 1/2) : result u ((1-u.B)/4) 1 := by
  have hr : u.r = 0 := by
    have h : (u.r:ℝ) < 1 := by linarith [u.low]
    have g : u.r < 1 := by exact_mod_cast h
    omega
  refine ⟨zero_le_one,?_⟩
  intro D H
  rw [hr]
  have eq : 4*((1-u.B)/4) = 1-u.B := by ring
  refine ⟨fun R hu => ?_,?_,?_,?_⟩
  · linarith only [(SmallBudget.endpoint H hu).1]
  · rw [eq]
    exact SmallBudget.equivalence H hi
  · intro law
    rw [eq]
    exact ⟨_,SmallBudget.achieve H law hi⟩
  · intro ε upper p hp
    rw [mul_add,eq] at upper
    obtain ⟨M,hM,hm⟩ := H.budget p hp
    have avg := by_length D (p:=p) (f:=fun n => (n:ℝ)) hm
    have h : UniformGap.short 0 u.B (D.count p) ≤ 4*ε := by
      simp [UniformGap.short,UniformGap.early]
      linarith only [SmallBudget.empty_le H hp upper]
    have h' := MassControl.transfer_mass (count_nonneg D hp) (normalized H hp) avg hM h
    rw [show 2*(4*ε) = 8*1*ε by ring] at h'
    exact h'

theorem benchmark_counts (u : Budget) :
    Counts (TreePlan.plan (policy u)) u.r u.B := by
  intro p _
  obtain ⟨hr,hm,hz⟩ := exact_law u p
  simp only [TreePlan.count]
  exact ⟨hr,hm,hz⟩

def formula (u : Budget) (V : ℝ) :=
  (u.B ≤ 1/2 ∧ V = (1-u.B)/4) ∨
  (1/2 < u.B ∧ ∃ c, 0 < c ∧ BayesSum.rootEquation u.r u.B c ∧
    (∀ y : ℝ, 0 < y → BayesSum.rootEquation u.r u.B y → y = c) ∧
    V = BayesSum.value u.r u.B c/4)

theorem minimax (u : Budget) :
    ∃ V K : ℝ, formula u V ∧ result u V K ∧
      BernoulliTree.Within (policy u) u.B ∧
      ∃ T, Achieves (TreePlan.plan (policy u)) T (4*V) := by
  have hv : ∃ V K, formula u V ∧ result u V K := by
    rcases le_or_gt u.B (1/2) with hl|hl
    · exact ⟨_,_,Or.inl ⟨hl,rfl⟩,small u hl⟩
    · obtain ⟨c,⟨hc,he⟩,hu⟩ := BayesSum.root_exists hl u.low u.high
      exact ⟨_,_,Or.inr ⟨hl,c,hc,he,fun y hy hy' => hu y ⟨hy,hy'⟩,rfl⟩,large u hc he⟩
  obtain ⟨V,K,hf,h⟩ := hv
  have hw := feasible u
  exact ⟨V,K,hf,h,hw,(h.2 _ (TreePlan.feasible hw)).2.2.1 (benchmark_counts u)⟩

/-- Direct use on arbitrary randomized stopping rules and complete stopped words.
    There is no assumption about a prior, a likelihood, a horizon, an optimal
    estimator, a conditional law at stopping, or a polynomial integral. -/
theorem stopping (u : Budget) :
    ∃ V K : ℝ, formula u V ∧ 0 ≤ K ∧
    BernoulliTree.Within (policy u) u.B ∧
    (∃ T, Achieves (TreePlan.plan (policy u)) T (4*V)) ∧
    ∀ d : BernoulliTree.Rule, BernoulliTree.Within d u.B →
      (∀ R : ℝ, Approaches (TreePlan.plan d) (4*R) → V ≤ R) ∧
      (Approaches (TreePlan.plan d) (4*V) ↔
        ∀ p ∈ unit,
          BernoulliTree.exits d p u.r = (u.r:ℝ)+1-u.B ∧
          BernoulliTree.exits d p (u.r+1) = u.B-u.r ∧
          ∀ n, n ≠ u.r → n ≠ u.r+1 → BernoulliTree.exits d p n = 0) ∧
      (∀ ε : ℝ, Approaches (TreePlan.plan d) (4*(V+ε)) → ∀ p ∈ unit,
        |BernoulliTree.exits d p u.r - ((u.r:ℝ)+1-u.B)| ≤ 8*K*ε ∧
        |BernoulliTree.exits d p (u.r+1) - (u.B-u.r)| ≤ 8*K*ε) := by
  obtain ⟨V,K,hf,h,hw,ht⟩ := minimax u
  refine ⟨V,K,hf,h.1,hw,ht,?_⟩
  intro d hd
  obtain ⟨hl,he,_,hn⟩ := h.2 _ (TreePlan.feasible hd)
  simp only [Counts,TreePlan.count] at he hn
  exact ⟨hl,he,hn⟩
end
end CorePaper

end

/-! ## Ordinary -/
section

/- Translate the finite-subsums formalism to actual expectations and an infimum
   in probability units. All unbounded nonnegative losses are covered by using
   only finite upper bounds with a convergent expected loss. -/
namespace Ordinary
open RecordRisk Benchmark Filter LowerComplete CorePaper
noncomputable section

variable {D : Plan} {T : ℕ → ℝ} {R B : ℝ}

def RiskLE (D : Plan) (T : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ p ∈ unit, ∃ L : ℝ, L ≤ R ∧ HasSum (fun i => D.w p i * (T i-p)^2) L

def bounds (D : Plan) : Set ℝ := {R | ∃ T, RiskLE D T R}
def minimaxRisk (D : Plan) : ℝ := sInf (bounds D)

theorem change_scale : RiskLE D T R ↔ Achieves D (fun i => 2*T i-1) (4*R) := by
  have eq (p : ℝ) (N : ℕ) :
      (∑ i ∈ Finset.range N, D.w p i * ((2*T i-1)-(2*p-1))^2) =
      4 * (∑ i ∈ Finset.range N, D.w p i * (T i-p)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  constructor
  · intro h p hp N
    obtain ⟨L,hL,hs⟩ := h p hp
    rw [eq]
    exact mul_le_mul_of_nonneg_left ((sum_le_hasSum _ (fun i _ =>
      mul_nonneg (w_nonneg D hp i) (sq_nonneg _)) hs).trans hL) (by norm_num)
  · intro h p hp
    have a (N : ℕ) : (∑ i ∈ Finset.range N, D.w p i * (T i-p)^2) ≤ R := by
      linarith only [h p hp N,eq p N]
    have s := (summable_of_sum_range_le (fun i =>
      mul_nonneg (w_nonneg D hp i) (sq_nonneg (T i-p))) a).hasSum
    exact ⟨_,le_of_tendsto s.tendsto_sum_nat (Eventually.of_forall a),s⟩

theorem from_signed (h : Achieves D T (4*R)) :
    RiskLE D (fun i => (T i+1)/2) R := by
  apply change_scale.mpr
  rwa [show (fun i => 2*((T i+1)/2)-1) = T by ext i; ring]

theorem inhabited (H : Feasible D B) : (bounds D).Nonempty := by
  refine ⟨1,(fun _ => 0),?_⟩
  intro p hp
  refine ⟨_,?_,(H.prob p hp).mul_right ((0-p)^2)⟩
  nlinarith [hp.1,hp.2]

theorem bounded (D : Plan) : BddBelow (bounds D) := by
  refine ⟨0,?_⟩
  rintro R ⟨T,h⟩
  have hn := change_scale.mp h 0 (by constructor <;> norm_num) 0
  simp only [Finset.range_zero, Finset.sum_empty] at hn
  linarith

theorem approaches_iff (H : Feasible D B) :
    Approaches D (4*R) ↔ minimaxRisk D ≤ R := by
  constructor
  · intro h
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨T,ht⟩ := h (4*ε) (by positivity)
    rw [← mul_add] at ht
    exact csInf_le (bounded D) ⟨_,from_signed ht⟩
  · intro h δ hd
    obtain ⟨y,⟨T,ht⟩,hy⟩ := exists_lt_of_csInf_lt (inhabited H)
      (show sInf (bounds D) < R+δ/4 from lt_of_le_of_lt h (by linarith))
    exact ⟨_,fun p hp N => (change_scale.mp ht p hp N).trans (by linarith)⟩

def canon (u : Budget) := TreePlan.plan (policy u)

theorem main (u : Budget) :
    ∃ V K : ℝ, formula u V ∧ 0 ≤ K ∧
    BernoulliTree.Within (policy u) u.B ∧
    (∃ T, RiskLE (canon u) T V) ∧ minimaxRisk (canon u) = V ∧
    ∀ D : Plan, Feasible D u.B →
      V ≤ minimaxRisk D ∧
      (minimaxRisk D = V ↔ Counts D u.r u.B) ∧
      (minimaxRisk D = V → (∃ T, RiskLE D T V) ∧
        MatchRecords.Recovers D (canon u) (MatchRecords.K D (canon u)) ∧
        MatchRecords.Recovers (canon u) D (MatchRecords.K (canon u) D)) ∧
      (∀ ε, minimaxRisk D ≤ V+ε → ∀ p ∈ unit,
        |D.count p u.r - ((u.r:ℝ)+1-u.B)| ≤ 8*K*ε ∧
        |D.count p (u.r+1) - (u.B-u.r)| ≤ 8*K*ε) := by
  obtain ⟨V,K,hf,h,hw,T,ht⟩ := CorePaper.minimax u
  have lb (D : Plan) (H : Feasible D u.B) : V ≤ minimaxRisk D :=
    (h.2 D H).1 _ ((approaches_iff H).mpr le_rfl)
  have he (D : Plan) (H : Feasible D u.B) :
      minimaxRisk D = V ↔ Counts D u.r u.B := by
    rw [← (h.2 D H).2.1, approaches_iff H]
    exact ⟨fun e => e.le,fun l => le_antisymm l (lb D H)⟩
  have hc : Feasible (canon u) u.B := TreePlan.feasible hw
  refine ⟨V,K,hf,h.1,hw,⟨_,from_signed ht⟩,(he _ hc).mpr (benchmark_counts u),?_⟩
  intro D H
  refine ⟨lb D H, he D H, ?_,fun ε hε => (h.2 D H).2.2.2 _ ((approaches_iff H).mpr hε)⟩
  intro e
  have law := (he D H).mp e
  obtain ⟨S,hs⟩ := (h.2 D H).2.2.1 law
  exact ⟨⟨_,from_signed hs⟩,MatchRecords.of_counts H hc law (benchmark_counts u)⟩
end
end Ordinary

end
