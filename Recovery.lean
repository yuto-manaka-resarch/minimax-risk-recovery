module

public import RiskModel
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-! Section 6: common measurable splitting, a reverse operation,
    and the conditional randomization used in symmetrizing records.
    No countability of observation values or regular conditional law is needed.
    A kernel is written in unbundled form as a measurable family of measures. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Recovery
variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]


def coin (b o : X → ℝ≥0∞) (s : ℝ≥0∞) (x : X) := min 1 (s * o x / b x)

theorem coin_meas {b o : X → ℝ≥0∞} (hb : Measurable b) (ho : Measurable o)
    (s : ℝ≥0∞) : Measurable (coin b o s) :=
  measurable_const.min ((measurable_const.mul ho).div hb)

omit [MeasurableSpace X] in
theorem coin_exact {b o : X → ℝ≥0∞} {s : ℝ≥0∞} {x : X}
    (fin : b x ≠ ∞) (dom : s * o x ≤ b x) : b x * coin b o s x = s * o x := by
  by_cases hz : b x = 0
  · have h : s * o x = 0 := le_bot_iff.mp (dom.trans_eq hz)
    rw [hz, zero_mul, h]
  have h : s*o x/b x ≤ 1 := (ENNReal.div_le_iff hz fin).mpr (by simpa using dom)
  rw [coin, min_eq_right h, ENNReal.mul_div_cancel hz fin]


theorem tag_meas (i : Bool) : Measurable (@tag X i) :=
  measurable_id.prodMk measurable_const

def pair (A R : Measure X) : Measure (X × Bool) := A.map (tag true) + R.map (tag false)

def erase (z : X × Bool) : Measure X := Measure.dirac z.1

theorem erase_markov : Markov (erase : X × Bool → Measure X) :=
  ⟨Measure.measurable_dirac.comp measurable_fst, fun _ => inferInstanceAs
    (IsProbabilityMeasure (Measure.dirac _))⟩

theorem erase_pair (A R : Measure X) : (pair A R).bind erase = A + R := by
  unfold erase pair
  rw [Measure.bind_dirac_eq_map _ measurable_fst, Measure.map_add _ _ measurable_fst,
    Measure.map_map measurable_fst (tag_meas true), Measure.map_map measurable_fst (tag_meas false)]
  change A.map id + R.map id = _
  rw [Measure.map_id, Measure.map_id]

def toss (q : X → ℝ≥0∞) (x : X) : Measure (X × Bool) :=
  q x • Measure.dirac (tag true x) + (1-q x) • Measure.dirac (tag false x)

theorem toss_markov {q : X → ℝ≥0∞} (hq : Measurable q) (hu : ∀ x, q x ≤ 1) :
    Markov (toss q) := by
  constructor
  · refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
    simp only [toss,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact (hq.mul ((Measure.measurable_coe hU).comp
      (Measure.measurable_dirac.comp (tag_meas true)))).add
        ((measurable_const.sub hq).mul ((Measure.measurable_coe hU).comp
          (Measure.measurable_dirac.comp (tag_meas false))))
  intro x
  constructor
  simp [toss, add_tsub_cancel_of_le (hu x)]

theorem weight_map {μ : Measure X} {q : X → ℝ≥0∞} {f : X → Y}
    (hf : Measurable f) {U : Set Y} (hU : MeasurableSet U) :
    (∫⁻ x, q x * Measure.dirac (f x) U ∂μ) = (μ.withDensity q).map f U := by
  rw [Measure.map_apply hf hU, withDensity_apply q (hf hU), ← lintegral_indicator (hf hU)]
  apply lintegral_congr
  intro x
  rw [Measure.dirac_apply' _ hU]
  by_cases h : f x ∈ U <;> simp [h]

theorem toss_law (μ : Measure X) {q : X → ℝ≥0∞} (hq : Measurable q) (hu : ∀ x, q x ≤ 1) :
    μ.bind (toss q) = pair (μ.withDensity q) (μ.withDensity (1-q)) := by
  ext U hU
  rw [Measure.bind_apply hU (toss_markov hq hu).1.aemeasurable, pair, Measure.add_apply,
    ← weight_map (tag_meas true) hU, ← weight_map (tag_meas false) hU]
  simp only [toss, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply]
  exact lintegral_add_left
    (hq.mul ((Measure.measurable_coe hU).comp (Measure.measurable_dirac.comp (tag_meas true)))) _

theorem split_law (γ : Measure X) {b o : X → ℝ≥0∞} {s : ℝ≥0∞}
    (hb : Measurable b) (ho : Measurable o) (fin : ∀ x, b x ≠ ∞)
    (dom : ∀ᵐ x ∂γ, s * o x ≤ b x) :
    let D := γ.withDensity b
    let T := γ.withDensity o
    let R := D.withDensity (1 - coin b o s)
    D.bind (toss (coin b o s)) = pair (s • T) R ∧
    s • T + R = D ∧ (pair (s • T) R).bind erase = D := by
  let q := coin b o s
  have mq := coin_meas hb ho s
  have hq : ∀ x, q x ≤ 1 := fun _ => min_le_left _ _
  have eq : (γ.withDensity b).withDensity q = s • γ.withDensity o := by
    rw [← withDensity_mul _ hb mq, ← withDensity_smul s ho]
    exact withDensity_congr_ae (dom.mono fun x hx => coin_exact (fin x) hx)
  have total : s • γ.withDensity o + (γ.withDensity b).withDensity (1-q) = γ.withDensity b := by
    rw [← eq, ← withDensity_add_left mq,
      show coin b o s+(1-q) = 1 from funext (fun x => add_tsub_cancel_of_le (hq x)), withDensity_one]
  exact ⟨(toss_law _ mq hq).trans (congrArg (fun A => pair A _) eq), total,
    (erase_pair _ _).trans total⟩

theorem normalize_residual {D T F : Measure X} {s B : ℝ≥0∞} {cost : X → ℝ≥0∞}
    (hs : s ≤ 1) (hB : B ≠ ∞)
    (hD : IsProbabilityMeasure D) (hT : IsProbabilityMeasure T)
    (dCost : (∫⁻ x, cost x ∂D) ≤ B) (tCost : (∫⁻ x, cost x ∂T) = B)
    (sum : s • T + F = D) :
    ∃ R : Measure X, IsProbabilityMeasure R ∧ (∫⁻ x, cost x ∂R) ≤ B ∧ F = (1-s) • R := by
  have sf : s ≠ ∞ := ne_of_lt (lt_of_le_of_lt hs ENNReal.one_lt_top)
  have mf : F Set.univ = 1-s := by
    have h := congrArg (fun d : Measure X => d Set.univ) sum
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
    exact (ENNReal.add_le_add_iff_left sf).mp (le_of_eq (h.trans (add_tsub_cancel_of_le hs).symm))
      |>.antisymm ((ENNReal.add_le_add_iff_left sf).mp
        (le_of_eq ((add_tsub_cancel_of_le hs).trans h.symm)))
  by_cases ht : 1-s = 0
  · refine ⟨T,hT,tCost.le,?_⟩
    rw [ht,zero_smul]
    exact Measure.measure_univ_eq_zero.mp (mf.trans ht)
  have tf : 1-s ≠ ∞ := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have law : F = (1-s) • ((1-s)⁻¹ • F) := by
    rw [smul_smul, ENNReal.mul_inv_cancel ht tf, one_smul]
  refine ⟨(1-s)⁻¹ • F, ⟨?_⟩, ?_, law⟩
  · rw [Measure.smul_apply,smul_eq_mul,mf,ENNReal.inv_mul_cancel ht tf]
  apply (ENNReal.mul_le_mul_iff_right ht tf).mp
  apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top sf hB)).mp
  rw [← add_mul, add_tsub_cancel_of_le hs, one_mul]
  rw [← sum,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,tCost,law,
    lintegral_smul_measure,smul_eq_mul] at dCost
  exact dCost

theorem markov_comp {K : W → Measure X} {L : X → Measure Y}
    (hk : Markov K) (hl : Markov L) : Markov (fun w => (K w).bind L) := by
  refine ⟨(Measure.measurable_bind' hl.1).comp hk.1, fun w => ⟨?_⟩⟩
  have := hk.2 w
  have := hl.2
  rw [Measure.bind_apply MeasurableSet.univ hl.1.aemeasurable]
  simp

theorem deterministic {f : W → X} (hf : Measurable f) :
    Markov (fun w => Measure.dirac (f w)) :=
  ⟨Measure.measurable_dirac.comp hf,fun _ => inferInstance⟩


/-- The common, unnormalized inverse recovers the latent coordinate at each
    record. Here it is a kernel, not a disintegration assumed to exist. -/
def latent (η : Measure W) (d : W × X → ℝ≥0∞) (x : X) : Measure (W × X) :=
  (η.withDensity (fun w => d (w,x))).map (fun w => (w,x))

def density (η : Measure W) (d : W × X → ℝ≥0∞) (x : X) := ∫⁻ w, d (w,x) ∂η

theorem density_meas (η : Measure W) [SFinite η]
    {d : W × X → ℝ≥0∞} (hd : Measurable d) : Measurable (density η d) :=
  Measurable.lintegral_prod_left (f:=fun w x => d (w,x)) hd

theorem latent_eval (η : Measure W) (d : W × X → ℝ≥0∞) (x : X)
    {U : Set (W × X)} (hU : MeasurableSet U) :
    latent η d x U = ∫⁻ w, U.indicator d (w,x) ∂η := by
  have hm : Measurable (fun w : W => (w,x)) := measurable_id.prodMk measurable_const
  rw [latent, Measure.map_apply hm hU, withDensity_apply _ (hm hU),
    ← lintegral_indicator (hm hU)]
  apply lintegral_congr
  intro w
  by_cases hw : (w,x) ∈ U <;> simp [hw]

theorem latent_meas (η : Measure W) [SFinite η]
    {d : W × X → ℝ≥0∞} (hd : Measurable d) : Measurable (latent η d) := by
  refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
  simp_rw [latent_eval _ _ _ hU]
  exact density_meas η (hd.indicator hU)

theorem latent_mass (η : Measure W) (d : W × X → ℝ≥0∞) (x : X) :
    latent η d x Set.univ = density η d x := by
  simp [latent_eval _ _ _ MeasurableSet.univ,density]

omit [MeasurableSpace X] in
theorem density_finite (η : Measure W) [IsProbabilityMeasure η]
    {d : W × X → ℝ≥0∞} (h : ∀ p, d p ≤ 1) (x : X) :
    density η d x ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
  simpa [density] using (lintegral_mono (μ:=η) (f:=fun w => d (w,x)) (g:=fun _ => (1:ℝ≥0∞))
    (fun w => h (w,x)))

theorem latent_joint (η : Measure W) [SFinite η] (γ : Measure X) [SFinite γ]
    {d : W × X → ℝ≥0∞} (hd : Measurable d) :
    γ.bind (latent η d) = (η.prod γ).withDensity d := by
  ext U hU
  rw [Measure.bind_apply hU (latent_meas η hd).aemeasurable, withDensity_apply _ hU,
    ← lintegral_indicator hU, lintegral_prod_symm _ (hd.indicator hU).aemeasurable]
  simp_rw [latent_eval _ _ _ hU]

theorem joint_marginal (η : Measure W) [SFinite η] (γ : Measure X) [SFinite γ]
    {d : W × X → ℝ≥0∞} (hd : Measurable d) :
    ((η.prod γ).withDensity d).map Prod.snd = γ.withDensity (density η d) := by
  ext U hU
  rw [Measure.map_apply measurable_snd hU, withDensity_apply _ (measurable_snd hU),
      withDensity_apply _ hU, ← lintegral_indicator hU, ← lintegral_indicator (measurable_snd hU),
      lintegral_prod_symm _ (hd.indicator (measurable_snd hU)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U <;> simp [hx, density]


/-- The null row can be completed by any fixed observation. -/
def complete (K : X → Measure Y) (y₀ : Y) (x : X) : Measure Y :=
  if K x Set.univ = 0 then Measure.dirac y₀ else (K x Set.univ)⁻¹ • K x

theorem complete_markov {K : X → Measure Y} (hm : Measurable K)
    (hf : ∀ x, K x Set.univ ≠ ∞) (y₀ : Y) : Markov (complete K y₀) := by
  have mt := (Measure.measurable_coe MeasurableSet.univ).comp hm
  constructor
  · have hm' : Measurable (fun x => (K x Set.univ)⁻¹ • K x) := by
      refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mt.inv.mul ((Measure.measurable_coe hU).comp hm)
    exact Measurable.ite (mt (measurableSet_singleton (0 : ℝ≥0∞))) measurable_const hm'
  intro x
  by_cases h : K x Set.univ = 0
  · rw [complete, ite_eq_left h]
    infer_instance
  rw [complete, ite_eq_right h]
  constructor
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (hf x)]

omit [MeasurableSpace X] in
theorem complete_identity (K : X → Measure Y) (hf : ∀ x, K x Set.univ ≠ ∞)
    (y₀ : Y) (x : X) : K x Set.univ • complete K y₀ x = K x := by
  by_cases h : K x Set.univ = 0
  · rw [h, zero_smul, Measure.measure_univ_eq_zero.mp h]
  rw [complete, ite_eq_right h, smul_smul, ENNReal.mul_inv_cancel h (hf x), one_smul]

theorem restore_joint (η : Measure W) [IsProbabilityMeasure η]
    (γ : Measure X) [SFinite γ] {d : W × X → ℝ≥0∞}
    (hd : Measurable d) (hd' : ∀ p, d p ≤ 1) (p₀ : W × X) :
    let K := complete (latent η d) p₀
    Markov K ∧ (γ.withDensity (density η d)).bind K = (η.prod γ).withDensity d := by
  have hf : ∀ x, latent η d x Set.univ ≠ ∞ := by
    intro x
    rw [latent_mass]
    exact density_finite η hd' x
  have hm := complete_markov (latent_meas η hd) hf p₀
  refine ⟨hm,?_⟩
  ext U hU
  rw [← latent_joint η γ hd, Measure.bind_apply hU hm.1.aemeasurable,
    Measure.bind_apply hU (latent_meas η hd).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (density_meas η hd) (g:=fun x => complete (latent η d) p₀ x U)
      ((Measure.measurable_coe hU).comp hm.1)]
  apply lintegral_congr
  intro x
  have he := congrArg (fun μ : Measure (W × X) => μ U)
      (complete_identity (latent η d) hf p₀ x)
  simp only [Measure.smul_apply,smul_eq_mul,latent_mass] at he
  exact he

/-- A simultaneous involution of the randomized record. The intended map
    sends the uniform permutation to its inverse and permutes the data. -/
theorem involution_law {τ : X → X} (μ : Measure X) (hm : Measurable τ)
    (hi : Function.Involutive τ) (hp : μ.map τ = μ) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).map τ = μ.withDensity (g ∘ τ) := by
  ext U hU
  rw [Measure.map_apply hm hU, withDensity_apply _ (hm hU), withDensity_apply _ hU,
    ← lintegral_indicator hU, ← lintegral_indicator (hm hU)]
  have he := lintegral_map (μ:=μ) ((hg.comp hm).indicator hU) hm
  rw [hp] at he
  rw [he]
  apply lintegral_congr
  intro x
  by_cases h : τ x ∈ U <;> simp [h,hi x]


/-- The raw input includes the random permutation. Its action on the
    auxiliary space keeps the original seed and inverts the permutation. -/
theorem fiber_preserving (η : Measure W) (γ : Measure X) [SFinite γ]
    {v : W → W} {f : W → X → X} (hv : Measurable v) (hf : Measurable (Function.uncurry f))
    (hp : η.map v = η) (hq : ∀ w, γ.map (f w) = γ) :
    (η.prod γ).map (fun p => (v p.1, f p.1 p.2)) = η.prod γ := by
  have hm : Measurable (fun p : W × X => (v p.1,f p.1 p.2)) :=
    (hv.comp measurable_fst).prodMk hf
  ext U hU
  rw [Measure.map_apply hm hU, Measure.prod_apply (hm hU), Measure.prod_apply hU]
  have hv' := lintegral_map (μ:=η) (measurable_measure_prodMk_left (ν:=γ) hU) hv
  rw [hp] at hv'
  rw [hv']
  apply lintegral_congr
  intro w
  have fm : Measurable (f w) := hf.comp (measurable_const.prodMk measurable_id)
  have e := Measure.map_apply (μ:=γ) fm ((show Measurable (Prod.mk (v w) : X → W × X) from measurable_prodMk_left) hU)
  rw [hq w] at e
  exact e.symm

def select (τ : W × X → W × X) (w : W × X) : Measure X :=
  Measure.dirac (τ w).2

def reverseShuffle (η : Measure W) (τ : W × X → W × X)
    (d : W × X → ℝ≥0∞) (p₀ : W × X) (x : X) : Measure (W × X) :=
  (complete (latent η (d ∘ τ)) p₀ x).bind (fun p => Measure.dirac (τ p))

theorem shuffle (η : Measure W) [IsProbabilityMeasure η] (γ : Measure X) [SFinite γ]
    {τ : W × X → W × X} (hτ : Measurable τ) (hi : Function.Involutive τ)
    (hp : (η.prod γ).map τ = η.prod γ) {d : W × X → ℝ≥0∞} (hd : Measurable d)
    (hd' : ∀ p, d p ≤ 1) (p₀ : W × X) :
    let raw := (η.prod γ).withDensity d
    let sym := γ.withDensity (density η (d ∘ τ))
    Markov (select τ) ∧ Markov (reverseShuffle η τ d p₀) ∧
      raw.bind (select τ) = sym ∧ sym.bind (reverseShuffle η τ d p₀) = raw := by
  have rx := restore_joint η γ (hd.comp hτ) (fun p => hd' (τ p)) p₀
  have hw := involution_law _ hτ hi hp hd
  refine ⟨deterministic (measurable_snd.comp hτ),markov_comp rx.1 (deterministic hτ),?_,?_⟩
  · change ((η.prod γ).withDensity d).bind (fun p => Measure.dirac ((Prod.snd ∘ τ) p)) = _
    rw [Measure.bind_dirac_eq_map _ (measurable_snd.comp hτ), ← Measure.map_map measurable_snd hτ, hw,
      joint_marginal η γ (hd.comp hτ)]
  · unfold reverseShuffle
    rw [← Measure.bind_bind rx.1.1.aemeasurable (deterministic hτ).1.aemeasurable, rx.2,
        Measure.bind_dirac_eq_map _ hτ, ← hw, Measure.map_map hτ hτ, hi.comp_self, Measure.map_id]

theorem bind_probability {K : X → Measure Y} {D : Measure X} (h : Markov K)
    (hD : IsProbabilityMeasure D) : IsProbabilityMeasure (D.bind K) := by
  constructor
  have := h.2
  rw [Measure.bind_apply MeasurableSet.univ h.1.aemeasurable]
  simp


def draw (η : Measure W) (τ : W × X → W × X) (d : W × X → ℝ≥0∞)
    (o : X → ℝ≥0∞) (s : ℝ≥0∞) (w : W × X) : Measure (X × Bool) :=
  (select τ w).bind (toss (coin (density η (d ∘ τ)) o s))

def undo (η : Measure W) (τ : W × X → W × X) (d : W × X → ℝ≥0∞)
    (p₀ : W × X) (z : X × Bool) : Measure (W × X) :=
  (erase z).bind (reverseShuffle η τ d p₀)

/-- The two Markov kernels on the right depend only on the mechanism,
    the target length profile and the success rate. The base measure γ
    may vary with the population, including in the exceptional null set. -/
theorem decompose (η : Measure W) [IsProbabilityMeasure η] (γ : Measure X) [SFinite γ]
    {τ : W × X → W × X} (hτ : Measurable τ) (hi : Function.Involutive τ)
    (hp : (η.prod γ).map τ = η.prod γ) {d : W × X → ℝ≥0∞} (hd : Measurable d)
    (hd' : ∀ p, d p ≤ 1) (p₀ : W × X)
    {o cost : X → ℝ≥0∞} (ho : Measurable o) (hc : Measurable cost)
    {s B : ℝ≥0∞} (hs : s ≤ 1) (hB : B ≠ ∞)
    (dom : ∀ᵐ x ∂γ, s * o x ≤ density η (d ∘ τ) x)
    (hr : IsProbabilityMeasure ((η.prod γ).withDensity d))
    (ht : IsProbabilityMeasure (γ.withDensity o))
    (rc : (∫⁻ p, cost (τ p).2 ∂(η.prod γ).withDensity d) ≤ B)
    (tc : (∫⁻ x, cost x ∂γ.withDensity o) = B) :
    let raw := (η.prod γ).withDensity d
    let T := γ.withDensity o
    let K := draw η τ d o s
    let L := undo η τ d p₀
    Markov K ∧ Markov L ∧ ∃ R : Measure X, IsProbabilityMeasure R ∧
      (∫⁻ x, cost x ∂R) ≤ B ∧
      raw.bind K = pair (s • T) ((1-s) • R) ∧
      (pair (s • T) ((1-s) • R)).bind L = raw := by
  obtain ⟨mk,ml,forward,back⟩ := shuffle η γ hτ hi hp hd hd' p₀
  have hdens := density_meas η (hd.comp hτ)
  have hspl := split_law γ hdens ho (fun x => density_finite η (fun p => hd' (τ p)) x) dom
  have coinK := toss_markov (coin_meas hdens ho s) (fun _ => min_le_left _ _)
  have pr := bind_probability mk hr
  rw [forward] at pr
  have cost_eq : (∫⁻ x, cost x ∂γ.withDensity (density η (d ∘ τ))) ≤ B := by
    rw [← forward]
    change (∫⁻ x, cost x ∂((η.prod γ).withDensity d).bind
      (fun p => Measure.dirac ((Prod.snd ∘ τ) p))) ≤ B
    rw [Measure.bind_dirac_eq_map _ (measurable_snd.comp hτ),
       lintegral_map hc (measurable_snd.comp hτ)]
    exact rc
  obtain ⟨R,prob,budget,hR⟩ := normalize_residual hs hB pr ht cost_eq tc hspl.2.1
  refine ⟨markov_comp mk coinK, markov_comp erase_markov ml, R, prob, budget, ?_, ?_⟩
  · unfold draw
    rw [← Measure.bind_bind mk.1.aemeasurable coinK.1.aemeasurable, forward, hspl.1, hR]
  · unfold undo
    rw [← Measure.bind_bind erase_markov.1.aemeasurable ml.1.aemeasurable,
      ← hR, hspl.2.2, back]


end Recovery
end
