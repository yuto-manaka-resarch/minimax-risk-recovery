module

public import RiskModel
public import LineBenchmark
public import CountsTheorem
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-! ## Bridge -/
section
/-! From a stopping rule on the binary mixture lines to the two recovery kernels.
The tape keeps the most recent observation first, as in LineExperiment. -/
namespace Bridge
open MeasureTheory LineMix LineExperiment LineModel Benchmark
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- The actual stopped prefixes, with their original seed. -/
def terminal (D : Design U E) : Set (U × Shuffle.Tape E) :=
  {p | (p.1,p.2.2) ∈ stop D p.2.1}

def weight (D : Design U E) : U × Shuffle.Tape E → ℝ≥0∞ :=
  (terminal D).indicator 1

def pad (x₀ : E) (n : ℕ) (z : Shuffle.Tape E) : Shuffle.Row E n :=
  if h : z.1 = n then h ▸ z.2 else fun _ => x₀

theorem pad_meas (x₀ : E) (n : ℕ) : Measurable (pad x₀ n) := by
  apply Shuffle.tape_meas
  intro m
  by_cases h : m = n
  · subst m
    have e : pad x₀ n ∘ Shuffle.tagRow n = (id : Shuffle.Row E n → Shuffle.Row E n) := by
      funext x
      simp [Function.comp_def,pad,Shuffle.tagRow]
    rw [e]
    exact measurable_id
  · simp [Function.comp_def,pad,Shuffle.tagRow,h]

theorem terminal_meas (D : Design U E) (x₀ : E) : MeasurableSet (terminal D) := by
  have eq : terminal D = ⋃ n, (Prod.snd ⁻¹' Shuffle.event n) ∩
      (fun p : U × Shuffle.Tape E => (p.1,pad x₀ n p.2)) ⁻¹' stop D n := by
    ext p
    rcases p with ⟨w,⟨m,y⟩⟩
    simp [terminal,Shuffle.event,pad]
  rw [eq]
  exact MeasurableSet.iUnion fun n => (measurable_snd (Shuffle.event_meas n)).inter
    ((measurable_fst.prodMk ((pad_meas x₀ n).comp measurable_snd)) (stop_meas D n))

theorem weight_meas (D : Design U E) (x₀ : E) : Measurable (weight D) :=
  measurable_const.indicator (terminal_meas D x₀)

theorem weight_le (D : Design U E) (p : U × Shuffle.Tape E) : weight D p ≤ 1 := by
  by_cases h : p ∈ terminal D <;> simp [weight,h]

variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]

theorem inhabit (P : Measure E) [IsProbabilityMeasure P] : Nonempty E := by
  by_contra h
  have he : (Set.univ : Set E) = ∅ := by
    ext x
    exact (h ⟨x⟩).elim
  have hp := measure_univ (μ:=P)
  rw [he,measure_empty] at hp
  exact zero_ne_one hp

theorem model_inhabit (M : Model E) : Nonempty E := by
  obtain ⟨P,hP⟩ := M.populated
  haveI := M.prob P hP
  exact inhabit P

theorem stop_mass (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) :
    Shuffle.mass η (weight D) P n = LineMix.base η P n (stop D n) := by
  have hd := weight_meas D (Classical.choice (inhabit P))
  have m : Measurable (Prod.snd : U × Shuffle.Tape E → Shuffle.Tape E) := measurable_snd
  have hf : Measurable ((stop D n).indicator (1 : U × LineMix.Path E n → ℝ≥0∞)) :=
    measurable_const.indicator (stop_meas D n)
  change Shuffle.raw η (weight D) P (Prod.snd ⁻¹' Shuffle.event n) = _
  rw [← Measure.map_apply m (Shuffle.event_meas n), Shuffle.raw,
      Recovery.joint_marginal η (Shuffle.base P) hd,
      Shuffle.count_slice P (Recovery.density_meas η hd), ← lintegral_indicator_one (stop_meas D n),
      LineMix.base,lintegral_prod_symm _ hf.aemeasurable]
  rfl

theorem mass_real (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) :
    (Shuffle.mass η (weight D) P n).toReal = LineExperiment.mass D η P n := by
  rw [stop_mass]
  rfl

theorem mass_en (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) :
    Shuffle.mass η (weight D) P n = ENNReal.ofReal (LineExperiment.mass D η P n) := by
  rw [← mass_real,stop_mass,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem moments {B : ℝ} (H : Within M D η B) (P : Measure E) (hP : P ∈ M.laws) :
    (∑' n, Shuffle.mass η (weight D) P n) = 1 ∧
    (∑' n, Shuffle.mass η (weight D) P n * n) ≤ ENNReal.ofReal B := by
  haveI := M.prob P hP
  obtain ⟨ht,L,hL,hm⟩ := terminates M D η H hP
  have h (n : ℕ) : 0 ≤ LineExperiment.mass D η P n := measureReal_nonneg
  constructor
  · simp only [mass_en, ← ENNReal.ofReal_tsum_of_nonneg h ht.summable,
      ht.tsum_eq, ENNReal.ofReal_one]
  · have t := ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (h n) (Nat.cast_nonneg n)) hm.summable
    rw [hm.tsum_eq] at t
    simp only [ENNReal.ofReal_mul (h _), ENNReal.ofReal_natCast] at t
    simp only [mass_en]
    exact t.ge.trans (ENNReal.ofReal_le_ofReal hL)





theorem target_support (u : Budget) (n : ℕ) (hn : target u n ≠ 0) : n ∈ support u := by
  by_contra h
  simp [support] at h
  exact hn (by simp [target,h.1,h.2])

theorem target_pair (u : Budget) (f : ℕ → ℝ≥0∞) :
    (∑' n, target u n * f n) =
      ENNReal.ofReal ((u.r:ℝ)+1-u.B) * f u.r +
      ENNReal.ofReal (u.B-u.r) * f (u.r+1) := by
  rw [tsum_eq_sum (s:=support u) (fun n hn => ?_)]
  · rw [support,Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self u.r))]
    simp [target]
  · exact mul_eq_zero_of_left (by
      by_contra hn'
      exact hn (target_support u n hn')) _

theorem target_one (u : Budget) : ∑' n, target u n = 1 := by
  have h := target_pair u (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← ENNReal.ofReal_add (sub_nonneg.mpr u.high) (sub_nonneg.mpr u.low.le)]
  convert ENNReal.ofReal_one using 2
  ring

theorem target_average (u : Budget) : ∑' n, target u n * n = ENNReal.ofReal u.B := by
  rw [target_pair u (fun n => n), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr u.high),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr u.low.le),
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr u.high) (by positivity))
      (mul_nonneg (sub_nonneg.mpr u.low.le) (by positivity))]
  congr 1
  push_cast
  ring




def fallback (η : Measure U) [IsProbabilityMeasure η] (E : Type*) : U × Shuffle.Tape E :=
  (Classical.choice (inhabit η), Shuffle.tagRow 0 Fin.elim0)

def Split (u : Budget) (e : ℝ) : Prop :=
  let s := Polarized.guarantee e (amplification u)
  (1-s = ENNReal.ofReal (min 1 (e*amplification u))) ∧
  ∀ P ∈ M.laws, Shuffle.Result η P (weight D) (fallback η E)
    (Shuffle.profile (target u)) s (ENNReal.ofReal u.B)

theorem of_mass (u : Budget) (hc : Saturated M) (H : Within M D η u.B)
    {e : ℝ} (he : 0 ≤ e)
    (hh : ∀ P ∈ M.laws,
      |LineExperiment.mass D η P u.r - ((u.r:ℝ)+1-u.B)| ≤ e ∧
      |LineExperiment.mass D η P (u.r+1) - (u.B-u.r)| ≤ e) :
    Split M D η u e := by
  have hd := weight_meas D (Classical.choice (model_inhabit M))
  have hl := Shuffle.lemma2 η hd (weight_le D) (fallback η E)
    (fun P => P ∈ M.laws) (fun P _ hp => hc P hp)
    (target_one u) (support u) (support_nonempty u) (target_support u) he
    ENNReal.ofReal_ne_top (target_average u)
  have hlaw : ∀ P : Measure E, IsProbabilityMeasure P → P ∈ M.laws →
      (∑' n, Shuffle.mass η (weight D) P n) = 1 ∧
      (∑' n, Shuffle.mass η (weight D) P n * n) ≤ ENNReal.ofReal u.B ∧
      ∀ n, target u n ≠ 0 →
        |(Shuffle.mass η (weight D) P n).toReal - (target u n).toReal| ≤ e := by
    intro P hP hp
    haveI := hP
    obtain ⟨ht,hm⟩ := moments M D η H P hp
    refine ⟨ht,hm,?_⟩
    intro n hn
    rw [mass_real]
    have mem := target_support u n hn
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · simpa [target,ENNReal.toReal_ofReal (sub_nonneg.mpr u.high)] using (hh P hp).1
    · simpa [target,ENNReal.toReal_ofReal (sub_nonneg.mpr u.low.le)] using (hh P hp).2
  exact ⟨(hl hlaw).1, fun P hp => (hl hlaw).2 P (M.prob P hp) hp⟩

/-- Full chain from the risk infimum through the observed count law to the
two measurable recovery kernels. No externally supplied estimate is required. -/
theorem main (u : Budget) (hc : Saturated M) :
    ∃ V K : ℝ, CorePaper.formula u V ∧ 0 ≤ K ∧
      Ordinary.minimaxRisk (Ordinary.canon u) = V ∧
      ∀ D : Design U E, Within M D η u.B →
        V ≤ risk M D η ∧ (risk M D η = V ↔ adjacent M D η u) ∧
        (risk M D η = V → ∃ T, upper M D η T V) ∧
        ∀ ε, risk M D η ≤ V + ε → Split M D η u (8*K*ε) := by
  obtain ⟨V,K,hV,hK,hcV,hh⟩ := LineMain.main M η u
  refine ⟨V,K,hV,hK,hcV,?_⟩
  intro d H
  obtain ⟨hl,ha,ht,hf⟩ := hh d H
  refine ⟨hl,ha,ht,?_⟩
  intro ε hε
  have h0 : 0 ≤ ε := by linarith
  exact of_mass M d η u hc H (by positivity) (hf ε hε)

end
end Bridge

end

/-! ## BridgeInteger -/
section
/-! Integer budgets, including the explicit four-observation bound. -/
namespace Bridge
open MeasureTheory LineMix LineExperiment LineModel Benchmark
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]

def whole (r : ℕ) : Budget := ⟨r,(r:ℝ)+1,by linarith,le_rfl⟩

theorem whole_mass (r : ℕ) (hc : Saturated M) (H : Within M D η ((r:ℝ)+1))
    {e : ℝ} (hh : ∀ P ∈ M.laws, |LineExperiment.mass D η P (r+1)-1| ≤ e) :
    Split M D η (whole r) e := by
  obtain ⟨S,hS⟩ := M.populated
  have he := (abs_nonneg _).trans (hh S hS)
  refine of_mass M D η (whole r) hc H he ?_
  intro P hP
  have h := hh P hP
  have hs := (terminates M D η H hP).1
  have pos (n : ℕ) : 0 ≤ LineExperiment.mass D η P n := measureReal_nonneg
  have q := sum_le_hasSum ({r,r+1} : Finset ℕ) (fun n _ => pos n) hs
  rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self r))] at q
  simp only [whole,sub_self,sub_zero,add_sub_cancel_left]
  refine ⟨?_,h⟩
  rw [abs_of_nonneg (pos r)]
  linarith only [q,(abs_le.mp h).1]

theorem integer (r : ℕ) (hc : Saturated M) (H : Within M D η ((r:ℝ)+1))
    {ε : ℝ} (h : risk M D η ≤ 1/(4*(1+IntegerComplete.root r)^2)+ε) :
    Split M D η (whole r) (2 * IntegerMass.bound r (IntegerComplete.root r) ε) :=
  whole_mass M D η r hc H (LineMain.integer M D η H h)

theorem four (hc : Saturated M) (H : Within M D η 4)
    {ε : ℝ} (h : risk M D η ≤ 1/36+ε) :
    Split M D η (whole 3) (6300*ε) := by
  have hb : Within M D η ((3:ℕ)+1:ℝ) := by norm_num; exact H
  exact whole_mass M D η 3 hc hb (LineMain.four M D η H h)

end
end Bridge

end

/-! ## BridgeModels -/
section
/-! Two concrete families: all probability laws and all laws dominated by
a reference probability. Neither construction assumes a nontrivial line
cover as a separate input. -/
namespace Bridge
open MeasureTheory ProbabilityTheory LineMix LineExperiment LineModel Benchmark
open scoped ENNReal
noncomputable section
variable {E : Type*} [MeasurableSpace E] {A : Set E}

def sideLaw (P Q : Measure E) (A : Set E) :=
  if P A = 0 then Q else ProbabilityTheory.cond P A

theorem side_prob (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (sideLaw P Q A) := by
  unfold sideLaw
  split
  · infer_instance
  · exact cond_isProbabilityMeasure ‹_›

theorem side_one (P Q : Measure E) [IsProbabilityMeasure P] (hQ : Q A = 1) :
    sideLaw P Q A A = 1 := by
  unfold sideLaw
  split
  · exact hQ
  · exact cond_apply_self ‹_› (measure_ne_top _ _)

theorem side_zero (P Q : Measure E) (hQ : Q A = 0) (ha : MeasurableSet A) :
    sideLaw P Q Aᶜ A = 0 := by
  unfold sideLaw
  split
  · exact hQ
  · rw [cond_apply ha.compl]
    simp

theorem side_restrict (P Q : Measure E) [IsProbabilityMeasure P] :
    P A • sideLaw P Q A = P.restrict A := by
  unfold sideLaw
  split
  · next h => rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
  · next h =>
      rw [ProbabilityTheory.cond,smul_smul,
        ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

theorem recover_mix (P Q R : Measure E) [IsProbabilityMeasure P] (ha : MeasurableSet A) :
    P = mix (sideLaw P Q Aᶜ) (sideLaw P R A) (P.real A) := by
  have h : 1 - P.real A = P.real Aᶜ := by
    rw [measureReal_compl ha, probReal_univ]
  rw [mix,h, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
    side_restrict, side_restrict,add_comm,Measure.restrict_add_restrict_compl ha]

/-- The general construction uses one probability at each endpoint.
The endpoints serve only as fallbacks when the corresponding event has zero mass. -/
def family (ha : MeasurableSet A) (F : Measure E → Prop)
    (Q R : Measure E) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hQ : Q A = 0) (hR : R A = 1) (hq : F Q) (hr : F R)
    (hdom : ∀ P, F P → ∀ S, S ≪ P → F S)
    (hconv : ∀ P S, F P → F S → ∀ t ∈ RecordRisk.unit, F (mix P S t)) :
    Model E where
  A := A
  measurable := ha
  laws := {P | IsProbabilityMeasure P ∧ F P}
  populated := ⟨Q,inferInstance,hq⟩
  prob _ h := h.1
  cover P h := by
    haveI : IsProbabilityMeasure P := h.1
    haveI : IsProbabilityMeasure (sideLaw P Q Aᶜ) := side_prob P Q
    haveI : IsProbabilityMeasure (sideLaw P R A) := side_prob P R
    refine ⟨sideLaw P Q Aᶜ, sideLaw P R A,inferInstance,inferInstance,
      side_zero P Q hQ ha,side_one P R hR,?_,recover_mix P Q R ha⟩
    intro t ht
    refine ⟨mix_prob _ _ ht, hconv _ _ ?_ ?_ t ht⟩
    · unfold sideLaw
      split
      · exact hq
      · exact hdom _ h.2 _ cond_absolutelyContinuous
    · unfold sideLaw
      split
      · exact hr
      · exact hdom _ h.2 _ cond_absolutelyContinuous

def allModel (ha : MeasurableSet A) {x y : E} (hx : x ∉ A) (hy : y ∈ A) : Model E :=
  family ha (fun _ => True) (Measure.dirac x) (Measure.dirac y)
    (by simp [Measure.dirac_apply' _ ha,hx]) (by simp [Measure.dirac_apply' _ ha,hy])
    trivial trivial (by intros; trivial) (by intros; trivial)

theorem all_saturated (ha : MeasurableSet A) {x y : E} (hx : x ∉ A) (hy : y ∈ A) :
    Saturated (allModel ha hx hy) :=
  fun _ _ _ h _ => ⟨h,trivial⟩

def dominated (ha : MeasurableSet A) (μ : Measure E) [IsProbabilityMeasure μ]
    (h0 : μ Aᶜ ≠ 0) (h1 : μ A ≠ 0) : Model E := by
  haveI := cond_isProbabilityMeasure h0
  haveI := cond_isProbabilityMeasure h1
  refine family ha (fun P => P ≪ μ) (ProbabilityTheory.cond μ Aᶜ)
    (ProbabilityTheory.cond μ A) ?_ (cond_apply_self h1 (measure_ne_top _ _))
    cond_absolutelyContinuous cond_absolutelyContinuous
    (fun _ hp _ hs => hs.trans hp) ?_
  · rw [cond_apply ha.compl]; simp
  · intro P R hp hr t _
    apply Measure.AbsolutelyContinuous.mk
    intro s _ hs
    simp [mix,Measure.add_apply,Measure.smul_apply,hp hs,hr hs]

theorem dominated_saturated (ha : MeasurableSet A) (μ : Measure E) [IsProbabilityMeasure μ]
    (h0 : μ Aᶜ ≠ 0) (h1 : μ A ≠ 0) : Saturated (dominated ha μ h0 h1) :=
  fun _ hp _ h ha' => ⟨h,ha'.trans hp.2⟩

end
end Bridge

end

/-! ## BridgeRecord -/
section
/-! Identify both probability laws used by Bridge.main as the actual
ordered, tagged records. -/
namespace Bridge
open MeasureTheory LineMix LineExperiment LineModel Benchmark
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]


theorem inject_meas (n : ℕ) : Measurable (injectRow (U:=U) (E:=E) n) :=
  measurable_fst.prodMk ((Shuffle.mk_meas n).comp measurable_snd)

variable (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]
variable (P : Measure E) [IsProbabilityMeasure P]


theorem raw_stopped : Shuffle.raw η (weight D) P = stopped D η P := by
  have hd := weight_meas D (Classical.choice (inhabit P))
  ext A hA
  let f := A.indicator (weight D)
  have hf : Measurable f := hd.indicator hA
  rw [Shuffle.raw, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod_symm _ hf.aemeasurable, Shuffle.base,lintegral_sum_measure,
    stopped, Measure.sum_apply _ hA]
  apply tsum_congr
  intro n
  have hfm : Measurable (fun y => ∫⁻ w, f (w,y) ∂η) := hf.lintegral_prod_left'
  rw [lintegral_map hfm (Shuffle.mk_meas n),
    Measure.map_apply (inject_meas n) hA,Measure.restrict_apply ((inject_meas n) hA),
    ← lintegral_indicator_one (((inject_meas n) hA).inter (stop_meas D n))]
  have hi : Measurable (((injectRow n ⁻¹' A) ∩ stop D n).indicator
      (1 : U × Path E n → ℝ≥0∞)) :=
    measurable_const.indicator (((inject_meas n) hA).inter (stop_meas D n))
  rw [LineMix.base,lintegral_prod_symm _ hi.aemeasurable]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro w
  by_cases h : (w,⟨n,y⟩) ∈ A
  · have hp : (w,y) ∈ injectRow n ⁻¹' A := h
    change A.indicator (weight D) (w,⟨n,y⟩) = _
    rw [Set.indicator_of_mem h]
    by_cases hs : (w,y) ∈ stop D n
    · have hx : (w,⟨n,y⟩) ∈ terminal D := hs
      rw [weight,Set.indicator_of_mem hx,
        Set.indicator_of_mem (show (w,y) ∈ injectRow n ⁻¹' A ∩ stop D n from ⟨hp,hs⟩)]
      rfl
    · have hx : (w,⟨n,y⟩) ∉ terminal D := hs
      rw [weight,Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show (w,y) ∉ injectRow n ⁻¹' A ∩ stop D n from fun q => hs q.2)]
  · have hp : (w,y) ∉ injectRow n ⁻¹' A := h
    change A.indicator (weight D) (w,⟨n,y⟩) = _
    rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show (w,y) ∉ injectRow n ⁻¹' A ∩ stop D n from fun q => hp q.1)]

/-- The benchmark tape distribution after forgetting the pre-sampling coin. -/
theorem benchmark_density (u : Budget) :
    Recovery.density (LineBenchmark.coin u)
      (weight (LineBenchmark.design (E:=E) u)) = Shuffle.profile (target u) := by
  ext z
  rcases z with ⟨n,y⟩
  let A := {b | n = LineBenchmark.fixed u b}
  have eq : (fun b => weight (LineBenchmark.design u) (b,Shuffle.tagRow n y)) =
      A.indicator (1 : Bool → ℝ≥0∞) := by
    ext b
    simp [weight,terminal,Shuffle.tagRow,LineBenchmark.stop_fixed,A,Set.indicator]
  change (∫⁻ b, weight (LineBenchmark.design u) (b,Shuffle.tagRow n y)
    ∂LineBenchmark.coin u) = target u n
  rw [eq,lintegral_indicator_one (Set.to_countable A).measurableSet]
  by_cases hn : n = u.r
  · subst n
    have ha : A = {false} := by ext b; cases b <;> simp [A,LineBenchmark.fixed]
    rw [ha,target,if_pos rfl, ← LineBenchmark.zero u, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hs : n = u.r+1
  · subst n
    have ha : A = {true} := by ext b; cases b <;> simp [A,LineBenchmark.fixed]
    rw [ha,target,if_neg hn,if_pos rfl, ← LineBenchmark.one u,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have ha : A = ∅ := by ext b; cases b <;> simp [A,LineBenchmark.fixed,hn,hs]
    simp [ha,target,hn,hs]

theorem benchmark_law (u : Budget) :
    (stopped (LineBenchmark.design u) (LineBenchmark.coin u) P).map Prod.snd =
      (Shuffle.base P).withDensity (Shuffle.profile (target u)) := by
  have hd := weight_meas (LineBenchmark.design u) (Classical.choice (inhabit P))
  rw [← raw_stopped,Shuffle.raw,Recovery.joint_marginal _ _ hd, benchmark_density]

/-- No assumed identification of an abstract density with a stopped experiment. -/
def Records (M : Model E) (u : Budget) (e : ℝ) : Prop :=
  let s := Polarized.guarantee e (amplification u)
  let K := Shuffle.split η (weight D) (Shuffle.profile (target u)) s
  let L := Shuffle.recover η (weight D) (fallback η E)
  (1-s = ENNReal.ofReal (min 1 (e*amplification u))) ∧
  Recovery.Markov K ∧ Recovery.Markov L ∧
  ∀ P ∈ M.laws, ∃ R : Measure (Shuffle.Tape E), IsProbabilityMeasure R ∧
    (∫⁻ z, Shuffle.cost z ∂R) ≤ ENNReal.ofReal u.B ∧
    let T := (stopped (LineBenchmark.design u) (LineBenchmark.coin u) P).map Prod.snd
    (stopped D η P).bind K = Recovery.pair (s • T) ((1-s) • R) ∧
    (Recovery.pair (s • T) ((1-s) • R)).bind L = stopped D η P

theorem split_records (M : Model E) {u : Budget} {e : ℝ} (h : Split M D η u e) :
    Records D η M u e := by
  obtain ⟨S,hS⟩ := M.populated
  obtain ⟨hk,hl,_⟩ := h.2 S hS
  refine ⟨h.1,hk,hl,?_⟩
  intro P hp
  haveI := M.prob P hp
  obtain ⟨_,_,R,hr,hb,hk',hl'⟩ := h.2 P hp
  refine ⟨R,hr,hb,?_⟩
  rw [benchmark_law, ← raw_stopped]
  exact ⟨hk',hl'⟩

/-- Main result with both experiments written as sums over actual stopping events. -/
theorem record_main (M : Model E) (u : Budget) (hc : Saturated M) :
    let V := risk M (LineBenchmark.design u) (LineBenchmark.coin u)
    CorePaper.formula u V ∧ Within M (LineBenchmark.design u) (LineBenchmark.coin u) u.B ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Design U E, Within M D η u.B →
      V ≤ risk M D η ∧ (risk M D η = V ↔ adjacent M D η u) ∧
      (risk M D η = V → ∃ T, upper M D η T V) ∧
      ∀ ε, risk M D η ≤ V + ε → Records D η M u (8*K*ε) := by
  obtain ⟨V,K,hv,hk,eq,h⟩ := main M η u hc
  dsimp only
  rw [LineBenchmark.optimal u M, eq]
  refine ⟨hv,LineBenchmark.affordable u M,K,hk,?_⟩
  intro D hd
  obtain ⟨lo,adj,att,sp⟩ := h D hd
  exact ⟨lo,adj,att,fun ε hε => split_records D η M (sp ε hε)⟩

end
end Bridge

end

/-! ## BridgeExact -/
section
/-! Zero excess gives exact equivalence of experiments, including both seeds. -/
namespace Bridge
open MeasureTheory LineMix LineExperiment LineModel Benchmark Recovery
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]



theorem Mutual.trans {M : Model E} {A : Measure E → Measure X}
    {B : Measure E → Measure Y} {C : Measure E → Measure Z}
    (h : Mutual M A B) (g : Mutual M B C) : Mutual M A C := by
  obtain ⟨K,L,hK,hL,H⟩ := h
  obtain ⟨F,G,hF,hG,T⟩ := g
  refine ⟨_,_,markov_comp hK hF,markov_comp hG hL,?_⟩
  intro P hP
  constructor
  · rw [← Measure.bind_bind hK.1.aemeasurable hF.1.aemeasurable,(H P hP).1,(T P hP).1]
  · rw [← Measure.bind_bind hG.1.aemeasurable hL.1.aemeasurable,(T P hP).2,(H P hP).2]

variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]
variable (u : Budget)

theorem keep_seed :
    Mutual M (fun P => (stopped (LineBenchmark.design u) (LineBenchmark.coin u) P).map Prod.snd)
      (stopped (LineBenchmark.design u) (LineBenchmark.coin u)) := by
  let d := LineBenchmark.design (E:=E) u
  let ν := LineBenchmark.coin u
  let p := fallback ν E
  have hd := weight_meas d (Classical.choice (model_inhabit M))
  have aux (P : Measure E) [IsProbabilityMeasure P] :=
    restore_joint ν (Shuffle.base P) hd (weight_le d) p
  obtain ⟨S,hS⟩ := M.populated
  haveI := M.prob S hS
  have m : Measurable (Prod.snd : Bool × Shuffle.Tape E → Shuffle.Tape E) := measurable_snd
  refine ⟨_,_,(aux S).1,deterministic m,?_⟩
  intro P hp
  haveI := M.prob P hp
  constructor
  · change ((stopped d ν P).map Prod.snd).bind _ = stopped d ν P
    rw [← raw_stopped,Shuffle.raw,Recovery.joint_marginal _ _ hd]
    exact (aux P).2
  · exact Measure.bind_dirac_eq_map _ m

theorem records_zero (h : Records D η M u 0) :
    Mutual M (stopped D η) (stopped (LineBenchmark.design u) (LineBenchmark.coin u)) := by
  have hg : Polarized.guarantee 0 (amplification u) = 1 := by simp [Polarized.guarantee]
  unfold Records at h
  rw [hg] at h
  obtain ⟨_,hk,hl,g⟩ := h
  refine Mutual.trans ?_ (keep_seed M u)
  have tg := deterministic (tag_meas (X:=Shuffle.Tape E) true)
  refine ⟨_,_,markov_comp hk erase_markov,markov_comp tg hl,?_⟩
  intro P hp
  obtain ⟨R,_,_,a,b⟩ := g P hp
  simp only [one_smul, tsub_self, zero_smul] at a b
  constructor
  · rw [← Measure.bind_bind hk.1.aemeasurable erase_markov.1.aemeasurable,a,
      erase_pair,add_zero]
  · rw [← Measure.bind_bind tg.1.aemeasurable hl.1.aemeasurable,
      Measure.bind_dirac_eq_map _ (tag_meas true)]
    simpa only [pair,Measure.map_zero, add_zero] using b

theorem exact_recovery (hc : Saturated M) (H : Within M D η u.B)
    (eq : risk M D η = risk M (LineBenchmark.design u) (LineBenchmark.coin u)) :
    Mutual M (stopped D η) (stopped (LineBenchmark.design u) (LineBenchmark.coin u)) := by
  obtain ⟨_,_,K,_,hh⟩ := record_main η M u hc
  have h := (hh D H).2.2.2 0 (by rw [eq,add_zero])
  rw [mul_zero] at h
  exact records_zero M D η u h

theorem four_records (hc : Saturated M) (H : Within M D η 4)
    {ε : ℝ} (h : risk M D η ≤ 1/36+ε) :
    Records D η M (whole 3) (6300*ε) :=
  split_records D η M (four M D η hc H h)

end
end Bridge

end

/-! ## BridgeMain -/
section
/-! The single entry point for risk, count rigidity and experiment recovery.
For the two concrete families only nondegeneracy of the event is assumed. -/
namespace Bridge
open MeasureTheory LineExperiment LineModel Benchmark
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable (M : Model E) (η : Measure U) [IsProbabilityMeasure η] (u : Budget)

def Conclusion : Prop :=
  let D₀ := LineBenchmark.design (E:=E) u
  let ν := LineBenchmark.coin u
  let V := risk M D₀ ν
  CorePaper.formula u V ∧ Within M D₀ ν u.B ∧
  ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Design U E, Within M D η u.B →
    V ≤ risk M D η ∧
    (risk M D η = V ↔ adjacent M D η u) ∧
    (risk M D η = V →
      (∃ T, upper M D η T V) ∧ Mutual M (stopped D η) (stopped D₀ ν)) ∧
    ∀ ε, risk M D η ≤ V + ε → Records D η M u (8*K*ε)

theorem complete (hc : Saturated M) : Conclusion M η u := by
  obtain ⟨hv,hw,K,hk,hd⟩ := record_main η M u hc
  refine ⟨hv,hw,K,hk,?_⟩
  intro D H
  obtain ⟨hl,ha,ht,hr⟩ := hd D H
  exact ⟨hl,ha,fun e => ⟨ht e,exact_recovery M D η u hc H e⟩,hr⟩

theorem all_checked {A : Set E} (ha : MeasurableSet A)
    {x y : E} (hx : x ∉ A) (hy : y ∈ A) :
    Conclusion (allModel ha hx hy) η u :=
  complete _ η u (all_saturated ha hx hy)

theorem dominated_checked {A : Set E} (ha : MeasurableSet A)
    (μ : Measure E) [IsProbabilityMeasure μ] (h0 : μ Aᶜ ≠ 0) (h1 : μ A ≠ 0) :
    Conclusion (dominated ha μ h0 h1) η u :=
  complete _ η u (dominated_saturated ha μ h0 h1)

end
end Bridge

end
