module

public import Recovery
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import CountsTheorem
public import Mathlib.MeasureTheory.Integral.Pi
public import BridgeMain

@[expose] public section

/-! ## LatticeBind -/
section
open MeasureTheory Recovery Set
open scoped ENNReal
namespace Reversible
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {K : X → Measure Y} {J : Y → Measure X}

theorem total (k : Markov K) (P : Measure X) :
    (P.bind K) univ = P univ := by
  haveI := k.2
  rw [Measure.bind_apply MeasurableSet.univ k.1.aemeasurable];simp

theorem mono (k : Markov K) {P Q : Measure X} (h : P ≤ Q) :
    P.bind K ≤ Q.bind K := by
  apply Measure.le_iff.mpr
  intro T hT
  rw [Measure.bind_apply hT k.1.aemeasurable,Measure.bind_apply hT k.1.aemeasurable]
  exact lintegral_mono' h le_rfl

theorem scale (k : Markov K) (P : Measure X) (c : ℝ≥0∞) :
    (c • P).bind K = c • P.bind K := by
  ext T hT
  rw [Measure.bind_apply hT k.1.aemeasurable, Measure.smul_apply,
      Measure.bind_apply hT k.1.aemeasurable,lintegral_smul_measure]

theorem finite_eq {P Q : Measure X} (h : P ≤ Q)
    (fin : P univ ≠ ∞) (eq : Q univ ≤ P univ) : P = Q := by
  apply le_antisymm h
  apply Measure.le_iff.mpr
  intro S hs
  apply ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin
    (measure_mono (subset_univ Sᶜ) : P Sᶜ ≤ P univ))
  exact (add_le_add le_rfl (h Sᶜ)).trans (by
    rw [measure_add_measure_compl hs,measure_add_measure_compl hs]; exact eq)

/-- A recovered pair has no contraction of its lattice overlap. -/
theorem meet (k : Markov K) (j : Markov J) {P Q : Measure X} [IsFiniteMeasure P]
    (p : (P.bind K).bind J = P) (q : (Q.bind K).bind J = Q) :
    (P ⊓ Q).bind K = P.bind K ⊓ Q.bind K := by
  have l : (P ⊓ Q).bind K ≤ P.bind K := mono k inf_le_left
  have a : (P.bind K ⊓ Q.bind K).bind J ≤ P ⊓ Q := by
    exact le_inf ((mono j inf_le_left).trans_eq p) ((mono j inf_le_right).trans_eq q)
  refine finite_eq (le_inf l (mono k inf_le_right)) ?_ ?_
  · rw [total k]
    exact ne_top_of_le_ne_top (measure_ne_top P _) ((inf_le_left : P ⊓ Q ≤ P) univ)
  · rw [← total j, total k]
    exact a univ

theorem overlap (P : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    P.withDensity f ⊓ P.withDensity g = P.withDensity (fun x => min (f x) (g x)) := by
  refine le_antisymm ?_ (le_inf (withDensity_mono (Filter.Eventually.of_forall
    fun _ => min_le_left _ _)) (withDensity_mono (Filter.Eventually.of_forall
    fun _ => min_le_right _ _)))
  apply Measure.le_iff.mpr
  intro T hT
  let A := {x | f x ≤ g x}
  have ha : MeasurableSet A := measurableSet_le hf hg
  rw [Measure.inf_apply hT]
  refine le_trans (sInf_le (show P.withDensity f (A ∩ T) + P.withDensity g (Aᶜ ∩ T) ∈
    {m | ∃ t, m = P.withDensity f (t ∩ T) + P.withDensity g (tᶜ ∩ T)} from ⟨A,rfl⟩)) ?_
  rw [← measure_inter_add_diff T ha, inter_comm A, inter_comm Aᶜ, Set.diff_eq]
  rw [withDensity_apply _ (hT.inter ha),withDensity_apply _ (hT.inter ha.compl),
      withDensity_apply _ (hT.inter ha),withDensity_apply _ (hT.inter ha.compl)]
  apply add_le_add
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hT.inter ha)] with x hx
    exact le_min le_rfl hx.2
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hT.inter ha.compl)] with x hx
    exact le_min (le_of_not_ge hx.2) le_rfl

end
end Reversible

end

/-! ## NoCross -/
section
/-! Reversibility prevents crossings of a likelihood threshold, on arbitrary spaces. -/
open MeasureTheory Recovery Filter Set
open scoped ENNReal
namespace Reversible
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {K : X → Measure Y} {J : Y → Measure X}
variable {P : Measure X} {f g : X → ℝ≥0∞}

theorem blocked (k : Markov K) (j : Markov J) (hf : Measurable f)
    (hg : Measurable g) [IsFiniteMeasure (P.withDensity f)]
    (p : ((P.withDensity f).bind K).bind J = P.withDensity f)
    (q : ((P.withDensity g).bind K).bind J = P.withDensity g)
    {T : Set Y} (hT : MeasurableSet T)
    (le : ((P.withDensity f).bind K).restrict T ≤ (P.withDensity g).bind K) :
    ∀ᵐ x ∂P, ∀ᵐ y ∂K x, y ∈ T → f x ≤ g x := by
  let h := fun x => min (f x) (g x)
  have hm : Measurable h := hf.min hg
  let w := fun x => K x T
  have wm : Measurable w := Measure.measurable_measure.mp k.1 T hT
  have hi : h * w ≤ᵐ[P] f * w :=
    Eventually.of_forall fun _ => mul_le_mul' (min_le_left _ _) le_rfl
  have ht : ∫⁻ x, (f*w) x ∂P = ((P.withDensity f).bind K) T := by
    rw [Measure.bind_apply hT k.1.aemeasurable]
    exact (lintegral_withDensity_eq_lintegral_mul P hf wm).symm
  have fin : ∫⁻ x, (f*w) x ∂P ≠ ∞ := by
    rw [ht]
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ T))
    rw [total k];exact measure_ne_top _ _
  have rev : (∫⁻ x, (f*w) x ∂P) ≤ ∫⁻ x, (h*w) x ∂P := by
    rw [ht, ← lintegral_withDensity_eq_lintegral_mul P hm wm]
    change _ ≤ ∫⁻ x, K x T ∂P.withDensity h
    rw [← Measure.bind_apply hT k.1.aemeasurable]
    unfold h
    rw [← overlap P hf hg,meet k j p q]
    have a := (le_inf Measure.restrict_le_self le) T
    rwa [Measure.restrict_apply hT,inter_self] at a
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hi
    (ne_top_of_le_ne_top fin (lintegral_mono_ae hi)) (hf.mul wm).aemeasurable rev] with x hx
  by_cases a : f x ≤ g x
  · exact Eventually.of_forall fun _ _ => a
  haveI := k.2 x
  have z : w x = 0 := by
    by_contra nw
    exact (ne_of_lt ((ENNReal.mul_lt_mul_iff_left nw (measure_ne_top (K x) T)).mpr
      (lt_of_le_of_lt (min_le_right (f x) (g x)) (lt_of_not_ge a)))) hx
  rw [ae_iff]
  exact measure_mono_null (fun y b => by by_contra u;exact b (fun v => (u v).elim)) z

theorem matching (k : Markov K) (j : Markov J) [IsFiniteMeasure P]
    (hf : Measurable f) [IsFiniteMeasure (P.withDensity f)]
    (p : (P.bind K).bind J = P) (q : ((P.withDensity f).bind K).bind J = P.withDensity f)
    {S : Set Y} (hS : MeasurableSet S) {u : Y → ℝ≥0∞} (hu : Measurable u)
    (onS : ∀ T : Set Y, MeasurableSet T → T ⊆ S →
      ((P.withDensity f).bind K) T = ∫⁻ y in T, u y ∂P.bind K) :
    ∀ᵐ x ∂P, ∀ᵐ y ∂K x, y ∈ S → f x = u y := by
  have cuts (c : ℝ≥0∞) (hc : c ≠ ∞) :
      ∀ᵐ x ∂P, ∀ᵐ y ∂K x, y ∈ S → (u y ≤ c → f x ≤ c) ∧ (c ≤ u y → c ≤ f x) := by
    haveI : IsFiniteMeasure (P.withDensity fun _ => c) := by
      rw [withDensity_const]
      exact ⟨by rw [Measure.smul_apply,smul_eq_mul]
                exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top P _)⟩
    have e : ((P.withDensity fun _ => c).bind K).bind J = P.withDensity fun _ => c := by
      rw [withDensity_const, scale k, scale j,p]
    have l := hS.inter (measurableSet_le hu (measurable_const (a:=c)))
    have r := hS.inter (measurableSet_le (measurable_const (a:=c)) hu)
    have a := blocked k j hf measurable_const q e l (by
      apply Measure.le_iff.mpr
      intro V hV
      rw [Measure.restrict_apply hV,onS _ (hV.inter l) (inter_subset_right.trans inter_subset_left),
          withDensity_const,scale k, ← withDensity_const,withDensity_apply _ hV]
      refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono
        (show V ∩ (S ∩ {x | u x ≤ c}) ⊆ V from inter_subset_left) le_rfl) le_rfl)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hV.inter l)] with y hy using hy.2.2)
    have b := blocked k j measurable_const hf e q r (by
      apply Measure.le_iff.mpr
      intro V hV
      rw [Measure.restrict_apply hV,withDensity_const,scale k,← withDensity_const,
        withDensity_apply _ (hV.inter r)]
      refine le_trans ?_ (measure_mono (show V ∩ (S ∩ {x | c ≤ u x}) ⊆ V from inter_subset_left))
      rw [onS _ (hV.inter r) (inter_subset_right.trans inter_subset_left)]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hV.inter r)] with y hy using hy.2.2)
    filter_upwards [a,b] with x ax bx
    filter_upwards [ax,bx] with y ay by'
    exact fun ys => ⟨fun h => ay ⟨ys,h⟩,fun h => by' ⟨ys,h⟩⟩
  filter_upwards [ae_all_iff.mpr (fun r : ℚ => cuts (Real.toNNReal r) ENNReal.coe_ne_top)] with x hx
  filter_upwards [ae_all_iff.mpr hx] with y hy
  intro sy
  rcases lt_trichotomy (f x) (u y) with a|a|a
  · obtain ⟨r,_,h,l⟩ := ENNReal.lt_iff_exists_rat_btwn.mp a
    exact (not_le_of_gt h ((hy r sy).2 l.le)).elim
  · exact a
  · obtain ⟨r,_,h,l⟩ := ENNReal.lt_iff_exists_rat_btwn.mp a
    exact (not_le_of_gt l ((hy r sy).1 h.le)).elim
end
end Reversible

end

/-! ## Level -/
section

/-! Fixed design. The best common lower density bound and its attainment.
    Necessity for arbitrary reversible kernels is a separate assertion. -/
open MeasureTheory Recovery
open scoped ENNReal
noncomputable section
namespace Shuffle
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

def floorAt (model : Measure X → Prop) (b : Tape X → ℝ≥0∞) (n : ℕ) :=
  ⨅ P : Measure X, ⨅ _ : IsProbabilityMeasure P, ⨅ _ : model P,
    essInf (fun y : Row X n => b (tagRow n y)) (Measure.pi fun _ : Fin n => P)

def level (model : Measure X → Prop) (b : Tape X → ℝ≥0∞) (ω : ℕ → ℝ≥0∞) :=
  ⨅ n, ⨅ _ : ω n ≠ 0, floorAt model b n / ω n

theorem floor_iff (model : Measure X → Prop) (b : Tape X → ℝ≥0∞) (n : ℕ) (v : ℝ≥0∞) :
    v ≤ floorAt model b n ↔
    ∀ P : Measure X, IsProbabilityMeasure P → model P →
      ∀ᵐ y ∂Measure.pi (fun _ : Fin n => P), v ≤ b (tagRow n y) := by
  unfold floorAt
  simp only [le_iInf_iff]
  constructor
  · intro h P hP hmodel
    refine Filter.Eventually.mono (ae_essInf_le (f:=fun y => b (tagRow n y))) ?_
    intro y hy
    exact (h P hP hmodel).trans hy
  · intro h P hP hmodel
    exact le_essInf_of_ae_le _ (h P hP hmodel)

theorem level_iff (model : Measure X → Prop) {b : Tape X → ℝ≥0∞} (hb : Measurable b)
    {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1) (s : ℝ≥0∞) :
    s ≤ level model b ω ↔
    ∀ P : Measure X, IsProbabilityMeasure P → model P →
      ∀ᵐ z ∂base P, s * profile ω z ≤ b z := by
  unfold level
  simp only [le_iInf_iff]
  have hm : MeasurableSet {z : Tape X | s * profile ω z ≤ b z} := measurableSet_le (measurable_const (a:=s) |>.mul (prof_meas (X:=X) ω)) hb
  constructor
  · intro h P hP hmodel
    apply Measure.ae_sum_iff.mpr
    intro n
    rw [ae_map_iff (mk_meas n).aemeasurable hm]
    by_cases hn : ω n = 0
    · exact Filter.Eventually.of_forall fun y => by simp [profile,tagRow,hn]
    have hh := (ENNReal.le_div_iff_mul_le (Or.inl hn)
      (Or.inl (weight_finite hω n))).mp (h n hn)
    exact (floor_iff model b n _).mp hh P hP hmodel
  · intro h n hn
    apply (ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl (weight_finite hω n))).mpr
    apply (floor_iff model b n _).mpr
    intro P hP hmodel
    have h' := Measure.ae_sum_iff.mp (h P hP hmodel) n
    exact (ae_map_iff (mk_meas n).aemeasurable hm).mp h'

theorem level_le_one (η : Measure W) [IsProbabilityMeasure η] (model : Measure X → Prop)
    {d : W × Tape X → ℝ≥0∞} (hd : Measurable d) (hu : ∀ p, d p ≤ 1)
    (p₀ : W × Tape X) {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1)
    (P : Measure X) [IsProbabilityMeasure P] (hP : model P)
    (hr : IsProbabilityMeasure (raw η d P)) :
    level model (sym (density η d)) ω ≤ 1 := by
  let s := level model (sym (density η d)) ω
  have dom := (level_iff model (sym_meas (density_meas η hd)) hω s).mp le_rfl P
    inferInstance hP
  obtain ⟨mk,_,forward,_,_⟩ := shuffle_all η P hd hu p₀
  have hr' := bind_probability mk hr
  unfold raw at hr'
  rw [forward] at hr'
  have ht := target_prob P hω
  have h : s • (base P).withDensity (profile ω) ≤
      (base P).withDensity (sym (density η d)) := by
    rw [← withDensity_smul s (prof_meas ω)]
    exact withDensity_mono dom
  have h' := h Set.univ
  simpa [Measure.smul_apply] using h'

theorem attain_level (η : Measure W) [IsProbabilityMeasure η]
    (model : Measure X → Prop) {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (hu : ∀ p, d p ≤ 1) (p₀ : W × Tape X)
    {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (mean : ∑' n, ω n * n = B)
    (P : Measure X) [IsProbabilityMeasure P] (hP : model P)
    (hr : IsProbabilityMeasure (raw η d P)) (hc : (∫⁻ p, cost p.2 ∂raw η d P) ≤ B) :
    Result η P d p₀ (profile ω) (level model (sym (density η d)) ω) B :=
  decompose_all η P hd hu p₀ (prof_meas ω) (level_le_one η model hd hu p₀ hω P hP hr) hB
    ((level_iff model (sym_meas (density_meas η hd)) hω _).mp le_rfl P inferInstance hP)
    hr (target_prob P hω) hc ((target_mean P ω).trans mean)

end Shuffle
end


end

/-! ## TapeLaw -/
section
open MeasureTheory Recovery Filter Set Shuffle
open scoped ENNReal
namespace Reversible
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {P : Measure X} {f : X → ℝ} {n : ℕ}

theorem pi_int (P : Measure X) [IsProbabilityMeasure P]
    (F : Fin n → X → ℝ) (hi : ∀ i, Integrable (F i) P) (hp : ∀ i x, 0 ≤ F i x) :
    (∫⁻ y : Fin n → X, ENNReal.ofReal (∏ i, F i (y i)) ∂Measure.pi fun _ => P) =
      ∏ i, ∫⁻ x, ENNReal.ofReal (F i x) ∂P := by
  letI ms : MeasureSpace X := {volume := P}
  haveI : IsProbabilityMeasure (volume : Measure X) := ‹IsProbabilityMeasure P›
  have hI : Integrable (fun y : Fin n → X => ∏ i, F i (y i)) (Measure.pi fun _ => P) :=
    Integrable.fin_nat_prod (E:=fun _ => X) (f:=F) hi
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun y => Finset.prod_nonneg fun i _ => hp i (y i))]
  have e : (∫ y : Fin n → X, ∏ i, F i (y i) ∂Measure.pi fun _ => P) =
      ∏ i, ∫ x, F i x ∂P := integral_fintype_prod_eq_prod (E:=fun _ => X) F
  rw [e, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (hp i))]
  apply Finset.prod_congr rfl
  exact fun i _ => ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))

def like (f : X → ℝ) (t : Tape X) : ℝ := ∏ i, f (t.2 i)
def lr (f : X → ℝ) (t : Tape X) := ENNReal.ofReal (like f t)
def tilt (P : Measure X) (f : X → ℝ) := P.withDensity (fun x => ENNReal.ofReal (f x))

theorem lr_m (hm : Measurable f) : Measurable (lr f) := by
  apply tape_meas
  intro n
  exact (Finset.measurable_prod Finset.univ
    (f:=fun i (y : Fin n → X) => f (y i)) fun i _ =>
      hm.comp (measurable_pi_apply i)).ennreal_ofReal

theorem tilt_prob (hi : Integrable f P) (hp : ∀ x, 0 ≤ f x)
    (he : ∫ x, f x ∂P = 1) : IsProbabilityMeasure (tilt P f) := by
  constructor
  rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),he,ENNReal.ofReal_one]

theorem pi_law [IsProbabilityMeasure P] (hi : Integrable f P)
    (hp : ∀ x, 0 ≤ f x) [IsProbabilityMeasure (tilt P f)] (n : ℕ) :
    Measure.pi (fun _ : Fin n => tilt P f) =
    (Measure.pi fun _ : Fin n => P).withDensity (lr f ∘ tagRow n) := by
  apply Measure.pi_eq
  intro s hs
  let F := fun i => (s i).indicator f
  have hn : ∀ i x, 0 ≤ F i x := fun i x => by by_cases h : x ∈ s i <;> simp [F,h,hp x]
  have eq : (univ.pi s).indicator (lr f ∘ tagRow n) =
      fun x => ENNReal.ofReal (∏ i, F i (x i)) := by
    ext1 x
    by_cases h : x ∈ univ.pi s
    · rw [indicator_of_mem h]
      exact congrArg ENNReal.ofReal (Finset.prod_congr rfl
        fun i _ => (indicator_of_mem (mem_univ_pi.mp h i) f).symm)
    · rw [indicator_of_notMem h]
      rw [mem_univ_pi,not_forall] at h
      obtain ⟨i,h⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (show F i (x i) = 0 from indicator_of_notMem h f),ENNReal.ofReal_zero]
  have h := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ h,← lintegral_indicator h,eq,
    pi_int P F (fun i => hi.indicator (hs i)) hn]
  apply Finset.prod_congr rfl
  intro i _
  rw [tilt,withDensity_apply _ (hs i),← lintegral_indicator (hs i)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s i <;> simp [F,hx]

theorem map_weight (P : Measure X) {F : X → Y} (hm : Measurable F)
    {v : Y → ℝ≥0∞} (hv : Measurable v) :
    (P.withDensity (v ∘ F)).map F = (P.map F).withDensity v := by
  ext T hT
  rw [Measure.map_apply hm hT,withDensity_apply _ (hT.preimage hm),withDensity_apply _ hT,
     ← lintegral_indicator hT,lintegral_map (hv.indicator hT) hm,
     ← lintegral_indicator (hT.preimage hm)]
  apply lintegral_congr
  intro x
  by_cases h : F x ∈ T <;> simp [h]

theorem base_law [IsProbabilityMeasure P] (hi : Integrable f P)
    (hp : ∀ x, 0 ≤ f x) (hm : Measurable f) [IsProbabilityMeasure (tilt P f)] :
    base (tilt P f) = (base P).withDensity (lr f) := by
  unfold base
  rw [withDensity_sum]
  congr 1;funext n
  rw [pi_law hi hp,map_weight _ (mk_meas _) (lr_m hm)]

theorem weight_swap (P : Measure X) {v w : X → ℝ≥0∞} (hv : Measurable v)
    (hw : Measurable w) :
    (P.withDensity v).withDensity w = (P.withDensity w).withDensity v := by
  rw [← withDensity_mul P hv hw,← withDensity_mul P hw hv,mul_comm]

end
end Reversible

end

/-! ## ChartSlice -/
section
open MeasureTheory Recovery Filter Set Shuffle
open scoped ENNReal
namespace UniversalBranch
noncomputable section
variable {X : Type*} [MeasurableSpace X]


structure Chart (Y Z : Type*) [MeasurableSpace Y] [MeasurableSpace Z] where
  S : Set Y
  t : Z → Y
  read : Y → Z
  hs : MeasurableSet S
  ht : Measurable t
  hr : Measurable read
  mem : ∀ z, t z ∈ S
  ret : ∀ z, read (t z) = z

variable {Y : Type*} [MeasurableSpace Y] (C : Chart Y X)
theorem win_integral (μ : Measure (Y)) (ν : Measure X)
    (eq : ∀ T, MeasurableSet T → T ⊆ C.S → μ T = ν (C.t ⁻¹' T))
    {f : X → ℝ≥0∞} (hf : Measurable f) {T : Set (Y)} (ht : MeasurableSet T)
    (sub : T ⊆ C.S) :
    ν.withDensity f (C.t ⁻¹' T) = ∫⁻ z in T, f (C.read z) ∂μ := by
  have r : μ.restrict C.S = ν.map (C.t) := by
    ext A ha
    rw [Measure.restrict_apply ha,eq _ (ha.inter C.hs) inter_subset_right,
      Measure.map_apply C.ht ha]
    congr 1;ext z;simp [C.mem]
  have hy : Measurable (fun z : Y => f (C.read z)) := hf.comp C.hr
  rw [withDensity_apply _ (C.ht ht), ←lintegral_indicator (C.ht ht),
    ← Measure.restrict_restrict_of_subset sub,← lintegral_indicator ht,r,
    lintegral_map (hy.indicator ht) C.ht]
  apply lintegral_congr
  intro x
  by_cases a : C.t x ∈ T
  · rw [indicator_of_mem (show x ∈ C.t ⁻¹' T from a), indicator_of_mem a]
    simp only [C.ret]
  · rw [indicator_of_notMem (show x ∉ C.t ⁻¹' T from a),indicator_of_notMem a]

end
end UniversalBranch

end

/-! ## ChartHits -/
section
/-! Observable success components and arbitrary residual families. -/
open Reversible MeasureTheory Recovery Filter Set Shuffle
open scoped ENNReal
namespace UniversalBranch
noncomputable section
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
variable {η : Measure W} {d : W × Tape X → ℝ≥0∞}
variable {Y : Type*} [MeasurableSpace Y] (C : Chart Y (Tape X))
variable {K : W × Tape X → Measure (Y)} {J : Y → Measure (W × Tape X)}
variable {s : ℝ≥0∞} {ω : ℕ → ℝ≥0∞}

/-- A reversible marked split. Only the forward success law and exact return
are required here. No representation hypothesis on either kernel is imposed. -/
def SplitFor (η : Measure W) (d : W × Tape X → ℝ≥0∞)
    (ω : ℕ → ℝ≥0∞) (s : ℝ≥0∞)
    (K : W × Tape X → Measure (Y)) (J : Y → Measure (W × Tape X))
    (P : Measure X) : Prop :=
  IsProbabilityMeasure (raw η d P) ∧
  ((raw η d P).bind K).bind J = raw η d P ∧
  ∀ T, MeasurableSet T → T ⊆ C.S →
    ((raw η d P).bind K) T = (s • (base P).withDensity (profile ω)) (C.t ⁻¹' T)

theorem win_compare (k : Markov K) (j : Markov J)
    {P Q : Measure X} (p : SplitFor C η d ω s K J P) (q : SplitFor C η d ω s K J Q)
    {f : X → ℝ} (hm : Measurable f)
    (eq : raw η d Q = (raw η d P).withDensity (fun z => lr f z.2))
    (eb : base Q = (base P).withDensity (lr f)) :
    ∀ᵐ x ∂raw η d P, ∀ᵐ y ∂K x, y ∈ C.S → lr f x.2 = lr f (C.read y) := by
  haveI := p.1
  haveI := q.1
  haveI : IsProbabilityMeasure ((raw η d P).withDensity (fun z => lr f z.2)) := by rw [← eq]; exact q.1
  have ml := lr_m hm
  have hy : Measurable (fun z : Y => lr f (C.read z)) := ml.comp C.hr
  have mm : Measurable (fun z : W × Tape X => lr f z.2) := ml.comp measurable_snd
  have back : (((raw η d P).withDensity (fun z => lr f z.2)).bind K).bind J =
      (raw η d P).withDensity (fun z => lr f z.2) := by
    rw [←eq];exact q.2.1
  apply matching k j mm p.2.1 back C.hs hy
  intro T ht sub
  rw [←eq,q.2.2 T ht sub, eb, weight_swap _ ml (prof_meas ω), ← withDensity_smul_measure]
  exact win_integral C _ _ p.2.2 ml ht sub
end
end UniversalBranch

end

/-! ## TwoTilts -/
section
/-! Two likelihood ratios suffice to identify the stopped length on a line. -/
open MeasureTheory Filter Set Recovery Shuffle
open scoped ENNReal Classical
namespace Reversible
noncomputable section
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
variable {A : Set X} {p : ℝ}

def pivot (A : Set X) (p : ℝ) (x : X) : ℝ := if x ∈ A then 2*p else 2*(1-p)
theorem pivot_m (ha : MeasurableSet A) (p : ℝ) : Measurable (pivot A p) :=
  Measurable.ite ha measurable_const measurable_const
omit [MeasurableSpace X] in
theorem pivot_nonneg (A : Set X) (hp : p ∈ RecordRisk.unit) (x : X) :
    0 ≤ pivot A p x := by
  unfold pivot
  split
  · linarith [hp.1]
  · linarith [hp.2]
theorem pivot_int (ha : MeasurableSet A) (p : ℝ) (P : Measure X) [IsProbabilityMeasure P] :
    Integrable (pivot A p) P :=
  Integrable.piecewise ha.nullMeasurableSet (f:=fun _ => 2*p) (g:=fun _ => 2*(1-p)) (integrable_const _).integrableOn (integrable_const _).integrableOn

theorem pivot_tilt {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : MeasurableSet A) (hP : P A = 0) (hQ : Q A = 1) (p : ℝ) :
    LineMix.mix P Q p = tilt (LineMix.mix P Q (1/2)) (pivot A p) := by
  have hq : Q Aᶜ = 0 := by rw [measure_compl ha (measure_ne_top Q A),hQ,measure_univ,tsub_self]
  have a : (fun x => ENNReal.ofReal (pivot A p x)) =ᵐ[P] fun _ => ENNReal.ofReal (2*(1-p)) := by
    filter_upwards [show ∀ᵐ x ∂P, x ∉ A from by rw [ae_iff];simpa using hP] with x hx
    simp [pivot,hx]
  have b : (fun x => ENNReal.ofReal (pivot A p x)) =ᵐ[Q] fun _ => ENNReal.ofReal (2*p) := by
    filter_upwards [show ∀ᵐ x ∂Q, x ∈ A from by rw [ae_iff];exact hq] with x hx
    simp [pivot,hx]
  rw [tilt,LineMix.mix,LineMix.mix, withDensity_add_measure,withDensity_smul_measure,
    withDensity_smul_measure,withDensity_congr_ae a, withDensity_congr_ae b,
    withDensity_const,withDensity_const,smul_smul,smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1-1/2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  ring_nf

omit [MeasurableSpace X] in
theorem pair_powers (A : Set X) (x : Tape X) :
    lr (pivot A (1/4)) x * lr (pivot A (3/4)) x = ENNReal.ofReal ((3/4:ℝ)^x.1) := by
  have hp : 0 ≤ like (pivot A (1/4)) x :=
    Finset.prod_nonneg fun i _ => pivot_nonneg A (by constructor <;> norm_num) (x.2 i)
  rw [lr, lr,← ENNReal.ofReal_mul hp]
  apply congrArg ENNReal.ofReal
  unfold like
  rw [← Finset.prod_mul_distrib]
  trans ∏ _ : Fin x.1, (3/4:ℝ)
  · apply Finset.prod_congr rfl
    intro i _
    unfold pivot
    split <;> norm_num
  · simp [div_pow]

omit [MeasurableSpace X] in
theorem same_length {x y : Tape X}
    (a : lr (pivot A (1/4)) x = lr (pivot A (1/4)) y)
    (b : lr (pivot A (3/4)) x = lr (pivot A (3/4)) y) : x.1 = y.1 := by
  have h := pair_powers A x
  rw [a,b,pair_powers] at h
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at e
  exact (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 3/4) (by norm_num)).injective e.symm

theorem raw_change (η : Measure W) [IsProbabilityMeasure η] {d : W × Tape X → ℝ≥0∞}
    (hd : Measurable d) {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : MeasurableSet A) (hP : P A = 0) (hQ : Q A = 1) (hp : p ∈ RecordRisk.unit) :
    raw η d (LineMix.mix P Q p) =
    (raw η d (LineMix.mix P Q (1/2))).withDensity (fun z => lr (pivot A p) z.2) := by
  haveI := LineMix.mix_prob P Q (show (1/2:ℝ) ∈ RecordRisk.unit by constructor <;> norm_num)
  haveI : IsProbabilityMeasure (tilt (LineMix.mix P Q (1/2)) (pivot A p)) := by
    rw [← pivot_tilt ha hP hQ];exact LineMix.mix_prob P Q hp
  have hm := lr_m (pivot_m ha p)
  rw [pivot_tilt ha hP hQ p,raw,raw,
    base_law (pivot_int ha p _) (pivot_nonneg A hp) (pivot_m ha p),
    prod_withDensity_right hm]
  exact weight_swap _ (hm.comp measurable_snd) hd
end
end Reversible

end

/-! ## ChartBranch -/
section
/-! Successful subrecords have the reference length masses, at every law. -/
open Reversible MeasureTheory Filter Set Recovery Shuffle LineModel
open scoped ENNReal
namespace UniversalBranch
noncomputable section
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
variable {η : Measure W} [IsProbabilityMeasure η] {d : W × Tape X → ℝ≥0∞}
variable {Y : Type*} [MeasurableSpace Y] (C : Chart Y (Tape X))
variable {K : W × Tape X → Measure (Y)} {J : Y → Measure (W × Tape X)}
variable {s : ℝ≥0∞} {ω : ℕ → ℝ≥0∞} {M : Model X}

theorem preserve_length (hd : Measurable d) (k : Markov K) (j : Markov J)
    (run : ∀ P ∈ M.laws, SplitFor C η d ω s K J P)
    {R : Measure X} (hR : R ∈ M.laws) :
    ∀ᵐ x ∂raw η d R, ∀ᵐ y ∂K x, y ∈ C.S → x.2.1 = (C.read y).1 := by
  obtain ⟨P,Q,hp,hq,a,b,line,eq⟩ := M.cover R hR
  haveI := M.prob R hR
  let L := LineMix.mix P Q
  have half : (1/2:ℝ) ∈ RecordRisk.unit := by constructor <;> norm_num
  haveI : IsProbabilityMeasure (L (1/2)) := LineMix.mix_prob P Q half
  have aux (p : ℝ) (h : p ∈ RecordRisk.unit) :
      ∀ᵐ x ∂raw η d (L (1/2)), ∀ᵐ y ∂K x, y ∈ C.S →
      lr (pivot M.A p) x.2 = lr (pivot M.A p) (C.read y) := by
    haveI : IsProbabilityMeasure (tilt (L (1/2)) (pivot M.A p)) := by
      unfold L;rw [←pivot_tilt M.measurable a b];exact LineMix.mix_prob P Q h
    apply win_compare C k j (run _ (line _ half)) (run _ (line p h)) (pivot_m M.measurable p)
      (raw_change η hd M.measurable a b h)
    rw [pivot_tilt M.measurable a b p]
    exact base_law (pivot_int M.measurable p _) (pivot_nonneg M.A h) (pivot_m M.measurable p)
  have ac : raw η d R ≪ raw η d (L (1/2)) := by
    calc
      raw η d R = raw η d (L (R.real M.A)) := congrArg (raw η d) eq
      _ = _ := raw_change η hd M.measurable a b (parameter M R)
      _ ≪ _ := withDensity_absolutelyContinuous _ _
  apply ac.ae_le
  filter_upwards [aux (1/4) (by constructor <;> norm_num),
    aux (3/4) (by constructor <;> norm_num)] with x hx hy
  filter_upwards [hx,hy] with y u v using fun t => same_length (u t) (v t)

def selected (d : W × Tape X → ℝ≥0∞)
    (K : W × Tape X → Measure (Y)) (x : W × Tape X) :=
  d x * K x (C.S)

theorem sel_m (hd : Measurable d) (k : Markov K) :
    Measurable (selected C d K) :=
  hd.mul (Measure.measurable_measure.mp k.1 _ C.hs)

theorem sel_le (k : Markov K) (x : W × Tape X) : selected C d K x ≤ d x := by
  haveI := k.2 x
  have h : K x (C.S) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  exact (mul_le_mul' le_rfl h).trans_eq (mul_one _)

theorem branch_count (hd : Measurable d) (k : Markov K) (j : Markov J)
    (run : ∀ P ∈ M.laws, SplitFor C η d ω s K J P) {P : Measure X} (hP : P ∈ M.laws) (n : ℕ) :
    mass η (selected C d K) P n = s * ω n := by
  haveI := M.prob P hP
  let S := C.S
  let T := S ∩ (C.read ⁻¹' event (X:=X) n)
  let V := (Prod.snd : W × Tape X → Tape X) ⁻¹' event n
  have ht : MeasurableSet T := C.hs.inter ((event_meas n).preimage C.hr)
  have hv : MeasurableSet V := (event_meas n).preimage measurable_snd
  have e : C.t ⁻¹' T = event n := by ext x;simp [T,S,C.mem,C.ret]
  have t : ((raw η d P).bind K) T = s * ω n := by
    rw [(run _ hP).2.2 T ht inter_subset_left,e,Measure.smul_apply,smul_eq_mul,
      count_slice P (prof_meas ω)]
    simp [profile,tagRow]
  have hm := Measure.measurable_measure.mp k.1 _ C.hs
  change (η.prod (base P)).withDensity (d * fun x => K x S) V = _
  rw [withDensity_mul _ hd hm]
  change (raw η d P).withDensity _ V = _
  rw [withDensity_apply _ hv,←lintegral_indicator hv,←t,
    Measure.bind_apply ht k.1.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [preserve_length C hd k j run hP] with x hx
  by_cases v : x ∈ V
  · rw [indicator_of_mem v]
    apply measure_congr
    filter_upwards [hx] with y hy
    exact propext ⟨fun a => ⟨a,(hy a).symm.trans v⟩,fun h => h.1⟩
  · rw [indicator_of_notMem v]
    symm
    rw [ae_iff] at hx
    refine measure_mono_null ?_ hx
    intro y a hy
    exact v ((hy a.1).trans a.2)
end
end UniversalBranch

end

/-! ## ChartOptimum -/
section
/-! The maximum common reversible fraction, with no hypothesis on the two kernels. -/
open Reversible MeasureTheory Filter Set Recovery Shuffle LineModel Bridge Benchmark LineExperiment
open scoped ENNReal
namespace UniversalBranch
noncomputable section
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
variable {η : Measure W} [IsProbabilityMeasure η] {d : W × Tape X → ℝ≥0∞}
variable {Y : Type*} [MeasurableSpace Y] (C : Chart Y (Tape X))
variable {K : W × Tape X → Measure (Y)} {J : Y → Measure (W × Tape X)}
variable {s : ℝ≥0∞} {ω : ℕ → ℝ≥0∞} {M : Model X}

theorem cap (hd : Measurable d) (hu : ∀ x, d x ≤ 1) (hm : Saturated M)
    (k : Markov K) (j : Markov J) (hw : ∑' n, ω n = 1) (hs : s ≤ 1)
    (run : ∀ P ∈ M.laws, SplitFor C η d ω s K J P) :
    s ≤ level (fun P => P ∈ M.laws) (sym (density η d)) ω := by
  unfold level
  simp only [le_iInf_iff]
  intro n hn
  apply (ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl (weight_finite hw n))).mpr
  apply (floor_iff _ _ _ _).mpr
  intro P hp hP
  haveI := hp
  have z := count_ae η P (sel_m C hd k)
    (fun x => (sel_le C k x).trans (hu x)) n (a:=(s * ω n).toReal) (le_refl 0)
    (by
      intro R hr ac
      rw [branch_count C hd k j run (hm P hP R hr ac),sub_self,abs_zero])
  filter_upwards [z] with y hy
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero,rowProb] at hy
  have fin : s * ω n ≠ ∞ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
    (weight_finite hw n)
  have he := ne_top_of_le_ne_top ENNReal.one_ne_top (sym_bound
    (dens_bound η (d:=selected C d K) (fun x => (sel_le C k x).trans (hu x))) (tagRow n y))
  have heq := (ENNReal.toReal_eq_toReal_iff' he fin).mp hy
  rw [← heq]
  have lower : ∀ z, density η (selected C d K) z ≤ density η d z :=
    fun z => lintegral_mono fun w => sel_le C k (w,z)
  unfold sym
  gcongr with σ
  exact lower _


def reversible (M : Model X) (D : Design W X) (η : Measure W) (u : Budget) :=
  level (fun P => P ∈ M.laws) (sym (density η (weight D))) (target u)

theorem upper (D : Design W X) (u : Budget) (hm : Saturated M)
    (k : Markov K) (j : Markov J) (hs : s ≤ 1)
    (run : ∀ P ∈ M.laws, SplitFor C η (weight D) (target u) s K J P) :
    s ≤ reversible M D η u :=
  cap C (weight_meas D (Classical.choice (model_inhabit M))) (weight_le D)
    hm k j (target_one u) hs run
end
end UniversalBranch

end
