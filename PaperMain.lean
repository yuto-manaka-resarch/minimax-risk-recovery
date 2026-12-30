module

public import RiskModel
public import NikGap
public import BridgeMain
public import PostBound

@[expose] public section

/-! ## NikRecords -/
section

/-! Risk to recovery with the polynomial coefficient of the paper.
    The parameter of the bound is fixed before the model and seed law. -/
open MeasureTheory LineMix LineExperiment LineModel Benchmark RecordRisk UniformGap
noncomputable section
namespace NikGap

universe u v
variable {E : Type u} {U : Type v} [MeasurableSpace E] [MeasurableSpace U]
variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]
variable {c ε V : ℝ} {b : Budget}

theorem line_counts (hc : calibrated b c V) (hf : Within M D η b.B)
    (hr : risk M D η ≤ V+ε) (S : Measure E) (hs : S ∈ M.laws) :
    short b.r b.B (mass D η S) ≤ H b.r c*ε ∧
      |mass D η S b.r - ((b.r:ℝ)+1-b.B)| ≤ 2*(H b.r c*ε) ∧
      |mass D η S (b.r+1) - (b.B-b.r)| ≤ 2*(H b.r c*ε) := by
  haveI := M.prob S hs
  obtain ⟨P,Q,hP,hQ,h₀,h₁,ha,he⟩ := M.cover S hs
  have F : Feasible (FullRisk.red (seeds η P Q) (binary D)) b.B :=
    TreePlan.feasible (Seeded.within_agg (restrict_budget M D η P Q hf ha))
  have H' := counts F hc ((LineModel.compare M D η P Q hf h₀ h₁ ha).trans hr) (parameter M S)
  have eq : (FullRisk.red (seeds η P Q) (binary D)).count (S.real M.A) = mass D η S :=
    funext fun n => (count_eq D η P Q (parameter M S) n).trans (by rw [← he])
  rwa [eq] at H'

theorem line_records (hc : calibrated b c V) (hf : Within M D η b.B)
    (hr : risk M D η ≤ V+ε) (hs : Bridge.Saturated M) :
    Bridge.Records D η M b (2*(H b.r c*ε)) := by
  have hh := line_counts M D η hc hf hr
  apply Bridge.split_records
  apply Bridge.of_mass M D η b hs hf
  · obtain ⟨P,hP⟩ := M.populated
    exact le_trans (abs_nonneg _) (hh P hP).2.1
  · exact fun P hp => (hh P hp).2

/-- A single calibration depending only on the budget, uniform in all
    observation spaces, line models, seeds, and feasible designs. -/
theorem universal (b : Budget) :
    let V := Ordinary.minimaxRisk (Ordinary.canon b)
    ∃ c : ℝ, calibrated b c V ∧ 0 < H b.r c ∧
    ∀ {E : Type u} [MeasurableSpace E] (M : Model E),
      risk M (LineBenchmark.design b) (LineBenchmark.coin b) = V ∧
      ∀ {U : Type v} [MeasurableSpace U] (η : Measure U) [IsProbabilityMeasure η],
      ∀ D : Design U E, Within M D η b.B →
      ∀ ε : ℝ, risk M D η ≤ V+ε →
        (∀ S ∈ M.laws, short b.r b.B (mass D η S) ≤ H b.r c*ε ∧
          |mass D η S b.r - ((b.r:ℝ)+1-b.B)| ≤ 2*(H b.r c*ε) ∧
          |mass D η S (b.r+1) - (b.B-b.r)| ≤ 2*(H b.r c*ε)) ∧
        (Bridge.Saturated M → Bridge.Records D η M b (2*(H b.r c*ε))) := by
  obtain ⟨V,K,hv,_,_,_,eq,_⟩ := Ordinary.main b
  obtain ⟨c,hc⟩ := calibrate hv
  dsimp only
  rw [eq]
  refine ⟨c,hc,H_pos hc,?_⟩
  intro E inst M
  refine ⟨(LineBenchmark.optimal b M).trans eq,?_⟩
  intro U instU η prob D hf ε hr
  exact ⟨line_counts M D η hc hf hr,line_records M D η hc hf hr⟩

end NikGap
end

end

/-! ## OneSample -/
section
/-! One-sided control avoids the artificial 1/(1-B) loss for B ≤ 1. -/
open MeasureTheory LineExperiment LineModel Benchmark Bridge UniformGap
open scoped ENNReal
noncomputable section
namespace OneSample
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {M : Model E} {η : Measure U} [IsProbabilityMeasure η] {D : Design U E}
variable {b : Budget} {ε c V : ℝ}

theorem zero_control (a : b.r = 0) (hf : Within M D η b.B)
    (hc : NikGap.calibrated b c V) (hr : risk M D η ≤ V+ε)
    (P : Measure E) (hp : P ∈ M.laws) :
    |mass D η P 0 - (1-b.B+NikGap.H 0 c*ε/2)| ≤ NikGap.H 0 c*ε/2 := by
  have hh := (NikGap.line_counts M D η hc hf hr P hp).1
  rw [a] at hh
  haveI := M.prob P hp
  obtain ⟨hs,L,hL,hm⟩ := terminates M D η hf hp
  have hk := (MassControl.transfer_mass (r:=0) (fun n => show 0 ≤ mass D η P n from
    measureReal_nonneg) hs hm hL (le_refl _)).1
  have hn := (abs_nonneg _).trans hk
  simp only [short,early,Finset.range_one,Finset.sum_singleton,le_refl,↓reduceIte,
    Nat.cast_zero,sub_self,mul_zero,zero_add,mul_one] at hh hn
  rw [abs_le]
  constructor <;> linarith

theorem A_one : Polarized.A 1 = 1 := by
  norm_num [Polarized.A,Finset.sum_range_succ]

theorem reversible_bound (a : b.r = 0) (hf : Within M D η b.B)
    (hc : NikGap.calibrated b c V) (hr : risk M D η ≤ V+ε) (hm : Saturated M) :
    ENNReal.ofReal (1-2*(NikGap.H 0 c*ε)/b.B) ≤ Reversible.reversible M D η b := by
  have hb : 0 < b.B := by simpa [a] using b.low
  have hl := b.high
  simp [a] at hl
  have hd := weight_meas D (Classical.choice (model_inhabit M))
  obtain ⟨Q,hQ⟩ := M.populated
  have he := (abs_nonneg _).trans (zero_control a hf hc hr Q hQ)
  have hn : 0 ≤ 2*(NikGap.H 0 c*ε) := by linarith
  unfold Reversible.reversible Shuffle.level
  simp only [le_iInf_iff]
  intro n hn'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hn') (Or.inl (Shuffle.weight_finite (target_one b) n))).mpr
  apply (Shuffle.floor_iff _ _ _ _).mpr
  intro P hP hp
  haveI := hP
  have mem := target_support b n hn'
  simp [support,a] at mem
  rcases mem with rfl|rfl
  · have z := Shuffle.count_ae η P hd (weight_le D) 0 he (by
      intro R HR ac
      haveI := HR
      rw [mass_real]
      exact zero_control a hf hc hr R (hm P hp R HR ac))
    filter_upwards [z] with y hy
    rw [Polarized.A_zero,one_mul,abs_le] at hy
    apply le_trans (mul_le_of_le_one_left' (show ENNReal.ofReal (1-2*(NikGap.H 0 c*ε)/b.B) ≤ 1 by
      rw [ENNReal.ofReal_le_one]
      exact sub_le_self _ (div_nonneg hn hb.le)))
    simp [target,a]
    apply ENNReal.ofReal_le_of_le_toReal
    unfold Shuffle.rowProb at hy
    linarith [hy.1]
  · have z := Shuffle.count_ae η P hd (weight_le D) 1 (a:=b.B) hn (by
      intro R HR ac
      haveI := HR
      rw [mass_real]
      simpa [a] using (NikGap.line_counts M D η hc hf hr R (hm P hp R HR ac)).2.2)
    filter_upwards [z] with y hy
    rw [A_one,one_mul,abs_le] at hy
    simp [target,a]
    rw [← ENNReal.ofReal_mul' hb.le,sub_mul,div_mul_cancel₀ _ hb.ne']
    apply ENNReal.ofReal_le_of_le_toReal
    unfold Shuffle.rowProb at hy
    linarith [hy.1]
end OneSample
end

end

/-! ## PostCarrier -/
section

/-! Packaging the attained reversible level as a witnessed decomposition.
The extra fixed coordinate is solely for universe compatibility. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Benchmark Recovery
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {M : Model E} {D : Design U E} {η : Measure U} [IsProbabilityMeasure η]
variable {u : Budget} {s : ℝ≥0∞}

omit [IsProbabilityMeasure η] in
theorem attain_carrier (w : U) (h : Reversible.attainable M D η u s) :
    1 - s.toReal ∈ decompositions M D η u := by
  obtain ⟨hs,K,J,hk,hj,H⟩ := h
  have sf := ne_top_of_le_ne_top ENNReal.one_ne_top hs
  have sr : s.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hs
  have s₁ : ENNReal.ofReal (1 - (1 - s.toReal)) = s := by
    rw [sub_sub_cancel, ENNReal.ofReal_toReal sf]
  have s₂ : ENNReal.ofReal (1 - s.toReal) = 1 - s := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal sf]
  let Y := Shuffle.Tape E × Bool
  let f := fun y : Y => (w,y)
  let r := Prod.snd (α:=U) (β:=Y)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have hr : Measurable r := measurable_snd
  let c := fun z : U × Y => Shuffle.cost z.2.1
  have hc : Measurable c := Shuffle.cost_meas.comp (measurable_fst.comp measurable_snd)
  have tf := deterministic hf
  have tr := deterministic hr
  have ht : 1-s.toReal ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr sr,sub_le_self _ ENNReal.toReal_nonneg⟩
  refine ⟨U × Y,inferInstance,ht,f ∘ tag true,r,c,_,_,hf.comp (tag_meas _),
    hr,hc,markov_comp hk tf,markov_comp tr hj,rfl,?_⟩
  intro P hp
  haveI := M.prob P hp
  obtain ⟨R,hR,cost,law,back⟩ := H P hp
  have hg := hf.comp (tag_meas (X:=Shuffle.Tape E) false)
  refine ⟨R.map (f ∘ tag false),(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hR,?_,?_,?_,?_⟩
  · rw [Measure.map_apply hg (hr (good_meas _))]
    have e : (f ∘ tag false) ⁻¹' (r ⁻¹' good (Shuffle.Tape E)) = ∅ := by
      ext x
      change (false = true) ↔ x ∈ (∅ : Set (Shuffle.Tape E))
      simp
    rw [e,measure_empty]
  · rw [lintegral_map hc hg]
    exact cost
  · rw [← Measure.bind_bind hk.1.aemeasurable tf.1.aemeasurable,
      Measure.bind_dirac_eq_map _ hf,law,pair,Measure.map_add _ _ hf,
      Measure.map_map hf (tag_meas true),Measure.map_map hf (tag_meas false),
      Measure.map_smul (1-s) hg.aemeasurable,s₁,s₂,reference,benchmark_law]
  · rw [← Measure.bind_bind hk.1.aemeasurable tf.1.aemeasurable,
      Measure.bind_dirac_eq_map _ hf, ← Measure.bind_bind tr.1.aemeasurable hj.1.aemeasurable,
      Measure.bind_dirac_eq_map _ hr,Measure.map_map hr hf]
    change (((stopped D η P).bind K).map id).bind J = _
    rw [Measure.map_id,law,back]

theorem branch_achieved (H : Within M D η u.B) :
    1 - (Reversible.reversible M D η u).toReal ∈ decompositions M D η u :=
  attain_carrier (Classical.choice (inhabit η)) (Reversible.achieved M D η u H)

end
end Postprocess

end

/-! ## PostMaximum -/
section

/-! The least failure fraction is achieved. Its lower bound applies even
when the residual output space is enlarged. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Benchmark Recovery
open scoped ENNReal
noncomputable section
variable {E U Z : Type*} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace Z]
variable {M : Model E} {D : Design U E} {η : Measure U} [IsProbabilityMeasure η]
variable {u : Budget} {t : ℝ}

theorem decompositions_nonempty (H : Within M D η u.B) :
    (decompositions M D η u).Nonempty := ⟨_,branch_achieved H⟩

theorem ordered (H : Within M D η u.B) :
    tExt M D η u ≤ tDec M D η u := tExt_le_tDec (decompositions_nonempty H)

theorem dec_range (H : Within M D η u.B) : tDec M D η u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨tExt_range.1.trans (ordered H),
    (tDec_le (branch_achieved H)).trans (sub_le_self _ ENNReal.toReal_nonneg)⟩

theorem least_decomposition (hc : Saturated M) (H : Within M D η u.B) :
    IsLeast (decompositions M D η u) (1 - (Reversible.reversible M D η u).toReal) := by
  refine ⟨branch_achieved H,?_⟩
  rintro t ⟨Z,ms,h⟩
  exact branch_min hc H h

theorem tDec_formula (hc : Saturated M) (H : Within M D η u.B) :
    tDec M D η u = 1 - (Reversible.reversible M D η u).toReal := by
  apply le_antisymm (tDec_le (branch_achieved H))
  exact le_csInf (decompositions_nonempty H) (least_decomposition hc H).2

theorem tDec_achieved (hc : Saturated M) (H : Within M D η u.B) :
    tDec M D η u ∈ decompositions M D η u := by
  rw [tDec_formula hc H]
  exact branch_achieved H

/-- The lower bound also holds for a residual carrier in any universe. -/
theorem tDec_le_any (hc : Saturated M) (H : Within M D η u.B)
    (h : DecomposeOn M D η u t Z) : tDec M D η u ≤ t := by
  rw [tDec_formula hc H]
  exact branch_min hc H h

/-- The formula stated directly as the common fraction bounded by all
row-wise essential infima. -/
theorem maximum_success (hc : Saturated M) (H : Within M D η u.B) :
    1 - tDec M D η u =
      (Shuffle.level (fun P => P ∈ M.laws)
        (Shuffle.sym (density η (weight D))) (target u)).toReal := by
  rw [tDec_formula hc H,sub_sub_cancel]
  rfl

end
end Postprocess

end

/-! ## PostRate -/
section

/-! From the kernel witnesses of Bridge.Records to an attained linear
upper bound on the failure probability, and the two infimum-based
versions of the zero-excess criterion. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Benchmark Recovery
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {M : Model E} {D : Design U E} {η : Measure U} [IsProbabilityMeasure η]
variable {u : Budget} {e : ℝ}

theorem amp_nonneg (u : Budget) : 0 ≤ amplification u :=
  Shuffle.ratio_nonneg (target u) (support u) (support_nonempty u)

theorem records_attain (he : 0 ≤ e) (h : Records D η M u e) :
    Reversible.attainable M D η u (Polarized.guarantee e (amplification u)) := by
  obtain ⟨_,hk,hj,run⟩ := h
  refine ⟨Polarized.guarantee_le (amp_nonneg u) he,_,_,hk,hj,?_⟩
  intro P hp
  haveI := M.prob P hp
  obtain ⟨R,hR,cost,law,back⟩ := run _ hp
  rw [benchmark_law] at law back
  exact ⟨R,hR,cost,law,back⟩

theorem records_decompose (he : 0 ≤ e) (h : Records D η M u e) :
    min 1 (e * amplification u) ∈ decompositions M D η u := by
  have a := attain_carrier (Classical.choice (inhabit η)) (records_attain he h)
  have hs := Polarized.guarantee_le (amp_nonneg u) he
  have hz := mul_nonneg he (amp_nonneg u)
  have eq := congrArg ENNReal.toReal h.1
  rw [ENNReal.toReal_sub_of_le hs ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (le_min zero_le_one hz)] at eq
  rw [← eq]
  exact a

theorem uniform_rate (M : Model E) (η : Measure U) [IsProbabilityMeasure η]
    (u : Budget) (hc : Saturated M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Design U E, Within M D η u.B →
      min 1 (K * (risk M D η - value M u)) ∈ decompositions M D η u := by
  obtain ⟨_,_,k,hk,H⟩ := record_main η M u hc
  refine ⟨8*k*amplification u,mul_nonneg (by positivity) (amp_nonneg u),?_⟩
  intro F hF
  let g := risk M F η - value M u
  have hg : 0 ≤ g := sub_nonneg.mpr (H F hF).1
  have hr := (H F hF).2.2.2 g (by unfold g value; linarith)
  rw [show 8*k*amplification u*(risk M F η - value M u) = 8*k*g*amplification u from
    by unfold g; ring]
  exact records_decompose (by positivity) hr

theorem dec_zero_iff (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔ tDec M D η u = 0 := by
  constructor
  · intro eq
    obtain ⟨K,_,hK⟩ := uniform_rate M η u hc
    have h := tDec_le (hK D H)
    rw [eq,sub_self,mul_zero,min_eq_right zero_le_one] at h
    exact le_antisymm h (dec_range H).1
  · intro eq
    exact (infimum_zero_iff hc H).mpr
      (le_antisymm ((ordered H).trans_eq eq) tExt_range.1)

theorem dec_zero_attained (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔ 0 ∈ decompositions M D η u := by
  constructor
  · intro eq
    have h := tDec_achieved hc H
    rw [(dec_zero_iff hc H).mp eq] at h
    exact h
  · exact fun h => (extract_zero_iff hc H).mpr (dec_extract h)

end
end Postprocess

end

/-! ## PaperMain -/
section

/-! Direct formulation in terms of infimal failure probabilities over
all common kernels and mean-bounded designs. -/
open MeasureTheory LineExperiment LineModel Benchmark Bridge Postprocess
open scoped ENNReal
noncomputable section
namespace PaperMain
universe e v
variable {E : Type e} {U : Type v} [MeasurableSpace E] [MeasurableSpace U]
variable {M : Model E} {η : Measure U} [IsProbabilityMeasure η] {D : Design U E}
variable {b : Budget} {c : ℝ}


theorem explicit (hf : Within M D η b.B) (hm : Saturated M)
    (hc : NikGap.calibrated b c (value M b)) :
    min 1 (K b c*(risk M D η - value M b)) ∈ decompositions M D η b := by
  let ε := risk M D η - value M b
  have he : 0 ≤ ε := sub_nonneg.mpr (((LineBenchmark.theorem_one b M η).2.2 D hf).1)
  have hr : risk M D η ≤ value M b + ε := by unfold ε; linarith
  have hp := NikGap.H_pos hc
  have hg := records_decompose (by positivity) (NikGap.line_records M D η hc hf hr hm)
  convert hg using 2
  unfold K ε
  ring

/-- Theorem 2.4, upper bound for the decomposition column up to budget one. -/
theorem dec_up_to_one (h : b.B ≤ 1) (hf : Within M D η b.B) (hm : Saturated M)
    (hc : NikGap.calibrated b c (value M b)) :
    tDec M D η b ≤ min 1 (2*NikGap.H 0 c/b.B*(risk M D η - value M b)) := by
  have a : b.r = 0 := by
    have h₀ : (b.r:ℝ) < 1 := b.low.trans_le h
    have h₁ : b.r < 1 := by exact_mod_cast h₀
    omega
  have hr : risk M D η ≤ value M b + (risk M D η - value M b) := by linarith
  have hg := OneSample.reversible_bound a hf hc hr hm
  have f := ne_top_of_le_ne_top ENNReal.one_ne_top (Reversible.achieved M D η b hf).1
  have he := ENNReal.toReal_mono f hg
  apply le_min (dec_range hf).2
  rw [tDec_formula hm hf]
  rw [ENNReal.toReal_ofReal'] at he
  have hl := (le_max_left _ _).trans he
  rw [div_mul_eq_mul_div,mul_assoc]
  linarith only [hl]

end PaperMain
end

end
