module

public import PaperMain

public section

open MeasureTheory LineExperiment LineModel Benchmark Bridge Postprocess
open scoped ENNReal
noncomputable section
namespace PaperMain
universe e v
variable {E : Type e} {U : Type v} [MeasurableSpace E] [MeasurableSpace U]

/-- Theorem 2.3, with the attained decomposition and both directions
of the comparison for the two infimal failure probabilities. -/
theorem theorem_two_three (b : Budget) (M : Model E) :
    ∃ c, NikGap.calibrated b c (value M b) ∧
    Within M (LineBenchmark.design b) (LineBenchmark.coin b) b.B ∧
    ∀ {W : Type v} [MeasurableSpace W] (η : Measure W) [IsProbabilityMeasure η]
      (D : Design W E), Within M D η b.B →
    value M b ≤ risk M D η ∧
    (risk M D η = value M b ↔ adjacent M D η b) ∧
    (risk M D η - value M b ≤ (1/4 - value M b)*tExt M D η b) ∧
    (Saturated M →
      (risk M D η = value M b ↔ Mutual M (stopped D η) (reference b)) ∧
      (risk M D η = value M b ↔ Extract M (stopped D η) (reference b) 0) ∧
      (risk M D η = value M b ↔ tExt M D η b = 0) ∧
      (risk M D η = value M b ↔ tDec M D η b = 0) ∧
      min 1 (K b c*(risk M D η - value M b)) ∈ decompositions M D η b ∧
      tExt M D η b ≤ tDec M D η b ∧
      tDec M D η b ≤ min 1 (K b c*(risk M D η - value M b))) := by
  obtain ⟨c,hc⟩ := NikGap.calibrate (LineBenchmark.theorem_one b M (LineBenchmark.coin b)).1
  refine ⟨c,hc,LineBenchmark.affordable b M,?_⟩
  intro W inst η prob D hf
  obtain ⟨lo,eq,_⟩ := (LineBenchmark.theorem_one b M η).2.2 D hf
  exact ⟨lo,eq,infimum_gap hf,fun hm =>
    ⟨mutual_reference_iff hm hf,extract_zero_iff hm hf,infimum_zero_iff hm hf,
      dec_zero_iff hm hf,explicit hf hm hc,ordered hf,tDec_le (explicit hf hm hc)⟩⟩

end PaperMain
end
