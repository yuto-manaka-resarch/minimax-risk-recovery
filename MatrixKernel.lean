module

public import Recovery
public import Ordinary

@[expose] public section

/-! ## RestoreSeed -/
section

/-! Exact removal and regeneration of a recorded random seed. The base
    probability and the terminal cells are fixed. Both kernels work for every
    likelihood f simultaneously, including likelihoods with zero entries. -/
namespace RestoreSeed
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The observed record without the auxiliary seed. -/
def records (μ : Measure Ω) (s : ℕ → Set Ω) (f : ℕ → ℝ≥0∞) : Measure ℕ :=
  Measure.sum fun i => (μ (s i) * f i) • Measure.dirac i

/-- Joint law obtained directly from the original seed and the cells. -/
def joint (μ : Measure Ω) (s : ℕ → Set Ω) (f : ℕ → ℝ≥0∞) : Measure (ℕ × Ω) :=
  Measure.sum fun i => f i • (μ.restrict (s i)).map (fun w => (i,w))

def erase (z : ℕ × Ω) : Measure ℕ := Measure.dirac z.1

/-- At a null cell we use the original seed law, keeping the record fixed. -/
def draw (μ : Measure Ω) (s : ℕ → Set Ω) (i : ℕ) : Measure Ω :=
  if μ (s i) = 0 then μ else (μ (s i))⁻¹ • μ.restrict (s i)

def restore (μ : Measure Ω) (s : ℕ → Set Ω) (i : ℕ) : Measure (ℕ × Ω) :=
  (draw μ s i).map (fun w => (i,w))

variable (μ : Measure Ω) (s : ℕ → Set Ω) (f : ℕ → ℝ≥0∞)

theorem tag_meas (i : ℕ) : Measurable (fun w : Ω => (i,w)) :=
  measurable_const.prodMk measurable_id

theorem erase_markov : Recovery.Markov (erase : ℕ × Ω → Measure ℕ) :=
  Recovery.deterministic measurable_fst

theorem joint_apply {A : Set (ℕ × Ω)} (hA : MeasurableSet A) :
    joint μ s f A = ∑' i, f i * μ (s i ∩ {w | (i,w) ∈ A}) := by
  rw [joint,Measure.sum_apply _ hA]
  apply tsum_congr
  intro i
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (tag_meas i) hA,
    Measure.restrict_apply (tag_meas i hA),Set.inter_comm]
  rfl

theorem joint_cell (i : ℕ) {U : Set Ω} (hU : MeasurableSet U) :
    joint μ s f ({i} ×ˢ U) = f i * μ (s i ∩ U) := by
  rw [joint_apply μ s f ((measurableSet_singleton i).prod hU),tsum_eq_single i]
  · simp
  intro j hj
  simp [hj]

/-- The seed marginal need not be μ for arbitrary likelihoods. -/
theorem seed_marginal :
    (joint μ s f).map Prod.snd = Measure.sum (fun i => f i • μ.restrict (s i)) := by
  rw [joint,Measure.map_sum measurable_snd.aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_map measurable_snd (tag_meas i)]
  exact congrArg (fun ν => f i • ν) (Measure.map_id (μ:=μ.restrict (s i)))

theorem records_singleton (i : ℕ) : records μ s f {i} = μ (s i) * f i := by
  rw [records,Measure.sum_apply _ (measurableSet_singleton i),tsum_eq_single i]
  · simp
  intro j hj
  simp [hj]

theorem records_mass : records μ s f Set.univ = ∑' i, μ (s i) * f i := by
  simp [records,Measure.sum_apply _ MeasurableSet.univ]

theorem marginal : (joint μ s f).map Prod.fst = records μ s f := by
  rw [joint,Measure.map_sum measurable_fst.aemeasurable,records]
  apply congrArg Measure.sum
  funext i
  rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_map measurable_fst (tag_meas i)]
  change f i • (μ.restrict (s i)).map (fun _ => i) = _
  rw [Measure.map_const,Measure.restrict_apply_univ,smul_smul,mul_comm]

theorem erase_joint : (joint μ s f).bind erase = records μ s f := by
  unfold erase
  rw [Measure.bind_dirac_eq_map _ measurable_fst,marginal]

theorem joint_mass : joint μ s f Set.univ = ∑' i, μ (s i) * f i := by
  rw [← records_mass, ← marginal, Measure.map_apply measurable_fst MeasurableSet.univ,
    Set.preimage_univ]

theorem probability (h : (∑' i, μ (s i) * f i) = 1) :
    IsProbabilityMeasure (records μ s f) ∧ IsProbabilityMeasure (joint μ s f) :=
  ⟨⟨(records_mass μ s f).trans h⟩,⟨(joint_mass μ s f).trans h⟩⟩

variable [IsProbabilityMeasure μ]

theorem draw_markov : Recovery.Markov (draw μ s) := by
  refine ⟨measurable_of_countable _,fun i => ?_⟩
  unfold draw
  split
  · infer_instance
  · rename_i hn
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

theorem restore_markov : Recovery.Markov (restore μ s) := by
  refine ⟨measurable_of_countable _,fun i => ⟨?_⟩⟩
  have := (draw_markov μ s).2 i
  rw [restore,Measure.map_apply (tag_meas i) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem draw_supported (i : ℕ) (hs : MeasurableSet (s i)) (h : μ (s i) ≠ 0) :
    draw μ s i (s i) = 1 := by
  rw [draw,ite_eq_right h,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hs,
    Set.inter_self,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem restore_supported (i : ℕ) (hs : MeasurableSet (s i)) (h : μ (s i) ≠ 0) :
    restore μ s i ({i} ×ˢ s i) = 1 := by
  rw [restore,Measure.map_apply (tag_meas i) ((measurableSet_singleton i).prod hs)]
  have he : (fun w : Ω => (i,w)) ⁻¹' ({i} ×ˢ s i) = s i := by ext w; simp
  rw [he,draw_supported μ s i hs h]

theorem scale (i : ℕ) :
    μ (s i) • restore μ s i = (μ.restrict (s i)).map (fun w => (i,w)) := by
  rw [restore,← Measure.map_smul _ (tag_meas i).aemeasurable]
  by_cases h : μ (s i) = 0
  · rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
  rw [draw,ite_eq_right h,smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

theorem restore_records : (records μ s f).bind (restore μ s) = joint μ s f := by
  ext A hA
  rw [Measure.bind_apply hA (restore_markov μ s).1.aemeasurable,records,
    lintegral_sum_measure,joint,Measure.sum_apply _ hA]
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,← scale,Measure.smul_apply,
    Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (μ (s i)),mul_assoc]

theorem erase_row (i : ℕ) : (restore μ s i).bind erase = Measure.dirac i := by
  have := (draw_markov μ s).2 i
  unfold erase
  rw [Measure.bind_dirac_eq_map _ measurable_fst,restore,
    Measure.map_map measurable_fst (tag_meas i)]
  change (draw μ s i).map (fun _ => i) = _
  rw [Measure.map_const,measure_univ,one_smul]

/-- At fixed μ and s, no parameter or likelihood enters either kernel.
    Equality holds as measures on the full product sigma algebra. -/
theorem equivalence :
    Recovery.Markov (erase : ℕ × Ω → Measure ℕ) ∧
    Recovery.Markov (restore μ s) ∧ ∀ g : ℕ → ℝ≥0∞,
      (joint μ s g).bind erase = records μ s g ∧
      (records μ s g).bind (restore μ s) = joint μ s g :=
  ⟨erase_markov, restore_markov μ s,fun g => ⟨erase_joint μ s g,restore_records μ s g⟩⟩
end
end RestoreSeed

end

/-! ## MatrixKernel -/
section

/-! Interoperability of the real-valued countable experiments with
    measurable kernels. The cast from real sums uses their convergence. -/
namespace MatrixKernel
open MeasureTheory RecordRisk
open scoped ENNReal
noncomputable section

def law (D : Plan) (p : ℝ) : Measure ℕ :=
  Measure.sum fun i => ENNReal.ofReal (D.w p i) • Measure.dirac i

def matrix (M : ℕ → ℕ → ℝ) (i : ℕ) : Measure ℕ :=
  Measure.sum fun j => ENNReal.ofReal (M i j) • Measure.dirac j

variable {D E : Plan} {M : ℕ → ℕ → ℝ}

theorem atom (g : ℕ → ℝ) (j : ℕ) :
    (Measure.sum fun i => ENNReal.ofReal (g i) • Measure.dirac i) {j} =
      ENNReal.ofReal (g j) := by
  rw [Measure.sum_apply _ (measurableSet_singleton j),tsum_eq_single j]
  · simp
  intro i hi
  simp [hi]

theorem law_singleton (D : Plan) (p : ℝ) (i : ℕ) :
    law D p {i} = ENNReal.ofReal (D.w p i) := atom (D.w p) i

theorem matrix_singleton (M : ℕ → ℕ → ℝ) (i j : ℕ) :
    matrix M i {j} = ENNReal.ofReal (M i j) := atom (M i) j

theorem prob_of_sum {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hs : HasSum g 1) :
    IsProbabilityMeasure (Measure.sum fun i => ENNReal.ofReal (g i) • Measure.dirac i) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hg hs.summable,hs.tsum_eq,ENNReal.ofReal_one]

theorem prob {B : ℝ} (h : Feasible D B) {p : ℝ} (hp : p ∈ unit) :
    IsProbabilityMeasure (law D p) := prob_of_sum (w_nonneg D hp) (h.prob p hp)

theorem markov (h : MatchRecords.Recovers D E M) : Recovery.Markov (matrix M) :=
  ⟨measurable_of_countable _,fun i => prob_of_sum (h.nonnegative i) (h.stochastic i)⟩

theorem transport (h : MatchRecords.Recovers D E M) :
    Recovery.Markov (matrix M) ∧ ∀ p ∈ unit, (law D p).bind (matrix M) = law E p := by
  refine ⟨markov h,?_⟩
  intro p hp
  apply Measure.ext_of_singleton
  intro j
  have ht := h.transport p hp j
  have hnn : ∀ i, 0 ≤ D.w p i * M i j :=
    fun i => mul_nonneg (w_nonneg D hp i) (h.nonnegative i j)
  rw [Measure.bind_apply (measurableSet_singleton j) (markov h).1.aemeasurable,
    law_singleton,← ht.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hnn ht.summable,
    law,lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,matrix_singleton,
    ENNReal.ofReal_mul (w_nonneg D hp i)]

/-- Reuse the seed reconstruction directly when atomic weights have been
    factored into a seed mass and an observation likelihood. -/
theorem seed_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : ℕ → Set Ω) (f : ℕ → ℝ≥0∞) {p : ℝ}
    (h : ∀ i, ENNReal.ofReal (D.w p i) = μ (s i) * f i) :
    law D p = RestoreSeed.records μ s f :=
  Measure.ext_of_singleton fun i =>
    (law_singleton D p i).trans ((h i).trans (RestoreSeed.records_singleton μ s f i).symm)

end
end MatrixKernel

end
