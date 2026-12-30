module

public import FullRisk
public import MatrixKernel

@[expose] public section

/- Explicit full joint law of the stopped word and random seed. -/
namespace FullLaw
open MeasureTheory FullRisk RecordRisk RestoreSeed BernoulliTree Ordinary Benchmark
open scoped ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Seeded.Rule Ω)
variable {B p : ℝ}

def law (p : ℝ) := joint μ (cell D) (fun i => ENNReal.ofReal (lik p i))

theorem records_eq (p : ℝ) :
    MatrixKernel.law (red μ D) p = records μ (cell D) (fun i => ENNReal.ofReal (lik p i)) := by
  apply MatrixKernel.seed_law
  intro i
  rw [weight,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal]

theorem equivalence :
    Recovery.Markov (erase : ℕ × Ω → Measure ℕ) ∧
    Recovery.Markov (restore μ (cell D)) ∧
    ∀ p : ℝ, (law μ D p).bind erase = MatrixKernel.law (red μ D) p ∧
      (MatrixKernel.law (red μ D) p).bind (restore μ (cell D)) = law μ D p := by
  refine ⟨erase_markov,restore_markov _ _,fun p => ?_⟩
  rw [records_eq]
  exact (RestoreSeed.equivalence μ (cell D)).2.2 _

theorem probability (h : Seeded.Within μ D B) (hp : p ∈ unit) :
    IsProbabilityMeasure (law μ D p) := by
  have H : Feasible (red μ D) B := TreePlan.feasible (Seeded.within_agg h)
  have ht := MatrixKernel.prob H hp
  rw [records_eq] at ht
  exact (RestoreSeed.probability μ (cell D) (fun i => ENNReal.ofReal (lik p i))
    ((records_mass _ _ _).symm.trans ht.measure_univ)).2

def action (T : Estimate Ω) (z : ℕ × Ω) := T.val z.1 z.2

theorem action_meas (T : Estimate Ω) : Measurable (action T) := by
  have h : Measurable (fun z : Ω × ℕ => T.val z.2 z.1) :=
    measurable_from_prod_countable_left (fun i => T.meas i)
  exact h.comp measurable_swap

theorem expected (h : Seeded.Within μ D B) (T : Estimate Ω) (hp : p ∈ unit) :
    HasSum (term μ D T p) (∫ z, (action T z-p)^2 ∂law μ D p) := by
  have := probability μ D h hp
  have a := SeedLoss.loss_int (law μ D p) Set.univ (action_meas T)
    (fun z => T.bd z.1 z.2) p
  rw [integrableOn_univ] at a
  unfold law joint at a
  apply (hasSum_integral_measure a).congr_fun
  intro i
  have hl : 0 ≤ lik p i := factor_nonneg hp _ _
  have hm : Measurable (fun z => (action T z - p)^2) :=
    ((action_meas T).sub measurable_const).pow_const _
  rw [integral_smul_measure,ENNReal.toReal_ofReal hl,smul_eq_mul,
    integral_map (tag_meas i).aemeasurable hm.aestronglyMeasurable]
  rfl

def riskValue := sInf {R : ℝ | ∃ T : Estimate Ω,
  ∀ p ∈ unit, (∫ z, (action T z-p)^2 ∂law μ D p) ≤ R}

theorem value_eq (h : Seeded.Within μ D B) : riskValue μ D = risk μ D := by
  unfold riskValue risk
  apply congrArg sInf
  ext R
  constructor
  · rintro ⟨T,ht⟩
    exact ⟨T,fun p hp => ⟨_,ht p hp,expected μ D h T hp⟩⟩
  · rintro ⟨T,ht⟩
    refine ⟨T,fun p hp => ?_⟩
    obtain ⟨L,hL,hs⟩ := ht p hp
    exact ((expected μ D h T hp).unique hs).le.trans hL

