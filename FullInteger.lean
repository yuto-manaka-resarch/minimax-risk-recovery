module

public import MatrixKernel
public import FullRisk
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import FullLaw
public import IntegerComplete

@[expose] public section

/-! ## MatrixReverse -/
section

/-! An arbitrary measurable Markov kernel on the countable records can be
    read back as a real stochastic matrix. No feasibility assumption or
    restriction to kernels preserving the count is required. -/
namespace MatrixReverse
open MeasureTheory RecordRisk MatrixKernel
open scoped ENNReal
noncomputable section

variable {D E : Plan} {K : ℕ → Measure ℕ}

def entries (K : ℕ → Measure ℕ) (i j : ℕ) := (K i {j}).toReal

theorem read_sum {f : ℕ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : (∑' i, f i) = ENNReal.ofReal a) :
    HasSum (fun i => (f i).toReal) a := by
  have ht : (∑' i, f i) ≠ ∞ := by rw [h]; exact ENNReal.ofReal_ne_top
  have g := ENNReal.hasSum_toReal ht
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top ht),h,
    ENNReal.toReal_ofReal ha] at g
  exact g

theorem row (hk : Recovery.Markov K) (i : ℕ) : HasSum (entries K i) 1 := by
  have := hk.2 i
  apply read_sum (f:=fun j => K i {j}) zero_le_one
  simpa using (lintegral_countable' (μ:=K i) (fun _ => 1)).symm

theorem recover (hk : Recovery.Markov K)
    (h : ∀ p ∈ unit, (law D p).bind K = law E p) :
    MatchRecords.Recovers D E (entries K) := by
  refine ⟨fun _ _ => ENNReal.toReal_nonneg,row hk,?_⟩
  intro p hp j
  have e := congrArg (fun ν : Measure ℕ => ν {j}) (h p hp)
  change ((law D p).bind K) {j} = law E p {j} at e
  rw [Measure.bind_apply (measurableSet_singleton j) hk.1.aemeasurable,
    lintegral_countable',law_singleton] at e
  apply (read_sum (w_nonneg E hp j) e).congr_fun
  intro i
  rw [law_singleton,ENNReal.toReal_mul,ENNReal.toReal_ofReal (w_nonneg D hp i),mul_comm]
  rfl

theorem reverse (hk : Recovery.Markov K)
    (h : ∀ p ∈ unit, (law D p).bind K = law E p) :
    TransferRisk.Dominates D E := ⟨_,recover hk h⟩

theorem iff_kernel :
    TransferRisk.Dominates D E ↔
      ∃ L : ℕ → Measure ℕ, Recovery.Markov L ∧
        ∀ p ∈ unit, (law D p).bind L = law E p := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,transport h⟩
  · rintro ⟨_,hk,h⟩
    exact reverse hk h
end
end MatrixReverse

end

/-! ## FullMain -/
section

/- Direct statistical formulation. All kernels below are measurable on whole
   spaces and are probabilities even on impossible observations. -/
namespace FullMain
open MeasureTheory FullLaw FullRisk RecordRisk Ordinary Benchmark BernoulliTree
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (D : Seeded.Rule Ω) (u : Budget)

def sends {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : ℝ → Measure X) (B : ℝ → Measure Y) :=
  ∃ K : X → Measure Y, Recovery.Markov K ∧ ∀ p ∈ unit, (A p).bind K = B p

theorem compose {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {A : ℝ → Measure X} {B : ℝ → Measure Y} {C : ℝ → Measure Z}
    (h : sends A B) (k : sends B C) : sends A C := by
  obtain ⟨K,hK,h1⟩ := h
  obtain ⟨L,hL,h2⟩ := k
  refine ⟨_,Recovery.markov_comp hK hL,fun p hp => ?_⟩
  rw [← Measure.bind_bind hK.1.aemeasurable hL.1.aemeasurable,h1 p hp,h2 p hp]

theorem drop : sends (law μ D) (MatrixKernel.law (red μ D)) :=
  ⟨_,(FullLaw.equivalence μ D).1,fun p _ => ((FullLaw.equivalence μ D).2.2 p).1⟩

theorem add : sends (MatrixKernel.law (red μ D)) (law μ D) :=
  ⟨_,(FullLaw.equivalence μ D).2.1,fun p _ => ((FullLaw.equivalence μ D).2.2 p).2⟩

theorem criteria (h : Seeded.Within μ D u.B) :
    (TransferRisk.Dominates (red μ D) (canon u) ↔
      sends (law μ D) (MatrixKernel.law (canon u))) ∧
    (sends (law μ D) (MatrixKernel.law (canon u)) →
      sends (MatrixKernel.law (canon u)) (law μ D)) := by
  have he : TransferRisk.Dominates (red μ D) (canon u) ↔
      sends (law μ D) (MatrixKernel.law (canon u)) := by
    constructor
    · rintro ⟨M,hM⟩
      exact compose (drop μ D) ⟨_,MatrixKernel.transport hM⟩
    · intro j
      obtain ⟨K,hK,hL⟩ := compose (add μ D) j
      exact MatrixReverse.reverse hK hL
  refine ⟨he,fun j => ?_⟩
  obtain ⟨_,_,_,hall⟩ := TransferRisk.all_budgets u
  have HD := FullRisk.feasible μ D (u:=u) h
  have hb := ((hall _ HD).2.2.mp (he.mpr j)).2
  exact compose ⟨_,MatrixKernel.transport hb⟩ (add μ D)

def adjacent :=
  ∀ p ∈ unit, lengthMass μ D p u.r = (u.r:ℝ)+1-u.B ∧
    lengthMass μ D p (u.r+1) = u.B-u.r ∧
    ∀ n, n ≠ u.r → n ≠ u.r+1 → lengthMass μ D p n = 0

theorem main (u : Budget) :
    ∃ V K : ℝ, CorePaper.formula u V ∧ 0 ≤ K ∧
    BernoulliTree.Within (policy u) u.B ∧
    minimaxRisk (canon u) = V ∧ (∃ T, RiskLE (canon u) T V) ∧
    ∀ D : Seeded.Rule Ω, Seeded.Within μ D u.B →
      (∀ p ∈ unit, IsProbabilityMeasure (law μ D p)) ∧
      V ≤ riskValue μ D ∧
      (riskValue μ D = V ↔ adjacent μ D u) ∧
      (riskValue μ D = V ↔ sends (law μ D) (MatrixKernel.law (canon u))) ∧
      (riskValue μ D = V → sends (MatrixKernel.law (canon u)) (law μ D)) ∧
      (riskValue μ D = V → ∃ T : Estimate Ω, ∀ p ∈ unit,
        (∫ z, (action T z-p)^2 ∂law μ D p) ≤ V) ∧
      (∀ ε, riskValue μ D ≤ V+ε → ∀ p ∈ unit,
        |lengthMass μ D p u.r - ((u.r:ℝ)+1-u.B)| ≤ 8*K*ε ∧
        |lengthMass μ D p (u.r+1) - (u.B-u.r)| ≤ 8*K*ε) := by
  obtain ⟨V,K,hf,hk,hv,h⟩ := FullRisk.main μ u
  obtain ⟨v,_,_,_,hw,ha,he,_⟩ := Ordinary.main u
  have eq : v = V := he.symm.trans hv.symm
  rw [eq] at ha
  refine ⟨V,K,hf,hk,hw,hv.symm,ha,?_⟩
  intro E hE
  obtain ⟨hl,had,hd,ht,hn⟩ := h E hE
  have ⟨h1,h2⟩ := criteria μ E u hE
  simp only [value_eq μ E hE]
  refine ⟨fun _ hp => FullLaw.probability μ E hE hp,hl,had,hd.trans h1,
    fun e => h2 (h1.mp (hd.mp e)),?_,hn⟩
  intro e
  obtain ⟨T,hT⟩ := ht e
  refine ⟨T,fun p hp => ?_⟩
  obtain ⟨_,hL,hs⟩ := hT p hp
  exact ((expected μ E hE T hp).unique hs).le.trans hL
end
end FullMain

end

/-! ## FullInteger -/
section

/- Section 43. The sharp *upper* bound for binary paths with recorded seeds
   at every integer budget, including the fully evaluated example B=4. -/
namespace FullInteger
open MeasureTheory FullLaw FullRisk Ordinary RecordRisk BayesSum IntegerComplete
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Seeded.Rule Ω}

theorem integer {r : ℕ} {ε : ℝ} (H : Seeded.Within μ D ((r:ℝ)+1))
    (h : riskValue μ D ≤ 1/(4*(1+root r)^2)+ε) :
    ∀ p ∈ unit, |lengthMass μ D p (r+1)-1| ≤ 2 * IntegerMass.bound r (root r) ε := by
  have hc : 0 < root r := by unfold root; positivity
  have hs : root r ^ 2 = (r:ℝ)+1 := Real.sq_sqrt (by positivity)
  have e : value r ((r:ℝ)+1) (root r) = 4*(1/(4*(1+root r)^2)) := by
    rw [value,sub_self,zero_mul,zero_add,add_sub_cancel_left,one_mul,cost,
      ← hs,show root r ^ 2 + root r = root r * (1+root r) by ring]
    field_simp
  have F : Feasible (red μ D) ((r:ℝ)+1) := TreePlan.feasible (Seeded.within_agg H)
  rw [value_eq μ D H,same_risk] at h
  have up := (approaches_iff F).mpr h
  rw [mul_add,← e] at up
  intro p hp
  rw [← lengthLaw]
  exact (IntegerComplete.integer F up p hp).2

theorem four {ε : ℝ} (H : Seeded.Within μ D 4)
    (h : riskValue μ D ≤ 1/36+ε) :
    ∀ p ∈ unit, |lengthMass μ D p 4 - 1| ≤ 6300*ε := by
  have e : root 3 = 2 := by
    unfold root
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hB : (↑(3:ℕ):ℝ)+1 = 4 := by norm_num
  have hr : riskValue μ D ≤ 1/(4*(1+root 3)^2)+ε := by
    rw [e]
    norm_num
    exact h
  have a := integer (r:=3) (show Seeded.Within μ D ((↑(3:ℕ):ℝ)+1) from hB.symm ▸ H) hr
  rw [e] at a
  have e' : 2*IntegerMass.bound 3 2 ε = 6300*ε := by
    rw [IntegerMass.bound,IntegerMass.scale,MarkBounds.beta_edge]
    norm_num [BayesSum.a, BayesSum.factor,rho,MarkBounds.rising]
    ring
  rw [e'] at a
  exact a
end
end FullInteger

end
