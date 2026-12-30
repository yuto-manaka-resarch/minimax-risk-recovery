module

public import TreePlan
public import Mathlib.MeasureTheory.Measure.Real
public import Ordinary

@[expose] public section

/-! ## Seeded -/
section

/-! A single arbitrary measurable random seed controls the whole binary path.
The seed need not have countable support.  No per-seed budget is required. -/
namespace Seeded
open MeasureTheory
open BernoulliTree (Word factor)
noncomputable section

structure Rule (Ω : Type*) [MeasurableSpace Ω] where
  go : ∀ n, Word n → Set Ω
  meas : ∀ n x, MeasurableSet (go n x)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- All seeds which reach this history.  The newest bit comes first. -/
def reach (D : Rule Ω) : ∀ n, Word n → Set Ω
  | 0, _ => Set.univ
  | n+1, x => reach D n (Fin.tail x) ∩ D.go n (Fin.tail x)

def stop (D : Rule Ω) (n : ℕ) (x : Word n) : Set Ω :=
  reach D n x \ D.go n x

theorem measurable_reach (D : Rule Ω) (n : ℕ) (x : Word n) :
    MeasurableSet (reach D n x) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    rw [reach]
    exact (ih _).inter (D.meas _ _)

theorem measurable_stop (D : Rule Ω) (n : ℕ) (x : Word n) :
    MeasurableSet (stop D n x) :=
  (measurable_reach D n x).diff (D.meas n x)

variable (μ : Measure Ω)

def Within (D : Rule Ω) (B : ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ N : ℕ,
    (∑ n ∈ Finset.range N, ∑ x : Word (n+1),
       μ.real (reach D (n+1) x) * factor p (n+1) x) ≤ B

variable [IsProbabilityMeasure μ]

/-- Conditional probability of continuing, with value zero at null histories. -/
def agg (D : Rule Ω) : BernoulliTree.Rule where
  go n x := μ.real (reach D n x ∩ D.go n x) / μ.real (reach D n x)
  legal n x := by
    refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
    exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left) measureReal_nonneg

theorem advance (D : Rule Ω) (n : ℕ) (x : Word n) :
    μ.real (reach D n x) * (agg μ D).go n x = μ.real (reach D n x ∩ D.go n x) := by
  change μ.real (reach D n x) * (μ.real (reach D n x ∩ D.go n x) /
      μ.real (reach D n x)) = _
  by_cases h : μ.real (reach D n x) = 0
  · have h' : μ.real (reach D n x ∩ D.go n x) = 0 :=
      measureReal_mono_null Set.inter_subset_left h
    rw [h,h',zero_mul]
  · rw [mul_div_cancel₀ _ h]

theorem reach_mass (D : Rule Ω) (n : ℕ) (x : Word n) :
    BernoulliTree.reach (agg μ D) n x = μ.real (reach D n x) := by
  induction n with
  | zero => rw [BernoulliTree.reach,reach,probReal_univ]
  | succ n ih =>
    rw [BernoulliTree.reach,ih,reach,advance]

theorem coefficient (D : Rule Ω) (n : ℕ) (x : Word n) :
    BernoulliTree.coeff (agg μ D) n x = μ.real (stop D n x) := by
  rw [BernoulliTree.coeff,reach_mass,mul_sub,mul_one,advance,stop]
  exact sub_eq_of_eq_add' (measureReal_inter_add_sdiff (μ := μ)
    (s := reach D n x) (D.meas n x)).symm

theorem cost_agg (D : Rule Ω) (p : ℝ) (N : ℕ) :
    BernoulliTree.cost (agg μ D) p N =
      ∑ n ∈ Finset.range N, ∑ x : Word (n+1),
       μ.real (reach D (n+1) x) * factor p (n+1) x := by
  simp only [BernoulliTree.cost,BernoulliTree.alive,BernoulliTree.node,reach_mass]

theorem within_agg {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Rule Ω} {B : ℝ}
    (h : Within μ D B) : BernoulliTree.Within (agg μ D) B := by
  intro p hp N
  rw [cost_agg]
  exact h p hp N

end
end Seeded

end

/-! ## TransferRisk -/
section

/-! Transfer any attained squared-error bound through a countable randomization.
    A supporting affine function proves Jensen's inequality row by row.
    Only finite sums over source records are needed at any one time. -/
namespace TransferRisk
open RecordRisk MatchRecords LowerComplete Benchmark
noncomputable section
variable {D E : Plan} {M : ℕ → ℕ → ℝ} {T : ℕ → ℝ} {R p : ℝ}

def clip (x : ℝ) := max (-1) (min 1 x)

theorem bounded (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem improved (x : ℝ) (hp : p ∈ unit) :
    (clip x - (2*p-1))^2 ≤ (x - (2*p-1))^2 := by
  unfold clip
  rcases le_total 1 x with h|h
  · rw [min_eq_left h,max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact pow_le_pow_left₀ (by linarith [hp.2]) (by linarith) 2
  rw [min_eq_right h]
  rcases le_total (-1) x with hx|hx
  · rw [max_eq_right hx]
  rw [max_eq_left hx]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hp.1,sq_nonneg (x+1)]

/-- Deterministic estimator on the source experiment, common to all parameters. -/
def estimate (M : ℕ → ℕ → ℝ) (T : ℕ → ℝ) (i : ℕ) :=
  ∑' j, M i j * clip (T j)

theorem estimate_sum (H : Recovers D E M) (T : ℕ → ℝ) (i : ℕ) :
    HasSum (fun j => M i j * clip (T j)) (estimate M T i) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (H.stochastic i).summable
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (H.nonnegative i j)]
  exact mul_le_of_le_one_right (H.nonnegative i j) (bounded _)

/-- The tangent to (z-y)^2 at s, evaluated at the clipped action. -/
def tangent (s y x : ℝ) := 2*(s-y)*clip x + (y^2-s^2)

theorem tangent_le (s x : ℝ) (hp : p ∈ unit) :
    tangent s (2*p-1) x ≤ (x-(2*p-1))^2 := by
  apply le_trans _ (improved x hp)
  unfold tangent
  nlinarith only [sq_nonneg (clip x-s)]

theorem row_identity (H : Recovers D E M) (T : ℕ → ℝ) (i : ℕ) (y : ℝ) :
    HasSum (fun j => M i j * tangent (estimate M T i) y (T j))
      ((estimate M T i-y)^2) := by
  have h := ((estimate_sum H T i).mul_left (2*(estimate M T i-y))).add
    ((H.stochastic i).mul_right (y^2-(estimate M T i)^2))
  rw [show 2*(estimate M T i-y)*estimate M T i + 1*(y^2-(estimate M T i)^2) =
    (estimate M T i-y)^2 by ring] at h
  apply h.congr_fun
  intro j
  unfold tangent
  ring

theorem column (H : Recovers D E M) (T : ℕ → ℝ) (hp : p ∈ unit) (N j : ℕ) :
    (∑ i ∈ Finset.range N, D.w p i * (M i j * tangent (estimate M T i) (2*p-1) (T j))) ≤
      E.w p j * (T j-(2*p-1))^2 := by
  have h := (H.transport p hp j).mul_right ((T j-(2*p-1))^2)
  refine le_trans (Finset.sum_le_sum ?_) (sum_le_hasSum (Finset.range N)
    (fun i _ => mul_nonneg (mul_nonneg (w_nonneg D hp i) (H.nonnegative i j))
      (sq_nonneg _)) h)
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent_le _ _ hp)
    (mul_nonneg (w_nonneg D hp i) (H.nonnegative i j))

theorem achieve (H : Recovers D E M) (h : Achieves E T R) :
    Achieves D (estimate M T) R := by
  intro p hp N
  have hsum := hasSum_sum (s:=Finset.range N)
    (f:=fun i j => D.w p i * (M i j * tangent (estimate M T i) (2*p-1) (T j)))
    (a:=fun i => D.w p i * (estimate M T i-(2*p-1))^2)
    (fun i _ => (row_identity H T i (2*p-1)).mul_left (D.w p i))
  refine le_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun n => ?_)
  exact le_trans (Finset.sum_le_sum (fun j _ => column H T hp N j)) (h p hp n)

theorem transfer (H : Recovers D E M) (h : Achieves E T R) :
    ∃ S, Achieves D S R := ⟨_, achieve H h⟩

theorem approaches (H : Recovers D E M) (h : Approaches E R) : Approaches D R := by
  intro δ hδ
  obtain ⟨_,ht⟩ := h δ hδ
  exact transfer H ht

def Dominates (D E : Plan) : Prop := ∃ M, Recovers D E M

def ExplicitPair (D E : Plan) : Prop :=
  Recovers D E (K D E) ∧ Recovers E D (K E D)

/-- Among feasible plans, even one-way recovery of an optimal plan forces
    the explicit two-way recovery. The forward implication uses rigidity. -/
theorem criterion {u : Budget} {V A : ℝ} (hv : CorePaper.result u V A)
    (HD : Feasible D u.B) (HE : Feasible E u.B) (he : Approaches E (4*V)) :
    (Approaches D (4*V) ↔ Dominates D E) ∧
    (Dominates D E ↔ ExplicitPair D E) := by
  have rev : Dominates D E → Approaches D (4*V) := by
    rintro ⟨_,h⟩
    exact approaches h he
  have fwd : Approaches D (4*V) → ExplicitPair D E := fun h =>
    of_counts HD HE ((hv.2 D HD).2.1.mp h) ((hv.2 E HE).2.1.mp he)
  have forget : ExplicitPair D E → Dominates D E := fun h => ⟨_,h.1⟩
  exact ⟨⟨fun h => forget (fwd h),rev⟩, ⟨fun h => fwd (rev h),forget⟩⟩

abbrev reference (u : Budget) := TreePlan.plan (policy u)

/-- The reference experiment here is the implemented randomized tree.
    No sign or size restriction on the budget beyond the Budget structure. -/
theorem all_budgets (u : Budget) :
    ∃ V, CorePaper.formula u V ∧
    (∃ T, Achieves (reference u) T (4*V)) ∧
    ∀ D : Plan, Feasible D u.B →
    (Approaches D (4*V) ↔ Dominates D (reference u)) ∧
    (Counts D u.r u.B ↔ Dominates D (reference u)) ∧
    (Dominates D (reference u) ↔ ExplicitPair D (reference u)) := by
  obtain ⟨V,_,hf,hv,hw,ht⟩ := CorePaper.minimax u
  refine ⟨V,hf,ht,?_⟩
  intro D HD
  have HE : Feasible (reference u) u.B := TreePlan.feasible hw
  have he := (hv.2 _ HE).2.1.mpr (CorePaper.benchmark_counts u)
  obtain ⟨iff1,iff2⟩ := criterion hv HD HE he
  exact ⟨iff1,(hv.2 D HD).2.1.symm.trans iff1,iff2⟩

/-- Value-free version. A single parameter-independent Markov kernel to the
    reference experiment characterizes the adjacent length law. -/
theorem counts_iff (u : Budget) (HD : Feasible D u.B) :
    Counts D u.r u.B ↔ Dominates D (reference u) := by
  obtain ⟨_,_,_,h⟩ := all_budgets u
  exact (h D HD).2.1
end
end TransferRisk

end

/-! ## SeedLoss -/
section

/-! Collapsing an external random seed on each terminal cell.
    The cell need not be measurable for the isolated inequality. -/

namespace SeedLoss
open MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def avg (μ : Measure Ω) (s : Set Ω) (f : Ω → ℝ) :=
  (∫ w in s, f w ∂μ) / μ.real s

theorem const_loss (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω) (t p : ℝ) :
    (∫ _ in s, (t-p)^2 ∂μ) = μ.real s * (t-p)^2 := by
  rw [setIntegral_const,smul_eq_mul]

theorem seed_int (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    IntegrableOn f s μ := by
  apply (integrable_const (μ := μ.restrict s) (1:ℝ)).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2

theorem loss_int (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (p : ℝ) :
    IntegrableOn (fun w => (f w - p)^2) s μ := by
  have hm : Measurable (fun x => (f x - p)^2) :=
    (hf.sub measurable_const).pow_const (2:ℕ)
  refine (integrable_const (μ := μ.restrict s) ((1+|p|)^2)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h := abs_sub (f x) p
  rw [abs_of_nonneg (hb x).1] at h
  have hbnd := h.trans (add_le_add (hb x).2 (le_refl |p|))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _), ← sq_abs (f x - p)]
  exact pow_le_pow_left₀ (abs_nonneg _) hbnd 2

theorem lower (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (p : ℝ) :
    μ.real s * (avg μ s f - p)^2 ≤ ∫ w in s, (f w - p)^2 ∂μ := by
  by_cases hs : μ.real s = 0
  · rw [hs,zero_mul]
    exact integral_nonneg (fun _ => sq_nonneg _)
  let a := avg μ s f
  have hmean : (∫ w in s, f w ∂μ) = a * μ.real s :=
    (div_mul_cancel₀ _ hs).symm
  have hi : Integrable f (μ.restrict s) := seed_int μ s hf hb
  have hm := hi.const_mul (2*(a-p))
  have hc := integrable_const (μ := μ.restrict s) (p^2-a^2)
  calc
    μ.real s * (avg μ s f - p)^2 =
        ∫ w in s, 2*(a-p)*f w + (p^2-a^2) ∂μ := by
      rw [integral_add hm hc, integral_const_mul, setIntegral_const, smul_eq_mul, hmean]
      change μ.real s * (a-p)^2 = _
      ring
    _ ≤ _ := by
      refine integral_mono (hm.add hc) (loss_int μ s hf hb p) ?_
      intro x
      change 2*(a-p)*f x + (p^2-a^2) ≤ (f x-p)^2
      nlinarith only [sq_nonneg (f x - a)]

end
end SeedLoss

end

/-! ## FullRisk -/
section

/- Full terminal information on one Bernoulli line. Arbitrary recorded randomness
   may affect stopping AND the action. There is only a mixed budget constraint. -/
namespace FullRisk
open MeasureTheory RecordRisk BernoulliTree Ordinary Benchmark
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Seeded.Rule Ω)

def cell (i : ℕ) := Seeded.stop D (number i).1 (number i).2
def lik (p : ℝ) (i : ℕ) := factor p (number i).1 (number i).2
def red := TreePlan.plan (Seeded.agg μ D)

theorem weight (p : ℝ) (i : ℕ) :
    (red μ D).w p i = μ.real (cell D i) * lik p i := by
  rw [red,TreePlan.plan_weight,wt,Seeded.coefficient]
  rfl

structure Estimate (Ω : Type*) [MeasurableSpace Ω] where
  val : ℕ → Ω → ℝ
  meas : ∀ i, Measurable (val i)
  bd : ∀ i x, val i x ∈ unit

def term (T : Estimate Ω) (p : ℝ) (i : ℕ) :=
  lik p i * ∫ w in cell D i, (T.val i w-p)^2 ∂μ

theorem valid (T : Estimate Ω) (p : ℝ) (i : ℕ) :
    IntegrableOn (fun w => (T.val i w-p)^2) (cell D i) μ :=
  SeedLoss.loss_int μ _ (T.meas i) (T.bd i) p

def upper (T : Estimate Ω) (R : ℝ) :=
  ∀ p ∈ unit, ∃ L : ℝ, L ≤ R ∧ HasSum (term μ D T p) L

def levels : Set ℝ := {R | ∃ T, upper μ D T R}
def risk := sInf (levels μ D)
def compressed (T : Estimate Ω) (i : ℕ) := SeedLoss.avg μ (cell D i) (T.val i)

theorem compress (T : Estimate Ω) {R : ℝ} (h : upper μ D T R) :
    RiskLE (red μ D) (compressed μ D T) R := by
  intro p hp
  obtain ⟨L,hL,hs⟩ := h p hp
  let f := fun i => (red μ D).w p i * (compressed μ D T i - p)^2
  have hn (i) : 0 ≤ f i := mul_nonneg (w_nonneg _ hp i) (sq_nonneg _)
  have hc (i) : f i ≤ term μ D T p i := by
    unfold f term compressed
    rw [weight,mul_comm (μ.real _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (SeedLoss.lower μ _ (T.meas i) (T.bd i) p)
      (factor_nonneg hp _ _)
  have hF : Summable f := Summable.of_nonneg_of_le hn hc hs.summable
  exact ⟨_,((hF.tsum_le_tsum hc hs.summable).trans hs.tsum_eq.le).trans hL,hF.hasSum⟩

def constEst (T : ℕ → ℝ) : Estimate Ω where
  val := fun i _ => (TransferRisk.clip (2*T i-1)+1)/2
  meas := fun _ => measurable_const
  bd := by
    intro i _
    have h := abs_le.mp (TransferRisk.bounded (2*T i-1))
    constructor <;> linarith [h.1,h.2]

theorem lift (T : ℕ → ℝ) {R : ℝ} (h : RiskLE (red μ D) T R) :
    upper μ D (constEst T) R := by
  have H : Achieves (red μ D) (fun i => TransferRisk.clip (2*T i-1)) (4*R) := by
    intro p hp N
    refine le_trans ?_ (change_scale.mp h p hp N)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (TransferRisk.improved _ hp) (w_nonneg _ hp i)
  intro p hp
  obtain ⟨L,hL,hs⟩ := from_signed H p hp
  refine ⟨L,hL,hs.congr_fun ?_⟩
  intro i
  simp only [term,constEst,SeedLoss.const_loss,weight]
  ring


theorem same_bounds : levels μ D = bounds (red μ D) := by
  ext R
  constructor
  · rintro ⟨T,h⟩
    exact ⟨_,compress μ D T h⟩
  · rintro ⟨T,h⟩
    exact ⟨_,lift μ D T h⟩

theorem same_risk : risk μ D = minimaxRisk (red μ D) := by
  rw [risk,minimaxRisk,same_bounds]

theorem feasible {u : Budget} (h : Seeded.Within μ D u.B) :
    Feasible (red μ D) u.B := TreePlan.feasible (Seeded.within_agg h)

def lengthMass (p : ℝ) (n : ℕ) :=
  ∑ x : Word n, μ.real (Seeded.stop D n x) * factor p n x

theorem lengthLaw (p : ℝ) (n : ℕ) : (red μ D).count p n = lengthMass μ D p n := by
  simp only [red,TreePlan.count,exits,wt,Seeded.coefficient,lengthMass]

theorem main (u : Budget) :
    ∃ V K : ℝ, CorePaper.formula u V ∧ 0 ≤ K ∧
    V = minimaxRisk (canon u) ∧
    ∀ D : Seeded.Rule Ω, Seeded.Within μ D u.B →
      V ≤ risk μ D ∧
      (risk μ D = V ↔ ∀ p ∈ unit, lengthMass μ D p u.r = (u.r:ℝ)+1-u.B ∧
        lengthMass μ D p (u.r+1) = u.B-u.r ∧
        ∀ n, n ≠ u.r → n ≠ u.r+1 → lengthMass μ D p n = 0) ∧
      (risk μ D = V ↔ TransferRisk.Dominates (red μ D) (canon u)) ∧
      (risk μ D = V → ∃ T, upper μ D T V) ∧
      (∀ ε, risk μ D ≤ V+ε → ∀ p ∈ unit,
        |lengthMass μ D p u.r - ((u.r:ℝ)+1-u.B)| ≤ 8*K*ε ∧
        |lengthMass μ D p (u.r+1) - (u.B-u.r)| ≤ 8*K*ε) := by
  obtain ⟨V,K,hf,hk,_,_,hv,h⟩ := Ordinary.main u
  refine ⟨V,K,hf,hk,hv.symm,?_⟩
  intro E hE
  have HE := feasible μ E (u:=u) hE
  obtain ⟨hl,he,ha,hn⟩ := h _ HE
  have ht := he.trans (TransferRisk.counts_iff u HE)
  simp only [LowerComplete.Counts,lengthLaw] at he hn
  simp only [same_risk]
  exact ⟨hl,he,ht,fun e => show V ∈ levels μ E by rw [same_bounds]; exact (ha e).1,hn⟩
end
end FullRisk

end
