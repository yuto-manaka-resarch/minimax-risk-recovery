module

public import RiskModel
public import BayesSum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Denumerable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! ## BernoulliTree -/
section

/-! Randomized binary stopping trees, with arbitrary horizon.
The newest bit is stored first, so that Fin.tail retrieves the past.
The probability of taking the next sample is a function only of the
already observed history. No parameter dependence is allowed. -/
namespace BernoulliTree
open Finset Topology Filter
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Record := Σ n, Word n

structure Rule where
  go : ∀ n, Word n → ℝ
  legal : ∀ n x, go n x ∈ Set.Icc (0:ℝ) 1

def yes : ∀ n, Word n → ℕ
  | 0, _ => 0
  | n+1, x => yes n (Fin.tail x) + if x 0 then 1 else 0

def no : ∀ n, Word n → ℕ
  | 0, _ => 0
  | n+1, x => no n (Fin.tail x) + if x 0 then 0 else 1

theorem length (n : ℕ) (x : Word n) : yes n x + no n x = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [yes,no]
    have h := ih (Fin.tail x)
    split <;> omega

def reach (D : Rule) : ∀ n, Word n → ℝ
  | 0, _ => 1
  | n+1, x => reach D n (Fin.tail x) * D.go n (Fin.tail x)

def coeff (D : Rule) (n : ℕ) (x : Word n) := reach D n x * (1-D.go n x)
def factor (p : ℝ) (n : ℕ) (x : Word n) := p^yes n x * (1-p)^no n x
def node (D : Rule) (p : ℝ) (n : ℕ) (x : Word n) := reach D n x * factor p n x
def wt (D : Rule) (p : ℝ) (i : Record) := coeff D i.1 i.2 * factor p i.1 i.2
def alive (D : Rule) (p : ℝ) (n : ℕ) := ∑ x : Word n, node D p n x
def exits (D : Rule) (p : ℝ) (n : ℕ) := ∑ x : Word n, wt D p ⟨n,x⟩
def cost (D : Rule) (p : ℝ) (N : ℕ) := ∑ n ∈ range N, alive D p (n+1)

def Within (D : Rule) (B : ℝ) :=
  ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ N, cost D p N ≤ B

variable (D : Rule) {p : ℝ}

theorem reach_nonneg (n : ℕ) (x : Word n) : 0 ≤ reach D n x := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach]
    exact mul_nonneg (ih _) (D.legal _ _).1

theorem coeff_nonneg (n : ℕ) (x : Word n) : 0 ≤ coeff D n x :=
  mul_nonneg (reach_nonneg D n x) (sub_nonneg.mpr (D.legal n x).2)

theorem factor_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (x : Word n) :
    0 ≤ factor p n x :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

theorem wt_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (i : Record) : 0 ≤ wt D p i :=
  mul_nonneg (coeff_nonneg D _ _) (factor_nonneg hp _ _)

theorem alive_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : 0 ≤ alive D p n :=
  sum_nonneg fun _ _ => mul_nonneg (reach_nonneg D _ _) (factor_nonneg hp _ _)

theorem exits_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : 0 ≤ exits D p n :=
  sum_nonneg fun _ _ => wt_nonneg D hp _

theorem alive_zero (p : ℝ) : alive D p 0 = 1 := by
  simp [alive,node,reach,factor,yes,no]

theorem split_node (p : ℝ) (n : ℕ) (x : Word n) :
    node D p (n+1) (Fin.cons true x) + node D p (n+1) (Fin.cons false x)
    + wt D p ⟨n,x⟩ = node D p n x := by
  simp [node,wt,coeff,factor,reach,yes,no,pow_succ]
  ring

theorem split_level (p : ℝ) (n : ℕ) :
    alive D p (n+1) + exits D p n = alive D p n := by
  unfold alive exits
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)),
    Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun x _ => split_node D p n x)

theorem telescope (p : ℝ) (N : ℕ) :
    ∑ n ∈ range N, exits D p n = 1 - alive D p N := by
  induction N with
  | zero => simp [alive_zero]
  | succ n ih =>
    rw [sum_range_succ,ih]
    linarith only [split_level D p n]

theorem cost_eq (p : ℝ) (N : ℕ) :
    cost D p N = (∑ n ∈ range N, exits D p n * n) + alive D p N * N := by
  unfold cost
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,Nat.cast_succ]
    linarith only [congrArg (fun z => z*(n:ℝ)) (split_level D p n)]


theorem level_probability (hp : p ∈ Set.Icc (0:ℝ) 1) {B : ℝ}
    (hb : ∀ N, cost D p N ≤ B) : HasSum (exits D p) 1 := by
  have summable : Summable (alive D p) := by
    apply summable_of_sum_range_le (alive_nonneg D hp) (c:=B+1)
    intro N
    have h := hb N
    unfold cost at h
    have hle := sum_le_sum_of_subset_of_nonneg (f:=alive D p)
      (range_mono (Nat.le_succ N)) (fun x _ _ => alive_nonneg D hp x)
    rw [sum_range_succ',alive_zero] at hle
    exact hle.trans (add_le_add h le_rfl)
  rw [hasSum_iff_tendsto_nat_of_nonneg (exits_nonneg D hp)]
  simp_rw [telescope]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub summable.tendsto_atTop_zero

theorem collect {f : Record → ℝ} (hn : ∀ i, 0 ≤ f i) {t : ℝ}
    (h : HasSum (fun n => ∑ x : Word n, f ⟨n,x⟩) t) : HasSum f t := by
  have hf := (summable_sigma_of_nonneg (f:=f) hn).mpr ⟨fun _ => (hasSum_fintype _).summable,
    by simpa only [tsum_fintype] using h.summable⟩
  rw [← h.tsum_eq]
  have ht := hf.tsum_sigma
  simp only [tsum_fintype] at ht
  exact ht ▸ hf.hasSum

theorem probability (hp : p ∈ Set.Icc (0:ℝ) 1) {B : ℝ}
    (hb : ∀ N, cost D p N ≤ B) : HasSum (wt D p) 1 :=
  collect (wt_nonneg D hp) (level_probability D hp hb)

theorem mean_bound (hp : p ∈ Set.Icc (0:ℝ) 1) {B : ℝ}
    (hb : ∀ N, cost D p N ≤ B) :
    ∃ M : ℝ, M ≤ B ∧ HasSum (fun i : Record => wt D p i * i.1) M := by
  let f := fun n => exits D p n * (n:ℝ)
  have hn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (exits_nonneg D hp n) (Nat.cast_nonneg n)
  have bound (N : ℕ) : ∑ n ∈ range N, f n ≤ B := by
    have h := hb N
    rw [cost_eq] at h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (alive_nonneg D hp N)
      (Nat.cast_nonneg N))) h
  refine ⟨_, Real.tsum_le_of_sum_range_le hn bound, ?_⟩
  apply collect (fun i => mul_nonneg (wt_nonneg D hp i) (Nat.cast_nonneg i.1))
  simp only [← sum_mul]
  exact (summable_of_sum_range_le hn bound).hasSum

theorem has_numbering : Nonempty (ℕ ≃ Record) := by
  letI : Infinite Record := Infinite.of_injective
    (fun n : ℕ => (⟨n,fun _ => true⟩ : Record))
    (fun _ _ h => congrArg Sigma.fst h)
  exact nonempty_equiv_of_countable

def number : ℕ ≃ Record := Classical.choice has_numbering


/-- The random seed is recorded.  The j-th seed may use its own budget;
only the weighted mean of the bounds has to be at most the total budget.
Seeds of probability zero can be assigned the immediate-stop policy. -/
structure Mixture (B : ℝ) where
  policy : ℕ → Rule
  weight : ℕ → ℝ
  bound : ℕ → ℝ
  positive : ∀ j, 0 ≤ weight j
  total : HasSum weight 1
  valid : ∀ j, Within (policy j) (bound j)
  costTotal : ∃ b : ℝ, b ≤ B ∧ HasSum (fun j => weight j * bound j) b

abbrev Seeded := Σ _j : ℕ, Record

variable {B : ℝ}
def weighted (s : Mixture B) (p : ℝ) (i : Seeded) :=
  s.weight i.1 * wt (s.policy i.1) p i.2

theorem weighted_nonneg (s : Mixture B) (hp : p ∈ Set.Icc (0:ℝ) 1) (i : Seeded) :
    0 ≤ weighted s p i :=
  mul_nonneg (s.positive _) (wt_nonneg _ hp _)

theorem join_seed {f : Seeded → ℝ} {g : ℕ → ℝ} {z : ℝ} (hn : ∀ i, 0 ≤ f i)
    (h : ∀ j, HasSum (fun r => f ⟨j,r⟩) (g j)) (hz : HasSum g z) :
    HasSum f z := by
  have htg : (fun i => ∑' r : Record, f ⟨i,r⟩) = g :=
    funext fun i => (h i).tsum_eq
  have hf := (summable_sigma_of_nonneg (f:=f) hn).mpr
    ⟨fun j => (h j).summable, by rw [htg]; exact hz.summable⟩
  have e := hf.tsum_sigma
  rw [htg,hz.tsum_eq] at e
  exact e ▸ hf.hasSum

theorem mixed_probability (s : Mixture B) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    HasSum (weighted s p) 1 := by
  refine join_seed (weighted_nonneg s hp) (fun j => ?_) s.total
  simpa only [weighted,mul_one] using
    (probability (s.policy j) hp (s.valid j p hp)).mul_left (s.weight j)

theorem mixed_mean (s : Mixture B) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : ℝ, M ≤ B ∧ HasSum (fun i : Seeded => weighted s p i * i.2.1) M := by
  choose m hm hs using fun j => mean_bound (s.policy j) hp (s.valid j p hp)
  have hm0 : ∀ j, 0 ≤ m j := fun j =>
    by
      rw [← (hs j).tsum_eq]
      exact tsum_nonneg (fun i => mul_nonneg (wt_nonneg _ hp i) (Nat.cast_nonneg _))
  obtain ⟨b,hb,hb'⟩ := s.costTotal
  let f := fun j => s.weight j * m j
  have hn : ∀ j, 0 ≤ f j := fun j => mul_nonneg (s.positive j) (hm0 j)
  have hle : ∀ j, f j ≤ s.weight j * s.bound j := fun j =>
    mul_le_mul_of_nonneg_left (hm j) (s.positive j)
  have hf := Summable.of_nonneg_of_le hn hle hb'.summable
  refine ⟨_, (hf.tsum_le_tsum hle hb'.summable).trans (hb'.tsum_eq.le.trans hb),
    join_seed (fun i => mul_nonneg (weighted_nonneg s hp i) (Nat.cast_nonneg _))
      (fun j => ?_) hf.hasSum⟩
  simpa only [weighted,f,mul_assoc] using (hs j).mul_left (s.weight j)

theorem has_seed_numbering : Nonempty (ℕ ≃ Seeded) := by
  letI : Infinite Seeded := Infinite.of_injective
    (fun n : ℕ => (⟨n,number 0⟩ : Seeded))
    (fun _ _ h => congrArg Sigma.fst h)
  exact nonempty_equiv_of_countable

def seedNumber : ℕ ≃ Seeded := Classical.choice has_seed_numbering

end
end BernoulliTree


end

/-! ## RecordRisk -/
section

/- Countably many terminal records with parameter-independent coefficients.
   Each record has counts and a weight. No maximum length or conditional
   binomial hypothesis is imposed. -/
namespace RecordRisk
open MeasureTheory Filter Topology BayesSum EventRisk
noncomputable section

structure Plan where
  yes : ℕ → ℕ
  no : ℕ → ℕ
  coeff : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ coeff i

def Plan.len (D : Plan) (i : ℕ) := D.yes i + D.no i
def Plan.w (D : Plan) (p : ℝ) (i : ℕ) :=
  D.coeff i * (p ^ D.yes i * (1-p) ^ D.no i)

structure Feasible (D : Plan) (B : ℝ) : Prop where
  prob : ∀ p ∈ unit, HasSum (D.w p) 1
  budget : ∀ p ∈ unit, ∃ M : ℝ, M ≤ B ∧ HasSum (fun i => D.w p i * D.len i) M

/-- Finite subsums handle even unbounded estimators with infinite risk. -/
def Achieves (D : Plan) (T : ℕ → ℝ) (R : ℝ) :=
  ∀ p ∈ unit, ∀ N : ℕ, (∑ i ∈ Finset.range N, D.w p i * (T i-(2*p-1))^2) ≤ R

def Approaches (D : Plan) (R : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ T, Achieves D T (R+δ)

def Plan.count (D : Plan) (p : ℝ) (n : ℕ) :=
  ∑' i : D.len ⁻¹' {n}, D.w p i

def Plan.invCost (D : Plan) (c p : ℝ) :=
  ∑' i, D.w p i / ((D.len i:ℝ)+c)

def tilt (p : ℝ) := 1-(2*p-1)^2

structure Prior (c : ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  inside : ∀ᵐ p ∂μ, p ∈ Set.Ioo (0:ℝ) 1
  full : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ U : Set ℝ, IsOpen U → x ∈ U → 0 < μ U
  mass : (∫ p, tilt p ∂μ) = rho c
  leaf : ∀ (k l : ℕ) (t : ℝ),
    (∫ p, p^k * (1-p)^l * tilt p ∂μ) / ((k:ℝ)+l+c) ≤
      ∫ p, p^k * (1-p)^l * (t-(2*p-1))^2 ∂μ

variable {D : Plan} {μ : Measure ℝ} {p B c R : ℝ} {r : ℕ}

theorem w_nonneg (D : Plan) (hp : p ∈ unit) (i : ℕ) : 0 ≤ D.w p i :=
  mul_nonneg (D.nonneg i) (mul_nonneg (pow_nonneg hp.1 _)
    (pow_nonneg (sub_nonneg.mpr hp.2) _))

theorem w_cont (D : Plan) (i : ℕ) : Continuous fun p => D.w p i :=
  continuous_const.mul ((continuous_id'.pow _).mul ((continuous_const.sub continuous_id').pow _))

theorem tilt_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 < tilt p := by
  unfold tilt
  nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)]

theorem prior_integrable (H : Prior c μ) {f : ℝ → ℝ} (h : Continuous f) :
    Integrable f μ := by
  letI := H.prob
  obtain ⟨C,g⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h.continuousOn
  apply (integrable_const C).mono' h.aestronglyMeasurable
  filter_upwards [H.inside] with x hx
  exact g x (Set.Ioo_subset_Icc_self hx)


theorem by_length (D : Plan) {f : ℕ → ℝ} {m : ℝ}
    (h : HasSum (fun i => D.w p i * f (D.len i)) m) :
    HasSum (fun n => D.count p n * f n) m := by
  apply (h.tsum_fiberwise D.len).congr_fun
  intro n
  unfold Plan.count
  rw [← tsum_mul_right]
  apply tsum_congr
  intro i
  have hi : D.len i = n := i.property
  rw [hi]

theorem normalized (H : Feasible D B) (hp : p ∈ unit) :
    HasSum (D.count p) 1 := (H.prob p hp).tsum_fiberwise D.len

theorem count_nonneg (D : Plan) (hp : p ∈ unit) (n : ℕ) : 0 ≤ D.count p n :=
  tsum_nonneg (fun _ => w_nonneg D hp _)

theorem inv_sum (H : Feasible D B) (hp : p ∈ unit) (hc : 0 < c) :
    HasSum (fun i => D.w p i / ((D.len i:ℝ)+c)) (D.invCost c p) ∧
    D.invCost c p ≤ 1/c := by
  have hs := (H.prob p hp).div_const c
  have le : ∀ i, D.w p i / ((D.len i:ℝ)+c) ≤ D.w p i / c :=
    fun i => div_le_div_of_nonneg_left (w_nonneg D hp i) hc (le_add_of_nonneg_left (by positivity))
  have summ := (Summable.of_nonneg_of_le
    (fun i => div_nonneg (w_nonneg D hp i) (by positivity)) le hs.summable).hasSum
  exact ⟨summ, hasSum_le le summ hs⟩

theorem at_parameter (H : Feasible D B) (hp : p ∈ unit) (r : ℕ) (hc : 0 < c) :
    b r c - B ≤ a r c * D.invCost c p ∧
    (a r c * D.invCost c p ≤ b r c - B →
      D.count p r = (r:ℝ)+1-B ∧ D.count p (r+1) = B-r ∧
      ∀ n, n ≠ r → n ≠ r+1 → D.count p n = 0) := by
  obtain ⟨M,hM,hm⟩ := H.budget p hp
  have avg := by_length D (p:=p) (f:=fun n => (n:ℝ)) hm
  have den : HasSum (fun n => D.count p n / ((n:ℝ)+c)) (D.invCost c p) := by
    simp only [div_eq_mul_inv]
    apply by_length D (f:=fun n => ((n:ℝ)+c)⁻¹)
    simpa only [div_eq_mul_inv] using (inv_sum H hp hc).1
  have h1 := normalized H hp
  exact ⟨sharpLower _ r c M B _ hc (count_nonneg D hp) h1 avg hM den,
    fun h => (sharpEquality _ r c M B _ hc (count_nonneg D hp) h1 avg hM den h).2⟩


theorem tilt_cont : Continuous tilt :=
  continuous_const.sub (((continuous_const.mul continuous_id').sub continuous_const).pow 2)

def partialCost (D : Plan) (c : ℝ) (N : ℕ) (p : ℝ) :=
  ∑ i ∈ Finset.range N, D.w p i / ((D.len i:ℝ)+c) * tilt p

def integrated (D : Plan) (c p : ℝ) := D.invCost c p * tilt p

theorem partial_cont (D : Plan) (c : ℝ) (N : ℕ) : Continuous (partialCost D c N) :=
  continuous_finsetSum _ (fun i _ => ((w_cont D i).div_const _).mul tilt_cont)

theorem int_bound (H : Feasible D B) (hc : 0 < c) (P : Prior c μ) :
    Integrable (integrated D c) μ ∧
    Tendsto (fun N => ∫ p, partialCost D c N p ∂μ) atTop (𝓝 (∫ p, integrated D c p ∂μ)) := by
  letI := P.prob
  have meas : ∀ N, AEStronglyMeasurable (partialCost D c N) μ :=
    fun N => (partial_cont D c N).aestronglyMeasurable
  have lim : ∀ᵐ p ∂μ, Tendsto (fun N => partialCost D c N p) atTop (𝓝 (integrated D c p)) := by
    filter_upwards [P.inside] with p hp
    exact ((inv_sum H (Set.Ioo_subset_Icc_self hp) hc).1.mul_right (tilt p)).tendsto_sum_nat
  have bounds : ∀ᵐ p ∂μ, 0 ≤ integrated D c p ∧ integrated D c p ≤ 1/c ∧
      ∀ N, 0 ≤ partialCost D c N p ∧ partialCost D c N p ≤ integrated D c p := by
    filter_upwards [P.inside] with p hp
    have hx : p ∈ unit := Set.Ioo_subset_Icc_self hp
    have hs := (inv_sum H hx hc).1.mul_right (tilt p)
    have hn : ∀ i, 0 ≤ D.w p i / ((D.len i:ℝ)+c) * tilt p :=
      fun i => mul_nonneg (div_nonneg (w_nonneg D hx i) (by positivity)) (tilt_pos hp).le
    have hz := (inv_sum H hx hc).1.nonneg (fun i =>
      div_nonneg (w_nonneg D hx i) (by positivity))
    refine ⟨hs.nonneg hn, le_trans (mul_le_of_le_one_right hz ?_) (inv_sum H hx hc).2,
      fun N => ⟨Finset.sum_nonneg (fun i _ => hn i),
        sum_le_hasSum (Finset.range N) (fun i _ => hn i) hs⟩⟩
    unfold tilt
    exact sub_le_self _ (sq_nonneg _)
  have ib : Integrable (fun _ : ℝ => 1/c) μ := integrable_const _
  constructor
  · apply ib.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas lim)
    filter_upwards [bounds] with p h
    rw [Real.norm_of_nonneg h.1]
    exact h.2.1
  · apply tendsto_integral_of_dominated_convergence _ meas ib _ lim
    intro N
    filter_upwards [bounds] with p h
    rw [Real.norm_of_nonneg (h.2.2 N).1]
    exact le_trans (h.2.2 N).2 h.2.1


theorem leaf_cost (P : Prior c μ) (D : Plan) (i : ℕ) (t : ℝ) :
    (∫ p, D.w p i / ((D.len i:ℝ)+c) * tilt p ∂μ) ≤
    ∫ p, D.w p i * (t-(2*p-1))^2 ∂μ := by
  have g := mul_le_mul_of_nonneg_left (P.leaf (D.yes i) (D.no i) t) (D.nonneg i)
  simp only [Plan.w, Plan.len, Nat.cast_add, div_mul_eq_mul_div, mul_assoc,
    integral_div, integral_const_mul]
  rw [← mul_div_assoc] at g
  simpa only [mul_assoc] using g

theorem lower_integral (H : Feasible D B) (hc : 0 < c) (P : Prior c μ)
    (upper : Approaches D R) :
    (∫ p, integrated D c p ∂μ) ≤ R := by
  letI := P.prob
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨T,ht⟩ := upper δ hδ
  apply le_of_tendsto (int_bound H hc P).2
  apply Eventually.of_forall
  intro N
  let L : ℕ → ℝ → ℝ := fun i p => D.w p i * (T i-(2*p-1))^2
  have hL : ∀ i, Continuous (L i) :=
    fun i => (w_cont D i).mul ((continuous_const.sub
      ((continuous_const.mul continuous_id').sub continuous_const)).pow 2)
  have hh : (∫ p, ∑ i ∈ Finset.range N, L i p ∂μ) ≤ R+δ := by
    calc
      _ ≤ ∫ _ : ℝ, R+δ ∂μ := by
        apply integral_mono_ae (prior_integrable P (continuous_finsetSum _ (fun i _ => hL i)))
          (integrable_const _)
        filter_upwards [P.inside] with p hp
        exact ht p (Set.Ioo_subset_Icc_self hp) N
      _ = _ := by simp
  apply le_trans _ hh
  unfold partialCost
  rw [integral_finsetSum (Finset.range N)
    (f := fun i (p : ℝ) => D.w p i / ((D.len i:ℝ)+c) * tilt p)
    (fun i _ => prior_integrable P (((w_cont D i).div_const ((D.len i:ℝ)+c)).mul tilt_cont)),
    integral_finsetSum (Finset.range N) (f := L) (fun i _ => prior_integrable P (hL i))]
  exact Finset.sum_le_sum (fun i _ => leaf_cost P D i (T i))


def defect (D : Plan) (B : ℝ) (r : ℕ) (c p : ℝ) :=
  a r c * integrated D c p - (b r c-B)*tilt p

theorem gap_integral (H : Feasible D B) (hc : 0 < c) (P : Prior c μ)
    (hr : rootEquation r B c) (upper : Approaches D R) :
    Integrable (defect D B r c) μ ∧ (0 ≤ᶠ[ae μ] defect D B r c) ∧
    (∫ p, defect D B r c p ∂μ) ≤ a r c * (R-value r B c) := by
  have h₁ := (int_bound H hc P).1.const_mul (a r c)
  have h₂ := (prior_integrable P tilt_cont).const_mul (b r c-B)
  refine ⟨h₁.sub h₂, ?_, ?_⟩
  · filter_upwards [P.inside] with p hp
    have h := (at_parameter H (Set.Ioo_subset_Icc_self hp) r hc).1
    change 0 ≤ a r c * (D.invCost c p * tilt p) - (b r c-B)*tilt p
    rw [← mul_assoc]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h (tilt_pos hp).le)
  · unfold defect
    rw [integral_sub h₁ h₂, integral_const_mul,integral_const_mul,P.mass,
      mul_sub,reference hc hr, mul_comm (rho c)]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (lower_integral H hc P upper) (apos r hc).le) le_rfl

theorem minimax (H : Feasible D B) (hc : 0 < c) (P : Prior c μ)
    (hr : rootEquation r B c) (upper : Approaches D R) : value r B c ≤ R := by
  obtain ⟨_,hn,hu⟩ := gap_integral H hc P hr upper
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((integral_nonneg_of_ae hn).trans hu) (apos r hc))

theorem all_points (P : Prior c μ) {f : ℝ → ℝ} {u : ℝ} (hf : Continuous f)
    (h : ∀ᵐ x ∂μ, f x ≤ u) (hp : p ∈ unit) : f p ≤ u := by
  have h0 : Set.Ioo (0:ℝ) 1 ⊆ {x | f x ≤ u} := by
    intro x hx
    by_contra hbad
    have he : 0 < μ {y | ¬ f y ≤ u} := by
      apply P.full x hx _ _ hbad
      simpa only [not_le] using (isOpen_lt (continuous_const (y:=u)) hf)
    exact he.ne' (ae_iff.mp h)
  have sub := closure_minimal h0 (isClosed_le hf continuous_const)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at sub
  exact sub hp

theorem length_rigidity (H : Feasible D B) (hc : 0 < c) (P : Prior c μ)
    (hr : rootEquation r B c) (upper : Approaches D (value r B c))
    (hp : p ∈ unit) :
    D.count p r = (r:ℝ)+1-B ∧ D.count p (r+1) = B-r ∧
      ∀ n, n ≠ r → n ≠ r+1 → D.count p n = 0 := by
  obtain ⟨hi,hn,hu⟩ := gap_integral H hc P hr upper
  rw [sub_self,mul_zero] at hu
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hu (integral_nonneg_of_ae hn))
  apply (at_parameter H hp r hc).2
  apply le_of_tendsto (((inv_sum H hp hc).1.tendsto_sum_nat).const_mul (a r c))
  apply Eventually.of_forall
  intro N
  apply all_points P (continuous_const.mul
    (continuous_finsetSum _ (fun i _ => (w_cont D i).div_const _))) _ hp
  filter_upwards [P.inside,hz] with x hx h0
  have hx' : x ∈ unit := Set.Ioo_subset_Icc_self hx
  have he : a r c * D.invCost c x ≤ b r c-B := by
    change a r c * (D.invCost c x * tilt x) - (b r c-B)*tilt x = 0 at h0
    rw [← mul_assoc] at h0
    exact le_of_mul_le_mul_right (sub_eq_zero.mp h0).le (tilt_pos hx)
  exact le_trans (mul_le_mul_of_nonneg_left
    (sum_le_hasSum (Finset.range N) (fun i _ => div_nonneg (w_nonneg D hx' i)
      (by positivity)) (inv_sum H hx' hc).1) (apos r hc).le) he
end
end RecordRisk

end

/-! ## TreePlan -/
section

/-! Realization of the countable terminal-record representation from
an actual randomized stopping tree. The estimator may use the full path. -/
namespace TreePlan
open BernoulliTree RecordRisk
noncomputable section

def plan (D : Rule) : Plan where
  yes i := yes (number i).1 (number i).2
  no i := no (number i).1 (number i).2
  coeff i := coeff D (number i).1 (number i).2
  nonneg i := coeff_nonneg D (number i).1 (number i).2

theorem plan_length (D : Rule) (i : ℕ) : (plan D).len i = (number i).1 :=
  BernoulliTree.length (number i).1 (number i).2

theorem plan_weight (D : Rule) (p : ℝ) (i : ℕ) : (plan D).w p i = wt D p (number i) :=
  rfl

theorem feasible {D : Rule} {B : ℝ} (h : Within D B) : Feasible (plan D) B := by
  constructor
  · exact fun p hp => number.hasSum_iff.mpr (probability D hp (h p hp))
  · intro p hp
    obtain ⟨M,hM,hM'⟩ := mean_bound D hp (h p hp)
    refine ⟨M,hM,?_⟩
    simp_rw [plan_length,plan_weight]
    exact number.hasSum_iff.mpr hM'

def atLength (D : Rule) (n : ℕ) (x : Word n) : (plan D).len ⁻¹' {n} :=
  ⟨number.symm ⟨n,x⟩, by
    change (plan D).len (number.symm ⟨n,x⟩) = n
    rw [plan_length,Equiv.apply_symm_apply]⟩

theorem atLength_bijective (D : Rule) (n : ℕ) : Function.Bijective (atLength D n) := by
  constructor
  · intro x y h
    have e : (⟨n,x⟩ : Record) = ⟨n,y⟩ :=
      number.symm.injective (congrArg Subtype.val h)
    simpa using e
  · rintro ⟨i,hi⟩
    change (plan D).len i = n at hi
    rw [plan_length] at hi
    obtain ⟨x,hx⟩ : ∃ x : Word n, number i = ⟨n,x⟩ := by
      rw [← hi]
      exact ⟨_,rfl⟩
    refine ⟨x,Subtype.ext ?_⟩
    change number.symm ⟨n,x⟩ = i
    rw [← hx,Equiv.symm_apply_apply]

theorem count (D : Rule) (p : ℝ) (n : ℕ) : (plan D).count p n = exits D p n := by
  let e := Equiv.ofBijective (atLength D n) (atLength_bijective D n)
  unfold Plan.count
  rw [← e.tsum_eq,tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  change (plan D).w p (number.symm ⟨n,x⟩) = wt D p ⟨n,x⟩
  rw [plan_weight,Equiv.apply_symm_apply]


variable {B : ℝ}

def mixed (s : Mixture B) : Plan where
  yes i := yes (seedNumber i).2.1 (seedNumber i).2.2
  no i := no (seedNumber i).2.1 (seedNumber i).2.2
  coeff i := s.weight (seedNumber i).1 *
    coeff (s.policy (seedNumber i).1) (seedNumber i).2.1 (seedNumber i).2.2
  nonneg i := mul_nonneg (s.positive (seedNumber i).1) (coeff_nonneg _ _ _)

theorem mixed_length (s : Mixture B) (i : ℕ) :
    (mixed s).len i = (seedNumber i).2.1 :=
  BernoulliTree.length (seedNumber i).2.1 (seedNumber i).2.2

theorem mixed_weight (s : Mixture B) (p : ℝ) (i : ℕ) :
    (mixed s).w p i = weighted s p (seedNumber i) :=
  mul_assoc _ _ _

theorem mixture_feasible (s : Mixture B) : Feasible (mixed s) B := by
  constructor
  · intro p hp
    have h := mixed_probability s hp
    rw [show (mixed s).w p = weighted s p ∘ seedNumber from funext (mixed_weight s p)]
    exact seedNumber.hasSum_iff.mpr h
  · intro p hp
    obtain ⟨M,hM,hM'⟩ := mixed_mean s hp
    refine ⟨M,hM,?_⟩
    simp_rw [mixed_length,mixed_weight]
    exact seedNumber.hasSum_iff.mpr hM'


def seededAt (s : Mixture B) (n : ℕ) (jx : ℕ × Word n) : (mixed s).len ⁻¹' {n} :=
  ⟨seedNumber.symm ⟨jx.1,⟨n,jx.2⟩⟩,by
    change (mixed s).len (seedNumber.symm ⟨jx.1,⟨n,jx.2⟩⟩) = n
    rw [mixed_length,Equiv.apply_symm_apply]⟩

theorem seededAt_bijective (s : Mixture B) (n : ℕ) :
    Function.Bijective (seededAt s n) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : (⟨i,⟨n,x⟩⟩ : Seeded) = ⟨j,⟨n,y⟩⟩ :=
      seedNumber.symm.injective (congrArg Subtype.val h)
    simpa using e
  · rintro ⟨i,hi⟩
    change (mixed s).len i = n at hi
    rw [mixed_length] at hi
    obtain ⟨x,hx⟩ : ∃ x : Word n, seedNumber i = ⟨(seedNumber i).1,⟨n,x⟩⟩ := by
      rw [← hi]
      exact ⟨_,rfl⟩
    refine ⟨((seedNumber i).1,x),Subtype.ext ?_⟩
    change seedNumber.symm ⟨(seedNumber i).1,⟨n,x⟩⟩ = i
    rw [← hx,Equiv.symm_apply_apply]

theorem seeded_count (s : Mixture B) {p : ℝ} (hp : p ∈ unit) (n : ℕ) :
    (mixed s).count p n = ∑' j, s.weight j * exits (s.policy j) p n := by
  let e := Equiv.ofBijective (seededAt s n) (seededAt_bijective s n)
  let f := fun i : (mixed s).len ⁻¹' {n} => (mixed s).w p i
  have hf : Summable f := ((mixture_feasible s).prob p hp).summable.subtype _
  have he : Summable (f ∘ e) := e.summable_iff.mpr hf
  change ∑' i, f i = _
  rw [← e.tsum_eq]
  change ∑' i, (f ∘ e) i = _
  rw [he.tsum_prod]
  apply tsum_congr
  intro j
  rw [tsum_fintype, exits, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (mixed s).w p (seedNumber.symm ⟨j,⟨n,x⟩⟩) = s.weight j * wt (s.policy j) p ⟨n,x⟩
  rw [mixed_weight,Equiv.apply_symm_apply]
  rfl

end
end TreePlan


end
