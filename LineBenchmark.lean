module

public import RiskModel
public import FullInteger
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-! ## LineMix -/
section
/-! Measurable simulation along a binary mixture line by a fixed, countable
    product of candidate pairs. No regular conditional probabilities. -/
namespace LineMix
open MeasureTheory BernoulliTree RecordRisk
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {n : ℕ} {p : ℝ}

abbrev Bank (E : Type*) := ℕ → E × E

def coord (b : Bool) (z : E × E) := if b then z.2 else z.1
def law (P Q : Measure E) (b : Bool) := if b then Q else P
def side (p : ℝ) (b : Bool) := if b then p else 1-p
def pick (x : Word n) (z : Bank E) (i : Fin n) := coord (x i) (z i.rev.val)

theorem coord_meas (b : Bool) : Measurable (coord (E:=E) b) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd

theorem pick_meas (x : Word n) : Measurable (pick (E:=E) x) :=
  Measurable.of_eval fun _ => (coord_meas _).comp (measurable_pi_apply _)

omit [MeasurableSpace E] in
theorem pick_tail (x : Word (n+1)) (z : Bank E) :
    Fin.tail (pick x z) = pick (Fin.tail x) z := by
  ext i
  simp only [Fin.tail, pick,Fin.val_rev,Fin.val_succ]
  congr 2
  omega

variable (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

instance law_prob (b : Bool) : IsProbabilityMeasure (law P Q b) := by
  cases b <;> simp [law] <;> infer_instance

theorem mix_prob (hp : p ∈ unit) : IsProbabilityMeasure (mix P Q p) := by
  constructor
  simp only [mix,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1,sub_add_cancel,ENNReal.ofReal_one]

def bank := Measure.infinitePi (fun _ : ℕ => P.prod Q)
instance bank_prob : IsProbabilityMeasure (bank P Q) := by unfold bank;infer_instance

theorem coord_law (b : Bool) (S : Set E) :
    (P.prod Q) (coord b ⁻¹' S) = law P Q b S := by
  cases b
  · change (P.prod Q) (Prod.fst ⁻¹' S) = P S
    rw [show Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set E) from by ext; simp,
      Measure.prod_prod,measure_univ,mul_one]
  · change (P.prod Q) (Prod.snd ⁻¹' S) = Q S
    rw [show Prod.snd ⁻¹' S = (Set.univ : Set E) ×ˢ S from by ext; simp,
      Measure.prod_prod,measure_univ,one_mul]

theorem pick_law (x : Word n) :
    (bank P Q).map (pick x) = Measure.pi (fun i => law P Q (x i)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  let f := fun i : Fin n => i.rev.val
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    simp only [f,Fin.val_rev] at h
    omega
  let T := Function.extend f (fun i => coord (x i) ⁻¹' s i) (fun _ => Set.univ)
  have ht (i) : T (f i) = coord (x i) ⁻¹' s i := hf.extend_apply _ _ _
  have hm : ∀ j ∈ Finset.univ.image f, MeasurableSet (T j) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [ht]
    exact (coord_meas _) (hs i)
  have hset : pick x ⁻¹' Set.pi Set.univ s = Set.pi (Finset.univ.image f : Finset ℕ) T := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,Finset.mem_coe,
      Finset.mem_image,Finset.mem_univ, true_and,forall_true_left]
    constructor
    · intro h j hj
      obtain ⟨i,rfl⟩ := hj
      rw [ht]
      exact h i
    · intro h i
      have a := h (f i) ⟨i,rfl⟩
      rw [ht] at a
      exact a
  rw [Measure.map_apply (pick_meas _) (MeasurableSet.univ_pi hs),hset,bank,
    Measure.infinitePi_pi _ hm, Finset.prod_image hf.injOn]
  exact Finset.prod_congr rfl (fun i _ => by rw [ht,coord_law])


theorem side_prod (p : ℝ) (x : Word n) :
    (∏ i, side p (x i)) = factor p n x := by
  induction n with
  | zero => simp [factor,yes,no]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change side p (x 0) * (∏ i, side p (Fin.tail x i)) = _
    rw [ih,factor,factor,yes,no,side]
    cases x 0 <;> simp <;> ring

theorem mix_pi (hp : p ∈ unit) (n : ℕ) :
    Measure.pi (fun _ : Fin n => mix P Q p) =
    Measure.sum (fun x : Word n =>
      ENNReal.ofReal (factor p n x) • Measure.pi (fun i => law P Q (x i))) := by
  have := mix_prob P Q hp
  apply Measure.pi_eq
  intro s hs
  have hside (b : Bool) : 0 ≤ side p b := by
    cases b
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  have each (i : Fin n) : mix P Q p (s i) =
      ∑ b : Bool, ENNReal.ofReal (side p b) * law P Q b (s i) := by
    rw [Fintype.sum_bool, add_comm]
    simp [mix,side,law]
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs),tsum_fintype]
  simp_rw [each]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,Finset.prod_mul_distrib,← side_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => hside _)]

def read (x : Word n) (w : U × Bank E) := (w.1,pick x w.2)
theorem read_meas (x : Word n) : Measurable (read (U:=U) (E:=E) x) :=
  measurable_fst.prodMk ((pick_meas _).comp measurable_snd)

variable (η : Measure U) [IsProbabilityMeasure η]

instance base_prob (n : ℕ) : IsProbabilityMeasure (base η P n) := by
  unfold base
  infer_instance
def seeds (η : Measure U) (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :=
  η.prod (bank P Q)
instance seeds_prob : IsProbabilityMeasure (seeds η P Q) := by
  unfold seeds
  infer_instance

theorem base_eq (hp : p ∈ unit) (n : ℕ) : base η (mix P Q p) n =
    Measure.sum (fun x : Word n =>
      ENNReal.ofReal (factor p n x) • (seeds η P Q).map (read x)) := by
  have := mix_prob P Q hp
  apply Measure.prod_eq
  intro s t hs ht
  rw [mix_pi P Q hp,Measure.sum_apply _ ht,Measure.sum_apply _ (hs.prod ht),
    tsum_fintype,tsum_fintype,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have eq : (seeds η P Q).map (read x) = η.prod (Measure.pi (fun i => law P Q (x i))) := by
    have h := Measure.map_prod_map η (bank P Q) measurable_id (pick_meas x)
    rw [Measure.map_id,pick_law] at h
    exact h.symm
  rw [eq,Measure.smul_apply,Measure.smul_apply,Measure.prod_prod,
    smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem base_integral (hp : p ∈ unit) {s : Set (U × Path E n)} (hs : MeasurableSet s)
    {f : U × Path E n → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f s (base η (mix P Q p) n)) :
    (∫ y in s, f y ∂base η (mix P Q p) n) =
    ∑ x : Word n, factor p n x *
       ∫ w in read x ⁻¹' s, f (read x w) ∂seeds η P Q := by
  unfold IntegrableOn at hi
  rw [base_eq P Q η hp,Measure.restrict_sum] at hi ⊢ <;> try exact hs
  rw [integral_sum_measure hi,tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (factor_nonneg hp n x),
      smul_eq_mul,setIntegral_map hs hf.aestronglyMeasurable (read_meas x).aemeasurable]

theorem base_mass (hp : p ∈ unit) {s : Set (U × Path E n)} (hs : MeasurableSet s) :
    (base η (mix P Q p) n).real s =
    ∑ x : Word n, (seeds η P Q).real (read x ⁻¹' s) * factor p n x := by
  have := mix_prob P Q hp
  have a := base_integral P Q η hp hs (f:=fun _ => 1) measurable_const
    (integrable_const _)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at a
  exact a.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
end
end LineMix

end

/-! ## LineExperiment -/
section
/-! A design may inspect the full observed prefix and its recorded random seed
    at every stage, starting at length zero. Prefixes are newest first. -/
namespace LineExperiment
open MeasureTheory LineMix RecordRisk BernoulliTree
noncomputable section



variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {n : ℕ} {p B : ℝ}

theorem past_meas : Measurable (past (U:=U) (E:=E) (n:=n)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply i.succ).comp measurable_snd)

variable (D : Design U E) (T : Action U E)

theorem reach_meas (n : ℕ) : MeasurableSet (reach D n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact past_meas (ih.inter (D.meas n))

theorem stop_meas (n : ℕ) : MeasurableSet (stop D n) :=
  (reach_meas D n).diff (D.meas n)

def binary : Seeded.Rule (U × Bank E) where
  go n x := read x ⁻¹' D.go n
  meas n x := read_meas x (D.meas n)

theorem binary_reach (x : Word n) : Seeded.reach (binary D) n x = read x ⁻¹' reach D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Seeded.reach,reach,ih]
    ext w
    simp only [binary,Set.mem_inter_iff,Set.mem_preimage,past,LineMix.read,pick_tail]

theorem binary_stop (x : Word n) : Seeded.stop (binary D) n x = read x ⁻¹' stop D n := by
  rw [Seeded.stop,binary_reach]
  rfl

def action : FullRisk.Estimate (U × Bank E) where
  val i w := T.val (number i).1 (read (number i).2 w)
  meas _ := (T.meas _).comp (read_meas _)
  bd _ _ := T.bd _ _

variable (η : Measure U) [IsProbabilityMeasure η]
variable (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]


theorem spend_eq (hp : p ∈ unit) (N : ℕ) :
    spend D η (mix P Q p) N =
    ∑ n ∈ Finset.range N, ∑ x : Word (n+1),
      (seeds η P Q).real (Seeded.reach (binary D) (n+1) x) * factor p (n+1) x := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [base_mass P Q η hp (reach_meas D (n+1))]
  simp only [binary_reach]

theorem within_iff :
    (∀ p ∈ unit, ∀ N, spend D η (mix P Q p) N ≤ B) ↔
      Seeded.Within (seeds η P Q) (binary D) B := by
  constructor
  · intro h p hp N
    rw [← spend_eq D η P Q hp]
    exact h p hp N
  · intro h p hp N
    rw [spend_eq D η P Q hp]
    exact h p hp N

theorem mass_eq (hp : p ∈ unit) (n : ℕ) :
    mass D η (mix P Q p) n =
      FullRisk.lengthMass (seeds η P Q) (binary D) p n := by
  rw [mass,base_mass P Q η hp (stop_meas D n)]
  simp only [FullRisk.lengthMass,binary_stop]

theorem loss_eq (hp : p ∈ unit) (n : ℕ) :
    loss D T η (mix P Q p) p n =
    ∑ x : Word n, FullRisk.term (seeds η P Q) (binary D) (action T) p
      (number.symm ⟨n,x⟩) := by
  have := mix_prob P Q hp
  have hi := SeedLoss.loss_int (base η (mix P Q p) n) (stop D n) (T.meas n) (T.bd n) p
  rw [loss,base_integral P Q η hp (stop_meas D n) (f := fun y => (T.val n y - p)^2)
    (((T.meas n).sub measurable_const).pow_const (2:ℕ)) hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [FullRisk.term,FullRisk.lik,FullRisk.cell,action,binary_stop]
  rw [Equiv.apply_symm_apply]

theorem rows_iff {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) {L : ℝ} :
    HasSum (fun n => ∑ x : Word n, f (number.symm ⟨n,x⟩)) L ↔ HasSum f L := by
  let g := fun i : Record => f (number.symm i)
  rw [← (show HasSum g L ↔ HasSum f L from number.symm.hasSum_iff)]
  constructor
  · exact collect (f:=g) (fun _ => h _)
  · intro hs
    have a : Summable g := hs.summable
    have b := (summable_sigma_of_nonneg (f:=g) (fun _ => h _)).mp a
    have e : (∑' i, g i) = L := hs.tsum_eq
    rw [a.tsum_sigma] at e
    have t := b.2.hasSum_iff.mpr e
    simpa only [tsum_fintype,g] using t

theorem risk_iff (hp : p ∈ unit) {L : ℝ} :
    HasSum (loss D T η (mix P Q p) p) L ↔
      HasSum (FullRisk.term (seeds η P Q) (binary D) (action T) p) L := by
  have eq := funext (loss_eq D T η P Q hp)
  rw [eq]
  apply rows_iff
  exact fun _ => mul_nonneg (factor_nonneg hp _ _) (integral_nonneg fun _ => sq_nonneg _)

theorem risk_eq (h : Seeded.Within (seeds η P Q) (binary D) B) (hp : p ∈ unit) :
    HasSum (loss D T η (mix P Q p) p)
      (∫ z, (FullLaw.action (action T) z - p)^2 ∂FullLaw.law (seeds η P Q) (binary D) p) :=
  (risk_iff D T η P Q hp).mpr (FullLaw.expected _ _ h _ hp)
end
end LineExperiment

end

/-! ## LineModel -/
section
/-! A family of observation laws covered by complete binary mixture lines.
    All actions in the infimum are measurable and take values in [0,1]. -/
namespace LineModel
open MeasureTheory LineMix LineExperiment RecordRisk
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U] {B p R : ℝ}


variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]
variable (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]


theorem parameter : P.real M.A ∈ unit := by
  refine ⟨measureReal_nonneg,?_⟩
  exact (measureReal_mono (μ:=P) (Set.subset_univ M.A)).trans_eq probReal_univ

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem endpoint (h₀ : P M.A = 0) (h₁ : Q M.A = 1) (hp : p ∈ unit) :
    (mix P Q p).real M.A = p := by
  simp [mix,measureReal_def,h₀,h₁,ENNReal.toReal_ofReal hp.1]

theorem restrict_budget (H : Within M D η B) (hc : ∀ t ∈ unit, mix P Q t ∈ M.laws) :
    Seeded.Within (seeds η P Q) (binary D) B :=
  (within_iff D η P Q).mp fun t ht => H _ (hc t ht)

theorem count_eq (hp : p ∈ unit) (n : ℕ) :
    (FullRisk.red (seeds η P Q) (binary D)).count p n = mass D η (mix P Q p) n :=
  (FullRisk.lengthLaw _ _ _ _).trans (mass_eq D η P Q hp n).symm

theorem terminates (H : Within M D η B) {S : Measure E} (hS : S ∈ M.laws) :
    HasSum (mass D η S) 1 ∧ ∃ L ≤ B, HasSum (fun n => mass D η S n * n) L := by
  have := M.prob S hS
  obtain ⟨P,Q,hP,hQ,_,_,hc,he⟩ := M.cover S hS
  have hf := TreePlan.feasible (Seeded.within_agg (restrict_budget M D η P Q H hc))
  have hs := parameter M S
  have e : (FullRisk.red (seeds η P Q) (binary D)).count (S.real M.A) = mass D η S :=
    (funext (count_eq D η P Q hs)).trans (congrArg (mass D η) he.symm)
  rw [← e]
  obtain ⟨L,hL,ha⟩ := hf.budget _ hs
  exact ⟨normalized hf hs,L,hL,by_length _ (f:=fun n => (n:ℝ)) ha⟩

def zeroAction : Action U E where
  val _ _ := 0
  meas _ := measurable_const
  bd _ _ := ⟨le_rfl,zero_le_one⟩

theorem inhabited (H : Within M D η B) : (levels M D η).Nonempty := by
  refine ⟨1,zeroAction,?_⟩
  intro S hS
  have := M.prob S hS
  have hp := parameter M S
  refine ⟨_,?_,((terminates M D η H hS).1.mul_right ((0-S.real M.A)^2)).congr_fun ?_⟩
  · nlinarith [hp.1,hp.2]
  · intro n
    simp only [loss,zeroAction,SeedLoss.const_loss,mass]

theorem restrict_upper (h₀ : P M.A = 0) (h₁ : Q M.A = 1)
    (hc : ∀ t ∈ unit, mix P Q t ∈ M.laws) {T : Action U E} (h : upper M D η T R) :
    FullRisk.upper (seeds η P Q) (binary D) (action T) R := by
  intro p hp
  obtain ⟨L,hL,hs⟩ := h _ (hc p hp)
  rw [endpoint M P Q h₀ h₁ hp] at hs
  exact ⟨L,hL,(risk_iff D T η P Q hp).mp hs⟩

theorem compare (H : Within M D η B) (h₀ : P M.A = 0) (h₁ : Q M.A = 1)
    (hc : ∀ t ∈ unit, mix P Q t ∈ M.laws) :
    Ordinary.minimaxRisk (FullRisk.red (seeds η P Q) (binary D)) ≤ risk M D η := by
  apply le_csInf (inhabited M D η H)
  rintro R ⟨T,h⟩
  exact csInf_le (Ordinary.bounded _) ⟨_,FullRisk.compress _ _ _ (restrict_upper M D η P Q h₀ h₁ hc h)⟩

theorem compare_full (H : Within M D η B) (h₀ : P M.A = 0) (h₁ : Q M.A = 1)
    (hc : ∀ t ∈ unit, mix P Q t ∈ M.laws) :
    FullLaw.riskValue (seeds η P Q) (binary D) ≤ risk M D η := by
  rw [FullLaw.value_eq _ _ (restrict_budget M D η P Q H hc),FullRisk.same_risk]
  exact compare M D η P Q H h₀ h₁ hc

theorem restrict_adjacent {u : Benchmark.Budget} (ha : adjacent M D η u)
    (hc : ∀ t ∈ unit, mix P Q t ∈ M.laws) :
    LowerComplete.Counts (FullRisk.red (seeds η P Q) (binary D)) u.r u.B := by
  intro p hp
  simp only [count_eq D η P Q hp]
  exact ha _ (hc p hp)
end
end LineModel

end

/-! ## LineAction -/
section
/-! The same action must work on every line. The line endpoints are used
    only in the proof. The design and the action never inspect their laws. -/
namespace LineAction
open MeasureTheory LineMix LineExperiment LineModel RecordRisk BernoulliTree
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {n : ℕ} {p V B : ℝ} (M : Model E) (D : Design U E)
variable (η : Measure U) [IsProbabilityMeasure η]
variable (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open scoped Classical in
def bit (y : E) : Bool := if y ∈ M.A then true else false
def bits (y : Path E n) : Word n := fun i => bit M (y i)

theorem bit_meas : Measurable (bit M) := by
  classical
  exact Measurable.ite M.measurable measurable_const measurable_const

theorem bits_meas : Measurable (bits (n:=n) M) :=
  Measurable.of_eval fun i => (bit_meas M).comp (measurable_pi_apply i)

theorem recover (h₀ : P M.A = 0) (h₁ : Q M.A = 1) (x : Word n) :
    ∀ᵐ w ∂seeds η P Q, bits M (pick x w.2) = x := by
  let s := fun i : Fin n => if x i then M.A else M.Aᶜ
  have hs (i : Fin n) : MeasurableSet (s i) := by
    unfold s
    split
    · exact M.measurable
    · exact M.measurable.compl
  have one (i : Fin n) : law P Q (x i) (s i) = 1 := by
    unfold s law
    split
    · exact h₁
    · rw [measure_compl M.measurable (measure_ne_top _ _),measure_univ,h₀,tsub_zero]
  have hset : (Set.univ : Set U) ×ˢ (pick x ⁻¹' Set.pi Set.univ s) ∈ ae (seeds η P Q) := by
    rw [mem_ae_iff_prob_eq_one
      (MeasurableSet.univ.prod (pick_meas x (MeasurableSet.univ_pi hs))),seeds,Measure.prod_prod,
      measure_univ,one_mul,← Measure.map_apply (pick_meas x) (MeasurableSet.univ_pi hs),
      pick_law,Measure.pi_pi]
    exact Finset.prod_eq_one (fun i _ => one i)
  filter_upwards [hset] with w hw
  funext i
  have a : pick x w.2 i ∈ s i := hw.2 i (Set.mem_univ _)
  unfold bits bit
  unfold s at a
  split at a
  · rename_i hi
    simp [hi,a]
  · rename_i hi
    simp [hi,show pick x w.2 i ∉ M.A from a]

def decoded (T : ℕ → ℝ) : Action U E where
  val n y := (FullRisk.constEst (Ω:=Unit) T).val (number.symm ⟨n,bits M y.2⟩) ()
  meas n := by
    let f := fun x : Word n => (FullRisk.constEst (Ω:=Unit) T).val (number.symm ⟨n,x⟩) ()
    exact (measurable_of_countable f).comp ((bits_meas M).comp measurable_snd)
  bd _ _ := (FullRisk.constEst (Ω:=Unit) T).bd _ ()

theorem term_eq (h₀ : P M.A = 0) (h₁ : Q M.A = 1) (T : ℕ → ℝ) (p : ℝ) (i : ℕ) :
    FullRisk.term (seeds η P Q) (binary D) (action (decoded M T)) p i =
    FullRisk.term (seeds η P Q) (binary D) (FullRisk.constEst T) p i := by
  unfold FullRisk.term
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (recover M η P Q h₀ h₁ (number i).2)] with w hw
  simp only [action,decoded,LineMix.read,hw,FullRisk.constEst]
  rw [Sigma.eta,Equiv.symm_apply_apply]

theorem attain {u : Benchmark.Budget} (T : ℕ → ℝ) (H : LineModel.Within M D η u.B)
    (hcA : adjacent M D η u)
    (ha : ∀ (d : Rule), RecordRisk.Feasible (TreePlan.plan d) u.B →
       LowerComplete.Counts (TreePlan.plan d) u.r u.B →
       Ordinary.RiskLE (TreePlan.plan d) T V) :
    LineModel.upper M D η (decoded M T) V := by
  intro S hS
  have := M.prob S hS
  obtain ⟨P,Q,hP,hQ,h₀,h₁,hc,he⟩ := M.cover S hS
  have h := restrict_budget M D η P Q H hc
  have hr := ha _ (TreePlan.feasible (Seeded.within_agg h)) (restrict_adjacent M D η P Q hcA hc)
  obtain ⟨L,hL,hs⟩ := FullRisk.lift (seeds η P Q) (binary D) T hr _ (parameter M S)
  refine ⟨L,hL,?_⟩
  have E := (risk_iff D (decoded M T) η P Q (parameter M S) (L:=L)).mpr
    (hs.congr_fun fun i => term_eq M D η P Q h₀ h₁ T _ i)
  rwa [← he] at E

def signed (g : ℕ → ℕ → ℝ) (i : ℕ) :=
  g (number i).1 (yes (number i).1 (number i).2)

theorem universal {u : Benchmark.Budget} (hv : CorePaper.formula u V) :
    ∃ T : ℕ → ℝ, ∀ d : Rule, Feasible (TreePlan.plan d) u.B →
      LowerComplete.Counts (TreePlan.plan d) u.r u.B → Ordinary.RiskLE (TreePlan.plan d) T V := by
  rcases hv with ⟨hi,he⟩|⟨_,c,hc,he,_,hv⟩
  · have hr : u.r = 0 := by
      have e : (u.r:ℝ) < 1 := by linarith [u.low]
      have : u.r < 1 := by exact_mod_cast e
      omega
    refine ⟨fun i => (signed SmallBudget.pick i + 1)/2,fun d H hl => Ordinary.from_signed ?_⟩
    rw [hr] at hl
    rw [he,show 4*((1-u.B)/4) = 1-u.B by ring]
    have e : signed SmallBudget.pick = SmallBudget.decide (TreePlan.plan d) := by
      funext i
      rw [SmallBudget.decide,TreePlan.plan_length]
      rfl
    rw [e]
    exact SmallBudget.achieve H hl hi
  · let g := fun n j : ℕ => (2*(j:ℝ)-n)/(n+c)
    refine ⟨fun i => (signed g i + 1)/2,fun d H hl => Ordinary.from_signed ?_⟩
    rw [hv,show 4*(BayesSum.value u.r u.B c / 4) = BayesSum.value u.r u.B c by ring]
    have e : signed g = UpperComplete.est (TreePlan.plan d) c := by
      funext i
      rw [UpperComplete.est,TreePlan.plan_length]
      rfl
    rw [e]
    exact UpperComplete.achieve H hc he hl
end
end LineAction

end

/-! ## LineMain -/
section
/-! Minimax comparison, exact equality and stability under the line condition. -/
namespace LineMain
open MeasureTheory LineMix LineExperiment LineModel LineAction RecordRisk Benchmark
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]

theorem main (u : Budget) :
    ∃ V K : ℝ, CorePaper.formula u V ∧ 0 ≤ K ∧ Ordinary.minimaxRisk (Ordinary.canon u) = V ∧
    ∀ D : Design U E, Within M D η u.B →
      V ≤ risk M D η ∧
      (risk M D η = V ↔ adjacent M D η u) ∧
      (risk M D η = V → ∃ T, upper M D η T V) ∧
      (∀ ε, risk M D η ≤ V + ε → ∀ S ∈ M.laws,
        |mass D η S u.r - ((u.r:ℝ)+1-u.B)| ≤ 8*K*ε ∧
        |mass D η S (u.r+1) - (u.B-u.r)| ≤ 8*K*ε) := by
  obtain ⟨V,K,hv,hK,_,_,he,h⟩ := Ordinary.main u
  refine ⟨V,K,hv,hK,he,?_⟩
  intro D H
  have lb (R : ℝ) (hr : R ∈ levels M D η) : V ≤ R := by
    obtain ⟨S,hS⟩ := M.populated
    obtain ⟨P,Q,hP,hQ,h₀,h₁,hc,_⟩ := M.cover S hS
    obtain ⟨T,ht⟩ := hr
    have F : Feasible (FullRisk.red (seeds η P Q) (binary D)) u.B := TreePlan.feasible (Seeded.within_agg (restrict_budget M D η P Q H hc))
    have ht' := restrict_upper M D η P Q h₀ h₁ hc ht
    exact (h _ F).1.trans (csInf_le (Ordinary.bounded _)
      ⟨_,FullRisk.compress _ _ _ ht'⟩)
  have hvD : V ≤ risk M D η := le_csInf (inhabited M D η H) lb
  have need (e : risk M D η = V) : adjacent M D η u := by
    intro S hS
    have := M.prob S hS
    obtain ⟨P,Q,hP,hQ,h₀,h₁,hc,heS⟩ := M.cover S hS
    have F : Feasible (FullRisk.red (seeds η P Q) (binary D)) u.B := TreePlan.feasible (Seeded.within_agg (restrict_budget M D η P Q H hc))
    have a := h _ F
    have eq := le_antisymm ((LineModel.compare M D η P Q H h₀ h₁ hc).trans_eq e) a.1
    have z := a.2.1.mp eq _ (parameter M S)
    simp only [count_eq D η P Q (parameter M S),← heS] at z
    exact z
  have suff (ha : adjacent M D η u) : V ∈ levels M D η := by
    obtain ⟨T,hT⟩ := universal hv
    exact ⟨_,attain M D η T H ha hT⟩
  refine ⟨hvD,⟨need,fun ha => le_antisymm
    (csInf_le (show BddBelow (levels M D η) from ⟨V,fun {x} => lb x⟩) (suff ha)) hvD⟩,
    fun e => suff (need e),?_⟩
  intro ε hε S hS
  have := M.prob S hS
  obtain ⟨P,Q,hP,hQ,h₀,h₁,hc,heS⟩ := M.cover S hS
  have F : Feasible (FullRisk.red (seeds η P Q) (binary D)) u.B := TreePlan.feasible (Seeded.within_agg (restrict_budget M D η P Q H hc))
  have a := (h _ F).2.2.2 ε ((LineModel.compare M D η P Q H h₀ h₁ hc).trans hε)
    _ (parameter M S)
  simp only [count_eq D η P Q (parameter M S),← heS] at a
  exact a

theorem integer {r : ℕ} {ε : ℝ} (H : Within M D η ((r:ℝ)+1))
    (h : risk M D η ≤ 1/(4*(1+IntegerComplete.root r)^2)+ε) :
    ∀ S ∈ M.laws, |mass D η S (r+1)-1| ≤
      2 * IntegerMass.bound r (IntegerComplete.root r) ε := by
  intro S hS
  have := M.prob S hS
  obtain ⟨P,Q,hP,hQ,h₀,h₁,hc,he⟩ := M.cover S hS
  have a := FullInteger.integer (r:=r) (restrict_budget M D η P Q H hc)
    ((compare_full M D η P Q H h₀ h₁ hc).trans h) _ (parameter M S)
  rwa [← mass_eq D η P Q (parameter M S),← he] at a

theorem four {ε : ℝ} (H : Within M D η 4) (h : risk M D η ≤ 1/36+ε) :
    ∀ S ∈ M.laws, |mass D η S 4-1| ≤ 6300*ε := by
  intro S hS
  have := M.prob S hS
  obtain ⟨P,Q,hP,hQ,h₀,h₁,hc,he⟩ := M.cover S hS
  have a := FullInteger.four (restrict_budget M D η P Q H hc)
    ((compare_full M D η P Q H h₀ h₁ hc).trans h) _ (parameter M S)
  rwa [← mass_eq D η P Q (parameter M S),← he] at a
end
end LineMain

end

/-! ## LineBenchmark -/
section
/-! The comparator is an experiment on the original observation space.
    A single independent Boolean seed chooses the length before observation. -/
namespace LineBenchmark
open MeasureTheory LineMix LineExperiment LineModel RecordRisk Benchmark
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable (u : Budget) (M : Model E) (P : Measure E) [IsProbabilityMeasure P]

instance coin_prob : IsProbabilityMeasure (coin u) :=
  mix_prob _ _ ⟨sub_nonneg.mpr u.low.le,by linarith [u.high]⟩


theorem reach_fixed (n : ℕ) : reach (design (E:=E) u) n = {y | n ≤ fixed u y.1} := by
  induction n with
  | zero => ext; simp [reach]
  | succ n ih =>
    rw [reach,ih]
    ext y
    simp only [Set.mem_preimage,Set.mem_inter_iff,Set.mem_ofPred_eq,design,past]
    omega

theorem stop_fixed (n : ℕ) : stop (design (E:=E) u) n = {y | n = fixed u y.1} := by
  rw [stop,reach_fixed]
  ext y
  simp only [Set.mem_sdiff,Set.mem_ofPred_eq,design]
  omega

theorem rectangle (s : Set Bool) (n : ℕ) :
    (base (coin u) P n).real {y | y.1 ∈ s} = (coin u).real s := by
  have e : {y : Bool × Path E n | y.1 ∈ s} = s ×ˢ Set.univ := by ext; simp
  rw [e,measureReal_def,base,Measure.prod_prod,measure_univ,mul_one,measureReal_def]

theorem one : (coin u).real {true} = u.B-u.r := by
  have h : 0 ≤ u.B-u.r := sub_nonneg.mpr u.low.le
  simp [coin,mix,measureReal_def,ENNReal.toReal_ofReal h]

theorem zero : (coin u).real {false} = (u.r:ℝ)+1-u.B := by
  have h : 0 ≤ 1-(u.B-u.r) := by linarith [u.high]
  simp [coin,mix,measureReal_def,ENNReal.toReal_ofReal h]
  ring

theorem survival (n : ℕ) : (base (coin u) P (n+1)).real (reach (design u) (n+1)) =
    delay u n := by
  rw [reach_fixed]
  refine (rectangle u P {b | n+1 ≤ fixed u b} (n+1)).trans ?_
  unfold delay
  split
  · rw [show {b | n+1 ≤ fixed u b} = Set.univ from by
      ext b;cases b <;> simp [fixed] <;> omega,probReal_univ]
  split
  · rw [show {b | n+1 ≤ fixed u b} = {true} from by
      ext b;cases b <;> simp [fixed] <;> omega,one]
  · rw [show {b | n+1 ≤ fixed u b} = ∅ from by
      ext b;cases b <;> simp [fixed] <;> omega,measureReal_empty]

theorem affordable : Within M (design u) (coin u) u.B := by
  intro S hS N
  have := M.prob S hS
  have h := Benchmark.feasible u 0 (by constructor <;> norm_num) N
  simp only [BernoulliTree.cost,survive] at h
  simpa only [spend,survival] using h

theorem counts : adjacent M (design u) (coin u) u := by
  intro S hS
  have := M.prob S hS
  have a (n : ℕ) : mass (design u) (coin u) S n = (coin u).real {b | n = fixed u b} := by
    rw [mass,stop_fixed]
    exact rectangle u S {b | n = fixed u b} n
  simp only [a]
  refine ⟨?_,?_,?_⟩
  · rw [show {b | u.r = fixed u b} = {false} from by
      ext b;cases b <;> simp [fixed],zero]
  · rw [show {b | u.r+1 = fixed u b} = {true} from by
      ext b;cases b <;> simp [fixed],one]
  · intro n h₁ h₂
    rw [show {b | n = fixed u b} = ∅ from by
      ext b;cases b <;> simp [fixed,h₁,h₂],measureReal_empty]

theorem optimal :
    risk M (design u) (coin u) = Ordinary.minimaxRisk (Ordinary.canon u) := by
  obtain ⟨_,_,_,_,e,h⟩ := LineMain.main M (coin u) u
  exact ((h _ (affordable u M)).2.1.mpr (counts u M)).trans e.symm

theorem theorem_one (η : Measure U) [IsProbabilityMeasure η] :
    CorePaper.formula u (risk M (design u) (coin u)) ∧
    Within M (design u) (coin u) u.B ∧
    ∀ D : Design U E, Within M D η u.B →
      risk M (design u) (coin u) ≤ risk M D η ∧
      (risk M D η = risk M (design u) (coin u) ↔ adjacent M D η u) ∧
      (adjacent M D η u → ∃ T, upper M D η T (risk M (design u) (coin u))) := by
  obtain ⟨V,_,hv,_,e,h⟩ := LineMain.main M η u
  rw [optimal,e]
  refine ⟨hv,affordable u M,fun D H => ?_⟩
  obtain ⟨lb,eq,att,_⟩ := h D H
  exact ⟨lb,eq,fun a => att (eq.mpr a)⟩
end
end LineBenchmark

end
