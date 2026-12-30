module

public import RiskModel
public import EventRisk
public import Recovery
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Rectangles

@[expose] public section

/-! ## Polarized -/
section

/-!
The polarization argument of §6. The n labels refer to positions,
not necessarily distinct values. Signed summands are REAL, never
truncated differences. The label set J indexes the equal mixture
of point masses, or of arbitrary laws after taking products.
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace Polarized
variable {n : ℕ}

abbrev Label (n : ℕ) := Fin n
abbrev Word (n : ℕ) := Label n → Label n

/-- Unnormalized expectation over n independent draws of labels in J. -/
def total (g : Word n → ℝ) (J : Finset (Fin n)) :=
  ∑ f : Word n, if ∀ i, f i ∈ J then g f else 0

def missed (f : Word n) : Finset (Fin n) := (univ.image f)ᶜ

theorem allowed (f : Word n) (S : Finset (Fin n)) :
    (∀ i, f i ∈ Sᶜ) ↔ S ⊆ missed f := by
  constructor
  · intro h x hx
    apply mem_compl.mpr
    intro hin
    obtain ⟨j,_,rfl⟩ := mem_image.mp hin
    exact mem_compl.mp (h j) hx
  · intro h i
    exact mem_compl.mpr fun hi => mem_compl.mp (h hi) (mem_image_of_mem _ (mem_univ i))

theorem missed_iff (f : Word n) : missed f = ∅ ↔ Function.Surjective f := by
  simp [missed,Finset.ext_iff, Function.Surjective]

theorem cancel (f : Word n) :
    (∑ S : Finset (Fin n), if ∀ i, f i ∈ Sᶜ then (-1:ℝ)^S.card else 0) =
     if missed f = ∅ then 1 else 0 := by
  rw [← sum_filter]
  have e : univ.filter (fun S : Finset (Fin n) => ∀ i, f i ∈ Sᶜ) = (missed f).powerset := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_powerset]
    exact allowed f S
  rw [e]
  exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x:=missed f))

theorem perm_count (g : Word n → ℝ) :
    (∑ f : Word n, if missed f = ∅ then g f else 0) =
    ∑ σ : Equiv.Perm (Fin n), g σ := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun σ _ => (σ : Word n)) ?_ ?_ ?_ ?_
  · intro σ _
    exact mem_filter.mpr ⟨mem_univ _,(missed_iff _).mpr σ.surjective⟩
  · intro a _ b _ h
    exact Equiv.coe_fn_injective h
  · intro f hf
    have hs := (missed_iff _).mp (mem_filter.mp hf).2
    have hb := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs,rfl⟩
    exact ⟨Equiv.ofBijective f hb,mem_univ _,rfl⟩
  · intro _ _
    rfl

theorem signed_total (g : Word n → ℝ) :
    (∑ S : Finset (Fin n), (-1:ℝ)^S.card * total g Sᶜ) =
    ∑ σ : Equiv.Perm (Fin n), g σ := by
  unfold total
  simp_rw [mul_sum]
  rw [sum_comm, ← perm_count]
  refine sum_congr rfl ?_
  intro f _
  have h := congrArg (fun a : ℝ => a*g f) (cancel f)
  simp only [sum_mul,ite_mul,zero_mul,one_mul] at h
  simp only [mul_ite,mul_zero]
  exact h

theorem all_positions (g : Word n → ℝ) (v : ℝ) (perm : ∀ σ : Equiv.Perm (Fin n), g σ = v) :
    (∑ J : Finset (Fin n), (-1:ℝ)^(n-J.card) * total g J) = n.factorial * v := by
  let e : Equiv.Perm (Finset (Fin n)) :=
    ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  have h := (Equiv.sum_comp e (fun S => (-1:ℝ)^S.card * total g Sᶜ)).trans (signed_total g)
  simp only [e,Equiv.coe_fn_mk,compl_compl,card_compl,Fintype.card_fin,perm,
    sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] at h
  exact h



theorem A_zero : A 0 = 1 := by norm_num [A]

theorem A_as_sum (n : ℕ) :
    A n = (∑ J : Finset (Fin n), (J.card:ℝ)^n) / n.factorial := by
  have h := sum_powerset_apply_card (x:=(univ : Finset (Fin n))) (fun j => (j:ℝ)^n)
  rw [powerset_univ,card_univ,Fintype.card_fin] at h
  simp only [nsmul_eq_mul] at h
  rw [h]
  rfl

theorem bound (g : Word n → ℝ) (v e : ℝ) (perm : ∀ σ : Equiv.Perm (Fin n), g σ = v)
    (diag : ∀ J, |total g J| ≤ (J.card:ℝ)^n * e) : |v| ≤ A n * e := by
  have ha : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := abs_sum_le_sum_abs
    (fun J : Finset (Fin n) => (-1:ℝ)^(n-J.card) * total g J) univ
  rw [all_positions g v perm, abs_mul, abs_of_pos ha] at h
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  have he := h.trans (sum_le_sum (fun J _ => diag J))
  rw [← sum_mul] at he
  rw [A_as_sum,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
  exact he


theorem word_sum (g : Word n → ℝ) (J : Finset (Fin n)) :
    total g J = ∑ f : (Fin n → J), g (fun i => f i) := by
  unfold total
  rw [← sum_filter]
  symm
  refine sum_bij (fun f _ i => (f i).val) ?_ ?_ ?_ ?_
  · intro f _
    exact mem_filter.mpr ⟨mem_univ _,fun i => (f i).property⟩
  · intro f _ g _ h
    exact funext fun i => Subtype.ext (congrFun h i)
  · intro f hf
    exact ⟨fun i => ⟨f i,(mem_filter.mp hf).2 i⟩,mem_univ _,rfl⟩
  · intro _ _
    rfl

theorem centered_total (g : Word n → ℝ) (J : Finset (Fin n)) (ω : ℝ) :
    total (fun f => g f - ω) J = total g J - (J.card:ℝ)^n * ω := by
  rw [word_sum,word_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul, Nat.cast_pow]

def Diagonal (g : Word n → ℝ) (ω e : ℝ) : Prop :=
  ∀ J : Finset (Fin n), 0 < (J.card:ℝ)^n → |total g J / (J.card:ℝ)^n - ω| ≤ e

theorem diagonal_bound (g : Word n → ℝ) (v ω e : ℝ)
    (perm : ∀ σ : Equiv.Perm (Fin n), g σ = v) (diag : Diagonal g ω e) :
    |v-ω| ≤ A n * e := by
  refine bound (fun f => g f - ω) (v-ω) e (fun σ => congrArg (fun k => k - ω) (perm σ)) ?_
  intro J
  by_cases h : 0 < (J.card:ℝ)^n
  · have he := diag J h
    rw [div_sub' h.ne', abs_div, abs_of_pos h, div_le_iff₀ h,mul_comm e] at he
    rw [centered_total]
    exact he
  · have hz : (J.card:ℝ)^n = 0 := le_antisymm (le_of_not_gt h) (by positivity)
    have h0 : Fintype.card (Fin n → J) = 0 := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact_mod_cast hz
    have hnil : (univ : Finset (Fin n → J)) = ∅ := card_eq_zero.mp h0
    rw [word_sum,hnil,sum_empty,abs_zero,hz,zero_mul]


def guarantee (e C : ℝ) := ENNReal.ofReal (1-e*C)

theorem guarantee_le {C e : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e) : guarantee e C ≤ 1 := by
  have h : 1-e*C ≤ 1 := sub_le_self _ (mul_nonneg he hc)
  simpa [guarantee] using ENNReal.ofReal_le_ofReal h

theorem enough {C e : ℝ} {ω b : ℝ≥0∞} (g : Word n → ℝ) (he : 0 ≤ e)
    (hf : ω ≠ ∞) (hA : A n ≤ C * ω.toReal)
    (sym : ∀ σ : Equiv.Perm (Fin n), g σ = b.toReal) (diag : Diagonal g ω.toReal e) :
    guarantee e C * ω ≤ b := by
  have h := diagonal_bound g _ _ _ sym diag
  have he' := h.trans (mul_le_mul_of_nonneg_right hA he)
  have hh : (1-e*C)*ω.toReal ≤ b.toReal := by
    linarith only [(abs_le.mp he').1]
  by_cases hz : 0 ≤ 1-e*C
  · have a := (ENNReal.ofReal_le_ofReal hh).trans ENNReal.ofReal_toReal_le
    rw [ENNReal.ofReal_mul hz, ENNReal.ofReal_toReal hf] at a
    exact a
  · rw [guarantee, ENNReal.ofReal_of_nonpos (le_of_not_ge hz),zero_mul]
    exact zero_le

def LocalTest {X : Type*} (len : X → ℕ) (o b : X → ℝ≥0∞)
    (C e : ℝ) (x : X) : Prop :=
  o x ≠ 0 →
  o x ≠ ∞ ∧ A (len x) ≤ C*(o x).toReal ∧
  ∃ g : Word (len x) → ℝ, (∀ σ : Equiv.Perm (Fin (len x)), g σ = (b x).toReal) ∧
    Diagonal g (o x).toReal e

theorem local_suffices {X : Type*} {len : X → ℕ} {o b : X → ℝ≥0∞}
    {C e : ℝ} {x : X} (he : 0 ≤ e) (test : LocalTest len o b C e x) :
    guarantee e C * o x ≤ b x := by
  by_cases h : o x = 0
  · rw [h,mul_zero]; exact zero_le
  obtain ⟨ht,hA,g,perm,diag⟩ := test h
  exact enough g he ht hA perm diag

open Recovery
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

theorem recover (η : Measure W) [IsProbabilityMeasure η] (γ : Measure X) [SFinite γ]
    {τ : W × X → W × X} (hτ : Measurable τ) (hi : Function.Involutive τ)
    (hp : (η.prod γ).map τ = η.prod γ) {d : W × X → ℝ≥0∞} (hd : Measurable d)
    (hd' : ∀ p, d p ≤ 1) (p₀ : W × X) (len : X → ℕ)
    {o : X → ℝ≥0∞} (ho : Measurable o) (hc : Measurable (fun x => (len x : ℝ≥0∞)))
    {C e : ℝ} {B : ℝ≥0∞} (hC : 0 ≤ C) (he : 0 ≤ e) (hB : B ≠ ∞)
    (test : ∀ᵐ x ∂γ, LocalTest len o (density η (d ∘ τ)) C e x)
    (hr : IsProbabilityMeasure ((η.prod γ).withDensity d))
    (ht : IsProbabilityMeasure (γ.withDensity o))
    (rc : (∫⁻ p, (len (τ p).2 : ℝ≥0∞) ∂(η.prod γ).withDensity d) ≤ B)
    (tc : (∫⁻ x, (len x : ℝ≥0∞) ∂γ.withDensity o) = B) :
    let s := guarantee e C
    let D := (η.prod γ).withDensity d
    let T := γ.withDensity o
    let K := draw η τ d o s
    let L := undo η τ d p₀
    Markov K ∧ Markov L ∧ ∃ R : Measure X, IsProbabilityMeasure R ∧
      (∫⁻ x, (len x : ℝ≥0∞) ∂R) ≤ B ∧
      D.bind K = pair (s • T) ((1-s) • R) ∧
      (pair (s • T) ((1-s) • R)).bind L = D :=
  decompose η γ hτ hi hp hd hd' p₀ ho hc (guarantee_le hC he) hB
    (test.mono (fun _ h => local_suffices he h)) hr ht rc tc


/- Specialize the local test to drawing from the empirical distribution
    of any subset of the positions. Subsets refer to labels, so repeated
    observations are counted with their proper multiplicity. -/
omit [MeasurableSpace X] in
theorem empirical {Z : Type*} {len : X → ℕ} {o b : X → ℝ≥0∞}
    {C e : ℝ} {x : X} (hz : o x ≠ ∞)
    (y : Fin (len x) → Z) (build : (Fin (len x) → Z) → X)
    (hC : A (len x) ≤ C * (o x).toReal)
    (hsym : ∀ σ : Equiv.Perm (Fin (len x)), b (build (y ∘ σ)) = b x)
    (diag : ∀ J : Finset (Fin (len x)), 0 < (J.card:ℝ)^(len x) →
       |(∑ f : Fin (len x) → J, (b (build (fun i => y (f i)))).toReal) /
         (J.card:ℝ)^(len x) - (o x).toReal| ≤ e) :
    LocalTest len o b C e x := by
  intro _
  refine ⟨hz,hC,(fun f => (b (build (y ∘ f))).toReal),?_,?_⟩
  · intro σ
    exact congrArg ENNReal.toReal (hsym σ)
  intro J hJ
  rw [word_sum]
  exact diag J hJ

/-- The clipped guarantee (6.1) gives (6.4) with the real-valued bound
    on the length error used in §4. -/
theorem failure_bound {e C K ε : ℝ} (hC : 0 ≤ C)
    (law : e ≤ 8*K*ε) :
    1 - guarantee e C ≤ ENNReal.ofReal (8*K*ε*C) := by
  apply tsub_le_iff_right.mpr
  have hv : (1:ℝ) ≤ 8*K*ε*C+(1-e*C) := by
    linarith only [mul_le_mul_of_nonneg_right law hC]
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal (8*K*ε*C+(1-e*C)) := ENNReal.ofReal_le_ofReal hv
    _ ≤ _ := ENNReal.ofReal_add_le

/-- Once the success law is exact, a nonnegative terminal loss bounded
    on the two branches transfers to the original experiment. -/
theorem tagged_risk {D : Measure W} {T R : Measure X}
    {K : W → Measure (X × Bool)} {s V A₀ : ℝ≥0∞}
    (h : D.bind K = pair (s • T) ((1-s) • R)) {loss : X × Bool → ℝ≥0∞}
    (hm : Measurable loss)
    (ht : (∫⁻ x, loss (tag true x) ∂T) ≤ V)
    (hr : (∫⁻ x, loss (tag false x) ∂R) ≤ A₀) :
    (∫⁻ z, loss z ∂D.bind K) ≤ s*V + (1-s)*A₀ := by
  rw [h,pair,lintegral_add_measure,lintegral_map hm (tag_meas true),
    lintegral_map hm (tag_meas false),lintegral_smul_measure,lintegral_smul_measure,
    smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (zero_le)) (mul_le_mul_of_nonneg_left hr (zero_le))

end Polarized
end

end

/-! ## Shuffle -/
section

/-! Actual finite permutations and the countable disjoint union of observation spaces. -/
open MeasureTheory Recovery
open scoped ENNReal
noncomputable section
namespace Shuffle

abbrev G (n : ℕ) := Equiv.Perm (Fin n)

variable {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y] {n : ℕ}


theorem mk_meas (n : ℕ) : Measurable (tagRow (X := X) n) := by
  intro U hU
  exact MeasurableSpace.measurableSet_iInf.mp hU n

theorem tape_meas {f : Tape X → Y} (h : ∀ n, Measurable (f ∘ tagRow n)) :
    Measurable f := by
  intro U hU
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => h n hU

def base (P : Measure X) : Measure (Tape X) :=
  Measure.sum fun n => (Measure.pi fun _ : Fin n => P).map (tagRow n)

instance sfin (P : Measure X) [IsProbabilityMeasure P] : SFinite (base P) := by
  unfold base
  infer_instance

def move (σ : G n) (x : Row X n) : Row X n := x ∘ σ

theorem measurable_move (σ : G n) : Measurable (move (X:=X) σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

theorem perm_law (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)] (σ : G n) :
    (Measure.pi Q).map (move σ) = Measure.pi (fun i => Q (σ i)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_move σ) (MeasurableSet.univ_pi hs)]
  have h : move σ ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => s (σ.symm j)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, move, Function.comp_apply]
    constructor
    · intro a j
      simpa using a (σ.symm j)
    · intro a j
      have t : s (σ.symm (σ j)) = s j := congrArg s (Equiv.symm_apply_apply σ j)
      rw [← t]
      exact a (σ j)
  rw [h, Measure.pi_pi, ← Equiv.prod_comp σ (fun j => Q j (s (σ.symm j)))]
  exact Finset.prod_congr rfl fun j _ => congrArg (fun k => Q (σ j) (s k)) (Equiv.symm_apply_apply σ j)

def sym (f : Tape X → ℝ≥0∞) (z : Tape X) : ℝ≥0∞ :=
  (z.1.factorial : ℝ≥0∞)⁻¹ * ∑ σ : G z.1, f (tagRow z.1 (move σ z.2))

theorem sym_meas {f : Tape X → ℝ≥0∞} (hf : Measurable f) : Measurable (sym f) := by
  apply tape_meas
  intro n
  change Measurable (fun x : Row X n => (n.factorial : ℝ≥0∞)⁻¹ *
    ∑ σ : G n, f (tagRow n (move σ x)))
  exact (measurable_const (a:=(n.factorial : ℝ≥0∞)⁻¹)).mul (Finset.measurable_sum (Finset.univ : Finset (G n)) (fun σ _ =>
    hf.comp ((mk_meas n).comp (measurable_move σ))))

omit [MeasurableSpace X] in
theorem sym_len (c : ℕ → ℝ≥0∞) (z : Tape X) :
    sym (fun p : Tape X => c p.1) z = c z.1 := by
  have hp : (z.1.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [sym,tagRow, Finset.sum_const, Finset.card_univ, G, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hp (ENNReal.natCast_ne_top _), one_mul]

omit [MeasurableSpace X] in
theorem sym_one (z : Tape X) : sym 1 z = 1 := sym_len (fun _ => 1) z

omit [MeasurableSpace X] in
theorem sym_bound {f : Tape X → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (z : Tape X) :
    sym f z ≤ 1 := by
  rw [← sym_one z]
  unfold sym
  gcongr with σ
  apply hf

omit [MeasurableSpace X] in
theorem invariant (f : Tape X → ℝ≥0∞) (x : Row X n) (τ : G n) :
    sym f (tagRow n (move τ x)) = sym f (tagRow n x) := by
  exact congrArg (fun a => (n.factorial : ℝ≥0∞)⁻¹ * a)
    (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (tagRow n (move σ x))))


def turn (p : G n × Row X n) : G n × Row X n := (p.1⁻¹, move p.1 p.2)

omit [MeasurableSpace X] in
theorem turn_twice : Function.Involutive (turn (X:=X) (n:=n)) := by
  rintro ⟨σ,x⟩
  simp only [turn, inv_inv, Prod.mk.injEq, true_and]
  funext i
  exact congrArg x (σ.apply_symm_apply i)

theorem swap (P : Measure X) [IsProbabilityMeasure P]
    {f g : Row X n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (σ : G n) :
    (∫⁻ y, f y * g (move σ y) ∂Measure.pi (fun _ => P)) =
       ∫⁻ y, g y * f (move σ⁻¹ y) ∂Measure.pi (fun _ => P) := by
  have e := lintegral_map (μ := Measure.pi (fun _ : Fin n => P))
    (hg.fun_mul (hf.comp (measurable_move σ⁻¹))) (measurable_move σ)
  rw [perm_law] at e
  refine Eq.trans ?_ e.symm
  apply lintegral_congr
  intro y
  have h : move σ⁻¹ (move σ y) = y := congrArg Prod.snd (turn_twice (σ,y))
  simp only [Function.comp_apply, h, mul_comm]

theorem expand (P : Measure X) (n : ℕ)
    {f g : Tape X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y, f (tagRow n y) * sym g (tagRow n y) ∂Measure.pi (fun _ => P)) =
    (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : G n,
    ∫⁻ y, f (tagRow n y) * g (tagRow n (move σ y)) ∂Measure.pi (fun _ => P) := by
  let F := fun (σ : G n) (y : Row X n) => f (tagRow n y) * g (tagRow n (move σ y))
  have mF : ∀ σ ∈ (Finset.univ : Finset (G n)), Measurable (F σ) :=
    fun σ _ => (hf.comp (mk_meas n)).mul (hg.comp ((mk_meas n).comp (measurable_move σ)))
  rw [← lintegral_finsetSum _ mF,
    ← lintegral_const_mul _ (Finset.measurable_sum _ mF)]
  apply lintegral_congr
  intro y
  simp only [sym, tagRow, F, mul_left_comm (f _), Finset.mul_sum]
  rfl

theorem selfadjoint (P : Measure X) [IsProbabilityMeasure P]
    {f g : Tape X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * sym g x ∂base P) = ∫⁻ x, g x * sym f x ∂base P := by
  rw [base, lintegral_sum_measure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_map (hf.fun_mul (sym_meas hg)) (mk_meas n),
    lintegral_map (hg.fun_mul (sym_meas hf)) (mk_meas n), expand P n hf hg, expand P n hg hf]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (G n)) _ _ fun σ => ?_
  exact swap P (hf.comp (mk_meas n)) (hg.comp (mk_meas n)) σ


end Shuffle
end

end

/-! ## MixPi -/
section

/-! From dominated diagonal tests to mixed tests and a.e. bounds on general spaces. -/
open MeasureTheory Polarized
open scoped ENNReal
noncomputable section
namespace Shuffle

variable {X : Type*} [MeasurableSpace X] {n : ℕ} {f : Row X n → ℝ}

def mix (Q : Fin n → Measure X) (J : Finset (Fin n)) : Measure X :=
  (J.card : ℝ≥0∞)⁻¹ • ∑ j : J, Q j

theorem mix_prob (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    {J : Finset (Fin n)} (hJ : J.Nonempty) : IsProbabilityMeasure (mix Q J) := by
  constructor
  have h : (J.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hJ
  rw [mix, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simp [ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _)]

theorem mix_ac {P : Measure X} {Q : Fin n → Measure X}
    (hQ : ∀ i, Q i ≪ P) (J : Finset (Fin n)) : mix Q J ≪ P := by
  apply Measure.AbsolutelyContinuous.mk
  intro U _ hu
  rw [mix, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simp [fun j : J => hQ j hu]

/-- A nonempty equal mixture raised to its n-th product, with repeated labels. -/
theorem mix_pi (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    {J : Finset (Fin n)} (hJ : J.Nonempty) :
    Measure.pi (fun _ : Fin n => mix Q J) =
    ((J.card : ℝ≥0∞)⁻¹ ^ n) • ∑ a : Fin n → J, Measure.pi (fun i => Q (a i)) := by
  have := mix_prob Q hJ
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simp only [Measure.pi_pi, mix, Measure.smul_apply, smul_eq_mul,
    Measure.finsetSum_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => J) (fun i j => Q j (s i))]

theorem bounded_int {D : ℝ} (hm : Measurable f) (hb : ∀ y, |f y| ≤ D)
    (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)] :
    Integrable f (Measure.pi Q) := by
  refine (integrable_const D).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hb x

def test (f : Row X n → ℝ) (Q : Fin n → Measure X) (a : Word n) :=
  ∫ x, f x ∂Measure.pi (fun i => Q (a i))

theorem mix_test (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    {J : Finset (Fin n)} (hJ : J.Nonempty) {D : ℝ} (hm : Measurable f)
    (hb : ∀ y, |f y| ≤ D) :
    total (test f Q) J = (J.card : ℝ)^n *
      ∫ x, f x ∂Measure.pi (fun _ : Fin n => mix Q J) := by
  have hp : (J.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hJ
  have hi : ∀ a ∈ (Finset.univ : Finset (Fin n → J)),
      Integrable f (Measure.pi (fun i => Q (a i))) :=
    fun _ _ => bounded_int hm hb _
  rw [mix_pi Q hJ, integral_smul_measure, integral_finsetSum_measure hi,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul, word_sum]
  rfl

theorem sym_test (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    (hm : Measurable f) (hs : ∀ y σ, f (move σ y) = f y) (σ : G n) :
    test f Q σ = ∫ x, f x ∂Measure.pi Q := by
  rw [test, ← perm_law Q σ, integral_map (measurable_move σ).aemeasurable
    hm.aestronglyMeasurable]
  simp_rw [hs]


theorem empty_total (g : Word n → ℝ) (hn : n ≠ 0) : total g ∅ = 0 := by
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  unfold total
  apply Finset.sum_eq_zero
  intro a _
  exact ite_eq_right fun h => by simpa using h i

/-- Exact centered or uncentered polarization. The empty summand is zero
    for positive length. At length zero the diagonal is the only product. -/
theorem polarize (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    (hn : n ≠ 0) {D : ℝ} (hm : Measurable f) (hb : ∀ y, |f y| ≤ D)
    (hs : ∀ y σ, f (move σ y) = f y) :
    (∑ J : Finset (Fin n), (-1:ℝ)^(n-J.card) * ((J.card : ℝ)^n *
      ∫ x, f x ∂Measure.pi (fun _ : Fin n => mix Q J))) =
      n.factorial * ∫ x, f x ∂Measure.pi Q := by
  rw [← all_positions (test f Q) _ (sym_test Q hm hs)]
  apply Finset.sum_congr rfl
  intro J _
  by_cases hJ : J.Nonempty
  · rw [mix_test Q hJ hm hb]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, empty_total _ hn,
      Finset.card_empty, Nat.cast_zero, zero_pow hn, zero_mul]

theorem mixed (P : Measure X) [IsProbabilityMeasure P] {D e : ℝ}
    (hm : Measurable f) (hb : ∀ y, |f y| ≤ D) (hs : ∀ y σ, f (move σ y) = f y)
    (diag : ∀ R : Measure X, IsProbabilityMeasure R → R ≪ P →
      |∫ y, f y ∂Measure.pi (fun _ : Fin n => R)| ≤ e)
    (Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (Q i)] (hQ : ∀ i, Q i ≪ P) :
    |∫ x, f x ∂Measure.pi Q| ≤ A n * e := by
  by_cases hn : n = 0
  · subst n
    have heq : Q = (fun _ => P) := funext fun i => Fin.elim0 i
    rw [heq, A_zero, one_mul]
    exact diag P inferInstance Measure.AbsolutelyContinuous.rfl
  refine Polarized.bound (test f Q) _ _ (sym_test Q hm hs) ?_
  intro J
  by_cases hJ : J.Nonempty
  · rw [mix_test Q hJ hm hb, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (J.card:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (diag _ (mix_prob Q hJ) (mix_ac hQ J)) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, empty_total _ hn,
      Finset.card_empty, Nat.cast_zero, zero_pow hn, zero_mul, abs_zero]

theorem diagonal_ae (P : Measure X) [IsProbabilityMeasure P] {D e : ℝ}
    (he : 0 ≤ e) (hm : Measurable f) (hb : ∀ y, |f y| ≤ D)
    (hs : ∀ y σ, f (move σ y) = f y)
    (diag : ∀ R : Measure X, IsProbabilityMeasure R → R ≪ P →
      |∫ y, f y ∂Measure.pi (fun _ : Fin n => R)| ≤ e) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => P), |f x| ≤ A n * e := by
  have ha : 0 ≤ A n := by unfold A; positivity
  apply Rectangles.densities P hm hb (mul_nonneg ha he)
  intro Q hq hq'
  have := hq
  exact mixed P hm hb hs diag Q hq'

end Shuffle
end


end

/-! ## OrderSeed -/
section

/-! Weighted finite permutations and conditional seed recovery on the whole record. -/
open MeasureTheory Recovery
open scoped ENNReal
noncomputable section
namespace Shuffle
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

def weighted (f : Tape X → ℝ≥0∞) (z : Tape X) : Measure (Tape X) :=
  (z.1.factorial : ℝ≥0∞)⁻¹ • Measure.sum fun σ : G z.1 =>
    f (tagRow z.1 (move σ z.2)) • Measure.dirac (tagRow z.1 (move σ z.2))

theorem weighted_eval (f : Tape X → ℝ≥0∞) (z : Tape X) {U : Set (Tape X)}
    (hU : MeasurableSet U) : weighted f z U = sym (U.indicator f) z := by
  rw [weighted, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hU, tsum_fintype, sym]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU]
  by_cases h : tagRow z.1 (move σ z.2) ∈ U <;> simp [h]

theorem weighted_mass (f : Tape X → ℝ≥0∞) (z : Tape X) :
    weighted f z Set.univ = sym f z := by
  rw [weighted_eval _ _ MeasurableSet.univ, Set.indicator_univ]

theorem weighted_meas {f : Tape X → ℝ≥0∞} (hf : Measurable f) : Measurable (weighted f) := by
  refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
  simp_rw [weighted_eval _ _ hU]
  exact sym_meas (hf.indicator hU)

theorem uniform_markov : Markov (weighted (1 : Tape X → ℝ≥0∞)) :=
  ⟨weighted_meas measurable_const, fun z => ⟨(weighted_mass 1 z).trans (sym_one z)⟩⟩

theorem forward_law (P : Measure X) [IsProbabilityMeasure P]
    {f : Tape X → ℝ≥0∞} (hf : Measurable f) :
    ((base P).withDensity f).bind (weighted 1) = (base P).withDensity (sym f) := by
  ext U hU
  rw [Measure.bind_apply hU uniform_markov.1.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hf (g := fun x => weighted 1 x U)
      ((Measure.measurable_coe hU).comp uniform_markov.1),
    withDensity_apply _ hU, ← lintegral_indicator hU]
  simp_rw [weighted_eval _ _ hU]
  simp only [Pi.mul_apply]
  rw [selfadjoint P hf (g:=U.indicator 1) ((show Measurable (1 : Tape X → ℝ≥0∞) from measurable_const).indicator hU)]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ U <;> simp [h]

theorem weighted_law (P : Measure X) [IsProbabilityMeasure P]
    {f : Tape X → ℝ≥0∞} (hf : Measurable f) :
    (base P).bind (weighted f) = (base P).withDensity f := by
  ext U hU
  rw [Measure.bind_apply hU (weighted_meas hf).aemeasurable,
    withDensity_apply _ hU, ← lintegral_indicator hU]
  simp_rw [weighted_eval _ _ hU]
  simpa only [Pi.one_apply,one_mul,sym_one,mul_one] using
    selfadjoint P (f:=1) measurable_const (hf.indicator hU)

theorem reverse_law (P : Measure X) [IsProbabilityMeasure P]
    {f : Tape X → ℝ≥0∞} (hf : Measurable f) (hu : ∀ x, f x ≤ 1) (x₀ : Tape X) :
    let K := complete (weighted f) x₀
    Markov K ∧ ((base P).withDensity (sym f)).bind K = (base P).withDensity f := by
  have fin : ∀ x, weighted f x Set.univ ≠ ∞ := by
    intro x
    rw [weighted_mass]
    exact ne_of_lt (lt_of_le_of_lt (sym_bound hu x) ENNReal.one_lt_top)
  have hm := complete_markov (weighted_meas hf) fin x₀
  refine ⟨hm,?_⟩
  ext U hU
  rw [← weighted_law P hf, Measure.bind_apply hU hm.1.aemeasurable,
    Measure.bind_apply hU (weighted_meas hf).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (sym_meas hf) (g:=fun x =>
      complete (weighted f) x₀ x U) ((Measure.measurable_coe hU).comp hm.1)]
  apply lintegral_congr
  intro x
  have he := congrArg (fun μ : Measure (Tape X) => μ U)
    (complete_identity (weighted f) fin x₀ x)
  simp only [Measure.smul_apply,smul_eq_mul,weighted_mass] at he
  exact he


def cost (z : Tape X) : ℝ≥0∞ := z.1

theorem cost_meas : Measurable (cost (X:=X)) :=
  tape_meas fun n => measurable_const (a:=(n : ℝ≥0∞))

omit [MeasurableSpace X] in
theorem dens_bound (η : Measure W) [IsProbabilityMeasure η]
    {d : W × Tape X → ℝ≥0∞} (hu : ∀ p, d p ≤ 1) (x : Tape X) :
    density η d x ≤ 1 := by
  simpa [density] using (lintegral_mono (μ:=η) (f:=fun w => d (w,x)) (g:=fun _ => (1:ℝ≥0∞))
    (fun w => hu (w,x)))

def randomize (p : W × Tape X) : Measure (Tape X) := weighted 1 p.2

def restore (η : Measure W) (d : W × Tape X → ℝ≥0∞) (p₀ : W × Tape X)
    (z : Tape X) : Measure (W × Tape X) :=
  (complete (weighted (density η d)) p₀.2 z).bind (complete (latent η d) p₀)

theorem shuffle_all (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (hu : ∀ p, d p ≤ 1) (p₀ : W × Tape X) :
    let raw := (η.prod (base P)).withDensity d
    let S := (base P).withDensity (sym (density η d))
    Markov (randomize (X:=X) (W:=W)) ∧ Markov (restore η d p₀) ∧
    raw.bind randomize = S ∧ S.bind (restore η d p₀) = raw ∧
    (∫⁻ z, cost z ∂S) = ∫⁻ p, cost p.2 ∂raw := by
  have hden := density_meas η hd
  obtain ⟨ho,ho'⟩ := reverse_law P hden (dens_bound η hu) p₀.2
  obtain ⟨hk,hk'⟩ := restore_joint η (base P) hd hu p₀
  have hr : Markov (randomize (X:=X) (W:=W)) :=
    ⟨uniform_markov.1.comp measurable_snd, fun p => uniform_markov.2 p.2⟩
  refine ⟨hr,markov_comp ho hk,?_,?_,?_⟩
  · have m : Measurable (Prod.snd : W × Tape X → Tape X) := measurable_snd
    rw [← forward_law P hden, ← joint_marginal η (base P) hd, ← Measure.bind_dirac_eq_map _ m,
        Measure.bind_bind (deterministic m).1.aemeasurable uniform_markov.1.aemeasurable]
    unfold randomize
    simp_rw [Measure.dirac_bind uniform_markov.1]
  · unfold restore
    rw [← Measure.bind_bind ho.1.aemeasurable hk.1.aemeasurable,ho',hk']
  · have m : Measurable (Prod.snd : W × Tape X → Tape X) := measurable_snd
    rw [← lintegral_map cost_meas m, joint_marginal η (base P) hd,
      lintegral_withDensity_eq_lintegral_mul _ (sym_meas hden) cost_meas,
      lintegral_withDensity_eq_lintegral_mul _ hden cost_meas]
    have h := selfadjoint P cost_meas hden
    have hc : sym (cost (X:=X)) = cost := funext (sym_len (fun i => i))
    rw [hc] at h
    simp only [Pi.mul_apply]
    exact (lintegral_congr fun _ => mul_comm _ _).trans h


/-- Both kernels are common across the entire family of populations. -/
def split (η : Measure W) (d : W × Tape X → ℝ≥0∞) (o : Tape X → ℝ≥0∞)
    (s : ℝ≥0∞) (p : W × Tape X) : Measure (Tape X × Bool) :=
  (randomize p).bind (toss (coin (sym (density η d)) o s))

def recover (η : Measure W) (d : W × Tape X → ℝ≥0∞) (p₀ : W × Tape X)
    (z : Tape X × Bool) : Measure (W × Tape X) :=
  (erase z).bind (restore η d p₀)

def Result (η : Measure W) (P : Measure X) (d : W × Tape X → ℝ≥0∞)
    (p₀ : W × Tape X) (o : Tape X → ℝ≥0∞) (s B : ℝ≥0∞) : Prop :=
  let raw := (η.prod (base P)).withDensity d
  let T := (base P).withDensity o
  let K := split η d o s
  let L := recover η d p₀
  Markov K ∧ Markov L ∧ ∃ R : Measure (Tape X), IsProbabilityMeasure R ∧
    (∫⁻ x, cost x ∂R) ≤ B ∧
    raw.bind K = pair (s • T) ((1-s) • R) ∧
    (pair (s • T) ((1-s) • R)).bind L = raw

theorem decompose_all (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (hu : ∀ p, d p ≤ 1) (p₀ : W × Tape X)
    {o : Tape X → ℝ≥0∞} (ho : Measurable o)
    {s B : ℝ≥0∞} (hs : s ≤ 1) (hB : B ≠ ∞)
    (dom : ∀ᵐ x ∂base P, s * o x ≤ sym (density η d) x)
    (hr : IsProbabilityMeasure ((η.prod (base P)).withDensity d))
    (ht : IsProbabilityMeasure ((base P).withDensity o))
    (rc : (∫⁻ p, cost p.2 ∂(η.prod (base P)).withDensity d) ≤ B)
    (tc : (∫⁻ x, cost x ∂(base P).withDensity o) = B) :
    Result η P d p₀ o s B := by
  obtain ⟨mk,ml,forward,back,hcost⟩ := shuffle_all η P hd hu p₀
  have hsym := sym_meas (density_meas η hd)
  have hspl := split_law (base P) hsym ho (fun x =>
    ne_of_lt (lt_of_le_of_lt (sym_bound (dens_bound η hu) x) ENNReal.one_lt_top)) dom
  have coinK := toss_markov (coin_meas hsym ho s) (fun _ => min_le_left _ _)
  have pr := bind_probability mk hr
  rw [forward] at pr
  obtain ⟨R,prob,budget,hR⟩ := normalize_residual hs hB pr ht (hcost.le.trans rc) tc hspl.2.1
  refine ⟨markov_comp mk coinK,markov_comp erase_markov ml,R,prob,budget,?_,?_⟩
  · unfold split
    rw [← Measure.bind_bind mk.1.aemeasurable coinK.1.aemeasurable, forward, hspl.1, hR]
  · unfold recover
    rw [← Measure.bind_bind erase_markov.1.aemeasurable ml.1.aemeasurable, ← hR, hspl.2.2, back]

end Shuffle
end


end

/-! ## Counts -/
section

/-! Relate the observable length distribution to the symmetrized density.
    Target normalization and mean are consequences of the scalar profile. -/
open MeasureTheory Recovery Polarized
open scoped ENNReal
noncomputable section
namespace Shuffle
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

def profile (ω : ℕ → ℝ≥0∞) (z : Tape X) : ℝ≥0∞ := ω z.1

theorem prof_meas (ω : ℕ → ℝ≥0∞) : Measurable (profile (X:=X) ω) :=
  tape_meas fun n => measurable_const (a:=ω n)

theorem prof_integral (P : Measure X) [IsProbabilityMeasure P] (ω : ℕ → ℝ≥0∞) :
    (∫⁻ z, profile ω z ∂base P) = ∑' n, ω n := by
  rw [base, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_map (prof_meas ω) (mk_meas n)]
  simp [profile,tagRow]

theorem target_prob (P : Measure X) [IsProbabilityMeasure P]
    {ω : ℕ → ℝ≥0∞} (h : ∑' n, ω n = 1) :
    IsProbabilityMeasure ((base P).withDensity (profile ω)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, prof_integral P ω, h]

theorem target_mean (P : Measure X) [IsProbabilityMeasure P] (ω : ℕ → ℝ≥0∞) :
    (∫⁻ z, cost z ∂(base P).withDensity (profile ω)) = ∑' n, ω n * n := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (prof_meas ω) cost_meas]
  exact prof_integral P (fun n => ω n * n)

def event (n : ℕ) : Set (Tape X) := {z | z.1 = n}

theorem event_meas (n : ℕ) : MeasurableSet (event (X:=X) n) := by
  have h : Measurable (fun z : Tape X => z.1) :=
    tape_meas fun m => measurable_const (a:=m)
  exact h (measurableSet_singleton n)

theorem count_slice (P : Measure X) {b : Tape X → ℝ≥0∞} (hb : Measurable b) (n : ℕ) :
    (base P).withDensity b (event n) =
    ∫⁻ y, b (tagRow n y) ∂Measure.pi (fun _ => P) := by
  rw [withDensity_apply b (event_meas n), ← lintegral_indicator (event_meas n),
    base, lintegral_sum_measure, tsum_eq_single n]
  · rw [lintegral_map (hb.indicator (event_meas n)) (mk_meas n)]
    simp [event,tagRow]
  · intro m hm
    rw [lintegral_map (hb.indicator (event_meas n)) (mk_meas m)]
    simp [event,tagRow,hm]

def raw (η : Measure W) (d : W × Tape X → ℝ≥0∞) (P : Measure X) :=
  (η.prod (base P)).withDensity d

def mass (η : Measure W) (d : W × Tape X → ℝ≥0∞) (P : Measure X) (n : ℕ) :=
  raw η d P {p | p.2.1 = n}

theorem mass_law (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d) (n : ℕ) :
    mass η d P n =
    ∫⁻ y, sym (density η d) (tagRow n y) ∂Measure.pi (fun _ => P) := by
  have m : Measurable (Prod.snd : W × Tape X → Tape X) := measurable_snd
  change raw η d P (Prod.snd ⁻¹' event n) = _
  rw [← Measure.map_apply m (event_meas n),raw,joint_marginal η (base P) hd,
    ← count_slice P (sym_meas (density_meas η hd)) n, ← forward_law P (density_meas η hd),
    Measure.bind_apply (event_meas n) uniform_markov.1.aemeasurable,
    ← lintegral_indicator_one (event_meas n)]
  apply lintegral_congr
  intro z
  rw [weighted_eval _ _ (event_meas n)]
  have h : (event n).indicator (1 : Tape X → ℝ≥0∞) =
      profile (fun i => if i = n then 1 else 0) := by
    ext p
    by_cases hp : p.1 = n <;> simp [event, Set.indicator, profile, hp]
  rw [h]
  exact (sym_len (fun i => if i = n then 1 else 0) z).symm


def rowProb (η : Measure W) (d : W × Tape X → ℝ≥0∞) (n : ℕ) (y : Row X n) :=
  (sym (density η d) (tagRow n y)).toReal

theorem row_meas (η : Measure W) [IsProbabilityMeasure η]
    {d : W × Tape X → ℝ≥0∞} (hd : Measurable d) (n : ℕ) :
    Measurable (rowProb η d n) :=
  ((sym_meas (density_meas η hd)).comp (mk_meas n)).ennreal_toReal

omit [MeasurableSpace X] in
theorem row_bounded (η : Measure W) [IsProbabilityMeasure η]
    {d : W × Tape X → ℝ≥0∞} (hu : ∀ p, d p ≤ 1) (n : ℕ) (y : Row X n) :
    |rowProb η d n y| ≤ 1 := by
  rw [rowProb, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top
    (sym_bound (dens_bound η hu) (tagRow n y))

theorem row_integral (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (hu : ∀ p, d p ≤ 1) (n : ℕ) (a : ℝ) :
    (∫ y, rowProb η d n y - a ∂Measure.pi (fun _ : Fin n => P)) = (mass η d P n).toReal - a := by
  rw [integral_sub (bounded_int (row_meas η hd n) (row_bounded η hu n) _)
    (integrable_const a), integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mass_law η P hd n]
  congr 1
  exact integral_toReal ((sym_meas (density_meas η hd)).comp (mk_meas n)).aemeasurable
    (Filter.Eventually.of_forall fun y => lt_of_le_of_lt
      (sym_bound (dens_bound η hu) (tagRow n y)) ENNReal.one_lt_top)

theorem count_ae (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (hu : ∀ p, d p ≤ 1) (n : ℕ) {e a : ℝ} (he : 0 ≤ e)
    (hcount : ∀ R : Measure X, IsProbabilityMeasure R → R ≪ P →
      |(mass η d R n).toReal - a| ≤ e) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin n => P), |rowProb η d n y - a| ≤ A n * e := by
  apply diagonal_ae P he ((row_meas η hd n).fun_sub (measurable_const (a:=a)))
    (D:=1 + |a|)
  · intro y
    exact (abs_sub _ _).trans (add_le_add (row_bounded η hu n y) le_rfl)
  · intro y σ
    rw [rowProb, rowProb, invariant]
  · intro R hR hRP
    have := hR
    rw [row_integral η R hd hu n]
    exact hcount R hR hRP

end Shuffle
end


end

/-! ## CountsTheorem -/
section

/-! Lemma 2 from scalar probabilities of the raw experiment. -/
open MeasureTheory Recovery Polarized
open scoped ENNReal
noncomputable section
namespace Shuffle
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

theorem lower_from_error {C e : ℝ} {o b : ℝ≥0∞} {n : ℕ} (he : 0 ≤ e) (ho : o ≠ ∞)
    (hA : A n ≤ C * o.toReal) (h : |b.toReal - o.toReal| ≤ A n * e) :
    guarantee e C * o ≤ b := by
  have he' := h.trans (mul_le_mul_of_nonneg_right hA he)
  have hh : (1-e*C)*o.toReal ≤ b.toReal := by
    linarith only [(abs_le.mp he').1]
  by_cases hz : 0 ≤ 1-e*C
  · have a := (ENNReal.ofReal_le_ofReal hh).trans ENNReal.ofReal_toReal_le
    rw [ENNReal.ofReal_mul hz, ENNReal.ofReal_toReal ho] at a
    exact a
  · rw [guarantee, ENNReal.ofReal_of_nonpos (le_of_not_ge hz),zero_mul]
    exact zero_le

theorem clipping (e C : ℝ) : 1 - guarantee e C = ENNReal.ofReal (min 1 (e*C)) := by
  unfold guarantee
  rcases le_total 1 (e*C) with h|h
  · rw [min_eq_left h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), tsub_zero,
      ENNReal.ofReal_one]
  · rw [min_eq_right h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr h),
      sub_sub_cancel]

theorem weight_finite {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1) (n : ℕ) : ω n ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt ((ENNReal.le_tsum (f:=ω) n).trans_eq hω) ENNReal.one_lt_top)

/-- A local form. It suffices to control the scalar mass at each target
    length under the probability laws absolutely continuous w.r.t. P. -/
theorem count_dom (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (hu : ∀ p, d p ≤ 1) {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1)
    {C e : ℝ} (he : 0 ≤ e)
    (hA : ∀ n, ω n ≠ 0 → A n ≤ C * (ω n).toReal)
    (hcount : ∀ n, ω n ≠ 0 → ∀ R : Measure X, IsProbabilityMeasure R → R ≪ P →
      |(mass η d R n).toReal - (ω n).toReal| ≤ e) :
    ∀ᵐ z ∂base P, guarantee e C * profile ω z ≤ sym (density η d) z := by
  apply Measure.ae_sum_iff.mpr
  intro n
  rw [ae_map_iff (mk_meas n).aemeasurable
    (measurableSet_le ((measurable_const (a := guarantee e C)).fun_mul (prof_meas ω)) (sym_meas (density_meas η hd)))]
  by_cases hn : ω n = 0
  · exact Filter.Eventually.of_forall fun y => by
      simp [profile,tagRow,hn]
  refine (count_ae η P hd hu n he (hcount n hn)).mono fun y hy => ?_
  exact lower_from_error he (weight_finite hω n) (hA n hn) hy

theorem count_to_split (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (hu : ∀ p, d p ≤ 1) (p₀ : W × Tape X)
    {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1)
    {C e : ℝ} {B : ℝ≥0∞} (he : 0 ≤ e) (hC : 0 ≤ C) (hB : B ≠ ∞)
    (mean : ∑' n, ω n * n = B)
    (hA : ∀ n, ω n ≠ 0 → A n ≤ C * (ω n).toReal)
    (hcount : ∀ n, ω n ≠ 0 → ∀ R : Measure X, IsProbabilityMeasure R → R ≪ P →
      |(mass η d R n).toReal - (ω n).toReal| ≤ e)
    (hr : IsProbabilityMeasure (raw η d P))
    (rc : (∫⁻ p, cost p.2 ∂raw η d P) ≤ B) :
    Result η P d p₀ (profile ω) (guarantee e C) B :=
  decompose_all η P hd hu p₀ (prof_meas ω) (guarantee_le hC he) hB
    (count_dom η P hd hu hω he hA hcount) hr (target_prob P hω) rc
    ((target_mean P ω).trans mean)


theorem ratio_nonneg (ω : ℕ → ℝ≥0∞) (I : Finset ℕ) (hi : I.Nonempty) :
    0 ≤ ratio ω I hi := by
  obtain ⟨n,hn⟩ := hi
  exact Finset.le_sup'_of_le (fun k => A k / (ω k).toReal) hn (by unfold A; positivity)

theorem max_ratio {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1)
    (I : Finset ℕ) (hi : I.Nonempty) (hs : ∀ n, ω n ≠ 0 → n ∈ I)
    (n : ℕ) (hn : ω n ≠ 0) : A n ≤ ratio ω I hi * (ω n).toReal :=
  (div_le_iff₀ (ENNReal.toReal_pos hn (weight_finite hω n))).mp
    (Finset.le_sup' (fun k => A k / (ω k).toReal) (hs n hn))


/-- Scalar moments of the actual recorded length. No a priori normalization. -/
theorem mass_moment (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (c : ℕ → ℝ≥0∞) :
    (∫⁻ p, profile c p.2 ∂raw η d P) = ∑' n, mass η d P n * c n := by
  have m : Measurable (Prod.snd : W × Tape X → Tape X) := measurable_snd
  rw [← lintegral_map (prof_meas c) m, raw, joint_marginal η (base P) hd,
    lintegral_withDensity_eq_lintegral_mul _ (density_meas η hd) (prof_meas c),
    base, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  simp only [Pi.mul_apply]
  rw [lintegral_map ((density_meas η hd).fun_mul (prof_meas c)) (mk_meas n)]
  have he : mass η d P n = ∫⁻ y, density η d (tagRow n y) ∂Measure.pi (fun _ => P) := by
    change raw η d P (Prod.snd ⁻¹' event n) = _
    rw [← Measure.map_apply m (event_meas n), raw, joint_marginal η (base P) hd,
      count_slice P (density_meas η hd)]
  rw [he]
  exact lintegral_mul_const (c n) ((density_meas η hd).comp (mk_meas n))

theorem mass_prob (η : Measure W) [IsProbabilityMeasure η] (P : Measure X)
    [IsProbabilityMeasure P] {d : W × Tape X → ℝ≥0∞} (hd : Measurable d)
    (total : ∑' n, mass η d P n = 1) : IsProbabilityMeasure (raw η d P) := by
  constructor
  simpa [profile,total] using mass_moment η P hd (fun _ => 1)

/-- Lemma 2. The two directions in Result use the very same kernels for
    every admissible P. The residual experiment can depend on P. -/
theorem lemma2 (η : Measure W) [IsProbabilityMeasure η]
    {d : W × Tape X → ℝ≥0∞} (hd : Measurable d) (hu : ∀ p, d p ≤ 1)
    (p₀ : W × Tape X) (model : Measure X → Prop)
    (closed : ∀ P : Measure X, IsProbabilityMeasure P → model P →
      ∀ R : Measure X, IsProbabilityMeasure R → R ≪ P → model R)
    {ω : ℕ → ℝ≥0∞} (hω : ∑' n, ω n = 1)
    (I : Finset ℕ) (hi : I.Nonempty) (hs : ∀ n, ω n ≠ 0 → n ∈ I)
    {e : ℝ} {B : ℝ≥0∞} (he : 0 ≤ e) (hB : B ≠ ∞) (mean : ∑' n, ω n * n = B)
    (law : ∀ P : Measure X, IsProbabilityMeasure P → model P →
      (∑' n, mass η d P n) = 1 ∧ (∑' n, mass η d P n * n) ≤ B ∧
      ∀ n, ω n ≠ 0 → |(mass η d P n).toReal - (ω n).toReal| ≤ e) :
    let C := ratio ω I hi
    let s := guarantee e C
    (1-s = ENNReal.ofReal (min 1 (e*C))) ∧
    ∀ P : Measure X, IsProbabilityMeasure P → model P →
      Result η P d p₀ (profile ω) s B := by
  refine ⟨clipping _ _,?_⟩
  intro P hP hmodel
  have := hP
  obtain ⟨total,budget,_⟩ := law P hP hmodel
  refine count_to_split η P hd hu p₀ hω he (ratio_nonneg ω I hi) hB mean
    (max_ratio hω I hi hs) ?_ (mass_prob η P hd total) ?_
  · intro n hn R hR hRP
    exact (law R hR (closed P hP hmodel R hR hRP)).2.2 n hn
  · exact (mass_moment η P hd (fun n => n)).le.trans budget

end Shuffle
end


end
