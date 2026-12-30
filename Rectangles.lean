module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

@[expose] public section

/-! Extending domination on measurable rectangles to a.e. domination.
    Tests are stable under cutting by cylinders. The cuts preserving
    all restricted tests form a sigma algebra by integral convergence. -/
namespace Rectangles
open MeasureTheory Filter Set
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {μ : Measure (Fin n → Ω)} {f g : (Fin n → Ω) → ℝ}

def Good (μ : Measure (Fin n → Ω)) (f g : (Fin n → Ω) → ℝ)
    (S : Set (Fin n → Ω)) : Prop :=
  MeasurableSet S ∧ ∀ s : Fin n → Set Ω, (∀ i, MeasurableSet (s i)) →
    (∫ x in S ∩ pi univ s, f x ∂μ) ≤ ∫ x in S ∩ pi univ s, g x ∂μ

def Cut (μ : Measure (Fin n → Ω)) (f g : (Fin n → Ω) → ℝ)
    (A : Set (Fin n → Ω)) : Prop :=
  ∀ S, Good μ f g S → Good μ f g (S ∩ A) ∧ Good μ f g (S ∩ Aᶜ)

theorem empty : Good μ f g ∅ := by
  refine ⟨MeasurableSet.empty,fun _ _ => ?_⟩
  simp

theorem cylinder {U : Set Ω} (hU : MeasurableSet U) (i : Fin n)
    {S : Set (Fin n → Ω)} (hs : Good μ f g S) :
    Good μ f g (S ∩ (Function.eval i ⁻¹' U)) := by
  refine ⟨hs.1.inter (hU.preimage (measurable_pi_apply i)),?_⟩
  intro s sm
  let t := fun j => if j=i then s j ∩ U else s j
  have tm : ∀ j, MeasurableSet (t j) := by
    intro j
    unfold t
    split
    · exact (sm j).inter hU
    · exact sm j
  have eq : S ∩ (Function.eval i ⁻¹' U) ∩ pi univ s = S ∩ pi univ t := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi]
    constructor
    · rintro ⟨⟨h,u⟩,v⟩
      refine ⟨h,fun j => ?_⟩
      by_cases e : j=i
      · subst j; simpa only [t, ite_eq_left rfl] using (show x i ∈ s i ∩ U from ⟨v i,u⟩)
      · simpa only [t, ite_eq_right e] using v j
    · rintro ⟨h,v⟩
      have a : x i ∈ s i ∩ U := by simpa only [t, ite_eq_left rfl] using v i
      refine ⟨⟨h,a.2⟩, fun j => ?_⟩
      by_cases e : j=i
      · subst j; exact a.1
      · simpa only [t,ite_eq_right e] using v j
  rw [eq]
  exact hs.2 t tm

theorem combine (hf : Integrable f μ) (hg : Integrable g μ)
    {S T : Set (Fin n → Ω)} (hs : Good μ f g S) (ht : Good μ f g T)
    (hd : Disjoint S T) : Good μ f g (S ∪ T) := by
  refine ⟨hs.1.union ht.1,fun s sm => ?_⟩
  have m := ht.1.inter (MeasurableSet.univ_pi sm)
  have d : Disjoint (S ∩ pi univ s) (T ∩ pi univ s) :=
    hd.mono inter_subset_left inter_subset_left
  rw [union_inter_distrib_right,
    setIntegral_union d m hf.integrableOn hf.integrableOn,
    setIntegral_union d m hg.integrableOn hg.integrableOn]
  exact add_le_add (hs.2 s sm) (ht.2 s sm)

theorem union (hf : Integrable f μ) (hg : Integrable g μ)
    {A B : Set (Fin n → Ω)} (ha : Cut μ f g A) (hb : Cut μ f g B) :
    Cut μ f g (A ∪ B) := by
  intro S hs
  obtain ⟨ha₀,ha₁⟩ := ha S hs
  obtain ⟨hb₀,hb₁⟩ := hb _ ha₁
  constructor
  · rw [show S ∩ (A ∪ B) = (S ∩ A) ∪ ((S ∩ Aᶜ) ∩ B) by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]]
    exact combine hf hg ha₀ hb₀ (by
      rw [disjoint_left]
      exact fun _ h k => k.1.2 h.2)
  · rw [compl_union,← inter_assoc]
    exact hb₁

theorem countable (hf : Integrable f μ) (hg : Integrable g μ)
    {A : ℕ → Set (Fin n → Ω)} (ha : ∀ i, Cut μ f g (A i)) :
    Cut μ f g (⋃ i, A i) := by
  have h : ∀ i, Cut μ f g (accumulate A i) := by
    intro i
    induction i with
    | zero => simpa using ha 0
    | succ i hi =>
      rw [accumulate_succ]
      exact union hf hg hi (ha _)
  rw [← iUnion_accumulate]
  intro S hs
  have p := fun i => (h i S hs).1
  have q := fun i => (h i S hs).2
  rw [compl_iUnion, inter_iUnion, inter_iInter]
  constructor
  · refine ⟨MeasurableSet.iUnion fun i => (p i).1,fun s sm => ?_⟩
    rw [iUnion_inter]
    have hm := fun i => (p i).1.inter (MeasurableSet.univ_pi sm)
    have ht : Monotone fun i => S ∩ accumulate A i ∩ pi univ s :=
      fun _ _ hij _ hx => ⟨⟨hx.1.1, monotone_accumulate hij hx.1.2⟩,hx.2⟩
    exact le_of_tendsto_of_tendsto
      (tendsto_setIntegral_of_monotone hm ht hf.integrableOn)
      (tendsto_setIntegral_of_monotone hm ht hg.integrableOn)
      (Eventually.of_forall fun i => (p i).2 s sm)
  · refine ⟨MeasurableSet.iInter fun i => (q i).1,fun s sm => ?_⟩
    rw [iInter_inter]
    have hm := fun i => (q i).1.inter (MeasurableSet.univ_pi sm)
    have ht : Antitone fun i => S ∩ (accumulate A i)ᶜ ∩ pi univ s :=
      fun _ _ hij _ hx => ⟨⟨hx.1.1, fun hv => hx.1.2 (monotone_accumulate hij hv)⟩,hx.2⟩
    exact le_of_tendsto_of_tendsto
      (tendsto_setIntegral_of_antitone hm ht ⟨0,hf.integrableOn⟩)
      (tendsto_setIntegral_of_antitone hm ht ⟨0,hg.integrableOn⟩)
      (Eventually.of_forall fun i => (q i).2 s sm)


theorem cut_of_measurable (hf : Integrable f μ) (hg : Integrable g μ)
    {S : Set (Fin n → Ω)} (hm : MeasurableSet S) : Cut μ f g S := by
  change MeasurableSet[MeasurableSpace.pi] S at hm
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hm
  change MeasurableSpace.GenerateMeasurable _ S at hm
  induction hm with
  | basic U hu =>
    obtain ⟨i,A,m,rfl⟩ := hu
    exact fun _ hs => ⟨cylinder m i hs,cylinder m.compl i hs⟩
  | empty =>
    intro T ht
    rw [inter_empty,compl_empty,inter_univ]
    exact ⟨empty,ht⟩
  | compl T _ ih =>
    intro U hu
    rw [compl_compl]
    exact (ih U hu).symm
  | iUnion T _ ih => exact countable hf hg ih

theorem le_ae (hf : Integrable f μ) (hg : Integrable g μ)
    (mf : Measurable f) (mg : Measurable g)
    (h : ∀ s : Fin n → Set Ω, (∀ i, MeasurableSet (s i)) →
      (∫ x in pi univ s, f x ∂μ) ≤ ∫ x in pi univ s, g x ∂μ) :
    f ≤ᵐ[μ] g := by
  have all : Good μ f g univ :=
    ⟨MeasurableSet.univ,fun s sm => by rw [univ_inter]; exact h s sm⟩
  let S := {x | g x ≤ f x}
  have ms : MeasurableSet S := measurableSet_le mg mf
  have hS := (cut_of_measurable hf hg ms univ all).1
  rw [univ_inter] at hS
  have hv := hS.2 (fun _ => univ) (fun _ => MeasurableSet.univ)
  have hl : (∫ x in S, f x ∂μ) ≤ ∫ x in S, g x ∂μ := by simpa using hv
  have hgf : g ≤ᵐ[μ.restrict S] f := ae_restrict_mem ms
  have eq := (integral_eq_iff_of_ae_le hg.integrableOn hf.integrableOn hgf).mp
    (le_antisymm (integral_mono_ae hg.integrableOn hf.integrableOn hgf) hl)
  have he : ∀ᵐ x ∂μ, x ∈ S → g x = f x := (ae_restrict_iff' ms).mp eq
  exact he.mono fun x hx => by
    rcases le_total (f x) (g x) with u|u
    · exact u
    · exact (hx u).ge

theorem abs_le_ae [IsFiniteMeasure μ] (hf : Integrable f μ) (mf : Measurable f)
    {ε : ℝ} (h : ∀ s : Fin n → Set Ω, (∀ i, MeasurableSet (s i)) →
      |∫ x in pi univ s, f x ∂μ| ≤ ε * μ.real (pi univ s)) :
    ∀ᵐ x ∂μ, |f x| ≤ ε := by
  have low : (fun _ => -ε) ≤ᵐ[μ] f := by
    refine le_ae (integrable_const _) hf measurable_const mf ?_
    intro s sm
    rw [setIntegral_const,smul_eq_mul,mul_neg,mul_comm]
    exact (abs_le.mp (h s sm)).1
  have high : f ≤ᵐ[μ] fun _ => ε := by
    refine le_ae hf (integrable_const _) mf measurable_const ?_
    intro s sm
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact (abs_le.mp (h s sm)).2
  exact (low.and high).mono fun _ hx => abs_le.mpr hx


theorem bounded [IsFiniteMeasure μ] (mf : Measurable f)
    {C : ℝ} (bound : ∀ x, |f x| ≤ C)
    {ε : ℝ} (h : ∀ s : Fin n → Set Ω, (∀ i, MeasurableSet (s i)) →
      |∫ x in pi univ s, f x ∂μ| ≤ ε * μ.real (pi univ s)) :
    ∀ᵐ x ∂μ, |f x| ≤ ε := by
  refine abs_le_ae ?_ mf h
  refine (integrable_const C).mono' mf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact bound x

open scoped ENNReal

/-- It suffices to test independent samples with different densities.
    The reference probability need not be atomless. -/
theorem densities (P : Measure Ω) [IsProbabilityMeasure P] (mf : Measurable f)
    {C : ℝ} (bound : ∀ x, |f x| ≤ C) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ Q : Fin n → Measure Ω, (∀ i, IsProbabilityMeasure (Q i)) →
      (∀ i, Q i ≪ P) → |∫ x, f x ∂Measure.pi Q| ≤ ε) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => P), |f x| ≤ ε := by
  refine bounded mf bound ?_
  intro s _sm
  let M := Measure.pi (fun _ : Fin n => P)
  let R := pi univ s
  by_cases hz : M R = 0
  · change |∫ x in R, f x ∂M| ≤ ε * M.real R
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure,abs_zero]
    exact mul_nonneg he ENNReal.toReal_nonneg
  have hn : ∀ i, P (s i) ≠ 0 := by
    intro i hi
    apply hz
    unfold M R
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  let Q := fun i => (P (s i))⁻¹ • P.restrict (s i)
  have hq : ∀ i, IsProbabilityMeasure (Q i) := by
    intro i
    constructor
    unfold Q
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hn i) (measure_ne_top _ _)
  have ac : ∀ i, Q i ≪ P := by
    intro i
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  have hr : M.restrict R = M R • Measure.pi Q := by
    unfold M R
    rw [Measure.restrict_pi_pi,Measure.pi_pi]
    apply Measure.pi_eq
    intro t _
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold Q
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,
      ENNReal.mul_inv_cancel (hn i) (measure_ne_top _ _),one_mul]
  change |∫ x in R, f x ∂M| ≤ ε * M.real R
  rw [hr,integral_smul_measure,smul_eq_mul,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,
    measureReal_def,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h Q hq ac) ENNReal.toReal_nonneg

end
end Rectangles
