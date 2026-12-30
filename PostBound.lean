module

public import RiskModel
public import ChartOptimum
public import BridgeMain

@[expose] public section

/-! ## Slice -/
section
open MeasureTheory Recovery Filter Set Shuffle
open scoped ENNReal
namespace Reversible
noncomputable section
variable {X : Type*} [MeasurableSpace X]

def win (X : Type*) : Set (X × Bool) := {x | x.2 = true}
theorem win_m (X : Type*) [MeasurableSpace X] : MeasurableSet (win X) :=
  measurable_snd (measurableSet_singleton true)
theorem win_eval (L R : Measure X) {T : Set (X × Bool)} (ht : MeasurableSet T)
    (hw : T ⊆ win X) : pair L R T = L (tag true ⁻¹' T) := by
  have h : tag false ⁻¹' T = ∅ := by
    ext x
    exact iff_of_false (fun z => Bool.false_ne_true (hw z)) (by simp)
  rw [pair,Measure.add_apply,Measure.map_apply (tag_meas _) ht,
      Measure.map_apply (tag_meas _) ht,h,measure_empty,add_zero]

end
end Reversible

end

/-! ## PostMean -/
section

/-! The deterministic estimator obtained by averaging the benchmark action
over the Markov kernel. All measurability statements are pointwise. -/
namespace Postprocess
open MeasureTheory Recovery
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {K : X → Measure Y} {f : Y → ℝ}

/-- The kernel is fixed across parameters. -/
def mean (K : X → Measure Y) (f : Y → ℝ) (x : X) := ∫ y, f y ∂K x

theorem mean_meas (hk : Markov K) (hf : Measurable f)
    (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) : Measurable (mean K f) := by
  have eq : mean K f = fun x => (∫⁻ y, ENNReal.ofReal (f y) ∂K x).toReal := by
    ext x
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => (hb y).1) hf.aestronglyMeasurable
  rw [eq]
  exact ((Measure.measurable_lintegral hf.ennreal_ofReal).comp hk.1).ennreal_toReal

theorem mean_range (hk : Markov K) (hf : Measurable f)
    (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (x : X) : mean K f x ∈ Set.Icc (0:ℝ) 1 := by
  haveI := hk.2 x
  have hi := SeedLoss.seed_int (K x) Set.univ hf hb
  rw [integrableOn_univ] at hi
  refine ⟨integral_nonneg (fun y => (hb y).1),?_⟩
  have h := integral_mono hi (integrable_const (1:ℝ)) (fun y => (hb y).2)
  simpa only [mean, integral_const, probReal_univ, one_smul] using h

theorem mean_jensen (hk : Markov K) (hf : Measurable f)
    (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (p : ℝ) (x : X) :
    (mean K f x - p)^2 ≤ ∫ y, (f y - p)^2 ∂K x := by
  haveI := hk.2 x
  simpa only [mean, SeedLoss.avg, Measure.restrict_univ,
    probReal_univ, div_one, one_mul] using SeedLoss.lower (K x) Set.univ hf hb p

theorem loss_lintegral (ν : Measure Y) [IsProbabilityMeasure ν] (hf : Measurable f)
    (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (p : ℝ) :
    ENNReal.ofReal (∫ y, (f y - p)^2 ∂ν) = ∫⁻ y, ENNReal.ofReal ((f y - p)^2) ∂ν := by
  have hi := SeedLoss.loss_int ν Set.univ hf hb p
  rw [integrableOn_univ] at hi
  exact ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

/-- Comparison of actual expected squared losses for each law. -/
theorem mean_loss_le (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (hk : Markov K) (law : μ.bind K = ν)
    (hf : Measurable f) (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (p : ℝ) :
    (∫ x, (mean K f x - p)^2 ∂μ) ≤ ∫ y, (f y - p)^2 ∂ν := by
  have hfm : Measurable (fun y => ENNReal.ofReal ((f y - p)^2)) :=
    ((hf.sub measurable_const).pow_const (2:ℕ)).ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp
  rw [loss_lintegral μ (mean_meas hk hf hb) (mean_range hk hf hb),
    loss_lintegral ν hf hb, ← law, Measure.lintegral_bind hk.1.aemeasurable hfm.aemeasurable]
  apply lintegral_mono
  intro x
  haveI := hk.2 x
  exact (ENNReal.ofReal_le_ofReal (mean_jensen hk hf hb p x)).trans_eq
    (loss_lintegral (K x) hf hb p)

end
end Postprocess

end

/-! ## PostStopped -/
section

/-! The risk defined by a series over stopping times is exactly the integral
over the joint law of the seed and the observed stopped prefix. -/
namespace Postprocess
open MeasureTheory LineMix LineExperiment LineModel Bridge
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

def onRecord (T : Action U E) (z : U × Shuffle.Tape E) := T.val z.2.1 (z.1,z.2.2)

theorem record_range (T : Action U E) (z : U × Shuffle.Tape E) :
    onRecord T z ∈ Set.Icc (0:ℝ) 1 := T.bd _ _

theorem record_meas (T : Action U E) (x₀ : E) : Measurable (onRecord T) := by
  intro s hs
  have eq : onRecord T ⁻¹' s = ⋃ n, (Prod.snd ⁻¹' Shuffle.event n) ∩
      (fun p : U × Shuffle.Tape E => (p.1,pad x₀ n p.2)) ⁻¹' (T.val n ⁻¹' s) := by
    ext p
    rcases p with ⟨w,⟨m,y⟩⟩
    simp [onRecord, Shuffle.event, pad]
  rw [eq]
  exact MeasurableSet.iUnion fun n => (measurable_snd (Shuffle.event_meas n)).inter
    ((measurable_fst.prodMk ((pad_meas x₀ n).comp measurable_snd)) (T.meas n hs))

variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]
variable {B : ℝ} {P : Measure E}

theorem stopped_prob (H : Within M D η B) (hp : P ∈ M.laws) :
    IsProbabilityMeasure (stopped D η P) := by
  haveI := M.prob P hp
  constructor
  rw [stopped, Measure.sum_apply _ MeasurableSet.univ, ← (moments M D η H P hp).1]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (inject_meas n) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, stop_mass]

theorem stopped_loss (H : Within M D η B) (hp : P ∈ M.laws) (T : Action U E) (p : ℝ) :
    HasSum (loss D T η P p) (∫ z, (onRecord T z - p)^2 ∂stopped D η P) := by
  haveI := stopped_prob M D η H hp
  have hm := record_meas T (Classical.choice (model_inhabit M))
  have hi := SeedLoss.loss_int (stopped D η P) Set.univ hm (record_range T) p
  rw [integrableOn_univ] at hi
  unfold stopped at hi
  apply (hasSum_integral_measure hi).congr_fun
  intro n
  have hfm : Measurable (fun z => (onRecord T z - p)^2) :=
    (hm.sub measurable_const).pow_const _
  rw [integral_map (inject_meas n).aemeasurable hfm.aestronglyMeasurable]
  rfl

theorem upper_iff (H : Within M D η B) (T : Action U E) (R : ℝ) :
    upper M D η T R ↔ ∀ P ∈ M.laws,
      (∫ z, (onRecord T z - P.real M.A)^2 ∂stopped D η P) ≤ R := by
  constructor
  · intro h Q hQ
    obtain ⟨L,hL,hs⟩ := h Q hQ
    exact ((stopped_loss M D η H hQ T _).unique hs).le.trans hL
  · exact fun h Q hQ => ⟨_,h Q hQ,stopped_loss M D η H hQ T _⟩

theorem levels_bdd (H : Within M D η B) : BddBelow (levels M D η) := by
  refine ⟨0,?_⟩
  rintro R ⟨T,hT⟩
  obtain ⟨Q,hQ⟩ := M.populated
  exact (integral_nonneg fun _ => sq_nonneg _).trans
    ((upper_iff M D η H T R).mp hT Q hQ)

end
end Postprocess

end

/-! ## PostOrder -/
section

/-! Blackwell comparison on the actual stopped experiments, with possibly
different observation-independent seed spaces. -/
namespace Postprocess
open MeasureTheory LineMix LineExperiment LineModel Bridge Recovery
open scoped ENNReal
noncomputable section
variable {E U W : Type*} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace W]
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- One kernel must work for every parameter law in the model. -/
def Simulates (M : Model E) (A : Measure E → Measure X) (B : Measure E → Measure Y) :=
  ∃ K : X → Measure Y, Markov K ∧ ∀ P ∈ M.laws, (A P).bind K = B P

variable {M : Model E} {A : Measure E → Measure X} {B : Measure E → Measure Y}
variable {C : Measure E → Measure Z}

theorem Simulates.trans (h : Simulates M A B) (g : Simulates M B C) : Simulates M A C := by
  obtain ⟨K,hk,law⟩ := h
  obtain ⟨J,hj,out⟩ := g
  refine ⟨_,markov_comp hk hj,?_⟩
  intro P hp
  rw [← Measure.bind_bind hk.1.aemeasurable hj.1.aemeasurable, law P hp, out P hp]

theorem mutual_iff : Mutual M A B ↔ Simulates M A B ∧ Simulates M B A := by
  constructor
  · rintro ⟨K,J,hk,hj,hs⟩
    exact ⟨⟨K,hk,fun P hp => (hs P hp).1⟩,⟨J,hj,fun P hp => (hs P hp).2⟩⟩
  · rintro ⟨⟨K,hk,hs⟩,⟨J,hj,hg⟩⟩
    exact ⟨K,J,hk,hj,fun P hp => ⟨hs P hp,hg P hp⟩⟩

/-- The averaged terminal action, evaluated at a given seed and stopped row. -/
def pull (K : U × Shuffle.Tape E → Measure Y) (f : Y → ℝ) (hk : Markov K)
    (hf : Measurable f) (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) : Action U E where
  val n y := mean K f (injectRow n y)
  meas n := (mean_meas hk hf hb).comp (inject_meas n)
  bd _ _ := mean_range hk hf hb _

variable {D : Design U E} {η : Measure U} [IsProbabilityMeasure η]
variable {F : Design W E} {ν : Measure W} [IsProbabilityMeasure ν]
variable {b c R : ℝ}

/-- A decision rule on any simulated family can be made deterministic on the
original seeded records, without any increase in worst-case loss. -/
theorem transfer (H : Within M D η b) (h : Simulates M (stopped D η) B)
    (prob : ∀ P ∈ M.laws, IsProbabilityMeasure (B P)) {f : Y → ℝ}
    (hf : Measurable f) (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ P ∈ M.laws, (∫ y, (f y - P.real M.A)^2 ∂B P) ≤ R) :
    ∃ T, upper M D η T R := by
  obtain ⟨K,hk,law⟩ := h
  refine ⟨pull K f hk hf hb, (upper_iff M D η H _ _).mpr ?_⟩
  intro P hp
  haveI := stopped_prob M D η H hp
  haveI := prob P hp
  exact (mean_loss_le _ _ hk (law P hp) hf hb (P.real M.A)).trans (hr P hp)

theorem levels_mono (H : Within M D η b) (G : Within M F ν c)
    (h : Simulates M (stopped D η) (stopped F ν)) : levels M F ν ⊆ levels M D η := by
  rintro R ⟨T,hT⟩
  exact transfer H h (fun _ hp => stopped_prob M F ν G hp)
    (record_meas T (Classical.choice (model_inhabit M))) (record_range T)
    ((upper_iff M F ν G T R).mp hT)

theorem risk_anti (H : Within M D η b) (G : Within M F ν c)
    (h : Simulates M (stopped D η) (stopped F ν)) : risk M D η ≤ risk M F ν := by
  apply le_csInf (LineModel.inhabited M F ν G)
  intro R hR
  exact csInf_le (levels_bdd M D η H) (levels_mono H G h hR)

theorem equivalent_risk (H : Within M D η b) (G : Within M F ν c)
    (h : Mutual M (stopped D η) (stopped F ν)) : risk M D η = risk M F ν :=
  le_antisymm (risk_anti H G (mutual_iff.mp h).1) (risk_anti G H (mutual_iff.mp h).2)

end
end Postprocess

end

/-! ## Optimum -/
section
/-! The maximum common reversible fraction, with no hypothesis on the two kernels. -/
open MeasureTheory Filter Set Recovery Shuffle LineModel Bridge Benchmark LineExperiment
open scoped ENNReal
namespace Reversible
noncomputable section
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
variable {η : Measure W} [IsProbabilityMeasure η] {d : W × Tape X → ℝ≥0∞}
variable {s : ℝ≥0∞}

def marked (X : Type*) [MeasurableSpace X] :
    UniversalBranch.Chart (Tape X × Bool) (Tape X) where
  S := win _
  t := tag true
  read := Prod.fst
  hs := win_m _
  ht := tag_meas _
  hr := measurable_fst
  mem := fun _ => rfl
  ret := fun _ => rfl

variable (M : Model X) (D : Design W X) (η : Measure W) [IsProbabilityMeasure η] (u : Budget)

def attainable (s : ℝ≥0∞) : Prop :=
  s ≤ 1 ∧ ∃ K : W × Tape X → Measure (Tape X × Bool),
    ∃ J : Tape X × Bool → Measure (W × Tape X), Markov K ∧ Markov J ∧
    ∀ P ∈ M.laws, ∃ R : Measure (Tape X), IsProbabilityMeasure R ∧
      (∫⁻ x, cost x ∂R) ≤ ENNReal.ofReal u.B ∧
      (stopped D η P).bind K =
        pair (s • (base P).withDensity (profile (target u))) ((1-s) • R) ∧
      (pair (s • (base P).withDensity (profile (target u))) ((1-s) • R)).bind J =
        stopped D η P

def reversible :=
  level (fun P => P ∈ M.laws) (sym (density η (weight D))) (target u)

theorem necessary (hm : Saturated M) (H : Within M D η u.B)
    (h : attainable M D η u s) : s ≤ reversible M D η u := by
  obtain ⟨hs,K,J,k,j,run⟩ := h
  have hd := weight_meas D (Classical.choice (model_inhabit M))
  apply UniversalBranch.cap (marked X) hd (weight_le D) hm k j (target_one u) hs
  intro P hP
  haveI := M.prob _ hP
  obtain ⟨R,_,_,a,b⟩ := run _ hP
  rw [←raw_stopped] at a b
  refine ⟨mass_prob η P hd (moments M D η H P hP).1,by rw [a,b],?_⟩
  intro T ht sub
  rw [a,win_eval _ _ ht sub]
  rfl

theorem achieved (H : Within M D η u.B) :
    attainable M D η u (reversible M D η u) := by
  have hd := weight_meas D (Classical.choice (model_inhabit M))
  have ht (P : Measure X) (hP : P ∈ M.laws) :
      Result η P (weight D) (fallback η X) (profile (target u))
        (reversible M D η u) (ENNReal.ofReal u.B) := by
    haveI := M.prob _ hP
    obtain ⟨tot,bud⟩ := moments M D η H P hP
    exact attain_level η (fun P => P ∈ M.laws) hd (weight_le D) (fallback η X) (target_one u)
      ENNReal.ofReal_ne_top (target_average u) P hP (mass_prob η P hd tot)
      ((mass_moment η P hd (fun n => n)).le.trans bud)
  obtain ⟨Q,hq⟩ := M.populated
  haveI := M.prob _ hq
  have hw := level_le_one η (fun P => P ∈ M.laws) hd (weight_le D)
    (fallback η X) (target_one u) Q hq (mass_prob η Q hd (moments M D η H Q hq).1)
  refine ⟨hw,_,_,(ht Q hq).1,(ht Q hq).2.1,?_⟩
  intro P hP
  haveI := M.prob _ hP
  rw [←raw_stopped]
  exact (ht P hP).2.2

/-- Paper 01, Theorem 5.2. Both the upper bound and the optimal kernels. -/
theorem largest (hm : Saturated M) (H : Within M D η u.B) :
    IsGreatest {s | attainable M D η u s} (reversible M D η u) :=
  ⟨achieved M D η u H, fun _ hs => necessary M D η u hm H hs⟩

end
end Reversible

end

/-! ## PostBenchmark -/
section

/-! The reference experiment can be taken with or without its independent
length-selection seed. The implication from simulation to optimality
requires only the binary-line condition. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Benchmark Recovery
open scoped ENNReal
noncomputable section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {M : Model E} {D : Design U E} {η : Measure U} [IsProbabilityMeasure η]



variable {u : Budget}

theorem reference_prob (M : Model E) (u : Budget) {P : Measure E} (hp : P ∈ M.laws) :
    IsProbabilityMeasure (reference u P) := by
  haveI := stopped_prob M _ _ (LineBenchmark.affordable u M) hp
  unfold reference
  infer_instance

theorem reference_mutual (M : Model E) (u : Budget) :
    Mutual M (reference u) (stopped (LineBenchmark.design u) (LineBenchmark.coin u)) :=
  keep_seed M u

omit [IsProbabilityMeasure η] in
theorem simulates_reference_iff :
    Simulates M (stopped D η) (reference u) ↔
    Simulates M (stopped D η) (stopped (LineBenchmark.design u) (LineBenchmark.coin u)) := by
  obtain ⟨h,g⟩ := mutual_iff.mp (reference_mutual M u)
  exact ⟨fun H => H.trans h,fun H => H.trans g⟩

theorem seeded_converse (H : Within M D η u.B)
    (h : Simulates M (stopped D η) (stopped (LineBenchmark.design u) (LineBenchmark.coin u))) :
    risk M D η = value M u :=
  le_antisymm (risk_anti H (LineBenchmark.affordable u M) h)
    (((LineBenchmark.theorem_one u M η).2.2 D H).1)

theorem converse (H : Within M D η u.B) (h : Simulates M (stopped D η) (reference u)) :
    risk M D η = value M u := seeded_converse H (simulates_reference_iff.mp h)

theorem seeded_iff (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔
    Simulates M (stopped D η) (stopped (LineBenchmark.design u) (LineBenchmark.coin u)) :=
  ⟨fun h => (mutual_iff.mp (exact_recovery M D η u hc H h)).1,seeded_converse H⟩

theorem simulates_iff (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔ Simulates M (stopped D η) (reference u) :=
  (seeded_iff hc H).trans simulates_reference_iff.symm

theorem mutual_reference_iff (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔ Mutual M (stopped D η) (reference u) := by
  constructor
  · intro eq
    obtain ⟨_,g⟩ := mutual_iff.mp (exact_recovery M D η u hc H eq)
    exact mutual_iff.mpr ⟨(simulates_iff hc H).mp eq,
      (mutual_iff.mp (reference_mutual M u)).1.trans g⟩
  · exact fun h => converse H (mutual_iff.mp h).1

theorem seeded_mutual_iff (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔
      Mutual M (stopped D η) (stopped (LineBenchmark.design u) (LineBenchmark.coin u)) :=
  ⟨exact_recovery M D η u hc H,fun h => seeded_converse H (mutual_iff.mp h).1⟩

/-- A single bounded measurable action on the ordered observation tape
attains the benchmark value without access to the random seed. -/
theorem reference_attains (M : Model E) (u : Budget) :
    ∃ f : Shuffle.Tape E → ℝ, Measurable f ∧ (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ P ∈ M.laws, (∫ y, (f y - P.real M.A)^2 ∂reference u P) ≤ value M u := by
  let ν := LineBenchmark.coin u
  let F := LineBenchmark.design (E:=E) u
  have G := LineBenchmark.affordable u M
  obtain ⟨T,hT⟩ := ((LineBenchmark.theorem_one u M ν).2.2 F G).2.2
    (LineBenchmark.counts u M)
  obtain ⟨K,hk,law⟩ := (mutual_iff.mp (reference_mutual M u)).1
  have hm := record_meas T (Classical.choice (model_inhabit M))
  refine ⟨mean K (onRecord T),mean_meas hk hm (record_range T),
    mean_range hk hm (record_range T),?_⟩
  intro P hp
  haveI := stopped_prob M F ν G hp
  haveI := reference_prob M u hp
  exact (mean_loss_le _ _ hk (law P hp) hm (record_range T) (P.real M.A)).trans
    ((upper_iff M F ν G T _).mp hT P hp)

end
end Postprocess

end

/-! ## PostExtract -/
section

/-! An extraction imposes only a condition on the successful output. There
is no regularity or conditional-distribution assumption on the failure law. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Recovery
open scoped ENNReal
noncomputable section
variable {E X Y : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]


theorem good_meas (Y : Type*) [MeasurableSpace Y] : MeasurableSet (good Y) :=
  measurable_snd (measurableSet_singleton true)





theorem bind_prob (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → Measure Y} (hk : Markov K) : IsProbabilityMeasure (μ.bind K) := by
  haveI := hk.2
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hk.1.aemeasurable]
  simp

theorem success_mass (Q : Measure (Y × Bool)) : success Q Set.univ = Q (good Y) := by
  rw [success, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]

theorem success_pair (S F : Measure Y) : success (pair S F) = S := by
  have yes : tag (X:=Y) true ⁻¹' good Y = Set.univ := by ext; simp [tag,good]
  have no : tag (X:=Y) false ⁻¹' good Y = ∅ := by ext; simp [tag,good]
  rw [success,pair,Measure.restrict_add,Measure.restrict_map (tag_meas true) (good_meas Y),
    Measure.restrict_map (tag_meas false) (good_meas Y),yes,no,Measure.restrict_univ,
    Measure.restrict_empty,Measure.map_zero,add_zero,Measure.map_map measurable_fst (tag_meas true)]
  exact Measure.map_id

theorem success_tag (S : Measure Y) : success (S.map (tag true)) = S := by
  simpa only [pair,Measure.map_zero,add_zero] using success_pair S 0

theorem exact_extract {M : Model E} {A : Measure E → Measure X} {B : Measure E → Measure Y}
    (h : Simulates M A B) : Extract M A B 0 := by
  obtain ⟨K,hk,law⟩ := h
  have t := deterministic (tag_meas (X:=Y) true)
  refine ⟨⟨le_rfl,zero_le_one⟩,_,markov_comp hk t,?_⟩
  intro P hp
  rw [← Measure.bind_bind hk.1.aemeasurable t.1.aemeasurable,law P hp,
    Measure.bind_dirac_eq_map _ (tag_meas true),success_tag,sub_zero,ENNReal.ofReal_one,one_smul]

theorem exact_simulates {M : Model E} {A : Measure E → Measure X} {B : Measure E → Measure Y}
    (pa : ∀ P ∈ M.laws, IsProbabilityMeasure (A P)) (pb : ∀ P ∈ M.laws, IsProbabilityMeasure (B P))
    (h : Extract M A B 0) : Simulates M A B := by
  obtain ⟨_,K,hk,law⟩ := h
  have t := deterministic (measurable_fst : Measurable (Prod.fst : Y × Bool → Y))
  refine ⟨_,markov_comp hk t,?_⟩
  intro P hp
  haveI := pa P hp
  haveI := pb P hp
  haveI := bind_prob (A P) hk
  have eq := law P hp
  rw [sub_zero,ENNReal.ofReal_one,one_smul] at eq
  have hg : (A P).bind K (good Y) = 1 := by
    rw [← success_mass,eq,measure_univ]
  have ha : ∀ᵐ z ∂(A P).bind K, z ∈ good Y := by
    rw [ae_iff]
    change (A P).bind K (good Y)ᶜ = 0
    rw [prob_compl_eq_one_sub (good_meas Y),hg,tsub_self]
  rw [← Measure.bind_bind hk.1.aemeasurable t.1.aemeasurable,
    Measure.bind_dirac_eq_map _ measurable_fst, ← eq,success,Measure.restrict_eq_self_of_ae_mem ha]

def halfOnFailure (f : Y → ℝ) (z : Y × Bool) := if z.2 = true then f z.1 else 1/2

theorem half_meas {f : Y → ℝ} (hf : Measurable f) : Measurable (halfOnFailure f) :=
  Measurable.ite (good_meas Y) (hf.comp measurable_fst) measurable_const

omit [MeasurableSpace Y] in
theorem half_range {f : Y → ℝ} (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (z : Y × Bool) :
    halfOnFailure f z ∈ Set.Icc (0:ℝ) 1 := by
  unfold halfOnFailure
  split
  · exact hb _
  · constructor <;> norm_num

/-- Exact risk of using a reference rule on success and 1/2 on failure. -/
theorem half_loss (Q : Measure (Y × Bool)) [IsProbabilityMeasure Q]
    (ν : Measure Y) [IsProbabilityMeasure ν] {t : ℝ} (ht : t ≤ 1)
    (law : success Q = ENNReal.ofReal (1-t) • ν)
    {f : Y → ℝ} (hf : Measurable f) (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (p : ℝ) :
    (∫ z, (halfOnFailure f z - p)^2 ∂Q) =
      (1-t) * (∫ y, (f y - p)^2 ∂ν) + t * (1/2 - p)^2 := by
  have hs := good_meas Y
  have hi := SeedLoss.loss_int Q Set.univ (half_meas hf) (half_range hb) p
  rw [integrableOn_univ] at hi
  have hm : Measurable (fun y => (f y - p)^2) :=
    (hf.sub measurable_const).pow_const _
  have ht' := sub_nonneg.mpr ht
  have hg : Q.real (good Y) = 1-t := by
    rw [measureReal_def, ← success_mass,law,Measure.smul_apply,smul_eq_mul,
      measure_univ,mul_one,ENNReal.toReal_ofReal ht']
  rw [← integral_add_compl hs hi]
  congr 1
  · calc
      _ = ∫ z in good Y, (f z.1 - p)^2 ∂Q := by
        apply setIntegral_congr_fun hs
        intro z hz
        change (halfOnFailure f z - p)^2 = _
        rw [halfOnFailure, if_pos (show z.2 = true from hz)]
      _ = ∫ y, (f y - p)^2 ∂success Q := by
        rw [success,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
      _ = _ := by
        rw [law,integral_smul_measure,ENNReal.toReal_ofReal ht',smul_eq_mul]
  · calc
      _ = ∫ _ in (good Y)ᶜ, (1/2 - p)^2 ∂Q := by
        apply setIntegral_congr_fun hs.compl
        intro z hz
        change (halfOnFailure f z - p)^2 = _
        rw [halfOnFailure,if_neg (show ¬z.2 = true from hz)]
      _ = _ := by
        rw [setIntegral_const,smul_eq_mul,measureReal_compl hs,probReal_univ,
          hg,sub_sub_cancel]

end
end Postprocess

end

/-! ## PostGap -/
section

/-! Converse bounds for arbitrary extraction, including infima over kernels
which need not be attained. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Benchmark Recovery Filter
open scoped ENNReal Topology
noncomputable section
variable {E U X Y : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable [MeasurableSpace X] [MeasurableSpace Y]

theorem all_failure (M : Model E) (A : Measure E → Measure X)
    (B : Measure E → Measure Y) (y : Y) : Extract M A B 1 := by
  let f := fun _ : X => (y,false)
  have hf : Measurable f := measurable_const
  have he : f ⁻¹' good Y = ∅ := by ext; simp [good,f]
  refine ⟨⟨zero_le_one,le_rfl⟩,_,deterministic hf,?_⟩
  intro P _
  rw [Measure.bind_dirac_eq_map _ hf,success,Measure.restrict_map hf (good_meas Y),
    he,Measure.restrict_empty,Measure.map_zero,Measure.map_zero,sub_self,
    ENNReal.ofReal_zero,zero_smul]

variable {M : Model E} {D : Design U E} {η : Measure U} [IsProbabilityMeasure η]
variable {u : Budget} {t : ℝ}




omit [IsProbabilityMeasure η] in
theorem failures_nonempty : (failures M D η u).Nonempty :=
  ⟨1,all_failure M _ _ (Shuffle.tagRow 0 Fin.elim0)⟩

omit [IsProbabilityMeasure η] in
theorem failures_bdd : BddBelow (failures M D η u) :=
  ⟨0,fun _ ht => ht.1.1⟩

omit [IsProbabilityMeasure η] in
theorem tExt_le (ht : t ∈ failures M D η u) : tExt M D η u ≤ t :=
  csInf_le failures_bdd ht

omit [IsProbabilityMeasure η] in
theorem tExt_range : tExt M D η u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_csInf failures_nonempty (fun _ ht => ht.1.1),
    tExt_le (all_failure M _ _ (Shuffle.tagRow 0 Fin.elim0))⟩

theorem extract_zero_iff (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔ Extract M (stopped D η) (reference u) 0 :=
  (simulates_iff hc H).trans ⟨exact_extract, exact_simulates
    (fun _ hp => stopped_prob M D η H hp) (fun _ hp => reference_prob M u hp)⟩

theorem extraction_action (H : Within M D η u.B)
    (h : Extract M (stopped D η) (reference u) t) :
    ∃ T, upper M D η T ((1-t) * value M u + t * (1/4)) := by
  obtain ⟨ht,K,hk,law⟩ := h
  obtain ⟨f,hf,hb,hr⟩ := reference_attains M u
  let Q := fun P => (stopped D η P).bind K
  have pq : ∀ P ∈ M.laws, IsProbabilityMeasure (Q P) := by
    intro P hp
    haveI := stopped_prob M D η H hp
    exact bind_prob _ hk
  have hs : Simulates M (stopped D η) Q := ⟨K,hk,fun _ _ => rfl⟩
  refine transfer H hs pq (half_meas hf) (half_range hb) ?_
  intro P hp
  haveI := M.prob P hp
  haveI := pq P hp
  haveI := reference_prob M u hp
  rw [half_loss (Q P) (reference u P) ht.2 (law P hp) hf hb]
  have hp' := parameter M P
  have hq : (1/2 - P.real M.A)^2 ≤ 1/4 := by nlinarith [hp'.1,hp'.2]
  exact add_le_add (mul_le_mul_of_nonneg_left (hr P hp) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hq ht.1)

/-- The converse inequality in the paper, with neither fullness nor a
finite horizon nor attainment of the adaptive risk as an assumption. -/
theorem extraction_gap (H : Within M D η u.B)
    (h : Extract M (stopped D η) (reference u) t) :
    0 ≤ risk M D η - value M u ∧ risk M D η - value M u ≤ (1/4 - value M u) * t := by
  have lo : value M u ≤ risk M D η := ((LineBenchmark.theorem_one u M η).2.2 D H).1
  have hi : risk M D η ≤ (1-t) * value M u + t * (1/4) :=
    csInf_le (levels_bdd M D η H) (extraction_action H h)
  exact ⟨sub_nonneg.mpr lo,by linarith only [hi]⟩

theorem extraction_gap_limit (H : Within M D η u.B) {v : ℕ → ℝ}
    (h : ∀ n, Extract M (stopped D η) (reference u) (v n)) (lim : Tendsto v atTop (𝓝 t)) :
    risk M D η - value M u ≤ (1/4 - value M u) * t :=
  ge_of_tendsto (lim.const_mul _) (Eventually.of_forall fun n => (extraction_gap H (h n)).2)

theorem infimum_gap (H : Within M D η u.B) :
    risk M D η - value M u ≤ (1/4 - value M u) * tExt M D η u := by
  obtain ⟨v,_,lim,hv⟩ := exists_seq_tendsto_sInf
    (failures_nonempty (M:=M) (D:=D) (η:=η) (u:=u)) failures_bdd
  exact extraction_gap_limit H hv lim

theorem infimum_zero_iff (hc : Saturated M) (H : Within M D η u.B) :
    risk M D η = value M u ↔ tExt M D η u = 0 := by
  constructor
  · intro eq
    exact le_antisymm (tExt_le ((extract_zero_iff hc H).mp eq)) tExt_range.1
  · intro eq
    have h := infimum_gap H
    rw [eq,mul_zero] at h
    exact le_antisymm (sub_nonpos.mp h) (((LineBenchmark.theorem_one u M η).2.2 D H).1)

theorem limiting_equivalence (hc : Saturated M) (H : Within M D η u.B)
    {v : ℕ → ℝ} (h : ∀ n, Extract M (stopped D η) (reference u) (v n))
    (lim : Tendsto v atTop (𝓝 0)) : Mutual M (stopped D η) (reference u) := by
  have a := extraction_gap_limit H h lim
  rw [mul_zero] at a
  exact (mutual_reference_iff hc H).mp
    (le_antisymm (sub_nonpos.mp a) (((LineBenchmark.theorem_one u M η).2.2 D H).1))

end
end Postprocess

end

/-! ## PostBranch -/
section

/-! An observed decomposition may use an arbitrary measurable carrier Z.
The distinguished branch has a measurable encoding and a measurable
decoder. On the other branch the law and the length may depend on the
design but the length is a common measurable function. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Benchmark Recovery
open scoped ENNReal
noncomputable section
universe e v
variable {E : Type e} {U : Type v} [MeasurableSpace E] [MeasurableSpace U]
variable {Z : Type*} [MeasurableSpace Z]



variable {M : Model E} {D : Design U E} {η : Measure U} {u : Budget} {t : ℝ}

theorem branch_extract (h : DecomposeOn M D η u t Z) :
    Extract M (stopped D η) (reference u) t := by
  obtain ⟨ht,i,r,_,K,_,hi,hr,_,hk,_,eq,hP⟩ := h
  have dr := deterministic hr
  refine ⟨ht,_,markov_comp hk dr,?_⟩
  intro P hp
  obtain ⟨R,_,bad,_,law,_⟩ := hP P hp
  have hz : ((ENNReal.ofReal t • R).map r).restrict (good (Shuffle.Tape E)) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.map_apply hr (good_meas _),Measure.smul_apply,bad,smul_zero]
  rw [← Measure.bind_bind hk.1.aemeasurable dr.1.aemeasurable,
    Measure.bind_dirac_eq_map _ hr,law,Measure.map_add _ _ hr,Measure.map_map hr hi,eq,
    success,Measure.restrict_add,hz,add_zero]
  exact success_tag _




theorem dec_extract : decompositions M D η u ⊆ failures M D η u := by
  rintro t ⟨Z,ms,h⟩
  exact branch_extract h

theorem dec_bdd : BddBelow (decompositions M D η u) := failures_bdd.mono dec_extract

theorem tDec_le (h : t ∈ decompositions M D η u) : tDec M D η u ≤ t :=
  csInf_le dec_bdd h

theorem tExt_le_tDec (h : (decompositions M D η u).Nonempty) :
    tExt M D η u ≤ tDec M D η u :=
  le_csInf h fun _ ht => tExt_le (dec_extract ht)

end
end Postprocess

end

/-! ## PostBound -/
section

/-! Every observable success branch, with arbitrary measurable residual
carrier and arbitrary Markov kernels, determines a chart as required by
the likelihood comparison. -/
namespace Postprocess
open MeasureTheory LineExperiment LineModel Bridge Benchmark Recovery
open scoped ENNReal
noncomputable section
variable {E U Z : Type*} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace Z]
variable {M : Model E} {D : Design U E} {η : Measure U} [IsProbabilityMeasure η]
variable {u : Budget} {t : ℝ}

theorem branch_cap (hc : Saturated M) (H : Within M D η u.B)
    (h : DecomposeOn M D η u t Z) :
    ENNReal.ofReal (1-t) ≤ Reversible.reversible M D η u := by
  obtain ⟨ht,i,r,_,K,J,hi,hr,_,hk,hj,eq,hP⟩ := h
  have eq' (y : Shuffle.Tape E) : r (i y) = (y,true) := congrFun eq y
  let C : UniversalBranch.Chart Z (Shuffle.Tape E) :=
    { S := r ⁻¹' good (Shuffle.Tape E)
      t := i
      read := Prod.fst ∘ r
      hs := hr (good_meas _)
      ht := hi
      hr := measurable_fst.comp hr
      mem := fun y => by
        change (r (i y)).2 = true
        rw [eq']
      ret := fun y => by
        change (r (i y)).1 = y
        rw [eq'] }
  have hs : ENNReal.ofReal (1-t) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (sub_le_self (1:ℝ) ht.1)
  apply UniversalBranch.upper C D u hc hk hj hs
  intro P hp
  haveI := M.prob P hp
  obtain ⟨R,_,hr0,_,law,back⟩ := hP P hp
  unfold UniversalBranch.SplitFor
  rw [raw_stopped]
  refine ⟨stopped_prob M D η H hp,back,?_⟩
  intro T hT sub
  have hz : R T = 0 := measure_mono_null sub hr0
  rw [law,Measure.add_apply,Measure.map_apply hi hT,Measure.smul_apply _ R T,hz,smul_zero,
    add_zero,reference,benchmark_law]

theorem branch_min (hc : Saturated M) (H : Within M D η u.B)
    (h : DecomposeOn M D η u t Z) :
    1 - (Reversible.reversible M D η u).toReal ≤ t := by
  have f := ne_top_of_le_ne_top ENNReal.one_ne_top (Reversible.achieved M D η u H).1
  have a := ENNReal.toReal_mono f (branch_cap hc H h)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h.1.2)] at a
  linarith only [a]

end
end Postprocess

end
