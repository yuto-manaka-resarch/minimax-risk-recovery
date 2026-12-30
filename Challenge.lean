module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Restricted minimax risk, optimal stopping lengths and recoverability

Statement of the selected conjunction from Theorem 2.3, hexagon:2612.11781v1.
The experiment uses a probability seed and records the newest observation first.
The seed and decision rule are known. For the precise statistical scope see Scope.md.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Recovery
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
def Markov (K : X → Measure Y) : Prop :=
  Measurable K ∧ ∀ x, IsProbabilityMeasure (K x)

def tag (i : Bool) (x : X) := (x,i)
end Recovery

/-! ### Budget and risk calibration -/
namespace Benchmark
structure Budget where
  r : ℕ
  B : ℝ
  low : (r:ℝ) < B
  high : B ≤ (r:ℝ)+1
end Benchmark

namespace BayesSum
def a (r : ℕ) (c : ℝ) := ((r:ℝ)+c)*(r+1+c)

def rho (c : ℝ) := c/(1+c)

def score (l c : ℝ) := (c^2-l)/(l+c)^2

def cost (l c : ℝ) := l/(l+c)^2

def rootEquation (r : ℕ) (B c : ℝ) : Prop :=
  ((r:ℝ)+1-B)*score r c + (B-r)*score ((r:ℝ)+1) c = 0

def value (r : ℕ) (B c : ℝ) :=
  ((r:ℝ)+1-B)*cost r c + (B-r)*cost ((r:ℝ)+1) c

def factor (r : ℕ) (c : ℝ) := 2/((r:ℝ)+2+c)
end BayesSum

namespace MarkBounds
def rising (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => rising a n * (a+n)
end MarkBounds

namespace Ultra
open MarkBounds
def rise (a : ℝ) (j : ℕ) := rising a j / (j.factorial : ℝ)

def evenK (c ρ : ℝ) (s : ℕ) := (1 + 2*(s:ℝ)/(c+2)) * rise (c+2) s / ρ

def oddK (c ρ : ℝ) (s : ℕ) := 2 * rise (c+3) s / ρ

def constant (c ρ : ℝ) (r : ℕ) :=
  if r % 2 = 0 then evenK c ρ (r/2) else oddK c ρ (r/2)
end Ultra

namespace NikGap
open BayesSum Benchmark
def H (r : ℕ) (c : ℝ) :=
  if c = 0 then 4 else Ultra.constant c 1 r * (4*a r c / (rho c * factor r c))

def calibrated (u : Budget) (c V : ℝ) :=
  (u.B ≤ 1/2 ∧ c = 0 ∧ V = (1-u.B)/4) ∨
  (1/2 < u.B ∧ 0 < c ∧ rootEquation u.r u.B c ∧
    (∀ y : ℝ, 0 < y → rootEquation u.r u.B y → y = c) ∧ V = value u.r u.B c/4)
end NikGap

/-! ### The amplification factor for a random-length record -/
namespace Polarized
open Finset
def A (n : ℕ) : ℝ :=
  (∑ j ∈ range (n+1), (n.choose j:ℝ) * (j:ℝ)^n) / n.factorial
end Polarized

namespace Shuffle
open Polarized
abbrev Row (X : Type*) (n : ℕ) := Fin n → X

abbrev Tape (X : Type*) := Σ n : ℕ, Row X n
variable {X : Type*} [MeasurableSpace X]
def tagRow (n : ℕ) (x : Row X n) : Tape X := ⟨n,x⟩

def ratio (ω : ℕ → ℝ≥0∞) (I : Finset ℕ) (hi : I.Nonempty) :=
  I.sup' hi (fun n => A n / (ω n).toReal)
end Shuffle

/-! ### Experiment, measurable actions and model class -/
namespace RecordRisk
def unit := Set.Icc (0:ℝ) 1
end RecordRisk
open RecordRisk

namespace LineMix
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {n : ℕ} {p : ℝ}

abbrev Path (E : Type*) (n : ℕ) := Fin n → E

def mix (P Q : Measure E) (p : ℝ) :=
  ENNReal.ofReal (1-p) • P + ENNReal.ofReal p • Q

def base (η : Measure U) (P : Measure E) (n : ℕ) :=
  η.prod (Measure.pi (fun _ : Fin n => P))
end LineMix

namespace LineExperiment
open LineMix
structure Design (U E : Type*) [MeasurableSpace U] [MeasurableSpace E] where
  go : ∀ n, Set (U × Path E n)
  meas : ∀ n, MeasurableSet (go n)

structure Action (U E : Type*) [MeasurableSpace U] [MeasurableSpace E] where
  val : ∀ n, U × Path E n → ℝ
  meas : ∀ n, Measurable (val n)
  bd : ∀ n y, val n y ∈ unit
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable {n : ℕ} {p B : ℝ}

def past (y : U × Path E (n+1)) := (y.1, Fin.tail y.2)
variable (D : Design U E) (T : Action U E)

def reach : ∀ n, Set (U × Path E n)
  | 0 => Set.univ
  | n+1 => past ⁻¹' (reach n ∩ D.go n)

def stop (n : ℕ) := reach D n \ D.go n
variable (η : Measure U) [IsProbabilityMeasure η]
variable (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def spend (N : ℕ) :=
  ∑ n ∈ Finset.range N, (base η P (n+1)).real (reach D (n+1))

def mass (n : ℕ) := (base η P n).real (stop D n)

def loss (p : ℝ) (n : ℕ) :=
  ∫ y in stop D n, (T.val n y - p)^2 ∂base η P n
end LineExperiment

open LineExperiment LineMix
namespace LineModel
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U] {B p R : ℝ}

structure Model (E : Type*) [MeasurableSpace E] where
  A : Set E
  measurable : MeasurableSet A
  laws : Set (Measure E)
  populated : laws.Nonempty
  prob : ∀ P ∈ laws, IsProbabilityMeasure P
  cover : ∀ P ∈ laws, ∃ Q₀ Q₁ : Measure E, IsProbabilityMeasure Q₀ ∧ IsProbabilityMeasure Q₁ ∧
    Q₀ A = 0 ∧ Q₁ A = 1 ∧ (∀ t ∈ unit, mix Q₀ Q₁ t ∈ laws) ∧
    P = mix Q₀ Q₁ (P.real A)
variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]
variable (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def Within (B : ℝ) := ∀ R ∈ M.laws, ∀ N, spend D η R N ≤ B

def upper (T : Action U E) (R : ℝ) :=
  ∀ P ∈ M.laws, ∃ L, L ≤ R ∧ HasSum (loss D T η P (P.real M.A)) L

def levels : Set ℝ := {R | ∃ T, upper M D η T R}

def risk := sInf (levels M D η)

def adjacent (u : Benchmark.Budget) :=
  ∀ P ∈ M.laws, mass D η P u.r = (u.r:ℝ)+1-u.B ∧
    mass D η P (u.r+1) = u.B-u.r ∧
    ∀ n, n ≠ u.r → n ≠ u.r+1 → mass D η P n = 0
end LineModel

open LineModel Benchmark
namespace LineBenchmark
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable (u : Budget) (M : Model E) (P : Measure E) [IsProbabilityMeasure P]

def fixed (b : Bool) := if b then u.r+1 else u.r

def coin := mix (Measure.dirac false) (Measure.dirac true) (u.B-u.r)

def design : Design Bool E where
  go n := {y | n < fixed u y.1}
  meas n := measurable_fst ((Set.to_countable {b | n < fixed u b}).measurableSet)
end LineBenchmark

/-! ### The stopped experiment and two notions of recovery -/
open Recovery
namespace Bridge
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable (M : Model E) (D : Design U E) (η : Measure U) [IsProbabilityMeasure η]

def target (u : Budget) (n : ℕ) : ℝ≥0∞ :=
  if n = u.r then ENNReal.ofReal ((u.r:ℝ)+1-u.B)
  else if n = u.r+1 then ENNReal.ofReal (u.B-u.r) else 0

def support (u : Budget) : Finset ℕ := {u.r,u.r+1}

theorem support_nonempty (u : Budget) : (support u).Nonempty :=
  ⟨u.r, by simp [support]⟩

def Saturated (M : Model E) : Prop :=
  ∀ P ∈ M.laws, ∀ R : Measure E, IsProbabilityMeasure R → R ≪ P → R ∈ M.laws

def amplification (u : Budget) : ℝ :=
  Shuffle.ratio (target u) (support u) (support_nonempty u)

def injectRow (n : ℕ) (p : U × Path E n) : U × Shuffle.Tape E :=
  (p.1,Shuffle.tagRow n p.2)
variable (P : Measure E) [IsProbabilityMeasure P]

def stopped :=
  Measure.sum fun n => ((LineMix.base η P n).restrict (stop D n)).map (injectRow n)

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def Mutual (M : Model E) (L : Measure E → Measure X) (R : Measure E → Measure Y) :=
  ∃ K : X → Measure Y, ∃ J : Y → Measure X, Markov K ∧ Markov J ∧
    ∀ P ∈ M.laws, (L P).bind K = R P ∧ (R P).bind J = L P
end Bridge

open Bridge
namespace Postprocess
section
variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
def reference (u : Budget) (P : Measure E) :=
  (stopped (LineBenchmark.design u) (LineBenchmark.coin u) P).map Prod.snd

def value (M : Model E) (u : Budget) :=
  risk M (LineBenchmark.design u) (LineBenchmark.coin u)
end
section
variable {E X Y : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]

def good (Y : Type*) : Set (Y × Bool) := {z | z.2 = true}

def success (Q : Measure (Y × Bool)) := (Q.restrict (good Y)).map Prod.fst

def Extract (M : Model E) (A : Measure E → Measure X) (B : Measure E → Measure Y) (t : ℝ) :=
  t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ K : X → Measure (Y × Bool), Markov K ∧
    ∀ P ∈ M.laws, success ((A P).bind K) = ENNReal.ofReal (1-t) • B P
end
section
variable {E U X Y : Type*} [MeasurableSpace E] [MeasurableSpace U]
variable [MeasurableSpace X] [MeasurableSpace Y]
def failures (M : Model E) (D : Design U E) (η : Measure U) (u : Budget) : Set ℝ :=
  {t | Extract M (stopped D η) (reference u) t}

def tExt (M : Model E) (D : Design U E) (η : Measure U) (u : Budget) : ℝ :=
  sInf (failures M D η u)
end
section
universe e v
variable {E : Type e} {U : Type v} [MeasurableSpace E] [MeasurableSpace U]
variable {Z : Type*} [MeasurableSpace Z]

def DecomposeOn (M : Model E) (D : Design U E) (η : Measure U) (u : Budget) (t : ℝ)
    (Z : Type*) [MeasurableSpace Z] : Prop :=
  t ∈ Set.Icc (0:ℝ) 1 ∧
  ∃ i : Shuffle.Tape E → Z, ∃ read : Z → Shuffle.Tape E × Bool, ∃ cost : Z → ℝ≥0∞,
  ∃ K : U × Shuffle.Tape E → Measure Z, ∃ J : Z → Measure (U × Shuffle.Tape E),
    Measurable i ∧ Measurable read ∧ Measurable cost ∧ Markov K ∧ Markov J ∧
    read ∘ i = tag true ∧ ∀ P ∈ M.laws,
    ∃ R : Measure Z, IsProbabilityMeasure R ∧ R (read ⁻¹' good (Shuffle.Tape E)) = 0 ∧
    (∫⁻ z, cost z ∂R) ≤ ENNReal.ofReal u.B ∧
    (stopped D η P).bind K = (ENNReal.ofReal (1-t) • reference u P).map i +
      ENNReal.ofReal t • R ∧
    ((stopped D η P).bind K).bind J = stopped D η P

def decompositions (M : Model E) (D : Design U E) (η : Measure U) (u : Budget) : Set ℝ :=
  {t | ∃ Z : Type (max e v), ∃ _ : MeasurableSpace Z, DecomposeOn M D η u t Z}

def tDec (M : Model E) (D : Design U E) (η : Measure U) (u : Budget) :=
  sInf (decompositions M D η u)
end
end Postprocess

open Postprocess
namespace PaperMain
universe e v
variable {E : Type e} {U : Type v} [MeasurableSpace E] [MeasurableSpace U]

def K (b : Budget) (c : ℝ) : ℝ := 2 * NikGap.H b.r c * amplification b

/-- The reference design attains minimax risk. Equality determines the length law.
Saturation gives the recovery equivalences and an attained linear bound. -/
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
  sorry

end PaperMain
end
