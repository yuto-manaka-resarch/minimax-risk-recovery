module

public import Ordinary
public import Optimal
public import AppendixA

@[expose] public section

/-! ## IntegerMass -/
section

/-! Integer-budget refinement from positive Bernstein coefficients.
    Only the scalar beta integral estimate is an input to improved. -/
namespace IntegerMass
open MeasureTheory UniformGap RecordRisk BayesSum EventRisk CountGroups MarkBounds
open Finset
noncomputable section
variable {D : Plan} {c ε p : ℝ} {r n j : ℕ}

def scale (r : ℕ) (c : ℝ) := rho c * betaWeight r (1+c/2) 0

theorem scale_pos (r : ℕ) (hc : 0 < c) : 0 < scale r c :=
  mul_pos (by unfold rho; positivity)
    ((beta_weights r (1+c/2) (by positivity)).positive 0 (Nat.zero_le r))

def term (n j : ℕ) (x : ℝ) := x^j*(1-x)^(n-j)

theorem term_cont (n j : ℕ) : Continuous (term n j) :=
  (continuous_id'.pow _).mul ((continuous_const.sub continuous_id').pow _)

theorem term_bound (hp : p ∈ unit) (hj : j ≤ n) :
    term n j p ≤ 1/(n.choose j:ℝ) := by
  have hp0 := hp.1
  have hp1 : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have h : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [le_div_iff₀ h]
  calc
    _ ≤ (p+(1-p))^n := by
      rw [add_pow]
      exact single_le_sum (f:=fun k => p^k*(1-p)^(n-k)*(n.choose k:ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
    _ = 1 := by rw [show p+(1-p)=1 by ring,one_pow]

theorem term_integral (hc : 0 < c) (n j : ℕ) :
    (∫ x : I, term n j x ∂RecordGap.tilted (PosteriorBeta.prior c)) =
    ∫ p, p^j*(1-p)^(n-j)*tilt p ∂PosteriorBeta.prior c := by
  rw [RecordGap.tilt_integral (LowerComplete.concrete hc) _ (term_cont n j)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem count_bound {B : ℝ} (H : Feasible D B) (hc : 0 < c) (hp : p ∈ unit)
    (weights : ∀ j ≤ n, scale r c / (n.choose j:ℝ) ≤
      ∫ t, t^j*(1-t)^(n-j)*tilt t ∂PosteriorBeta.prior c) :
    scale r c * D.count p n ≤
      ∫ t : I, D.count t n ∂RecordGap.tilted (PosteriorBeta.prior c) := by
  let μ := RecordGap.tilted (PosteriorBeta.prior c)
  have : IsFiniteMeasure μ := RecordGap.finite (LowerComplete.concrete hc)
  have e (x : I) : D.count x n = ∑ j ∈ range (n+1), C D n j * term n j x :=
    count_eq H x.2 n
  have h (j : ℕ) (_ : j ∈ range (n+1)) :
      Integrable (fun x : I => C D n j * term n j x) μ :=
    (compact_integrable μ ((term_cont n j).comp continuous_subtype_val)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ h,count_eq H hp,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have g := mul_le_mul_of_nonneg_left (term_bound hp hj') (scale_pos r hc).le
  rw [← mul_div_assoc,mul_one] at g
  rw [integral_const_mul,term_integral hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.trans (weights j hj')) (tsum_nonneg fun _ => D.nonneg _)

theorem short_bound (H : Feasible D ((r:ℝ)+1)) (hc : 0 < c) (hp : p ∈ unit)
    (weights : ∀ n ≤ r, ∀ j ≤ n, scale r c / (n.choose j:ℝ) ≤
      ∫ t, t^j*(1-t)^(n-j)*tilt t ∂PosteriorBeta.prior c) :
    scale r c * short r ((r:ℝ)+1) (D.count p) ≤
      ∫ t : I, short r ((r:ℝ)+1) (D.count t) ∂RecordGap.tilted (PosteriorBeta.prior c) := by
  let μ := RecordGap.tilted (PosteriorBeta.prior c)
  have : IsFiniteMeasure μ := RecordGap.finite (LowerComplete.concrete hc)
  have h (n : ℕ) (hn : n ∈ range (r+1)) :
      Integrable (fun t : I => D.count t n * early r n) μ := by
    obtain ⟨b,hb⟩ := RecordGap.count_poly H r n (Nat.lt_succ_iff.mp (mem_range.mp hn))
    simp_rw [hb]
    exact (compact_integrable μ ((poly_cont b).comp continuous_subtype_val)).mul_const _
  simp only [short,sub_self,zero_add]
  rw [integral_finsetSum _ h,mul_sum]
  apply sum_le_sum
  intro n hn
  have hl := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have he : 0 ≤ early r n := by
    rw [early,ite_eq_left hl]
    have : (n:ℝ) ≤ r := by exact_mod_cast hl
    linarith
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (count_bound H hc hp (weights n hl)) he

def bound (r : ℕ) (c ε : ℝ) := (a r c * (4*ε) / factor r c) / scale r c

theorem improved (H : Feasible D ((r:ℝ)+1)) (hc : 0 < c)
    (hr : rootEquation r ((r:ℝ)+1) c)
    (upper : Approaches D (value r ((r:ℝ)+1) c + 4*ε))
    (weights : ∀ n ≤ r, ∀ j ≤ n, rho c * betaWeight r (1+c/2) 0 / (n.choose j:ℝ) ≤
      ∫ t, t^j*(1-t)^(n-j)*tilt t ∂PosteriorBeta.prior c) :
    ∀ p ∈ unit, short r ((r:ℝ)+1) (D.count p) ≤ bound r c ε ∧
      |D.count p (r+1)-1| ≤ 2 * bound r c ε := by
  intro p hp
  obtain ⟨v,hv⟩ := RecordGap.short_poly H r
  have h := RecordGap.poly_integral H hc (LowerComplete.concrete hc) hr upper v hv
  rw [add_sub_cancel_left] at h
  have step := short_bound H hc hp weights
  simp_rw [hv] at step
  have hu : short r ((r:ℝ)+1) (D.count p) ≤ bound r c ε := by
    rw [bound,le_div_iff₀' (scale_pos r hc)]
    exact step.trans ((le_div_iff₀' (factor_bounds r hc).1).mpr h)
  obtain ⟨M,hM,hm⟩ := H.budget p hp
  have avg := by_length D (p:=p) (f:=fun n => (n:ℝ)) hm
  have both := MassControl.transfer_mass (count_nonneg D hp) (normalized H hp) avg hM hu
  rw [add_sub_cancel_left] at both
  exact ⟨hu,both.2⟩

end
end IntegerMass

end

/-! ## IntegerComplete -/
section

/-! Stability at a positive integer budget.  The tilted weights and
the unique positive root need not be supplied by the caller. -/
namespace IntegerComplete
open RecordRisk BayesSum UniformGap
noncomputable section
variable {D : Plan} {r : ℕ} {c ε : ℝ}

theorem improved (H : Feasible D ((r:ℝ)+1)) (hc : 0 < c)
    (hr : rootEquation r ((r:ℝ)+1) c)
    (upper : Approaches D (value r ((r:ℝ)+1) c + 4*ε)) :
    ∀ p ∈ unit, short r ((r:ℝ)+1) (D.count p) ≤ IntegerMass.bound r c ε ∧
      |D.count p (r+1)-1| ≤ 2 * IntegerMass.bound r c ε :=
  IntegerMass.improved H hc hr upper (fun _ hn _ hj => IntegerBeta.lower hc hj hn)

def root (r : ℕ) := Real.sqrt ((r:ℝ)+1)

theorem root_eq (r : ℕ) : rootEquation r ((r:ℝ)+1) (root r) := by
  have h : 0 ≤ (r:ℝ)+1 := by positivity
  simp only [rootEquation,score,root,Real.sq_sqrt h,sub_self,zero_mul,zero_div,mul_zero,zero_add]

theorem integer (H : Feasible D ((r:ℝ)+1))
    (upper : Approaches D (value r ((r:ℝ)+1) (root r) + 4*ε)) :
    ∀ p ∈ unit, short r ((r:ℝ)+1) (D.count p) ≤ IntegerMass.bound r (root r) ε ∧
      |D.count p (r+1)-1| ≤ 2 * IntegerMass.bound r (root r) ε :=
  improved H (by unfold root; positivity) (root_eq r) upper

end
end IntegerComplete

end
