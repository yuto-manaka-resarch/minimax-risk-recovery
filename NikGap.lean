module

public import RiskModel
public import AppendixA
public import Ordinary

@[expose] public section

/-! Application of Lemma A.1 to the shortfall polynomial.
    H = D₊ times the exact all-polynomials norm in equation (4.2). -/
open MeasureTheory Polynomial RecordRisk BayesSum UniformGap Benchmark
noncomputable section
namespace NikGap



theorem calibrate {u : Budget} {V : ℝ} (hv : CorePaper.formula u V) :
    ∃ c, calibrated u c V := by
  rcases hv with ⟨hi,hv⟩ | ⟨hl,c,hc,hr,hu,hv⟩
  · exact ⟨0,Or.inl ⟨hi,rfl,hv⟩⟩
  · exact ⟨c,Or.inr ⟨hl,hc,hr,hu,hv⟩⟩

variable {D : Plan} {c B p ε V : ℝ} {r : ℕ}

theorem norm_pos (hc : 0 < c) (r : ℕ) : 0 < Ultra.constant c 1 r := by
  unfold Ultra.constant
  split
  · have hp := Ultra.rise_pos (show 0 < c+2 by positivity) (r/2)
    unfold Ultra.evenK
    positivity
  · have hp := Ultra.rise_pos (show 0 < c+3 by positivity) (r/2)
    unfold Ultra.oddK
    positivity

theorem H_pos {u : Budget} (hc : calibrated u c V) : 0 < H u.r c := by
  rcases hc with ⟨_,rfl,_⟩ | ⟨_,h,_,_,_⟩
  · simp [H]
  · rw [H,if_neg h.ne']
    exact mul_pos (norm_pos h _) (div_pos (mul_pos (by norm_num) (apos _ h))
      (mul_pos (rhopos h) (factor_bounds _ h).1))

def monomialPoly {r : ℕ} (v : Fin (r+1) → ℝ) := ∑ i : Fin (r+1), C (v i) * X^(i:ℕ)

theorem eval_monomial (v : Fin (r+1) → ℝ) (x : ℝ) :
    (monomialPoly v).eval x = poly v x := by
  simp only [monomialPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,poly]

theorem upper_poly (hc : 0 < c) (v : Fin (r+1) → ℝ) (hv : ∀ x : I, 0 ≤ poly v x)
    (hp : p ∈ unit) :
    poly v p ≤ Ultra.constant c 1 r * ∫ x, poly v x ∂Ultra.positiveBeta c := by
  have h : Ultra.NonnegativeAt r (monomialPoly v) := by
    constructor
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      exact Nat.le_of_lt_succ i.2
    · intro x hl hu
      rw [eval_monomial]
      exact hv ⟨x,hl,hu⟩
  simpa only [Ultra.mean,eval_monomial] using Ultra.beta_upper hc r _ h p hp.1 hp.2

theorem interior (hf : Feasible D B) (hc : 0 < c) (hr : rootEquation r B c)
    (h : Approaches D (value r B c + 4*ε)) (hp : p ∈ unit) :
    short r B (D.count p) ≤ H r c*ε := by
  obtain ⟨v,hv⟩ := RecordGap.short_poly hf r
  have hm (x : I) : 0 ≤ poly v x := by
    rw [← hv]
    exact (RecordGap.pointwise hf x.2 r hc).1
  have hh := RecordGap.poly_integral hf hc (LowerComplete.concrete hc) hr h v hv
  have ht : (∫ x : I, poly v x ∂RecordGap.tilted (PosteriorBeta.prior c)) =
      rho c * ∫ x, poly v x ∂Ultra.positiveBeta c := by
    rw [RecordGap.tilt_integral (LowerComplete.concrete hc) _ (poly_cont v),Ultra.positiveBeta,
      ← IntegerBeta.tilted_prior hc]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  rw [ht] at hh
  rw [show short r B (D.count p) = poly v p from hv ⟨p,hp⟩]
  apply (upper_poly hc v hm hp).trans
  rw [H,if_neg hc.ne',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_pos hc r).le
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (rhopos hc) (factor_bounds r hc).1)]
  linarith only [hh]

theorem residual {u : Budget} (hf : Feasible D u.B) (hc : calibrated u c V)
    (h : Ordinary.minimaxRisk D ≤ V + ε) (hp : p ∈ unit) :
    short u.r u.B (D.count p) ≤ H u.r c*ε := by
  have h' := (Ordinary.approaches_iff hf).mpr h
  rcases hc with ⟨hi,rfl,rfl⟩ | ⟨_,hc,hr,_,rfl⟩
  · have h₀ : u.r = 0 := by
      have ht : (u.r:ℝ) < 1 := by linarith [u.low]
      have he : u.r < 1 := by exact_mod_cast ht
      omega
    rw [h₀]
    simp [H,short,early]
    linarith only [SmallBudget.empty_le hf hp h']
  · rw [show 4*(value u.r u.B c/4+ε) = value u.r u.B c + 4*ε by ring] at h'
    exact interior hf hc hr h' hp

theorem counts {u : Budget} (hf : Feasible D u.B) (hc : calibrated u c V)
    (h : Ordinary.minimaxRisk D ≤ V + ε) (hp : p ∈ unit) :
    short u.r u.B (D.count p) ≤ H u.r c*ε ∧
      |D.count p u.r - ((u.r:ℝ)+1-u.B)| ≤ 2*(H u.r c*ε) ∧
      |D.count p (u.r+1) - (u.B-u.r)| ≤ 2*(H u.r c*ε) := by
  have w := residual hf hc h hp
  obtain ⟨M,hM,hm⟩ := hf.budget p hp
  have avg := by_length D (p:=p) (f:=fun n => (n:ℝ)) hm
  exact ⟨w,MassControl.transfer_mass (count_nonneg D hp) (normalized hf hp) avg hM w⟩

end NikGap
end
