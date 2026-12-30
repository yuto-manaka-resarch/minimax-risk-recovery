module

public import RiskModel
public import Ordinary
public import Optimal

@[expose] public section

/-! ## IntegerBeta -/
section

/-! Exact tilted mass of a Bernoulli word.  The beta-binomial bound
applies simultaneously to all short lengths, including the empty word. -/
namespace IntegerBeta
open MeasureTheory PosteriorBeta MarkBounds
noncomputable section

theorem gamma_rising {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a+n) = Real.Gamma a * rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one (by positivity : 0 < a+n).ne',
      ih,rising]
    ring

theorem word {a : ℝ} (ha : 0 < a) {n j : ℕ} (hj : j ≤ n) :
    (∫ p, p^j*(1-p)^(n-j) ∂law a a) =
      rising a j * rising a (n-j) / rising (2*a) n := by
  rw [mass ha ha]
  have he : a+(j:ℝ)+(a+((n-j:ℕ):ℝ)) = 2*a+n := by
    rw [Nat.cast_sub hj]
    ring
  unfold normB
  have h2 : 0 < 2*a := by positivity
  rw [he,show a+a=2*a by ring,gamma_rising ha j,gamma_rising ha (n-j),gamma_rising h2 n]
  have hga := (Real.Gamma_pos_of_pos ha).ne'
  have hgb := (Real.Gamma_pos_of_pos h2).ne'
  have hr := (rising_pos (2*a) h2 n).ne'
  field_simp

theorem tilted_prior {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ p, f p * RecordRisk.tilt p ∂prior c) =
      BayesSum.rho c * ∫ p, f p ∂law (1+c/2) (1+c/2) := by
  have h := half_pos hc
  have eq : ∀ x : ℝ, RecordRisk.tilt x = 4*(x^1*(1-x)^1) := by
    intro x
    unfold RecordRisk.tilt
    ring
  have hmass : (∫ x, RecordRisk.tilt x ∂law (c/2) (c/2)) = BayesSum.rho c :=
    prior_tilt hc
  simp_rw [eq] at hmass
  rw [integral_const_mul,mass h h] at hmass
  have e : ∀ x : ℝ, f x * RecordRisk.tilt x = 4*(x^1*(1-x)^1*f x) := by
    intro x
    rw [eq]
    ring
  simp_rw [e]
  rw [prior,integral_const_mul,update h h,← mul_assoc,hmass,Nat.cast_one,add_comm (c/2) 1]

theorem tilted_word {c : ℝ} (hc : 0 < c) {n j : ℕ} (hj : j ≤ n) :
    (∫ p, p^j*(1-p)^(n-j)*RecordRisk.tilt p ∂prior c) =
      BayesSum.rho c * betaWeight n (1+c/2) j / (n.choose j:ℝ) := by
  have h : 0 < 1+c/2 := by positivity
  have hd : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [tilted_prior hc (fun p => p^j*(1-p)^(n-j)),word h hj,betaWeight]
  rw [eq_div_iff hd.ne']
  ring

theorem endpoint_le {a : ℝ} (ha : 0 < a) {r n : ℕ} (hn : n ≤ r) :
    betaWeight r a 0 ≤ betaWeight n a 0 := by
  apply antitone_nat_of_succ_le (f := fun k => betaWeight k a 0) _ hn
  intro k
  change betaWeight (k+1) a 0 ≤ betaWeight k a 0
  have h2 : 0 < 2*a := by positivity
  have hk := rising_pos (2*a) h2 k
  have he := rising_pos (2*a) h2 (k+1)
  rw [beta_edge,beta_edge,div_le_div_iff₀ he hk,rising,rising]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rising_pos a ha k).le
  rw [mul_comm (a+(k:ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith) hk.le

theorem lower {c : ℝ} (hc : 0 < c) {r n j : ℕ} (hj : j ≤ n) (hn : n ≤ r) :
    BayesSum.rho c * betaWeight r (1+c/2) 0 / (n.choose j:ℝ) ≤
      ∫ p, p^j*(1-p)^(n-j)*RecordRisk.tilt p ∂prior c := by
  have ha : 0 < 1+c/2 := by positivity
  have he := edge (beta_weights n _ ha) (by linarith) 0 j (Nat.zero_le j) (by omega)
  rw [tilted_word hc hj]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((endpoint_le ha hn).trans he) (BayesSum.rhopos hc).le) (Nat.cast_nonneg _)

end
end IntegerBeta

end

/-! ## Jacobi -/
section

/-! Recover both systems of reciprocal squared norms from one recurrence. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra

structure BasisData (μ : Measure ℝ) (c ρ : ℝ) (q : ℕ → ℝ[X]) : Prop where
  unit : OnUnit μ
  mass : μ.real Set.univ = ρ
  degree : ∀ j, (q j).natDegree = j
  first : q 0 = 1
  norm : ∀ j, (q j).eval 1 = 1
  orth : ∀ j (p : ℝ[X]), p.natDegree < j → mean μ (q j * p) = 0
  recX : ∀ j, X*q j = C (A c j)*q (j+1) + C (1-A c j)*q (j-1)

variable {c ρ : ℝ} {q : ℕ → ℝ[X]} {μ : Measure ℝ}

theorem A_pos (hc : 0 < c) (j : ℕ) : 0 < A c j := by unfold A; positivity
theorem A_zero (hc : 0 < c) : A c 0 = 1 := by
  unfold A
  simp [show c+1 ≠ 0 by positivity]

theorem A_lt (hc : 0 < c) (j : ℕ) : A c (j+1) < 1 := by
  rw [A,Nat.cast_succ,div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) j]

variable [IsFiniteMeasure μ]

theorem x_pair (h : BasisData μ c ρ q) (j : ℕ) (p : ℝ[X]) :
    mean μ (X * q j * p) = A c j * mean μ (q (j+1) * p) +
      (1-A c j) * mean μ (q (j-1) * p) := by
  rw [h.recX,add_mul,mul_assoc (C _),mul_assoc (C _),mean_lin h.unit,mean_scale]

theorem norm_step (h : BasisData μ c ρ q) (j : ℕ) :
    A c j * mean μ (q (j+1)*q (j+1)) =
      (1-A c (j+1)) * mean μ (q j*q j) := by
  have e : mean μ (X*q j*q (j+1)) = mean μ (X*q (j+1)*q j) := by ring_nf
  rw [x_pair h, x_pair h, Nat.add_sub_cancel,
    mul_comm (q (j-1)), h.orth (j+1) (q (j-1)) (by rw [h.degree]; omega),
    h.orth (j+1+1) _ (by rw [h.degree]; omega), mul_zero, mul_zero, add_zero, zero_add] at e
  exact e

theorem jacobi_norm (h : BasisData μ c ρ q) (hc : 0 < c) (hr : 0 < ρ) (j : ℕ) :
    mean μ (q j*q j) = (d c ρ j)⁻¹ := by
  induction j with
  | zero =>
    rw [h.first,one_mul,mean]
    simp only [eval_one,integral_const,smul_eq_mul,mul_one,h.mass,d,rise_zero,
      Nat.cast_zero,mul_zero,zero_add]
    have h' : 0 < c+1 := by positivity
    field_simp
  | succ j ih =>
    have e := norm_step h j
    have u := d_ratio hc hr j
    rw [w] at u
    rw [ih] at e
    apply mul_left_cancel₀ (A_pos hc j).ne'
    rw [e]
    have hn := d_pos hc hr j
    have hn' := d_pos hc hr (j+1)
    field_simp
    linarith only [u]

theorem jacobi_frame (h : BasisData μ c ρ q) (hc : 0 < c) (hr : 0 < ρ) :
    Frame μ 1 q (d c ρ) := by
  refine ⟨h.degree,h.first,h.norm,d_pos hc hr,by simp,?_⟩
  intro i j
  rw [one_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij,hij,jacobi_norm h hc hr]
  rw [ite_eq_right hij]
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · rw [mul_comm]
    exact h.orth _ _ ((h.degree i).trans_lt hlt)
  · exact h.orth _ _ ((h.degree j).trans_lt hgt)


def R (c : ℝ) (q : ℕ → ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => C (A c (j+1))⁻¹ * (q (j+1) - C (1-A c (j+1))*R c q j)

omit [IsFiniteMeasure μ] in
theorem R_degree_le (h : BasisData μ c ρ q) (j : ℕ) : (R c q j).natDegree ≤ j := by
  induction j with
  | zero => simp [R]
  | succ j ih =>
    rw [R]
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    exact max_le (h.degree _).le ((natDegree_C_mul_le _ _).trans (ih.trans (Nat.le_succ _)))

omit [IsFiniteMeasure μ] in
theorem R_relation (h : BasisData μ c ρ q) (hc : 0 < c) (j : ℕ) :
    (1+X) * R c q j = q j + q (j+1) := by
  induction j with
  | zero =>
    have e := h.recX 0
    rw [h.first,A_zero hc] at e
    simp only [mul_one,sub_self,map_zero,map_one,one_mul,add_zero] at e
    simp only [R,mul_one,h.first,e]
  | succ j ih =>
    have he : (1+X)*(q (j+1) - C (1-A c (j+1))*R c q j) =
        C (A c (j+1))*(q (j+1)+q (j+1+1)) := by
      rw [mul_sub,mul_left_comm (1+X) (C _),ih,add_mul,one_mul,h.recX,
        Nat.add_sub_cancel,map_sub,map_one]
      ring
    rw [R,mul_left_comm (1+X) (C _),he,← mul_assoc,←map_mul,
      inv_mul_cancel₀ (A_pos hc (j+1)).ne',map_one,one_mul]
  
theorem R_pair (h : BasisData μ c ρ q) (hc : 0 < c) (hr : 0 < ρ) (j : ℕ) :
    mean μ (q j * R c q j) = (w c ρ j)⁻¹ := by
  cases j with
  | zero =>
    rw [R,← h.first, jacobi_norm h hc hr,w,A_zero hc,one_mul]
  | succ j =>
    have h0 := h.orth (j+1) _ (Nat.lt_succ_of_le (R_degree_le h j))
    rw [R, mul_left_comm _ (C _),mean_scale,
      show q (j+1) * (q (j+1) - C (1-A c (j+1))*R c q j) =
      C (-(1-A c (j+1)))*(q (j+1) * R c q j) + q (j+1) * q (j+1) by rw [map_neg]; ring,
      mean_lin h.unit,h0,mul_zero,zero_add,jacobi_norm h hc hr,w,mul_inv]

theorem R_frame (h : BasisData μ c ρ q) (hc : 0 < c) (hr : 0 < ρ) :
    Frame μ (1+X) (R c q) (w c ρ) := by
  refine ⟨?_,rfl,?_,w_pos hc hr,?_,?_⟩
  · intro j
    apply le_antisymm (R_degree_le h j)
    by_contra! hlt
    have hz := h.orth j _ hlt
    rw [R_pair h hc hr] at hz
    exact (inv_ne_zero (w_pos hc hr j).ne') hz
  · intro j
    have he := congrArg (Polynomial.eval 1) (R_relation h hc j)
    rw [eval_mul,eval_add,eval_one,eval_X,eval_add,h.norm,h.norm] at he
    linarith
  · intro x hx
    rw [eval_add,eval_one,eval_X]
    linarith only [(abs_le.mp hx).1]
  · have he : ∀ i j, j < i → mean μ ((1+X) * R c q i * R c q j) = 0 := by
      intro i j hij
      have hlt := (R_degree_le h j).trans_lt hij
      rw [R_relation h hc i,add_mul,← one_mul (q i * R c q j),← map_one (C : ℝ →+* ℝ[X]),
        mean_lin h.unit,h.orth i _ hlt,h.orth (i+1) _ (hlt.trans (Nat.lt_succ_self _)),mul_zero,zero_add]
    intro i j
    by_cases hij : i = j
    · rw [ite_eq_left hij,hij,R_relation h hc j,add_mul,← one_mul (q j * R c q j),
        ← map_one (C : ℝ →+* ℝ[X]),mean_lin h.unit,
        h.orth (j+1) _ (Nat.lt_succ_of_le (R_degree_le h j)),R_pair h hc hr,one_mul,add_zero]
    rw [ite_eq_right hij]
    rcases lt_or_gt_of_ne hij with hlt|hgt
    · rw [mul_right_comm]
      exact he _ _ hlt
    exact he _ _ hgt

end Ultra
end


end

/-! ## UltraSharp -/
section

/-! Sharp polynomial inequality from the three analytic inputs. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra


theorem all_degrees {μ τ : Measure ℝ} [IsFiniteMeasure μ] [IsProbabilityMeasure τ]
    {c ρ : ℝ} {q : ℕ → ℝ[X]} (hc : 0 < c) (hr : 0 < ρ)
    (basis : BasisData μ c ρ q) (proj : Projection μ τ)
    (evenRep : ∀ s, EvenSquares s) (oddRep : ∀ s, OddSquares s) (r : ℕ) :
    Optimal μ r (constant c ρ r) := by
  unfold constant
  by_cases he : r % 2 = 0
  · rw [ite_eq_left he]
    have t := even_optimal proj (jacobi_frame basis hc hr) hc hr (evenRep (r/2))
    rw [show 2*(r/2) = r by omega] at t
    exact t
  · rw [ite_eq_right he]
    have t := odd_optimal proj (R_frame basis hc hr) hc hr (oddRep (r/2))
    rw [show 2*(r/2)+1 = r by omega] at t
    exact t

theorem normalized {μ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
    {c : ℝ} {q : ℕ → ℝ[X]} (hc : 0 < c) (basis : BasisData μ c 1 q)
    (proj : Projection μ τ) (evenRep : ∀ s, EvenSquares s) (oddRep : ∀ s, OddSquares s)
    (r : ℕ) :
    Optimal μ r (if r % 2 = 0 then (1 + 2*((r/2:ℕ):ℝ)/(c+2)) * rise (c+2) (r/2)
      else 2 * rise (c+3) (r/2)) := by
  simpa only [constant,evenK,oddK,div_one] using
    all_degrees hc one_pos basis proj evenRep oddRep r

end Ultra
end


end

/-! ## Touch -/
section

/-! A polynomial minorant at the right endpoint.
First lower a strictly positive polynomial until it touches zero.
A left endpoint zero costs one degree and an interior zero costs two. -/
open MeasureTheory Polynomial Set Filter Topology
noncomputable section
namespace Ultra

theorem real_eval_cont (p : ℝ[X]) : Continuous (fun x : ℝ => p.eval x) := by
  simp_rw [eval_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow _)

theorem touch {p : ℝ[X]} {n : ℕ} (hn : 0 < n) (hp : Good n p)
    (h1 : 0 < p.eval 1) :
    ∃ q : ℝ[X], Good n q ∧ q.eval 1 = p.eval 1 ∧
      (∀ x : ℝ, |x| ≤ 1 → q.eval x ≤ p.eval x) ∧
      ∃ t : ℝ, -1 ≤ t ∧ t < 1 ∧ q.eval t = 0 := by
  by_cases h : ∃ t : ℝ, -1 ≤ t ∧ t < 1 ∧ p.eval t = 0
  · exact ⟨p,hp,rfl,fun _ _ => le_rfl,h⟩
  have hpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < p.eval x := by
    intro x hx
    rcases (show x ≤ 1 from hx.2).eq_or_lt with rfl|hl
    · exact h1
    · exact lt_of_le_of_ne (hp.2 x (abs_le.mpr hx)) (fun he => h ⟨x,hx.1,hl,he.symm⟩)
  have hc : ContinuousOn (fun x : ℝ => (1-x) / p.eval x) (Icc (-1) 1) :=
    (continuous_const.sub continuous_id).continuousOn.div
      (real_eval_cont p).continuousOn (fun x hx => (hpos x hx).ne')
  have h0 : (0:ℝ) ∈ Icc (-1) 1 := ⟨by norm_num,by norm_num⟩
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hc
  have ht0 : 0 < (1-t) / p.eval t :=
    lt_of_lt_of_le (div_pos (by norm_num) (hpos 0 h0)) (hmax h0)
  have htl : 0 < 1-t := by
    by_contra! hneg
    exact (not_le_of_gt ht0) (div_nonpos_of_nonpos_of_nonneg hneg (hpos t ht).le)
  let k := p.eval t / (1-t)
  have hk : 0 ≤ k := (div_pos (hpos t ht) htl).le
  let q := p - C k * (1-X)
  have hev (x : ℝ) : q.eval x = p.eval x - k*(1-x) := by simp [q]
  refine ⟨q,⟨?_,?_⟩,by rw [hev];ring,?_,t,ht.1,sub_pos.mp htl,?_⟩
  · apply (natDegree_sub_le _ _).trans
    refine max_le hp.1 ((natDegree_C_mul_le _ _).trans ?_)
    exact (natDegree_sub_le _ _).trans (by simp;omega)
  · intro x hx
    have H : x ∈ Icc (-1:ℝ) 1 := abs_le.mp hx
    have hh : (1-x) * p.eval t ≤ (1-t) * p.eval x :=
      (div_le_div_iff₀ (hpos x H) (hpos t ht)).mp (hmax H)
    rw [hev,sub_nonneg,show k=p.eval t/(1-t) from rfl,div_mul_eq_mul_div]
    exact (div_le_iff₀ htl).mpr (by linarith only [hh])
  · intro x hx
    rw [hev]
    exact sub_le_self _ (mul_nonneg hk (sub_nonneg.mpr (abs_le.mp hx).2))
  · rw [hev,show k=p.eval t/(1-t) from rfl,div_mul_cancel₀ _ htl.ne',sub_self]


theorem real_sub_factor (p : ℝ[X]) (t : ℝ) :
    ∃ q : ℝ[X], p = C (p.eval t) + (X-C t)*q := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨u,hu⟩ := hq
    refine ⟨s+u,?_⟩
    rw [eval_add, map_add, mul_add, add_add_add_comm, ← hs, ← hu]
  | monomial n a hp =>
    obtain ⟨s,hs⟩ := hp
    refine ⟨s*X+C ((C a * X^n).eval t),?_⟩
    rw [pow_succ,← mul_assoc,eval_mul,eval_X,map_mul]
    calc
      _ = (C ((C a * X^n).eval t) + (X-C t)*s)*X := congrArg (· * X) hs
      _ = _ := by ring

theorem real_root_factor {p : ℝ[X]} {t : ℝ} (ht : p.eval t = 0) :
    ∃ q : ℝ[X], p = (X-C t)*q := by
  obtain ⟨q,h⟩ := real_sub_factor p t
  exact ⟨q,by simpa [ht] using h⟩

theorem vanish_first {p : ℝ[X]} {t : ℝ} (ht : -1 < t) (hu : t < 1)
    (hs : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ (x-t)*p.eval x) : p.eval t = 0 := by
  have hc : Tendsto (fun x => p.eval x) (𝓝 t) (𝓝 (p.eval t)) :=
    (real_eval_cont p).continuousAt
  apply le_antisymm
  · apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Iio t) hc)
    filter_upwards [Ioo_mem_nhdsLT ht] with x hx
    by_contra! h
    exact (not_lt_of_ge (hs x (abs_le.mpr ⟨hx.1.le,hx.2.le.trans hu.le⟩)))
      (mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) h)
  · apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi t) hc)
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    by_contra! h
    exact (not_lt_of_ge (hs x (abs_le.mpr ⟨ht.le.trans hx.1.le,hx.2.le⟩)))
      (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) h)

theorem factor_nonneg {p : ℝ[X]} {t : ℝ} (ht : -1 ≤ t) (hu : t < 1)
    (hs : ∀ x : ℝ, |x| ≤ 1 → x ≠ t → 0 ≤ p.eval x) :
    ∀ x : ℝ, |x| ≤ 1 → 0 ≤ p.eval x := by
  intro x hx
  by_cases he : x = t
  · subst x
    have hc : Tendsto (fun y => p.eval y) (𝓝 t) (𝓝 (p.eval t)) :=
      (real_eval_cont p).continuousAt
    apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi t) hc)
    filter_upwards [Ioo_mem_nhdsGT hu] with y hy
    exact hs y (abs_le.mpr ⟨ht.trans hy.1.le,hy.2.le⟩) hy.1.ne'
  · exact hs x hx he

end Ultra
end

end

/-! ## Minorant -/
section

/-! Endpoint minorants for nonnegative real polynomials. The parity of the
    degree bound determines the weight of the square. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra

def weightE (n : ℕ) : ℝ[X] := if n%2 = 0 then 1 else 1+X

def HasMinor (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ a : ℝ[X], a.natDegree ≤ n/2 ∧ p.eval 1 = (weightE n).eval 1 * a.eval 1 ^ 2 ∧
    ∀ x : ℝ, |x| ≤ 1 → (weightE n).eval x * a.eval x ^ 2 ≤ p.eval x

theorem minor_left {n : ℕ} {p : ℝ[X]} (hn : 1 ≤ n) (h : HasMinor (n-1) p) :
    HasMinor n ((X-C (-1))*p) := by
  obtain ⟨a,ha,he,hb⟩ := h
  by_cases hn' : n%2=0
  · have h' : (n-1)%2 ≠ 0 := by omega
    simp only [weightE, ite_eq_right h',eval_add,eval_one,eval_X] at he hb
    refine ⟨(1+X)*a,?_,?_,?_⟩
    · apply natDegree_mul_le.trans
      have hv : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
      omega
    · simp only [weightE,ite_eq_left hn',eval_mul,eval_C,eval_sub,eval_X,eval_one,eval_add,he]
      ring
    · intro x hx
      have hh := mul_le_mul_of_nonneg_left (hb x hx) (show 0 ≤ 1+x by linarith [(abs_le.mp hx).1])
      simp only [weightE,ite_eq_left hn',eval_mul,eval_C,eval_sub,eval_X,eval_one,eval_add]
      linarith only [hh]
  · have h' : (n-1)%2 = 0 := by omega
    simp only [weightE,ite_eq_left h',eval_one] at he hb
    refine ⟨a,by omega,?_,?_⟩
    · simp only [weightE,ite_eq_right hn',eval_mul,eval_C,eval_sub,eval_X,eval_one,eval_add,he]
      ring
    · intro x hx
      have hh := mul_le_mul_of_nonneg_left (hb x hx) (show 0 ≤ 1+x by linarith [(abs_le.mp hx).1])
      simp only [weightE,ite_eq_right hn',eval_mul,eval_C,eval_sub,eval_X,eval_one,eval_add]
      linarith only [hh]

theorem minor_interior {n : ℕ} {p : ℝ[X]} (hn : 2 ≤ n) (t : ℝ) (h : HasMinor (n-2) p) :
    HasMinor n ((X-C t)^2*p) := by
  obtain ⟨a,ha,he,hb⟩ := h
  have h' : weightE (n-2) = weightE n := by
    unfold weightE
    rw [show (n-2)%2=n%2 by omega]
  rw [h'] at he hb
  refine ⟨(X-C t)*a,?_,?_,?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega
  · simp only [eval_mul,eval_pow,eval_C,eval_sub,eval_X,he]
    ring
  · intro x hx
    have hh := mul_le_mul_of_nonneg_left (hb x hx) (sq_nonneg (x-t))
    simp only [eval_mul,eval_pow,eval_C,eval_sub,eval_X]
    linarith only [hh]

theorem minor_steps (n : ℕ) (ih : ∀ m < n, ∀ p, Good m p → HasMinor m p)
    (q : ℝ[X]) (hq : Good n q) (hq1 : 0 < q.eval 1)
    {t : ℝ} (ht : -1 ≤ t) (hu : t < 1) (hqt : q.eval t = 0) : HasMinor n q := by
  obtain ⟨b,hb⟩ := real_root_factor hqt
  have hl : X-C t ≠ 0 := by
    intro hz
    have he := natDegree_X_sub_C t
    rw [hz,natDegree_zero] at he
    omega
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hb,hz] at hq1
    simp at hq1
  have hdeg := hq.1
  rw [hb,natDegree_mul hl hb0,natDegree_X_sub_C] at hdeg
  have hsg (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ (x-t)*b.eval x := by
    simpa only [hb,eval_mul,eval_sub,eval_X,eval_C] using hq.2 x hx
  rcases ht.eq_or_lt with he|he
  · subst t
    rw [hb]
    apply minor_left (by omega)
    apply ih (n-1) (by omega) b
    refine ⟨by omega,factor_nonneg le_rfl hu ?_⟩
    intro x hx hxt
    have hpos : 0 < x-(-1) := sub_pos.mpr (lt_of_le_of_ne (abs_le.mp hx).1 hxt.symm)
    by_contra! h
    exact (not_lt_of_ge (hsg x hx)) (mul_neg_of_pos_of_neg hpos h)
  · obtain ⟨d,hd⟩ := real_root_factor (vanish_first he hu hsg)
    have hd0 : d ≠ 0 := by
      intro hz
      apply hb0
      rw [hd,hz,mul_zero]
    rw [hd,natDegree_mul hl hd0,natDegree_X_sub_C] at hdeg
    rw [hb,hd,← mul_assoc,← sq]
    apply minor_interior (by omega)
    apply ih (n-2) (by omega) d
    refine ⟨by omega,factor_nonneg he.le hu ?_⟩
    intro x hx hxt
    have hh := hsg x hx
    rw [hd,eval_mul,eval_sub,eval_C,eval_X,← mul_assoc,← sq] at hh
    by_contra! h
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hxt)) h)

theorem endpoint_minor (n : ℕ) : ∀ p, Good n p → HasMinor n p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp
    rcases (hp.2 1 (by simp)).eq_or_lt with hz|hp1
    · refine ⟨0,by simp,by simpa using hz.symm,fun x hx => ?_⟩
      simpa using hp.2 x hx
    by_cases hn : 0 < n
    · obtain ⟨q,hq,hq1,hb,t,ht,hu,hqt⟩ := touch hn hp hp1
      obtain ⟨a,ha,he,hs⟩ := minor_steps n ih q hq (hq1.symm ▸ hp1) ht hu hqt
      exact ⟨a,ha,hq1.symm.trans he,fun x hx => (hs x hx).trans (hb x hx)⟩
    · have hn0 : n = 0 := by omega
      subst n
      obtain ⟨u,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hp.1)
      rw [eval_C] at hp1
      refine ⟨C (Real.sqrt u),by simp,?_,fun x _ => ?_⟩ <;>
        simp [weightE,Real.sq_sqrt hp1.le]

end Ultra
end

end

/-! ## GenBasis -/
section

/-! Explicit normalized Jacobi recursion and polynomial lowering.
    All scalar parameters use the normalization of the paper. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra

def G (c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => C (A c j)⁻¹ * (X*G c j - C (1-A c j)*G c (j-1))
termination_by j => j
decreasing_by all_goals omega

theorem G_zero (c : ℝ) : G c 0 = 1 := by rw [G]

theorem G_next (c : ℝ) (j : ℕ) :
    G c (j+1) = C (A c j)⁻¹ * (X*G c j - C (1-A c j)*G c (j-1)) := by
  rw [G]

variable {c : ℝ}

theorem G_lin (hc : 0 < c) (j : ℕ) : X*G c j = C (A c j)*G c (j+1) +
    C (1-A c j)*G c (j-1) := by
  rw [G_next,← mul_assoc,← map_mul,mul_inv_cancel₀ (A_pos hc j).ne',map_one,one_mul,
    sub_add_cancel]

theorem G_norm (hc : 0 < c) (j : ℕ) : (G c j).eval 1 = 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [G_zero,eval_one]
    | succ j =>
      rw [G_next,eval_mul,eval_sub,eval_mul,eval_mul,eval_C,eval_C,eval_X,
        ih j (by omega),ih (j-1) (by omega)]
      have h := A_pos hc j
      field_simp
      ring

theorem G_deg (hc : 0 < c) (j : ℕ) : (G c j).natDegree = j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [G_zero,natDegree_one]
    | succ j =>
      have hn : G c j ≠ 0 := by
        intro hz
        have hv := G_norm hc j
        rw [hz,eval_zero] at hv
        exact zero_ne_one hv
      have hd : (X*G c j).natDegree = j+1 := by
        rw [natDegree_mul X_ne_zero hn,natDegree_X,ih j (by omega),add_comm]
      have hd' : (C (1-A c j)*G c (j-1)).natDegree < j+1 :=
        (natDegree_C_mul_le _ _).trans_lt ((ih (j-1) (by omega)).trans_lt (by omega))
      rw [G_next,natDegree_C_mul (inv_ne_zero (A_pos hc j).ne'),
        natDegree_sub_eq_left_of_natDegree_lt (hd'.trans_eq hd.symm),hd]

def dropG (c : ℝ) (j : ℕ) :=
  C (j:ℝ)*(G c (j-1) - X*G c j)

theorem G_low_coeff (hc : 0 < c) (j : ℕ) :
    let a := A c (j+1)
    let b := 1-a
    let r := (j:ℝ)+1
    1 - (r+1)*a + (r - 2*b)*A c j = 0 ∧
      (r - 2*b)*(1-A c j) - j*b = 0 := by
  dsimp only [A]
  rw [Nat.cast_succ]
  have hj : 0 < 2*(j:ℝ)+c+1 := by positivity
  have hj' : 0 < 2*((j:ℝ)+1)+c+1 := by positivity
  constructor <;> field_simp <;> ring

theorem G_lower (hc : 0 < c) (j : ℕ) :
    C (A c j)*dropG c (j+1) =
      ((1-X^2)*G c j + X*dropG c j) - C (1-A c j)*dropG c (j-1) := by
  simp only [dropG,Nat.add_sub_cancel]
  have ht : C (A c j)*G c (j+1) = X*G c j - C (1-A c j)*G c (j-1) :=
    eq_sub_of_add_eq (G_lin hc j).symm
  rw [show C (A c j) * (C ((j+1 : ℕ):ℝ) * (G c j - X * G c (j+1))) =
      C ((j+1 : ℕ):ℝ) * (C (A c j)*G c j - X * (C (A c j)*G c (j+1))) by ring,ht]
  cases j with
  | zero => simp [A_zero hc];ring
  | succ j =>
    obtain ⟨h1,h2⟩ := G_low_coeff hc j
    have h1' := congrArg (C : ℝ →+* ℝ[X]) h1
    have h2' := congrArg (C : ℝ →+* ℝ[X]) h2
    simp only [map_sub,map_add,map_mul,map_zero,map_one,map_ofNat] at h1' h2'
    simp only [Nat.cast_succ,Nat.add_sub_cancel,map_sub,map_one,map_add]
    have e := G_lin hc j
    rw [map_sub,map_one] at e
    linear_combination -(G c (j+1))*h1' - (G c (j-1))*h2' - (C (j:ℝ)+1-2*(1-C (A c (j+1)))) * e

end Ultra
end

end

/-! ## SignedMoment -/
section

/-! Stein recurrence for the image of a symmetric beta law.
    We use the total shape parameter d and coordinates y = 2p - 1. -/
open MeasureTheory Polynomial MarkBounds
noncomputable section
namespace Ultra

def signedLaw (d : ℝ) := (PosteriorBeta.law (d/2) (d/2)).map (fun p : ℝ => 2*p-1)

theorem signed_prob {d : ℝ} (hd : 0 < d) : IsProbabilityMeasure (signedLaw d) := by
  have := PosteriorBeta.probability (half_pos hd) (half_pos hd)
  unfold signedLaw
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr this
  fun_prop

theorem signed_unit (d : ℝ) : OnUnit (signedLaw d) := by
  refine ae_map_iff (by fun_prop : AEMeasurable (fun p : ℝ => 2*p-1)
    (PosteriorBeta.law (d/2) (d/2))) (by simp only [← Real.norm_eq_abs]; exact measurableSet_le measurable_id.norm measurable_const) |>.mpr ?_
  filter_upwards [PosteriorBeta.support (d/2) (d/2)] with x hx
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

def J (μ : Measure ℝ) (p : ℝ[X]) (n : ℕ) := mean μ (X^n*p)

variable {μ : Measure ℝ}

theorem J_add [IsFiniteMeasure μ] (hμ : OnUnit μ) (p q : ℝ[X]) (n : ℕ) :
    J μ (p+q) n = J μ p n + J μ q n := by
  simp only [J,mean,mul_add,eval_add]
  exact integral_add (poly_int hμ _) (poly_int hμ _)

theorem J_sub [IsFiniteMeasure μ] (hμ : OnUnit μ) (p q : ℝ[X]) (n : ℕ) :
    J μ (p-q) n = J μ p n - J μ q n := by
  simp only [J,mean,mul_sub,eval_sub]
  exact integral_sub (poly_int hμ _) (poly_int hμ _)

theorem J_scale (μ : Measure ℝ) (u : ℝ) (p : ℝ[X]) (n : ℕ) :
    J μ (C u * p) n = u * J μ p n := by
  unfold J
  rw [mul_left_comm,mean_scale]

theorem J_X (μ : Measure ℝ) (p : ℝ[X]) (n : ℕ) : J μ (X*p) n = J μ p (n+1) := by
  unfold J
  rw [pow_succ,mul_assoc]

theorem J_one (μ : Measure ℝ) (n : ℕ) : J μ 1 n = mom μ n := by
  simp [J,mean,mom]

theorem J_shift [IsFiniteMeasure μ] (hμ : OnUnit μ) (j k : ℕ) :
    J μ ((1+X)^(k+1)) j = J μ ((1+X)^k) j + J μ ((1+X)^k) (j+1) := by
  rw [pow_succ',add_mul,one_mul,J_add hμ,J_X]

theorem shifted_beta {d : ℝ} (hd : 0 < d) (k : ℕ) :
    J (signedLaw d) ((1+X)^k) 0 = 2^k * (rising (d/2) k / rising d k) := by
  have e := IntegerBeta.word (half_pos hd) (le_refl k)
  simp only [Nat.sub_self,pow_zero,mul_one,rising,show 2*(d/2)=d by ring] at e
  rw [J,pow_zero,one_mul,mean,signedLaw,integral_map (by fun_prop)
    (poly_meas _).aestronglyMeasurable, ← e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [eval_pow,eval_add,eval_one,eval_X]
  rw [show (1:ℝ)+(2*x-1) = 2*x by ring,mul_pow]

theorem shifted_initial {d : ℝ} (hd : 0 < d) (k : ℕ) :
    (d+k) * J (signedLaw d) ((1+X)^k) 1 =
      k * J (signedLaw d) ((1+X)^k) 0 := by
  have := signed_prob hd
  have h := J_shift (signed_unit d) 0 k
  rw [shifted_beta hd,shifted_beta hd] at h
  rw [shifted_beta hd]
  have hk := rising_pos d hd k
  have hk' : 0 < d+k := by positivity
  rw [eq_sub_of_add_eq' h.symm,pow_succ,rising,rising]
  field_simp
  ring

theorem shifted_rec {d : ℝ} (hd : 0 < d) (j k : ℕ) :
    (d+k+j) * J (signedLaw d) ((1+X)^k) (j+1) =
      k * J (signedLaw d) ((1+X)^k) j + j * J (signedLaw d) ((1+X)^k) (j-1) := by
  have := signed_prob hd
  induction j generalizing k with
  | zero => simpa using shifted_initial hd k
  | succ j ih =>
    have hu := ih (k+1)
    rw [J_shift (signed_unit d),J_shift (signed_unit d),J_shift (signed_unit d)] at hu
    have hj : (j:ℝ)*J (signedLaw d) ((1+X)^k) (j-1+1) =
        (j:ℝ)*J (signedLaw d) ((1+X)^k) j := by
      cases j <;> simp
    rw [Nat.cast_succ,Nat.add_sub_cancel]
    rw [Nat.cast_succ] at hu
    linarith only [hu,ih k,hj]

theorem signed_rec {d : ℝ} (hd : 0 < d) (j : ℕ) :
    (d+j) * mom (signedLaw d) (j+1) = j * mom (signedLaw d) (j-1) := by
  simpa [J_one] using shifted_rec hd j 0

end Ultra
end

end

/-! ## Axis -/
section

/-! Projection invariance from two identical mixed moment identities. -/
open MeasureTheory
noncomputable section
namespace Ultra

def MixRec (F : ℕ → ℕ → ℕ → ℝ) (x y : ℝ) :=
  ∀ i j k : ℕ, F i j (k+1) = x*F (i+1) j k + y*F i (j+1) k

theorem axis_step {F : ℕ → ℕ → ℕ → ℝ} {d x y : ℝ} (h : MixRec F x y)
    (s : ∀ i j : ℕ, (d+i+j)*F (i+1) j 0 = i*F (i-1) j 0) (i j k : ℕ) :
    (d+i+j+k)*F (i+1) j k = i*F (i-1) j k + k*x*F i j (k-1) := by
  induction k generalizing i j with
  | zero => simpa using s i j
  | succ k ih =>
    have ha := ih (i+1) j
    have hb := ih i (j+1)
    rw [Nat.cast_succ,Nat.add_sub_cancel] at ha
    rw [Nat.cast_succ] at hb
    have hc : (k:ℝ)*F i j k =
        k*(x*F (i+1) j (k-1) + y*F i (j+1) (k-1)) := by
      cases k with
      | zero => simp
      | succ k => rw [h, Nat.add_sub_cancel]
    have hd : (i:ℝ)*F (i-1+1) j k = i*F i j k := by cases i <;> simp
    rw [h,h,Nat.cast_succ,Nat.add_sub_cancel]
    linear_combination x * ha + y * hb - x * hc - x * hd

theorem axis_rotated {F : ℕ → ℕ → ℕ → ℝ} {d x y : ℝ} (h : MixRec F x y)
    (ha : ∀ i j : ℕ, (d+i+j)*F (i+1) j 0 = i*F (i-1) j 0)
    (hb : ∀ i j : ℕ, (d+i+j)*F i (j+1) 0 = j*F i (j-1) 0)
    (hu : x^2+y^2 = 1) (k : ℕ) :
    (d+k)*F 0 0 (k+1) = k*F 0 0 (k-1) := by
  let G := fun i j k => F j i k
  have hr : MixRec G y x := by
    intro i j k
    dsimp [G]
    rw [h,add_comm]
  have g : ∀ i j : ℕ, (d+i+j)*G (i+1) j 0 = i*G (i-1) j 0 := by
    intro i j
    dsimp [G]
    rw [add_right_comm,hb]
  have h1 : (d+k)*F 1 0 k = k*x*F 0 0 (k-1) := by simpa using axis_step h ha 0 0 k
  have h2 : (d+k)*F 0 1 k = k*y*F 0 0 (k-1) := by simpa [G] using axis_step hr g 0 0 k
  rw [h]
  linear_combination x*h1 + y*h2 + (k:ℝ)*F 0 0 (k-1)*hu

theorem axis_identify {F : ℕ → ℕ → ℕ → ℝ} {d x y : ℝ} (hd : 0 < d) (h : MixRec F x y)
    (ha : ∀ i j : ℕ, (d+i+j)*F (i+1) j 0 = i*F (i-1) j 0)
    (hb : ∀ i j : ℕ, (d+i+j)*F i (j+1) 0 = j*F i (j-1) 0)
    (hz : F 0 0 0 = mom (signedLaw d) 0) (hu : x^2+y^2 = 1) (n : ℕ) :
    F 0 0 n = mom (signedLaw d) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hz
    | succ n =>
      apply mul_left_cancel₀ (show 0 < d+n by positivity).ne'
      rw [axis_rotated h ha hb hu,signed_rec hd,ih (n-1) (by omega)]

end Ultra
end

end

/-! ## DiskMoment -/
section

/-! Mixed moments of (y, z sqrt(1-y²)) from two independent symmetric beta
    variables. These identities suffice for all polynomial comparisons. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra

def radialMom (d : ℝ) (i k : ℕ) := J (signedLaw d) ((1-X^2)^k) i

def diskMom (c : ℝ) (i j : ℕ) :=
  radialMom (c+2) i (j/2) * mom (signedLaw (c+1)) j

variable {d c : ℝ}

theorem radial_step (hd : 0 < d) (i k : ℕ) :
    radialMom d i (k+1) = radialMom d i k - radialMom d (i+2) k := by
  have := signed_prob hd
  unfold radialMom
  rw [pow_succ',sub_mul,one_mul,J_sub (signed_unit _),sq,mul_assoc,J_X,J_X]

theorem radial_i (hd : 0 < d) (i k : ℕ) :
    (d+(i:ℝ)+2*k)*radialMom d (i+1) k = i*radialMom d (i-1) k := by
  induction k generalizing i with
  | zero => simpa [radialMom,J_one] using signed_rec hd i
  | succ k ih =>
    rw [radial_step hd,radial_step hd,Nat.cast_succ]
    have h := ih (i+2)
    rw [show i+2-1 = i+1 by omega,Nat.cast_add,Nat.cast_ofNat] at h
    have h' : (i:ℝ)*radialMom d (i-1+2) k = i*radialMom d (i+1) k := by
      cases i <;> simp
    rw [show i+1+2 = i+2+1 by omega]
    linarith only [ih i,h,h']

theorem radial_k (hd : 0 < d) (i k : ℕ) :
    (d+(i:ℝ)+2*k+1)*radialMom d i (k+1) = (d+2*k)*radialMom d i k := by
  rw [radial_step hd]
  have h := radial_i hd (i+1) k
  rw [Nat.add_sub_cancel,Nat.cast_succ] at h
  linarith only [h]

theorem signed_odd (hd : 0 < d) (j : ℕ) (hj : j%2 ≠ 0) :
    mom (signedLaw d) j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      have e := signed_rec hd j
      apply mul_left_cancel₀ (show 0 < d+j by positivity).ne'
      rw [e,mul_zero]
      cases j with
      | zero => simp
      | succ j =>
        rw [Nat.add_sub_cancel,ih j (by omega) (by omega),mul_zero]

theorem disk_i (hc : 0 < c) (i j : ℕ) :
    (c+2+(i:ℝ)+j)*diskMom c (i+1) j = i*diskMom c (i-1) j := by
  unfold diskMom
  by_cases he : j%2=0
  · have h : (j:ℝ) = 2*((j/2:ℕ):ℝ) := by exact_mod_cast (show j = 2*(j/2) by omega)
    rw [h,← mul_assoc,radial_i (by linarith),mul_assoc]
  · simp [signed_odd (show 0 < c+1 by linarith) j he]

theorem disk_j (hc : 0 < c) (i j : ℕ) :
    (c+2+(i:ℝ)+j)*diskMom c i (j+1) = j*diskMom c i (j-1) := by
  unfold diskMom
  cases j with
  | zero => simp [signed_odd (show 0 < c+1 by linarith) 1 (by norm_num)]
  | succ j =>
    rw [Nat.add_sub_cancel]
    by_cases he : j%2=0
    · have h : (j:ℝ) = 2*((j/2:ℕ):ℝ) := by exact_mod_cast (show j = 2*(j/2) by omega)
      have hr := radial_k (show 0 < c+2 by linarith) i (j/2)
      rw [← h] at hr
      have hs := signed_rec (show 0 < c+1 by linarith) (j+1)
      rw [Nat.add_sub_cancel,Nat.cast_succ,show c+1+((j:ℝ)+1)=c+2+j by ring] at hs
      rw [show (j+1+1)/2 = j/2+1 by omega,Nat.cast_succ,
        show c+2+(i:ℝ)+(j+1) = c+2+i+j+1 by ring,← mul_assoc,hr]
      rw [mul_right_comm (c+2+(j:ℝ)),hs,mul_right_comm,mul_assoc]
    · rw [signed_odd (by linarith) j he,signed_odd (by linarith) (j+1+1) (by omega)]
      ring

theorem disk_base (c : ℝ) (i : ℕ) (hc : 0 < c) :
    diskMom c i 0 = mom (signedLaw (c+2)) i := by
  have := signed_prob (show 0 < c+1 by linarith)
  simp [diskMom,radialMom,J_one,mom,Measure.real]

end Ultra
end

end

/-! ## Stein -/
section
/-! Algebraic integration by parts on the beta law.
    The test monomials encode the derivative operator (1-x²)d/dx. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra

def Stein (μ : Measure ℝ) (d : ℝ) (p u : ℝ[X]) :=
  ∀ k : ℕ, J μ u k = (d+k)*J μ p (k+1) - k*J μ p (k-1)

variable {μ : Measure ℝ} {d c : ℝ} {p u q v : ℝ[X]}

theorem stein_const (hd : 0 < d) : Stein (signedLaw d) d 1 0 := by
  intro k
  rw [J_one,J_one,signed_rec hd k,sub_self]
  simp [J,mean]

theorem stein_unscale {a : ℝ} (ha : 0 < a) (h : Stein μ d (C a*p) (C a*u)) :
    Stein μ d p u := by
  intro k
  have h' := h k
  rw [J_scale,J_scale,J_scale] at h'
  apply mul_left_cancel₀ ha.ne'
  linarith only [h']

theorem stein_times (h : Stein μ d p u) (a : ℝ) :
    Stein μ d (C a*p) (C a*u) := by
  intro k
  rw [J_scale,J_scale,J_scale,h]
  ring

variable [IsFiniteMeasure μ]

theorem stein_sub (hμ : OnUnit μ) (h : Stein μ d p u) (g : Stein μ d q v) :
    Stein μ d (p-q) (u-v) := by
  intro k
  rw [J_sub hμ,J_sub hμ,J_sub hμ,h,g]
  ring

theorem stein_X (hμ : OnUnit μ) (h : Stein μ d p u) :
    Stein μ d (X*p) ((1-X^2)*p+X*u) := by
  intro k
  rw [sub_mul,one_mul,sq,mul_assoc,J_add hμ,J_sub hμ,J_X,J_X,J_X,h,
    Nat.cast_succ,Nat.add_sub_cancel,J_X]
  have hh : (k:ℝ)*J μ p (k-1+1) = k*J μ p k := by cases k <;> simp
  linarith only [hh]

omit [IsFiniteMeasure μ] in
theorem G_stein (hc : 0 < c) (j : ℕ) : Stein (signedLaw (c+2)) (c+2) (G c j) (dropG c j) := by
  have := signed_prob (show 0 < c+2 by linarith)
  have hu := signed_unit (c+2)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [show dropG c 0 = 0 by simp [dropG],G_zero]
      exact stein_const (by linarith)
    | succ j =>
      apply stein_unscale (A_pos hc j)
      rw [G_lower hc,eq_sub_of_add_eq (G_lin hc j).symm]
      exact stein_sub hu (stein_X hu (ih j (by omega))) (stein_times (ih (j-1) (by omega)) _)

theorem J_G_step (hμ : OnUnit μ) (hc : 0 < c) (j k : ℕ) :
    J μ (G c j) (k+1) = A c j * J μ (G c (j+1)) k +
       (1-A c j)*J μ (G c (j-1)) k := by
  rw [← J_X,G_lin hc,J_add hμ,J_scale,J_scale]

omit [IsFiniteMeasure μ] in
theorem J_G_zero (hc : 0 < c) (j : ℕ) (hj : 0 < j) :
    J (signedLaw (c+2)) (G c j) 0 = 0 := by
  have := signed_prob (show 0 < c+2 by linarith)
  have hu := signed_unit (c+2)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => omega
    | succ j =>
      have H := G_stein hc j 0
      rw [dropG,J_scale,J_sub hu,J_X,Nat.cast_zero,zero_mul,sub_zero,add_zero] at H
      rw [J_G_step hu hc] at H
      have hc' := A_pos hc j
      by_cases hh : 1 < j
      · rw [ih (j-1) (by omega) (by omega),mul_zero,add_zero] at H
        apply mul_left_cancel₀ (mul_pos (show 0 < c+2+j by positivity) hc').ne'
        linarith only [H]
      · by_cases hj0 : j = 0
        · subst j
          rw [Nat.cast_zero,zero_mul,A_zero hc] at H
          apply mul_left_cancel₀ (show 0 < c+2 by linarith).ne'
          linarith only [H]
        · have hj1 : j = 1 := by omega
          subst j
          have e : (c+3)*(1-A c 1) = 1 := by
            unfold A
            norm_num
            field_simp
            ring
          rw [Nat.cast_one] at H
          apply mul_left_cancel₀ (mul_pos (show 0 < c+3 by linarith) hc').ne'
          have he := congrArg (fun x => x * J (signedLaw (c+2)) (G c (1-1)) 0) e
          simp only [Nat.sub_self] at H
          linarith only [H,he]

omit [IsFiniteMeasure μ] in
theorem J_G_lt (hc : 0 < c) (j k : ℕ) (hlt : k < j) :
    J (signedLaw (c+2)) (G c j) k = 0 := by
  have := signed_prob (show 0 < c+2 by linarith)
  induction k generalizing j with
  | zero => exact J_G_zero hc j hlt
  | succ k ih =>
    rw [J_G_step (signed_unit _) hc,ih (j+1) (by omega),ih (j-1) (by omega)]
    ring

omit [IsFiniteMeasure μ] in
theorem concrete_basis (hc : 0 < c) : BasisData (signedLaw (c+2)) c 1 (G c) := by
  have := signed_prob (show 0 < c+2 by linarith)
  refine ⟨signed_unit _,by simp [Measure.real],G_deg hc,G_zero c,G_norm hc,?_,G_lin hc⟩
  intro j f hf
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,Finset.mul_sum,mean_sum (signed_unit _)]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < j := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans_lt hf
  rw [show G c j*(C (f.coeff i)*X^i) = C (f.coeff i)*(X^i*G c j) by ring,mean_scale]
  exact (congrArg (f.coeff i * ·) (J_G_lt hc j i hi')).trans (mul_zero _)

end Ultra
end

end

/-! ## ProjectMom -/
section
/-! Projection on a unit vector preserves all moments.
    A finite-dimensional polynomial identity suffices for each test. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra

def lateral (z : ℝ × ℝ) := z.2 * rad z.1

def mixedPower (x : ℝ) (i j k : ℕ) (z : ℝ × ℝ) :=
  z.1^i * lateral z ^ j * project x z ^ k

def mixedMom (c x : ℝ) (i j k : ℕ) :=
  ∫ z, mixedPower x i j k z ∂(signedLaw (c+2)).prod (signedLaw (c+1))

variable {c x : ℝ}

theorem mixed_integrable (hc : 0 < c) (hx : |x| ≤ 1) (i j k : ℕ) :
    Integrable (mixedPower x i j k) ((signedLaw (c+2)).prod (signedLaw (c+1))) := by
  have := signed_prob (show 0 < c+2 by linarith)
  have := signed_prob (show 0 < c+1 by linarith)
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold mixedPower project lateral rad
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (signed_unit (c+2)),
    Measure.quasiMeasurePreserving_snd.ae (signed_unit (c+1))] with z h1 h2
  have prod_le {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
    (mul_le_of_le_one_left hb₀ ha).trans hb
  have hu : |lateral z| ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mp
    rw [lateral,mul_pow,rad_sq h1]
    exact prod_le ((sq_le_one_iff_abs_le_one _).mpr h2)
      (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr h1)) (sub_le_self _ (sq_nonneg _))
  rw [mixedPower,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  exact prod_le (prod_le (pow_le_one₀ (abs_nonneg _) h1) (by positivity)
    (pow_le_one₀ (abs_nonneg _) hu)) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (project_unit hx h1 h2))

theorem mixed_expand (hc : 0 < c) (hx : |x| ≤ 1) : MixRec (mixedMom c x) x (rad x) := by
  intro i j k
  unfold mixedMom
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((mixed_integrable hc hx (i+1) j k).const_mul x)
      ((mixed_integrable hc hx i (j+1) k).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [mixedPower,project,lateral,pow_succ]
  ring

theorem mixed_base (hc : 0 < c) (hx : |x| ≤ 1) (i j : ℕ) :
    mixedMom c x i j 0 = diskMom c i j := by
  have := signed_prob (show 0 < c+2 by linarith)
  have := signed_prob (show 0 < c+1 by linarith)
  unfold mixedMom diskMom radialMom J mean
  rw [integral_prod _ (mixed_integrable hc hx i j 0),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [signed_unit (c+2)] with y hy
  have hfun (z : ℝ) : mixedPower x i j 0 (y,z) = (y^i*rad y^j)*z^j := by
    simp only [mixedPower,lateral,pow_zero,mul_pow]
    ring
  simp_rw [hfun]
  rw [integral_const_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,eval_one,eval_pow,eval_X]
  change y^i * rad y^j * mom (signedLaw (c+1)) j =
    y^i * (1-y^2)^(j/2) * mom (signedLaw (c+1)) j
  by_cases he : j%2 = 0
  · rw [← rad_sq hy,← pow_mul,show 2*(j/2) = j by omega]
  · rw [signed_odd (by linarith) j he,mul_zero,mul_zero]

theorem coordinate_moment (hc : 0 < c) (hx : |x| ≤ 1) (n : ℕ) :
    mixedMom c x 0 0 n = mom (signedLaw (c+2)) n := by
  apply axis_identify (show 0 < c+2 by linarith) (mixed_expand hc hx)
  · intro i j
    rw [mixed_base hc hx,mixed_base hc hx,disk_i hc]
  · intro i j
    rw [mixed_base hc hx,mixed_base hc hx,disk_j hc]
  · rw [mixed_base hc hx,disk_base _ _ hc]
  · rw [rad_sq hx]
    ring

end Ultra
end

end

/-! ## MomentTransport -/
section

/-! Only the odd-moment vanishing and the projection moment identities are
    used here. No abstract assumption on the law of a projection is needed. -/
open MeasureTheory Polynomial Finset
noncomputable section
namespace Ultra

variable {c x : ℝ}

theorem atom_signed (hc : 0 < c) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (n m : ℕ) :
    (atom (signedLaw (c+1)) x n m).eval y =
      (rad x*rad y)^m * (x*y)^(n-m) * (n.choose m : ℝ) * mom (signedLaw (c+1)) m := by
  simp only [atom,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X]
  by_cases hm : m % 2 = 0
  · have h : (1-y^2)^(m/2) = rad y^m := by
      rw [← rad_sq hy,← pow_mul,show 2*(m/2)=m by omega]
    rw [h,mul_pow,mul_pow]
    ring
  · rw [signed_odd (by linarith) m hm]
    ring

theorem mono_signed (hc : 0 < c) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) :
    (monoPoly (signedLaw (c+1)) x n).eval y = ∫ z, project x (y,z)^n ∂signedLaw (c+1) := by
  have := signed_prob (show 0 < c+1 by linarith)
  simp_rw [pow_exp x y n]
  rw [monoPoly,eval_finsetSum,integral_finsetSum _ (f:=term x y n)
    (fun m _ => (pow_int (signed_unit _) m).const_mul _)]
  refine sum_congr rfl fun m _ => ?_
  rw [atom_signed hc x hy]
  exact (integral_const_mul _ _).symm

theorem transfer_eval (hc : 0 < c) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (p : ℝ[X]) :
    (transform (signedLaw (c+1)) x p).eval y =
      ∫ z, p.eval (project x (y,z)) ∂signedLaw (c+1) := by
  have := signed_prob (show 0 < c+1 by linarith)
  simp_rw [eval_eq_sum_range (p:=p)]
  rw [transform, eval_finsetSum, integral_finsetSum _
    (f:=fun n z => p.coeff n * project x (y,z)^n)
    (fun n _ => (proj_pow_int (signed_unit _) x y n).const_mul _)]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul,eval_C,mono_signed hc x hy,integral_const_mul]

theorem transfer_good (hc : 0 < c) (hx : |x| ≤ 1) {r : ℕ} {p : ℝ[X]} (hp : Good r p) :
    Good r (transform (signedLaw (c+1)) x p) := by
  refine ⟨(degree_transform _ _ _).trans hp.1,?_⟩
  intro y hy
  rw [transfer_eval hc x hy]
  exact integral_nonneg_of_ae ((signed_unit _).mono fun z hz => hp.2 _ (project_unit hx hy hz))

theorem transfer_one (hc : 0 < c) (x : ℝ) (p : ℝ[X]) :
    (transform (signedLaw (c+1)) x p).eval 1 = p.eval x := by
  have := signed_prob (show 0 < c+1 by linarith)
  rw [transfer_eval hc x (by simp : |(1:ℝ)| ≤ 1)]
  simp [project,rad,Measure.real]

theorem mono_invariant (hc : 0 < c) (hx : |x| ≤ 1) (n : ℕ) :
    mean (signedLaw (c+2)) (monoPoly (signedLaw (c+1)) x n) = mom (signedLaw (c+2)) n := by
  have := signed_prob (show 0 < c+2 by linarith)
  have := signed_prob (show 0 < c+1 by linarith)
  rw [← coordinate_moment hc hx,mixedMom,integral_prod _ (mixed_integrable hc hx 0 0 n)]
  unfold mean
  apply integral_congr_ae
  filter_upwards [signed_unit (c+2)] with y hy
  rw [mono_signed hc x hy]
  simp [mixedPower]

theorem transfer_integral (hc : 0 < c) (hx : |x| ≤ 1) (p : ℝ[X]) :
    mean (signedLaw (c+2)) (transform (signedLaw (c+1)) x p) = mean (signedLaw (c+2)) p := by
  have := signed_prob (show 0 < c+2 by linarith)
  rw [transform,mean_sum (signed_unit _)]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow,mean_sum (signed_unit _)]
  refine sum_congr rfl fun i _ => ?_
  rw [mean_scale,mean_scale,mono_invariant hc hx]
  simp [mean,mom]

theorem transfer_concrete (hc : 0 < c) {r : ℕ} {K : ℝ}
    (ep : ∀ p, Good r p → p.eval 1 ≤ K * mean (signedLaw (c+2)) p) :
    Bound (signedLaw (c+2)) r K := by
  intro p hp x hx
  have h := ep _ (transfer_good hc hx hp)
  rw [transfer_one hc,transfer_integral hc hx] at h
  exact h

end Ultra
end

end

/-! ## AppendixA -/
section

/-! The sharp nonnegative polynomial inequality, including existence
    of an extremizer and necessity of the constant, on the actual beta law.
    No auxiliary orthogonality, square representation, or projection
    hypotheses are used as inputs. -/
open MeasureTheory Polynomial
noncomputable section
namespace Ultra

variable {c : ℝ}

theorem right_even (hc : 0 < c) (s : ℕ) {p : ℝ[X]} (hp : Good (2*s) p) :
    p.eval 1 ≤ evenK c 1 s * mean (signedLaw (c+2)) p := by
  have := signed_prob (show 0 < c+2 by linarith)
  obtain ⟨a,ha,he,hb⟩ := endpoint_minor _ p hp
  have hv : weightE (2*s) = 1 := ite_eq_left (by omega)
  rw [hv] at he hb
  rw [← even_sum hc one_pos s]
  simpa only [eval_one,one_mul] using endpoint_majorant (signed_unit _)
    (jacobi_frame (concrete_basis hc) hc one_pos) s p a (by omega) he hb

theorem right_odd (hc : 0 < c) (s : ℕ) {p : ℝ[X]} (hp : Good (2*s+1) p) :
    p.eval 1 ≤ oddK c 1 s * mean (signedLaw (c+2)) p := by
  have := signed_prob (show 0 < c+2 by linarith)
  obtain ⟨a,ha,he,hb⟩ := endpoint_minor _ p hp
  have hv : weightE (2*s+1) = 1+X := ite_eq_right (by omega)
  rw [hv] at he hb
  have h := endpoint_majorant (signed_unit _)
    (R_frame (concrete_basis hc) hc one_pos) s p a (by omega) he hb
  rw [odd_sum hc one_pos,eval_add,eval_one,eval_X,
    show (1+1)*(oddK c 1 s /2) = oddK c 1 s by ring] at h
  exact h

theorem signed_optimal (hc : 0 < c) (n : ℕ) :
    Optimal (signedLaw (c+2)) n (constant c 1 n) := by
  have := signed_prob (show 0 < c+2 by linarith)
  have hh : Sharp (signedLaw (c+2)) n (constant c 1 n) := by
    unfold constant
    split
    · have h := even_sharp (signed_unit _) (jacobi_frame (concrete_basis hc) hc one_pos)
        hc one_pos (n/2)
      rw [show 2*(n/2) = n by omega] at h
      exact h
    · have h := odd_sharp (signed_unit _) (R_frame (concrete_basis hc) hc one_pos)
        hc one_pos (n/2)
      rw [show 2*(n/2)+1 = n by omega] at h
      exact h
  refine ⟨transfer_concrete hc ?_,hh,fun _ => sharp_le hh⟩
  intro p hp
  unfold constant
  split
  · exact right_even hc (n/2) (by rwa [show 2*(n/2)=n by omega])
  · exact right_odd hc (n/2) (by rwa [show 2*(n/2)+1=n by omega])

def positiveBeta (c : ℝ) := PosteriorBeta.law (1+c/2) (1+c/2)

def NonnegativeAt (n : ℕ) (p : ℝ[X]) :=
  p.natDegree ≤ n ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ p.eval x

def BetaBound (c : ℝ) (n : ℕ) (K : ℝ) :=
  ∀ p : ℝ[X], NonnegativeAt n p →
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → p.eval x ≤ K * mean (positiveBeta c) p

def BetaSharp (c : ℝ) (n : ℕ) (K : ℝ) :=
  ∃ p : ℝ[X], NonnegativeAt n p ∧ 0 < mean (positiveBeta c) p ∧
    p.eval 1 = K * mean (positiveBeta c) p

def toSymm (p : ℝ[X]) := p.comp (C (1/2)*(1+X))
def fromSymm (p : ℝ[X]) := p.comp (C 2*X-1)

theorem eval_toSymm (p : ℝ[X]) (x : ℝ) : (toSymm p).eval x = p.eval ((1+x)/2) := by
  simp only [toSymm,eval_comp,eval_mul,eval_C,eval_add,eval_one,eval_X]
  congr 1
  ring

theorem eval_fromSymm (p : ℝ[X]) (x : ℝ) : (fromSymm p).eval x = p.eval (2*x-1) := by
  simp only [fromSymm,eval_comp,eval_mul,eval_C,eval_sub,eval_one,eval_X]

theorem good_toSymm {n : ℕ} {p : ℝ[X]} (hp : NonnegativeAt n p) : Good n (toSymm p) := by
  constructor
  · have h : (C (1/2) * (1+X) : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
    apply natDegree_comp_le.trans
    exact (Nat.mul_le_mul_left _ h).trans (by simpa using hp.1)
  · intro x hx
    rw [eval_toSymm]
    exact hp.2 _ (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])

theorem good_fromSymm {n : ℕ} {p : ℝ[X]} (hp : Good n p) : NonnegativeAt n (fromSymm p) := by
  constructor
  · have h : (C 2 * X-1 : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    apply natDegree_comp_le.trans
    exact (Nat.mul_le_mul_left _ h).trans (by simpa using hp.1)
  · intro x h₀ h₁
    rw [eval_fromSymm]
    exact hp.2 _ (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem mean_fromSymm (c : ℝ) (p : ℝ[X]) :
    mean (signedLaw (c+2)) p = mean (positiveBeta c) (fromSymm p) := by
  rw [mean,signedLaw,integral_map (by fun_prop) (poly_meas _).aestronglyMeasurable,
    show (c+2)/2=1+c/2 by ring]
  simp only [positiveBeta,mean,eval_fromSymm]

theorem mean_toSymm (c : ℝ) (p : ℝ[X]) :
    mean (signedLaw (c+2)) (toSymm p) = mean (positiveBeta c) p := by
  rw [mean_fromSymm]
  unfold mean
  apply integral_congr_ae
  filter_upwards with x
  rw [eval_fromSymm,eval_toSymm,show (1+(2*x-1))/2 = x by ring]

theorem beta_upper (hc : 0 < c) (n : ℕ) : BetaBound c n (constant c 1 n) := by
  intro p hp x h₀ h₁
  have h := (signed_optimal hc n).1 (toSymm p) (good_toSymm hp) (2*x-1)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  rwa [mean_toSymm,eval_toSymm,show (1+(2*x-1))/2=x by ring] at h

theorem beta_extremizer (hc : 0 < c) (n : ℕ) : BetaSharp c n (constant c 1 n) := by
  obtain ⟨p,hp,hpos,he⟩ := (signed_optimal hc n).2.1
  rw [mean_fromSymm] at hpos he
  exact ⟨fromSymm p,good_fromSymm hp,hpos,by rwa [eval_fromSymm,show 2*(1:ℝ)-1=1 by norm_num]⟩

/-- Lemma A.1, with the beta law defined from its density, including the best
    coefficient, attainment at the right endpoint and all degrees. -/
theorem appendix_A (hc : 0 < c) (n : ℕ) :
    let K := if n%2 = 0 then (1 + 2*((n/2:ℕ):ℝ)/(c+2)) * rise (c+2) (n/2)
      else 2 * rise (c+3) (n/2)
    IsLeast {L | BetaBound c n L} K ∧ BetaSharp c n K := by
  have hs := beta_extremizer hc n
  have hh : IsLeast {L | BetaBound c n L} (constant c 1 n) := by
    refine ⟨beta_upper hc n,?_⟩
    intro L hL
    obtain ⟨p,hp,hpos,he⟩ := hs
    exact le_of_mul_le_mul_right (he.symm.le.trans (hL p hp 1 zero_le_one le_rfl)) hpos
  simpa only [constant,evenK,oddK,div_one] using And.intro hh hs

end Ultra
end

end
