import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic

noncomputable section

open scoped Polynomial BigOperators Topology
open Polynomial Polynomial.Chebyshev

namespace MathLibrary.ApproximationTheory

/-- Uniform norm of the polynomial on the actual closed interval [-1,1]. -/
def cheb_norm (p : ℝ[X]) : ℝ :=
  ‖p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖

private def cheb_right : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩

private theorem eval_le_cheb_norm (p : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |p.eval x| ≤ cheb_norm p := by
  simpa [cheb_norm, Real.norm_eq_abs] using
    (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)).norm_coe_le_norm ⟨x,hx⟩

private theorem cheb_norm_le (p : ℝ[X]) (M : ℝ)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) :
    cheb_norm p ≤ M := by
  letI : Nonempty (Set.Icc (-1:ℝ) 1) := ⟨cheb_right⟩
  unfold cheb_norm
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  simpa [Real.norm_eq_abs] using h x x.property

private theorem cheb_norm_T (n : ℕ) : cheb_norm (T ℝ n) = 1 := by
  apply le_antisymm
  · apply cheb_norm_le
    intro x hx
    exact abs_eval_T_real_le_one n (abs_le.mpr hx)
  · have h := eval_le_cheb_norm (T ℝ n) cheb_right.property
    simpa [cheb_right, T_eval_one] using h

/-- Math Workspace anchor: h-05784ec34725aefa
All actual alternating extrema, strictly ordered nodes, their alternating values and norm. -/
theorem cheb_extrema {n : ℕ} (hn : n ≠ 0) :
    node n 0 = 1 ∧ node n n = -1 ∧
      (∀ i j : ℕ, i < j → j ≤ n → node n j < node n i) ∧
      cheb_norm (T ℝ n) = 1 ∧
      (∀ k ≤ n, (T ℝ n).eval (node n k) = (-1) ^ k) ∧
      ∀ x : ℝ, |(T ℝ n).eval x| = 1 ↔ ∃ k ≤ n, x = node n k := by
  exact ⟨node_eq_one, node_eq_neg_one hn, fun i j hij hj => node_lt hj hij, cheb_norm_T n,
    fun k hk => eval_T_real_node (Finset.mem_Iic.mpr hk),
    fun x => abs_eval_T_real_eq_one_iff hn x⟩

/-- The coefficient scale that makes the nth Chebyshev polynomial monic. -/
def cheb_scale (n : ℕ) : ℝ := ((2 : ℝ) ^ (n-1))⁻¹

/-- The actual normalized monic Chebyshev polynomial. -/
def monic_cheb (n : ℕ) : ℝ[X] := C (cheb_scale n) * T ℝ n

private theorem cheb_scale_pos (n : ℕ) : 0 < cheb_scale n := by unfold cheb_scale; positivity

private theorem cheb_scale_zpow {n : ℕ} (hn : 0 < n) :
    cheb_scale n = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  unfold cheb_scale
  have h : (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) := by omega
  rw [h,zpow_neg,zpow_natCast]

private theorem cheb_monic_degree (n : ℕ) : (monic_cheb n).Monic ∧ (monic_cheb n).natDegree = n := by
  have hpos := cheb_scale_pos n
  have hunit : IsUnit (cheb_scale n) := isUnit_iff_ne_zero.mpr hpos.ne'
  unfold monic_cheb
  constructor
  · rw [Monic,leadingCoeff_C_mul_of_isUnit hunit,leadingCoeff_T,Int.natAbs_natCast,cheb_scale]
    exact inv_mul_cancel₀ (by positivity)
  · rw [natDegree_C_mul hpos.ne',natDegree_T,Int.natAbs_natCast]

private theorem monic_cheb_norm (n : ℕ) : cheb_norm (monic_cheb n) = cheb_scale n := by
  have hs := cheb_scale_pos n
  apply le_antisymm
  · apply cheb_norm_le
    intro x hx
    simp only [monic_cheb,eval_mul,eval_C,abs_mul,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (abs_eval_T_real_le_one n (abs_le.mpr hx))
  · have h := eval_le_cheb_norm (monic_cheb n) cheb_right.property
    simpa [monic_cheb,cheb_right,T_eval_one,abs_of_pos hs] using h

/-- Math Workspace anchor: h-bb0f03817cce189e
Rescaling by the positive leading-coefficient factor gives precisely the standard
Chebyshev equality case. Hence the normalized monic minimizer is unique. -/
theorem cheb_monic_unique {n : ℕ} (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hb : cheb_norm p ≤ cheb_scale n) : p = monic_cheb n := by
  let K : ℝ := (2 : ℝ) ^ (n-1)
  have hK : 0 < K := by dsimp [K]; positivity
  let q := C K * p
  have hqdeg : q.degree ≤ n := by
    rw [← natDegree_le_iff_degree_le]
    exact (natDegree_C_mul_le _ _).trans hd.le
  have hqbound (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) : |q.eval x| ≤ 1 := by
    simp only [q,eval_mul,eval_C,abs_mul,abs_of_pos hK]
    calc
      _ ≤ K * cheb_norm p := mul_le_mul_of_nonneg_left (eval_le_cheb_norm p hx) hK.le
      _ ≤ K * cheb_scale n := mul_le_mul_of_nonneg_left hb hK.le
      _ = 1 := by change K * K⁻¹ = 1; exact mul_inv_cancel₀ hK.ne'
  have hcoeffp : p.coeff n = 1 := by rw [← hd,coeff_natDegree,hp]
  have hqcoeff : q.coeff n = 2 ^ (n-1) := by
    change (Polynomial.C K * p).coeff n = K
    rw [coeff_C_mul,hcoeffp,mul_one]
  have hq := (coeff_eq_iff_of_forall_abs_le_one hqdeg hqbound).mp hqcoeff
  have hmul := congrArg (fun r : ℝ[X] => C (cheb_scale n) * r) hq
  change C (cheb_scale n) * (C K * p) = monic_cheb n at hmul
  rw [← mul_assoc, ← Polynomial.C_mul, show cheb_scale n * K = 1 by
    change K⁻¹ * K = 1; exact inv_mul_cancel₀ hK.ne', C_1, one_mul] at hmul
  exact hmul

/-- Math Workspace anchor: h-31bb949becd7e8c9
The exact global minimizer and attained lower bound for every positive degree. -/
theorem cheb_monic_minimum {n : ℕ} (hn : 0 < n) :
    (monic_cheb n).Monic ∧ (monic_cheb n).natDegree = n ∧
      cheb_scale n = (2 : ℝ) ^ (1-(n:ℤ)) ∧
      cheb_norm (monic_cheb n) = cheb_scale n ∧
      (∀ k ≤ n, (monic_cheb n).eval (node n k) = (-1)^k * cheb_scale n) ∧
      ∀ p : ℝ[X], p.Monic → p.natDegree = n → cheb_scale n ≤ cheb_norm p := by
  refine ⟨(cheb_monic_degree n).1,(cheb_monic_degree n).2,cheb_scale_zpow hn,
    monic_cheb_norm n,?_,?_⟩
  · intro k hk
    simp only [monic_cheb,eval_mul,eval_C, eval_T_real_node (Finset.mem_Iic.mpr hk),mul_comm]
  · intro p hp hd
    by_contra! h
    rw [cheb_monic_unique p hp hd h.le, monic_cheb_norm] at h
    exact lt_irrefl _ h

/-- Math Workspace anchor: h-31bb949becd7e8c9
Degree zero is checked separately: every monic constant equals one, with norm one. -/
theorem cheb_monic_degree_zero (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = 0) :
    p = 1 ∧ cheb_norm p = 1 := by
  have hcoeff : p.coeff 0 = 1 := by rw [← hd, coeff_natDegree, hp]
  have heq := eq_C_of_natDegree_eq_zero hd
  rw [hcoeff,C_1] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  simpa only [Nat.cast_zero,T_zero] using cheb_norm_T 0

private theorem T_three_real : T ℝ 3 = 4 * X^3 - 3*X := by
  rw [show (3:ℤ) = 1+2 by norm_num, T_add_two]
  norm_num [T_two,T_one]
  ring

/-- Math Workspace anchor: h-7f8a48e724f075bf
The fourth polynomial by the defining recurrence and the exact list of all simple roots. -/
theorem cheb_four_and_roots :
    T ℝ 4 = 8*X^4-8*X^2+1 ∧
      ∀ n : ℕ, 0 < n →
      (∀ x : ℝ, IsRoot (T ℝ n) x ↔
        ∃ k < n, x = Real.cos ((2*k+1)*Real.pi/(2*n))) ∧
      (∀ k : ℕ, k < n →
        (T ℝ n).rootMultiplicity (Real.cos ((2*k+1)*Real.pi/(2*n))) = 1) := by
  constructor
  · rw [show (4:ℤ) = 2+2 by norm_num, T_add_two]
    norm_num [T_three_real,T_two]
    ring
  · intro n hn
    refine ⟨?_, fun k hk => rootMultiplicity_T_real hk⟩
    intro x
    rw [← mem_roots (T_ne_zero ℝ (n : ℤ)), roots_T_real, Finset.mem_val, Finset.mem_image]
    simp [eq_comm]

private theorem cheb_C3 : monic_cheb 3 = X^3 - C (3/4 : ℝ) * X := by
  unfold monic_cheb
  norm_num [cheb_scale]
  rw [T_three_real]
  calc
    C (1/4 : ℝ) * (4*X^3-3*X) =
      (C (1/4 : ℝ)*C 4)*X^3 - (C (1/4 : ℝ)*C 3)*X  := by rw [Polynomial.C_ofNat, Polynomial.C_ofNat]; ring
    _ = X^3 - C (3/4 : ℝ)*X := by rw [← Polynomial.C_mul, ← Polynomial.C_mul]; norm_num

private theorem cubic_difference_monic (q : ℝ[X]) (hq : q.natDegree ≤ 2) :
    ((X:ℝ[X])^3-q).Monic ∧ ((X:ℝ[X])^3-q).natDegree = 3 := by
  have hlt : q.degree < 3 := q.degree_le_natDegree.trans_lt (by exact_mod_cast (show q.natDegree < 3 by omega))
  refine ⟨monic_X_pow_sub hlt,?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

/-- Math Workspace anchor: h-f7122d26d982f63b
The unique genuine degree-at-most-two polynomial achieving the best
uniform error against the cubic, with exact extremal errors and points. -/
theorem cubic_best_approximation :
    let q : ℝ[X] := C (3/4 : ℝ)*X
    q.natDegree ≤ 2 ∧ cheb_norm (X^3-q) = 1/4 ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 →
        1/4 ≤ cheb_norm (X^3-p) ∧ (cheb_norm (X^3-p) = 1/4 ↔ p = q)) ∧
      ((X^3-q).eval 1 = 1/4 ∧ (X^3-q).eval (1/2) = -(1/4) ∧
        (X^3-q).eval (-(1/2)) = 1/4 ∧ (X^3-q).eval (-1) = -(1/4)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(X^3-q).eval x| = 1/4 ↔
        x=1 ∨ x=1/2 ∨ x=-(1/2) ∨ x= -1) := by
  let q : ℝ[X] := C (3/4:ℝ)*X
  have hscale : cheb_scale 3 = 1/4 := by norm_num [cheb_scale]
  have hnorm : cheb_norm (X^3-q) = 1/4 := by rw [← cheb_C3,monic_cheb_norm,hscale]
  have hqdeg : q.natDegree ≤ 2 := by
    unfold q
    rw [natDegree_C_mul (by norm_num : (3/4:ℝ)≠0),natDegree_X]
    norm_num
  refine ⟨hqdeg,hnorm,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hm,hd⟩ := cubic_difference_monic p hp
    have hl := (cheb_monic_minimum (n:=3) (by omega)).2.2.2.2.2 (X^3-p) hm hd
    rw [hscale] at hl
    refine ⟨hl,?_⟩
    constructor
    · intro h
      have heq := cheb_monic_unique (X^3-p) hm hd (by rw [hscale,h])
      rw [cheb_C3] at heq
      exact sub_right_inj.mp heq
    · intro h
      rw [h]
      exact hnorm
  · norm_num [q]
  · intro x hx
    have hh : |(X^3-q).eval x| = 1/4 ↔ |(T ℝ 3).eval x| = 1 := by
      change |(X^3 - Polynomial.C (3/4:ℝ)*X).eval x| = 1/4 ↔ _
      rw [← cheb_C3]
      simp only [monic_cheb,eval_mul,eval_C,abs_mul,hscale, abs_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num)]
      constructor <;> intro h <;> linarith
    rw [hh]
    change |(T ℝ (↑(3:ℕ):ℤ)).eval x| = 1 ↔ _
    rw [abs_eval_T_real_eq_one_iff (n:=3) (by omega)]
    constructor
    · rintro ⟨k,hk,rfl⟩
      interval_cases k
      · norm_num
      · simp only [Nat.cast_one, one_mul]
        norm_num
      · have harg : (2:ℝ)*Real.pi/3 = Real.pi - Real.pi/3 := by ring
        norm_num [harg,Real.cos_pi_sub,Real.cos_pi_div_three]
      · have harg : (3:ℝ)*Real.pi/3 = Real.pi := by ring
        norm_num [harg,Real.cos_pi]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,by omega,by norm_num⟩
      · exact ⟨1,by omega,by norm_num [Real.cos_pi_div_three]⟩
      · refine ⟨2,by omega,?_⟩
        have harg : (2:ℝ)*Real.pi/3 = Real.pi - Real.pi/3 := by ring
        norm_num [harg,Real.cos_pi_sub,Real.cos_pi_div_three]
      · refine ⟨3,by omega,?_⟩
        have harg : (3:ℝ)*Real.pi/3 = Real.pi := by ring
        norm_num [harg,Real.cos_pi]


private theorem cheb_norm_C_mul (c : ℝ) (p : ℝ[X]) :
    cheb_norm (C c * p) = |c| * cheb_norm p := by
  have h : (C c * p).toContinuousMapOn (Set.Icc (-1:ℝ) 1) =
    c • p.toContinuousMapOn (Set.Icc (-1:ℝ) 1) := by
    ext x
    simp [smul_eq_mul]
  rw [cheb_norm,h,norm_smul,Real.norm_eq_abs,cheb_norm]

/-- The actual nonmonic quartic from the textbook. -/
def quartic_target : ℝ[X] := C (-2 : ℝ)*X^4+X^3-X+1

/-- The stated optimal cubic for the nonmonic quartic. -/
def quartic_approximant : ℝ[X] := X^3 - C (2:ℝ)*X^2-X+C (5/4:ℝ)

private theorem quartic_target_degree : quartic_target.natDegree ≤ 4 := by
  unfold quartic_target
  compute_degree

private theorem quartic_approximant_degree : quartic_approximant.natDegree ≤ 3 := by
  unfold quartic_approximant
  compute_degree

private theorem quartic_target_coeff : quartic_target.coeff 4 = -2 := by
  norm_num [quartic_target,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]

private theorem quartic_normalized {q : ℝ[X]} (hq : q.natDegree ≤ 3) :
    (C (-1/2:ℝ)*(quartic_target-q)).Monic ∧
      (C (-1/2:ℝ)*(quartic_target-q)).natDegree = 4 := by
  let P := C (-1/2:ℝ)*(quartic_target-q)
  have hdeg : P.natDegree ≤ 4 :=
    (natDegree_C_mul_le _ _).trans <|
      (natDegree_sub_le _ _).trans (max_le quartic_target_degree (hq.trans (by omega)))
  have hcoef : P.coeff 4 = 1 := by
    have hz : q.coeff 4=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [P,coeff_C_mul,coeff_sub,quartic_target_coeff,hz]
  have hdeg' : P.natDegree = 4 := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoef]; norm_num)
  have hmon : P.Monic := by
    rw [Monic,leadingCoeff,hdeg']
    exact hcoef
  exact ⟨hmon, hdeg'⟩

private theorem quartic_error_formula :
    quartic_target-quartic_approximant=C (-2:ℝ)*monic_cheb 4 := by
  have hdegL : (quartic_target-quartic_approximant).natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans <| max_le quartic_target_degree (quartic_approximant_degree.trans (by omega))
  have hdegR : (C (-2:ℝ)*monic_cheb 4).natDegree ≤ 4 :=
    (natDegree_C_mul_le _ _).trans (cheb_monic_degree 4).2.le
  ext k
  by_cases hk : k ≤ 4
  · have ht := cheb_four_and_roots.1
    have ht' : T ℝ ((4:ℕ):ℤ) = 8*X^4-8*X^2+1 := ht
    have ht'' : T ℝ ((4:ℕ):ℤ) = C (8:ℝ)*X^4-C (8:ℝ)*X^2+1 := by
      simp only [Polynomial.C_ofNat]
      exact ht'
    unfold quartic_target quartic_approximant monic_cheb
    rw [ht'']
    interval_cases k <;>
      norm_num [cheb_scale,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_one]
  · have hk' : 4 < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hdegL.trans_lt hk'),
      coeff_eq_zero_of_natDegree_lt (hdegR.trans_lt hk')]

/-- Math Workspace anchor: h-09691cf772b13c4d
The actual nonmonic quartic has the stated unique cubic minimizer,
with the exact one-quarter error. -/
theorem quartic_best_approximation :
    quartic_approximant.natDegree ≤ 3 ∧
      cheb_norm (quartic_target-quartic_approximant) = 1/4 ∧
      ∀ q : ℝ[X], q.natDegree ≤ 3 →
        1/4 ≤ cheb_norm (quartic_target-q) ∧
        (cheb_norm (quartic_target-q)=1/4 ↔ q=quartic_approximant) := by
  have hscale : cheb_scale 4=1/8 := by norm_num [cheb_scale]
  have opt : cheb_norm (quartic_target-quartic_approximant)=1/4 := by
    rw [quartic_error_formula,cheb_norm_C_mul,monic_cheb_norm,hscale]
    norm_num
  refine ⟨quartic_approximant_degree,opt,?_⟩
  intro q hq
  let p := C (-1/2:ℝ)*(quartic_target-q)
  obtain ⟨hm,hd⟩ := quartic_normalized hq
  have hnorm : cheb_norm p = (1/2)*cheb_norm (quartic_target-q) := by
    unfold p
    rw [cheb_norm_C_mul]
    norm_num
  have hb := (cheb_monic_minimum (n:=4) (by omega)).2.2.2.2.2 p hm hd
  rw [hscale,hnorm] at hb
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have hpeq := cheb_monic_unique p hm hd (by rw [hnorm,h,hscale]; norm_num)
    have hmuleq := congrArg (fun z : ℝ[X] => C (-2:ℝ)*z) hpeq
    change C (-2:ℝ)*(C (-1/2:ℝ)*(quartic_target-q))=C (-2:ℝ)*monic_cheb 4 at hmuleq
    rw [← mul_assoc,← Polynomial.C_mul,show (-2:ℝ)*(-1/2)=1 by norm_num,C_1,one_mul,
      ← quartic_error_formula] at hmuleq
    exact sub_right_inj.mp hmuleq
  · intro hq'
    rw [hq']
    exact opt

end MathLibrary.ApproximationTheory
