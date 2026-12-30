import MathLibrary.ComplexAnalysis.Chapter8Residue
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic

/-! # Exercise 8.4: the finite residues of a decaying polynomial quotient -/

namespace MathLibrary.ComplexAnalysis

open Bornology Complex Filter Metric Polynomial Real Set
open scoped BigOperators Classical NNReal Topology

noncomputable section

/-- The rational function specified by its numerator and denominator polynomials. -/
def polynomialQuotient (P Q : ℂ[X]) (z : ℂ) : ℂ := P.eval z / Q.eval z

private theorem eval_ne_zero_of_not_mem_roots {Q : ℂ[X]} (hQ : Q ≠ 0) {z : ℂ}
    (hz : z ∉ Q.roots.toFinset) : Q.eval z ≠ 0 := by
  intro h
  exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr h))

private theorem polynomialQuotient_partialFractions (P Q : ℂ[X]) (hQ : Q ≠ 0) :
    ∃ A : ℂ[X], ∃ d : (a : ℂ) → Fin (Q.rootMultiplicity a) → ℂ,
      ∀ z, Q.eval z ≠ 0 → polynomialQuotient P Q z = A.eval z +
        ∑ a ∈ Q.roots.toFinset, ∑ j, d a j * (z - a) ^ ((j.val : ℤ) - Q.rootMultiplicity a) := by
  classical
  let s := Q.roots.toFinset
  let m (a : ℂ) := Q.rootMultiplicity a
  let g (a : ℂ) : ℂ[X] := X - C a
  have hcoprime : Set.Pairwise (↑s : Set ℂ) (fun a b => IsCoprime (g a) (g b)) :=
    fun _ _ _ _ hab => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  obtain ⟨A, d, hdeg, heq⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow P
    (fun a _ => monic_X_sub_C a) hcoprime m
  have hfactor : Q = C Q.leadingCoeff * ∏ a ∈ s, (g a) ^ m a := by
    simpa only [s, m, g, prod_multiset_root_eq_finset_root] using (IsAlgClosed.splits Q).eq_prod_roots
  refine ⟨C Q.leadingCoeff⁻¹ * A, fun a j => Q.leadingCoeff⁻¹ * (d a j).coeff 0, ?_⟩
  intro z hz
  let v (a : ℂ) := (z - a) ^ m a
  let D := ∏ a ∈ s, v a
  have hdiff (a : ℂ) (ha : a ∈ s) : z - a ≠ 0 := by
    refine sub_ne_zero.mpr (fun h => hz ?_)
    rw [h]
    exact (Polynomial.mem_roots hQ).mp (Multiset.mem_toFinset.mp ha)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (hdiff a ha))
  have hconstant (a : ℂ) (ha : a ∈ s) (j : Fin (m a)) : (d a j).eval z = (d a j).coeff 0 := by
    have hd := hdeg a ha j
    change (d a j).degree < (X - C a).degree at hd
    rw [degree_X_sub_C] at hd
    have hd' : d a j = C ((d a j).coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_C, if_neg (Nat.succ_ne_zero k)]
        exact (degree_lt_iff_coeff_zero _ 1).mp hd _ (Nat.succ_le_succ (Nat.zero_le k))
    simpa only [eval_C] using congrArg (Polynomial.eval z) hd'
  have hQz : Q.eval z = Q.leadingCoeff * D := by
    simpa only [eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X, g, D, v] using
      congrArg (Polynomial.eval z) hfactor
  have hPz : P.eval z = A.eval z * D +
      ∑ a ∈ s, ∑ j : Fin (m a), (d a j).eval z * (z - a) ^ j.val * ∏ k ∈ s.erase a, v k := by
    simpa only [eval_add, eval_mul, eval_pow, eval_prod, eval_finset_sum, eval_sub, eval_X, eval_C, g, v, D] using
      congrArg (Polynomial.eval z) heq
  have hdiv : P.eval z / D = A.eval z +
      ∑ a ∈ s, ∑ j : Fin (m a), (d a j).coeff 0 * (z - a) ^ ((j.val : ℤ) - m a) := by
    rw [hPz, add_div, Finset.sum_div, mul_div_cancel_right₀ _ hD]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hE : ∏ k ∈ s.erase a, v k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k hk => pow_ne_zero _ (hdiff k (Finset.mem_of_mem_erase hk)))
    rw [hconstant a ha j, zpow_sub₀ (hdiff a ha), zpow_natCast, zpow_natCast]
    change _ = _ * ((z - a) ^ j.val / v a)
    rw [show D = v a * ∏ k ∈ s.erase a, v k from (Finset.mul_prod_erase s v ha).symm,
      mul_div_mul_right _ _ hE, mul_div_assoc]
  calc
    polynomialQuotient P Q z = Q.leadingCoeff⁻¹ * (P.eval z / D) := by
      simp only [polynomialQuotient, hQz, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by simp only [hdiv, eval_mul, eval_C, mul_add, Finset.mul_sum, mul_assoc, s, m]

private theorem circleIntegral_shiftedPower {a w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha : a ∉ sphere w R) (n : ℤ) :
    (∮ z in C(w, R), (z - a) ^ n) =
      if a ∈ ball w R then if n = -1 then (2 * π * I : ℂ) else 0 else 0 := by
  by_cases hn : n = -1
  · subst n
    simp only [zpow_neg_one, if_true]
    by_cases hi : a ∈ ball w R
    · rw [if_pos hi, circleIntegral.integral_sub_inv_of_mem_ball hi]
    · rw [if_neg hi]
      have hx : a ∉ closedBall w R := fun h =>
        ha (mem_sphere.mpr (le_antisymm (mem_closedBall.mp h) (not_lt.mp (mem_ball.not.mp hi))))
      have hd : DifferentiableOn ℂ (fun z : ℂ => (z - a)⁻¹) (closedBall w R) :=
        (differentiable_id.sub_const a).differentiableOn.inv
          (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hx))
      exact (hd.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hR
  · simpa only [if_neg hn, ite_self] using circleIntegral.integral_sub_zpow_of_ne hn w a R

private def simpleFractionCoeff {m : ℕ} (d : Fin m → ℂ) : ℂ :=
  ∑ j, if (j.val : ℤ) - m = -1 then d j else 0

private theorem circleIntegral_partialFractions {P Q A : ℂ[X]} (hQ : Q ≠ 0)
    {d : (a : ℂ) → Fin (Q.rootMultiplicity a) → ℂ}
    (he : ∀ z, Q.eval z ≠ 0 → polynomialQuotient P Q z = A.eval z +
      ∑ a ∈ Q.roots.toFinset, ∑ j, d a j * (z - a) ^ ((j.val : ℤ) - Q.rootMultiplicity a))
    {w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hoff : ∀ a ∈ Q.roots.toFinset, a ∉ sphere w R) :
    (∮ z in C(w, R), polynomialQuotient P Q z) =
      (2 * π * I : ℂ) * ∑ a ∈ Q.roots.toFinset, if a ∈ ball w R then simpleFractionCoeff (d a) else 0 := by
  classical
  let s := Q.roots.toFinset
  let u (a : ℂ) (j : Fin (Q.rootMultiplicity a)) (z : ℂ) :=
    d a j * (z - a) ^ ((j.val : ℤ) - Q.rootMultiplicity a)
  have hSingle (a : ℂ) (ha : a ∈ s) (j : Fin (Q.rootMultiplicity a)) : CircleIntegrable (u a j) w R := by
    change CircleIntegrable (fun z => d a j * (z - a) ^ ((j.val : ℤ) - Q.rootMultiplicity a)) w R
    exact (circleIntegrable_sub_zpow_iff.mpr (Or.inr (Or.inr (by simpa [abs_of_nonneg hR] using hoff a ha)))).const_fun_smul
  have hSum (a : ℂ) (ha : a ∈ s) : CircleIntegrable (fun z => ∑ j, u a j z) w R :=
    CircleIntegrable.fun_sum Finset.univ (fun j _ => hSingle a ha j)
  have hAint : CircleIntegrable A.eval w R := A.differentiable.continuous.continuousOn.circleIntegrable hR
  have hAzero : (∮ z in C(w, R), A.eval z) = 0 :=
    (A.differentiable.differentiableOn.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hR
  have hh : EqOn (polynomialQuotient P Q) (fun z => A.eval z + ∑ a ∈ s, ∑ j, u a j z) (sphere w R) :=
    fun z hz => he z (eval_ne_zero_of_not_mem_roots hQ (fun h => hoff z h hz))
  rw [circleIntegral.integral_congr hR hh, circleIntegral.integral_add hAint (CircleIntegrable.fun_sum s hSum),
    hAzero, zero_add, circleIntegral.integral_fun_sum hSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [circleIntegral.integral_fun_sum (fun j _ => hSingle a ha j)]
  by_cases hi : a ∈ ball w R
  · rw [if_pos hi, simpleFractionCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u]
    rw [circleIntegral.integral_const_mul, circleIntegral_shiftedPower hR (hoff a ha), if_pos hi]
    split <;> ring
  · rw [if_neg hi, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only [u]
    rw [circleIntegral.integral_const_mul, circleIntegral_shiftedPower hR (hoff a ha), if_neg hi, mul_zero]

private theorem polynomialQuotient_residue_from_decomposition {P Q A : ℂ[X]} (hQ : Q ≠ 0)
    {d : (a : ℂ) → Fin (Q.rootMultiplicity a) → ℂ}
    (he : ∀ z, Q.eval z ≠ 0 → polynomialQuotient P Q z = A.eval z +
      ∑ a ∈ Q.roots.toFinset, ∑ j, d a j * (z - a) ^ ((j.val : ℤ) - Q.rootMultiplicity a))
    {a : ℂ} (ha : a ∈ Q.roots.toFinset) : complexResidue (polynomialQuotient P Q) a = simpleFractionCoeff (d a) := by
  classical
  let s := Q.roots.toFinset
  have hopen : IsOpen ((↑(s.erase a) : Set ℂ)ᶜ) := (s.erase a).finite_toSet.isClosed.isOpen_compl
  have hevent : ∀ᶠ z in 𝓝 a, z ∉ s.erase a := hopen.mem_nhds (by simp)
  obtain ⟨ρ, hρ, hclear⟩ := exists_subdisk_of_eventually (by norm_num : 0 < (1 : ℝ)) hevent
  let R : ℝ≥0 := ⟨ρ, hρ.1.le⟩
  obtain ⟨r, hr, hrR⟩ := exists_between (show (0 : ℝ≥0) < R from NNReal.coe_pos.mp hρ.1)
  have hp (z : ℂ) (hz : z ∈ puncturedDisk a R) : z ∉ s :=
    fun h => hclear z hz.1 (Finset.mem_erase.mpr ⟨hz.2, h⟩)
  have hd : DifferentiableOn ℂ (polynomialQuotient P Q) (puncturedDisk a R) :=
    P.differentiableOn.div Q.differentiableOn (fun z hz => eval_ne_zero_of_not_mem_roots hQ (hp z hz))
  have hs (z : ℂ) (hz : z ∈ s) : z ∉ sphere a (r : ℝ) := by
    intro h
    have hn := mem_sphere_iff_norm.mp h
    exact hp z (mem_puncturedDisk_iff.mpr
      ⟨hn.symm ▸ NNReal.coe_pos.mpr hr, hn.symm ▸ NNReal.coe_lt_coe.mpr hrR⟩) hz
  have hOnly : s.filter (fun z => z ∈ ball a (r : ℝ)) = {a} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hb⟩
      by_contra hne
      exact hp z ⟨ball_subset_ball (NNReal.coe_le_coe.mpr hrR.le) hb, hne⟩ hz
    · rintro rfl
      exact ⟨ha, mem_ball_self (NNReal.coe_pos.mpr hr)⟩
  have hI := circleIntegral_partialFractions hQ he r.coe_nonneg hs
  rw [← Finset.sum_filter, hOnly] at hI
  rw [Finset.sum_singleton, circleIntegral_puncturedDisk_eq_residue hr hrR hd, smul_eq_mul] at hI
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero hI

/-- On a circle enclosing the denominator roots, the integral equals the sum of their residues. -/
theorem circleIntegral_polynomialQuotient_eq_residue_sum {P Q : ℂ[X]} (hQ : Q ≠ 0) {R : ℝ}
    (hR : 0 ≤ R) (hinside : ∀ a ∈ Q.roots.toFinset, a ∈ ball 0 R) :
    (∮ z in C(0, R), polynomialQuotient P Q z) =
      (2 * π * I : ℂ) * ∑ a ∈ Q.roots.toFinset, complexResidue (polynomialQuotient P Q) a := by
  classical
  obtain ⟨A, d, he⟩ := polynomialQuotient_partialFractions P Q hQ
  have hOff a ha : a ∉ sphere (0 : ℂ) R := fun h =>
    (mem_ball.mp (hinside a ha)).ne (mem_sphere.mp h)
  rw [circleIntegral_partialFractions hQ he hR hOff]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by
    rw [if_pos (hinside a ha), polynomialQuotient_residue_from_decomposition hQ he ha]

private theorem eventually_ball_contains_roots (Q : ℂ[X]) :
    ∀ᶠ R : ℝ in atTop, ∀ a ∈ Q.roots.toFinset, a ∈ ball 0 R := by
  classical
  filter_upwards [eventually_ge_atTop (1 + ∑ a ∈ Q.roots.toFinset, ‖a‖)] with R hR a ha
  have hle : ‖a‖ ≤ ∑ z ∈ Q.roots.toFinset, ‖z‖ := Finset.single_le_sum (fun z _ => norm_nonneg z) ha
  exact mem_ball_zero_iff.mpr (by linarith)

/-- Math Workspace anchor: h-eb926f63018a5615
The degree gap of two gives uniform quadratic decay on sufficiently large circles. -/
theorem polynomialQuotient_largeCircle_bounds {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : P.natDegree + 2 ≤ Q.natDegree) : ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
    (∀ z ∈ sphere 0 R, ‖polynomialQuotient P Q z‖ ≤ K / R ^ 2) ∧
      ‖∮ z in C(0, R), polynomialQuotient P Q z‖ ≤ 2 * π * K / R := by
  have hdegree : (P * X ^ 2).degree ≤ Q.degree := by
    rw [degree_eq_natDegree hQ]
    exact degree_le_of_natDegree_le (by rwa [natDegree_mul_X_pow 2 hP])
  obtain ⟨K, hK, ho⟩ := (Polynomial.isBigO_cobounded_of_degree_le hdegree).exists_pos
  obtain ⟨M, _, hm⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp ho.bound
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop M, eventually_ball_contains_roots Q]
    with R hR hM hInside
  have hbound (z : ℂ) (hz : z ∈ sphere 0 R) : ‖polynomialQuotient P Q z‖ ≤ K / R ^ 2 := by
    have hnor : ‖z‖ = R := by simpa using mem_sphere_iff_norm.mp hz
    have hnq := eval_ne_zero_of_not_mem_roots hQ (fun h => (mem_ball.mp (hInside z h)).ne (mem_sphere.mp hz))
    have hzM : z ∈ {x : ℂ | M ≤ ‖x‖} := by
      change M ≤ ‖z‖
      simpa only [hnor] using hM
    have hb := hm hzM
    simp only [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hnor] at hb
    rw [polynomialQuotient, norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hnq) (sq_pos_of_pos hR)]
    exact hb
  refine ⟨hbound, (circleIntegral.norm_integral_le_of_norm_le_const hR.le hbound).trans ?_⟩
  have heq : 2 * π * R * (K / R ^ 2) = 2 * π * K / R := by
    field_simp [hR.ne']
  exact heq.le

/-- The integral of the quotient on a large circle tends to zero. -/
theorem polynomialQuotient_largeCircle_tendsto_zero {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : P.natDegree + 2 ≤ Q.natDegree) :
    Tendsto (fun R : ℝ => ∮ z in C(0, R), polynomialQuotient P Q z) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := polynomialQuotient_largeCircle_bounds hP hQ hdeg
  refine squeeze_zero_norm' (hK.mono fun _ h => h.2) ?_
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul (2 * π * K))

/-- Including removable denominator roots in the sum also gives zero. -/
theorem polynomialQuotient_residue_sum_roots {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : P.natDegree + 2 ≤ Q.natDegree) :
    ∑ a ∈ Q.roots.toFinset, complexResidue (polynomialQuotient P Q) a = 0 := by
  let s := ∑ a ∈ Q.roots.toFinset, complexResidue (polynomialQuotient P Q) a
  have he : (fun R : ℝ => ∮ z in C(0, R), polynomialQuotient P Q z) =ᶠ[atTop]
      fun _ => (2 * π * I : ℂ) * s := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ball_contains_roots Q] with R hR hi
    exact circleIntegral_polynomialQuotient_eq_residue_sum hQ hR hi
  have h := (polynomialQuotient_largeCircle_tendsto_zero hP hQ hdeg).congr' he
  have hz : (2 * π * I : ℂ) * s = 0 := (tendsto_nhds_unique h tendsto_const_nhds).symm
  exact (mul_eq_zero.mp hz).resolve_left Complex.two_pi_I_ne_zero

private theorem polynomialQuotient_local_factor {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) (a : ℂ) :
    (Q.rootMultiplicity a ≤ P.rootMultiplicity a → RemovableInDisk (polynomialQuotient P Q) a 1) ∧
      (P.rootMultiplicity a < Q.rootMultiplicity a →
        PoleOrderInDisk (polynomialQuotient P Q) a 1 (Q.rootMultiplicity a - P.rootMultiplicity a)) := by
  let mP := P.rootMultiplicity a
  let mQ := Q.rootMultiplicity a
  let P₀ := P /ₘ (X - C a) ^ mP
  let Q₀ := Q /ₘ (X - C a) ^ mQ
  let g (z : ℂ) := P₀.eval z / Q₀.eval z
  have hPv : P₀.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hP
  have hQv : Q₀.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hQ
  have hNear : ∀ᶠ z in 𝓝 a, Q₀.eval z ≠ 0 := Q₀.differentiable.continuous.continuousAt.eventually_ne hQv
  obtain ⟨r, hr, hrQ⟩ := exists_subdisk_of_eventually (by norm_num : 0 < (1 : ℝ)) hNear
  have hg : DifferentiableOn ℂ g (ball a r) := P₀.differentiableOn.div Q₀.differentiableOn hrQ
  have hga : g a ≠ 0 := div_ne_zero hPv hQv
  have hEvalP (z : ℂ) : P.eval z = (z - a) ^ mP * P₀.eval z := by
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, P₀, mP] using
      (congrArg (Polynomial.eval z) (pow_mul_divByMonic_rootMultiplicity_eq P a)).symm
  have hEvalQ (z : ℂ) : Q.eval z = (z - a) ^ mQ * Q₀.eval z := by
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, Q₀, mQ] using
      (congrArg (Polynomial.eval z) (pow_mul_divByMonic_rootMultiplicity_eq Q a)).symm
  have he (z : ℂ) (hz : z ∈ puncturedDisk a r) :
      polynomialQuotient P Q z = (z - a) ^ ((mP : ℤ) - mQ) * g z := by
    have hz₀ : z - a ≠ 0 := sub_ne_zero.mpr hz.2
    rw [polynomialQuotient, hEvalP, hEvalQ, zpow_sub₀ hz₀, zpow_natCast, zpow_natCast]
    simp only [g, div_eq_mul_inv, mul_inv_rev]
    ring
  constructor
  · intro hm
    have hcast : (mP : ℤ) - mQ = ((mP - mQ : ℕ) : ℤ) := (Int.ofNat_sub hm).symm
    refine ⟨fun z => (z - a) ^ (mP - mQ) * g z, r, hr,
      (((differentiable_id.sub_const a).pow _).differentiableOn.mul hg), ?_⟩
    intro z hz
    rw [he z hz, hcast, zpow_natCast]
  · intro hm
    have hcast : (mP : ℤ) - mQ = -((mQ - mP : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hm.le]
      ring
    refine ⟨Nat.sub_pos_of_lt hm, r, hr, g, hg, hga, ?_⟩
    intro z hz
    rw [he z hz, hcast]

/-- The finite poles after cancellation are the roots with larger multiplicity in the denominator. -/
def polynomialQuotientPoles (P Q : ℂ[X]) : Finset ℂ :=
  Q.roots.toFinset.filter fun a => P.rootMultiplicity a < Q.rootMultiplicity a

theorem mem_polynomialQuotientPoles_iff {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {a : ℂ} :
    a ∈ polynomialQuotientPoles P Q ↔ ∃ m, PoleOrderInDisk (polynomialQuotient P Q) a 1 m := by
  unfold polynomialQuotientPoles
  rw [Finset.mem_filter]
  constructor
  · intro h
    exact ⟨_, (polynomialQuotient_local_factor hP hQ a).2 h.2⟩
  · rintro ⟨m, hm⟩
    have hl : P.rootMultiplicity a < Q.rootMultiplicity a := by
      by_contra! hle
      obtain ⟨F, hF⟩ := (polynomialQuotient_local_factor hP hQ a).1 hle
      exact (not_tendsto_atTop_of_tendsto_nhds hF.tendsto.norm) hm.tendsto_norm_atTop
    refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr ?_), hl⟩
    exact (rootMultiplicity_pos hQ).mp ((Nat.zero_le _).trans_lt hl)

private theorem polynomialQuotient_residue_eq_zero_of_cancelled {P Q : ℂ[X]} (hP : P ≠ 0)
    (hQ : Q ≠ 0) {a : ℂ} (hcancel : Q.rootMultiplicity a ≤ P.rootMultiplicity a) :
    complexResidue (polynomialQuotient P Q) a = 0 := by
  obtain ⟨F, r, hr, hF, he⟩ := (polynomialQuotient_local_factor hP hQ a).1 hcancel
  let R : ℝ≥0 := ⟨r, hr.1.le⟩
  refine complexResidue_eq_zero_of_removable (R := R) (NNReal.coe_pos.mp hr.1)
    ((hF.mono diff_subset).congr he.symm) ?_
  exact ⟨F, r, ⟨hr.1, le_rfl⟩, hF, he⟩

/-- Math Workspace anchor: h-eb926f63018a5615
The sum of the residues at all finite poles is zero under the degree gap of two. -/
theorem polynomialQuotient_residue_sum_poles {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : P.natDegree + 2 ≤ Q.natDegree) :
    ∑ a ∈ polynomialQuotientPoles P Q, complexResidue (polynomialQuotient P Q) a = 0 := by
  rw [polynomialQuotientPoles, Finset.sum_filter]
  refine (Finset.sum_congr rfl (fun a _ => ?_)).trans (polynomialQuotient_residue_sum_roots hP hQ hdeg)
  by_cases ha : P.rootMultiplicity a < Q.rootMultiplicity a
  · rw [if_pos ha]
  · rw [if_neg ha, polynomialQuotient_residue_eq_zero_of_cancelled hP hQ (not_lt.mp ha)]

end

end MathLibrary.ComplexAnalysis
