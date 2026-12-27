import MathLibrary.Analysis.SharpC11.SharpWhitneyPairConstant
import MathLibrary.Analysis.SharpC11.LipschitzQuadraticIntegral
import MathLibrary.Analysis.WhitneyReciprocalExamples
import Mathlib.Topology.MetricSpace.Lipschitz

namespace MathLibrary.Analysis.Whitney

open Filter Set MeasureTheory intervalIntegral MathLibrary.Analysis.WhitneyFiniteOrder
open scoped ContDiff NNReal ENNReal Topology

private theorem node_mem_reciprocalSet (n : ℕ) : reciprocalWhitneyNode n ∈ reciprocalWhitneySet :=
  mem_insert_of_mem _ (mem_range_self n)

private theorem zero_mem_reciprocalSet : (0 : ℝ) ∈ reciprocalWhitneySet := mem_insert _ _

/-- The square values and their actual slopes have pair cost two at
every ordered pair of distinct points. -/
theorem square_jet_pair_optimal_constant {p q : ℝ} (hpq : p < q) :
    sharpJetPairConstant (fun x => x ^ 2) (fun x => 2 * x) p q = 2 := by
  unfold sharpJetPairConstant
  have hGap : 0 < q - p := sub_pos.mpr hpq
  have hR : q ^ 2 - p ^ 2 - (q - p) * (2 * p + 2 * q) / 2 = 0 := by ring
  rw [hR, endpointOptimalSlopeConstant]
  norm_num only [abs_zero, mul_zero, zero_pow, zero_add]
  rw [show (q - p) ^ 2 * (2 * q - 2 * p) ^ 2 = (2 * (q - p) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  exact (div_eq_iff (pow_ne_zero _ hGap.ne')).mpr (by ring)

/-- The actual pair-cost supremum of the square data on the reciprocal set. -/
theorem reciprocal_square_jet_optimal_constant :
    sharpJetOptimalConstant reciprocalWhitneySet (fun x => x ^ 2) (fun x => 2 * x) = 2 := by
  apply le_antisymm
  · change _ ≤ ((2 : ℝ≥0) : ℝ≥0∞)
    apply sharpJetOptimalConstant_le_iff.mpr
    intro p _ q _ hpq
    rw [square_jet_pair_optimal_constant hpq]
    norm_num
  · unfold sharpJetOptimalConstant
    have hPair : (2 : ℝ≥0∞) = ENNReal.ofReal
        (sharpJetPairConstant (fun x => x ^ 2) (fun x => 2 * x) 0 (reciprocalWhitneyNode 0)) := by
      rw [square_jet_pair_optimal_constant (reciprocalWhitneyNode_pos 0)]
      norm_num
    exact le_sSup ⟨0, zero_mem_reciprocalSet, reciprocalWhitneyNode 0, node_mem_reciprocalSet 0,
      reciprocalWhitneyNode_pos 0, hPair⟩

/-- The square itself is a globally smooth extension with derivative
`2*x` and derivative Lipschitz bound two. -/
theorem square_jet_global_extension :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : ℝ => x ^ 2) ∧
      (∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x) ∧
      LipschitzWith 2 (deriv (fun x : ℝ => x ^ 2)) := by
  have hDeriv (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine ⟨contDiff_id.pow 2, hDeriv, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  rw [(hDeriv x).deriv, (hDeriv y).deriv, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The attained least global derivative Lipschitz bound for the square
values and their actual slopes on the reciprocal set.

Math Workspace anchor: h-fe148c32a02a5e6f
-/
theorem reciprocal_square_jet_minimum_lipschitz :
    IsLeast {K : ℝ≥0 | ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧
      EqOn F (fun x => x ^ 2) reciprocalWhitneySet ∧
      EqOn (deriv F) (fun x => 2 * x) reciprocalWhitneySet ∧ LipschitzWith K (deriv F)} 2 := by
  obtain ⟨hSmooth, hDeriv, hLipschitz⟩ := square_jet_global_extension
  refine ⟨⟨fun x : ℝ => x ^ 2, (contDiff_infty.mp hSmooth) 1, fun _ _ => rfl,
    fun x _ => (hDeriv x).deriv, hLipschitz⟩, ?_⟩
  intro K hK
  obtain ⟨F, _, _, hSlopes, hLip⟩ := hK
  have hOne : (1 : ℝ) ∈ reciprocalWhitneySet := by
    simpa [reciprocalWhitneyNode] using node_mem_reciprocalSet 0
  have hDistance := hLip.dist_le_mul 1 0
  rw [hSlopes hOne, hSlopes zero_mem_reciprocalSet] at hDistance
  have hReal : (2 : ℝ) ≤ (K : ℝ) := by simpa [Real.dist_eq] using hDistance
  exact_mod_cast hReal

private theorem reciprocalWhitneyNode_strictAnti : StrictAnti reciprocalWhitneyNode := by
  intro m n hmn
  unfold reciprocalWhitneyNode
  have hCast : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [hCast])

/-- Consecutive nodes are the two actual endpoints of a bounded complementary interval. -/
theorem reciprocalWhitneyNode_adjacent {n : ℕ} :
    reciprocalWhitneyNode (n + 1) < reciprocalWhitneyNode n ∧
      Disjoint (Ioo (reciprocalWhitneyNode (n + 1)) (reciprocalWhitneyNode n))
        reciprocalWhitneySet := by
  refine ⟨reciprocalWhitneyNode_strictAnti (Nat.lt_succ_self n), Set.disjoint_left.mpr ?_⟩
  intro x hx hxE
  rcases hxE with rfl | ⟨m, rfl⟩
  · exact hx.1.not_ge (reciprocalWhitneyNode_pos (n + 1)).le
  · by_cases hmn : m ≤ n
    · exact hx.2.not_ge (reciprocalWhitneyNode_strictAnti.antitone hmn)
    · have hnm : n + 1 ≤ m := by omega
      exact hx.1.not_ge (reciprocalWhitneyNode_strictAnti.antitone hnm)

/-- With zero slopes, the pair cost for the square values is explicit on
nonnegative ordered points. -/
theorem square_zero_slope_pair_optimal_constant {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    endpointOptimalSlopeConstant (q - p) (q ^ 2 - p ^ 2) 0 = 4 * ((q + p) / (q - p)) := by
  have hGap := sub_pos.mpr hpq
  have hSum : 0 < q + p := add_pos_of_pos_of_nonneg (hp.trans_lt hpq) hp
  have hR : 0 < q ^ 2 - p ^ 2 := by nlinarith only [mul_pos hGap hSum]
  rw [endpointOptimalSlopeConstant, abs_of_pos hR]
  norm_num only [zero_pow, mul_zero, add_zero]
  rw [show 4 * (q ^ 2 - p ^ 2) ^ 2 = (2 * (q ^ 2 - p ^ 2)) ^ 2 by ring,
    Real.sqrt_sq (by positivity), show q ^ 2 - p ^ 2 = (q - p) * (q + p) by ring]
  field_simp [hGap.ne']
  ring

/-- With the library's zero-based node index, the adjacent-pair cost for
the square values and zero slopes is `4 * (2*n + 3)`.

Math Workspace anchor: h-fe148c32a02a5e6f
-/
theorem reciprocal_square_zero_slope_adjacent_optimal_constant (n : ℕ) :
    sharpJetPairConstant (fun x => x ^ 2) (fun _ => 0)
      (reciprocalWhitneyNode (n + 1)) (reciprocalWhitneyNode n) = 4 * (2 * (n : ℝ) + 3) := by
  simp only [sharpJetPairConstant, add_zero, mul_zero, zero_div, sub_zero]
  let p := reciprocalWhitneyNode (n + 1)
  let q := reciprocalWhitneyNode n
  have hpq : p < q := (reciprocalWhitneyNode_adjacent (n := n)).1
  have hRatio : (q + p) / (q - p) = 2 * (n : ℝ) + 3 := by
    apply (div_eq_iff (sub_pos.mpr hpq).ne').mpr
    simp only [p, q, reciprocalWhitneyNode, Nat.cast_add, Nat.cast_one]
    have hOne : 0 < (n : ℝ) + 1 := by positivity
    have hTwo : 0 < (n : ℝ) + 1 + 1 := by positivity
    field_simp [hOne.ne', hTwo.ne']
    ring
  change endpointOptimalSlopeConstant (q - p) (q ^ 2 - p ^ 2) 0 = _
  rw [square_zero_slope_pair_optimal_constant (reciprocalWhitneyNode_pos (n + 1)).le hpq, hRatio]

/-- The actual adjacent pairs approach the accumulation point while their
sharp interpolation constants diverge to infinity. -/
theorem reciprocal_square_zero_slope_adjacent_optimal_diverges :
    Tendsto (fun n : ℕ => (reciprocalWhitneyNode (n + 1), reciprocalWhitneyNode n)) atTop
        (𝓝 ((0 : ℝ), (0 : ℝ))) ∧
      Tendsto (fun n : ℕ =>
        sharpJetPairConstant (fun x => x ^ 2) (fun _ => 0)
          (reciprocalWhitneyNode (n + 1)) (reciprocalWhitneyNode n)) atTop atTop := by
  refine ⟨(reciprocalWhitneyNode_tendsto.comp (tendsto_add_atTop_nat 1)).prodMk_nhds
    reciprocalWhitneyNode_tendsto, ?_⟩
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [reciprocal_square_zero_slope_adjacent_optimal_constant]
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith only [hN, hNn, Nat.cast_nonneg (α := ℝ) n]

/-- No finite real number bounds all pair costs for the zero-slope square data. -/
theorem reciprocal_square_zero_slope_pair_costs_unbounded :
    ¬ ∃ M : ℝ, ∀ p ∈ reciprocalWhitneySet, ∀ q ∈ reciprocalWhitneySet, p < q →
      sharpJetPairConstant (fun x => x ^ 2) (fun _ => 0) p q ≤ M := by
  rintro ⟨M, hBound⟩
  obtain ⟨n, hn⟩ := (reciprocal_square_zero_slope_adjacent_optimal_diverges.2.eventually_gt_atTop M).exists
  exact hn.not_ge (hBound _ (node_mem_reciprocalSet (n + 1)) _
    (node_mem_reciprocalSet n) (reciprocalWhitneyNode_adjacent (n := n)).1)

/-- The actual reciprocal-set supremum for square values with zero slopes is infinite. -/
theorem reciprocal_square_zero_slope_optimal_constant :
    sharpJetOptimalConstant reciprocalWhitneySet (fun x => x ^ 2) (fun _ => 0) = ⊤ := by
  let K := sharpJetOptimalConstant reciprocalWhitneySet (fun x => x ^ 2) (fun _ => 0)
  change K = ⊤
  by_contra hTop
  have hBound : K ≤ (K.toNNReal : ℝ≥0∞) := by rw [ENNReal.coe_toNNReal hTop]
  exact reciprocal_square_zero_slope_pair_costs_unbounded
    ⟨(K.toNNReal : ℝ), sharpJetOptimalConstant_le_iff.mp hBound⟩

/-- With zero slopes and unchanged square values, no differentiable global
extension can have a finite derivative Lipschitz bound.

Math Workspace anchor: h-fe148c32a02a5e6f
-/
theorem reciprocal_square_zero_slope_no_lipschitz_extension :
    ¬ ∃ (F : ℝ → ℝ) (M : ℝ≥0), Differentiable ℝ F ∧
      EqOn F (fun x => x ^ 2) reciprocalWhitneySet ∧
      EqOn (deriv F) (fun _ => 0) reciprocalWhitneySet ∧ LipschitzWith M (deriv F) := by
  rintro ⟨F, M, hDiff, hValue, hSlope, hLip⟩
  obtain ⟨n, hBig⟩ := (reciprocal_square_zero_slope_adjacent_optimal_diverges.2.eventually_gt_atTop
    (2 * (M : ℝ))).exists
  let p := reciprocalWhitneyNode (n + 1)
  let q := reciprocalWhitneyNode n
  have hp : p ∈ reciprocalWhitneySet := node_mem_reciprocalSet (n + 1)
  have hq : q ∈ reciprocalWhitneySet := node_mem_reciprocalSet n
  have hpq : p < q := (reciprocalWhitneyNode_adjacent (n := n)).1
  have hGap : 0 < q - p := sub_pos.mpr hpq
  have hFTC : F q - F p = ∫ t in p..q, deriv F t :=
    (intervalIntegral.integral_deriv_eq_sub (fun t _ => hDiff t)
      (hLip.continuous.intervalIntegrable p q)).symm
  have hQuadratic := WhitneyFiniteOrder.abs_quadratic_remainder_le_of_intervalIntegral_from_side
    (p := p) (q := p) (x := q) hLip left_mem_uIcc (by simp) hFTC
  have hpPositive : 0 < p := reciprocalWhitneyNode_pos _
  have hPositive : 0 < q ^ 2 - p ^ 2 := by
    have hSum : 0 < q + p := add_pos (hpPositive.trans hpq) hpPositive
    nlinarith only [mul_pos hGap hSum]
  rw [hValue hq, hValue hp, hSlope hp, zero_mul, sub_zero, abs_of_pos hPositive, sq_abs] at hQuadratic
  have hCost : endpointOptimalSlopeConstant (q - p) (q ^ 2 - p ^ 2) 0 ≤ 2 * (M : ℝ) := by
    calc
      _ = 4 * ((q + p) / (q - p)) := square_zero_slope_pair_optimal_constant hpPositive.le hpq
      _ = 4 * (q ^ 2 - p ^ 2) / (q - p) ^ 2 := by field_simp [hGap.ne']; ring
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hGap)).mpr (by nlinarith only [hQuadratic])
  have hBig' : 2 * (M : ℝ) < endpointOptimalSlopeConstant (q - p) (q ^ 2 - p ^ 2) 0 := by
    simpa only [sharpJetPairConstant, add_zero, mul_zero, zero_div, sub_zero] using hBig
  exact hBig'.not_ge hCost

end MathLibrary.Analysis.Whitney
