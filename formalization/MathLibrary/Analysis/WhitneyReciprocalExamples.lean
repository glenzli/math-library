import MathLibrary.Analysis.WhitneyCompatibility
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Whitney data on the reciprocal nodes

The gaps between adjacent reciprocals give a quantitative uniform bound for
the square data. Linear data instead give quotient one at every scale.
-/

open Set Filter
open scoped ENNReal Topology

namespace MathLibrary.Analysis.Whitney

/-- The reciprocal nodes indexed from the first positive integer. -/
noncomputable def reciprocalWhitneyNode (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The closed set consisting of zero and all positive reciprocals. -/
def reciprocalWhitneySet : Set ℝ :=
  insert 0 (range reciprocalWhitneyNode)

theorem reciprocalWhitneyNode_pos (n : ℕ) : 0 < reciprocalWhitneyNode n := by
  unfold reciprocalWhitneyNode
  positivity

theorem reciprocalWhitneyNode_tendsto : Tendsto reciprocalWhitneyNode atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem reciprocalWhitneySet_isCompact : IsCompact reciprocalWhitneySet :=
  reciprocalWhitneyNode_tendsto.isCompact_insert_range

private theorem zero_mem_reciprocalWhitneySet : 0 ∈ reciprocalWhitneySet :=
  mem_insert 0 _

private theorem reciprocalWhitneyNode_mem (n : ℕ) : reciprocalWhitneyNode n ∈ reciprocalWhitneySet :=
  mem_insert_of_mem _ (mem_range_self n)

private theorem reciprocalWhitneySet_subset_unit : reciprocalWhitneySet ⊆ Icc 0 1 := by
  rintro _ (rfl | ⟨n, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(reciprocalWhitneyNode_pos n).le, ?_⟩
    unfold reciprocalWhitneyNode
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem square_reciprocal_le_adjacent_gap {A : ℝ} (hA : 1 ≤ A) :
    (1 / A) ^ 2 ≤ 2 * (1 / A - 1 / (A + 1)) := by
  have hPos : 0 < A := zero_lt_one.trans_le hA
  have hNextPos : 0 < A + 1 := by positivity
  calc
    (1 / A) ^ 2 = 1 / A ^ 2 := by rw [div_pow, one_pow]
    _ ≤ 2 / (A * (A + 1)) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hPos) (mul_pos hPos hNextPos)).mpr
      have hMul := mul_le_mul_of_nonneg_left (show A + 1 ≤ 2 * A by linarith) hPos.le
      nlinarith only [hMul]
    _ = 2 * (1 / A - 1 / (A + 1)) := by
      field_simp [hPos.ne', hNextPos.ne']
      ring

private theorem larger_node_square_le_twice_gap {x y : ℝ}
    (hx : x ∈ reciprocalWhitneySet) (hy : y ∈ reciprocalWhitneySet) (hyx : y < x) :
    x ^ 2 ≤ 2 * (x - y) := by
  have hxIcc := reciprocalWhitneySet_subset_unit hx
  have hyIcc := reciprocalWhitneySet_subset_unit hy
  rcases hx with rfl | ⟨n, rfl⟩
  · exact (not_lt_of_ge hyIcc.1 hyx).elim
  · rcases hy with rfl | ⟨m, rfl⟩
    · obtain ⟨h0, h1⟩ := hxIcc
      nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1), h0]
    · change 1 / ((m : ℝ) + 1) < 1 / ((n : ℝ) + 1) at hyx
      have hNM : (n : ℝ) + 1 < (m : ℝ) + 1 := lt_of_one_div_lt_one_div (by positivity) hyx
      have hnm : n < m := by exact_mod_cast (add_lt_add_iff_right 1).mp hNM
      have hCast : (↑(n + 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnm
      have hNext : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one] at hCast
        linarith
      have hyBound : 1 / ((m : ℝ) + 1) ≤ 1 / (((n : ℝ) + 1) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      change (1 / ((n : ℝ) + 1)) ^ 2 ≤ 2 * (1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1))
      exact (square_reciprocal_le_adjacent_gap (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
        (by linarith only [hyBound])

private theorem node_squares_le_twice_distance {x y : ℝ}
    (hx : x ∈ reciprocalWhitneySet) (hy : y ∈ reciprocalWhitneySet) (hxy : 0 < |y - x|) :
    x ^ 2 ≤ 2 * |y - x| ∧ y ^ 2 ≤ 2 * |y - x| := by
  have hx0 := (reciprocalWhitneySet_subset_unit hx).1
  have hy0 := (reciprocalWhitneySet_subset_unit hy).1
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hxy)) with h | h
  · rw [abs_of_neg (sub_neg.mpr h), neg_sub]
    have hL := larger_node_square_le_twice_gap hx hy h
    exact ⟨hL, ((sq_le_sq₀ hy0 hx0).mpr h.le).trans hL⟩
  · rw [abs_of_pos (sub_pos.mpr h)]
    have hR := larger_node_square_le_twice_gap hy hx h
    exact ⟨((sq_le_sq₀ hx0 hy0).mpr h.le).trans hR, hR⟩

/-- For the square values and zero slopes, the actual quotient is the sum
of the two nonnegative nodes. -/
theorem reciprocal_square_zero_slope_quotient {x y : ℝ} (hx : x ∈ reciprocalWhitneySet)
    (hy : y ∈ reciprocalWhitneySet) (hxy : 0 < |y - x|) :
    whitneyRemainderQuotient (fun t => t ^ 2) (fun _ => 0) x y = x + y := by
  unfold whitneyRemainderQuotient
  rw [zero_mul, sub_zero, show y ^ 2 - x ^ 2 = (y - x) * (x + y) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (reciprocalWhitneySet_subset_unit hx).1 (reciprocalWhitneySet_subset_unit hy).1)]
  rw [mul_comm |y - x|, mul_div_assoc, div_self hxy.ne', mul_one]

/-- The Whitney modulus for the square data tends to zero uniformly over
all distinct reciprocal point pairs. -/
theorem reciprocal_square_zero_slope_compatible :
    Tendsto (whitneyRemainderModulus reciprocalWhitneySet (fun t => t ^ 2) (fun _ => 0))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_whitneyRemainderModulus_iff.mpr fun ε hε => ⟨ε ^ 2 / 8, by positivity, ?_⟩
  intro x hx y hy hxy hδ
  have hδ' : 2 * |y - x| ≤ (ε / 2) ^ 2 := by nlinarith only [hδ]
  obtain ⟨hxB, hyB⟩ := node_squares_le_twice_distance hx hy hxy
  have hHalf : 0 ≤ ε / 2 := (half_pos hε).le
  have hxε := (sq_le_sq₀ (reciprocalWhitneySet_subset_unit hx).1 hHalf).mp (hxB.trans hδ')
  have hyε := (sq_le_sq₀ (reciprocalWhitneySet_subset_unit hy).1 hHalf).mp (hyB.trans hδ')
  rw [reciprocal_square_zero_slope_quotient hx hy hxy]
  linarith

/-- A concrete horizontal extension for these data. The sine correction
vanishes at all reciprocal nodes and cancels the square's slope there. -/
noncomputable def reciprocalSquareHorizontalExtension (x : ℝ) : ℝ :=
  x ^ 2 + x ^ 3 / Real.pi * Real.sin (2 * Real.pi / x)

private noncomputable def reciprocalSquareHorizontalDerivative (x : ℝ) : ℝ :=
  2 * x + 3 * x ^ 2 / Real.pi * Real.sin (2 * Real.pi / x) - 2 * x * Real.cos (2 * Real.pi / x)

@[simp]
theorem reciprocalSquareHorizontalExtension_zero : reciprocalSquareHorizontalExtension 0 = 0 := by
  simp [reciprocalSquareHorizontalExtension]

private theorem tendsto_zero_mul_of_abs_le_one {a b : ℝ → ℝ}
    (ha : Tendsto a (𝓝 0) (𝓝 0)) (hb : ∀ x, |b x| ≤ 1) :
    Tendsto (fun x => a x * b x) (𝓝 0) (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hUpper : Tendsto (fun x => |a x|) (𝓝 0) (𝓝 0) := by simpa only [abs_zero] using ha.abs
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) hUpper
  rw [Real.dist_eq, sub_zero, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

private theorem reciprocalSquareHorizontal_hasDerivAt_zero :
    HasDerivAt reciprocalSquareHorizontalExtension 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hC : ContinuousAt (fun t : ℝ => t ^ 2 / Real.pi) 0 :=
    ((continuous_id.pow 2).div_const Real.pi).continuousAt
  have hSmall : Tendsto (fun t : ℝ => t ^ 2 / Real.pi) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using hC.tendsto
  have hSin := tendsto_zero_mul_of_abs_le_one hSmall (fun x => Real.abs_sin_le_one (2 * Real.pi / x))
  have hLim : Tendsto (fun t : ℝ => t + t ^ 2 / Real.pi * Real.sin (2 * Real.pi / t)) (𝓝 0) (𝓝 0) := by
    simpa only [add_zero] using tendsto_id.add hSin
  apply (hLim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [slope_def_field, reciprocalSquareHorizontalExtension_zero, sub_zero, sub_zero,
    reciprocalSquareHorizontalExtension]
  field_simp [ht, Real.pi_ne_zero]

private theorem reciprocalSquareHorizontal_hasDerivAt_of_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt reciprocalSquareHorizontalExtension (reciprocalSquareHorizontalDerivative x) x := by
  have hInv := (hasDerivAt_inv hx).const_mul (2 * Real.pi)
  have hSin := (Real.hasDerivAt_sin (2 * Real.pi / x)).comp x
    (show HasDerivAt (fun t : ℝ => 2 * Real.pi / t) _ x by simpa only [div_eq_mul_inv] using hInv)
  have hCube := (hasDerivAt_pow 3 x).div_const Real.pi
  have h := (hasDerivAt_pow 2 x).add (hCube.mul hSin)
  convert h using 1
  dsimp [reciprocalSquareHorizontalDerivative, id_eq]
  field_simp [hx, Real.pi_ne_zero]
  ring

private theorem reciprocalSquareHorizontal_hasDerivAt (x : ℝ) :
    HasDerivAt reciprocalSquareHorizontalExtension (reciprocalSquareHorizontalDerivative x) x := by
  rcases eq_or_ne x (0 : ℝ) with rfl | hx
  · simpa [reciprocalSquareHorizontalDerivative] using reciprocalSquareHorizontal_hasDerivAt_zero
  · exact reciprocalSquareHorizontal_hasDerivAt_of_ne hx

/-- The explicit horizontal extension is globally C¹. -/
theorem reciprocal_square_horizontal_extension_c1 : ContDiff ℝ 1 reciprocalSquareHorizontalExtension := by
  have hDeriv : deriv reciprocalSquareHorizontalExtension = reciprocalSquareHorizontalDerivative :=
    funext fun x => (reciprocalSquareHorizontal_hasDerivAt x).deriv
  refine contDiff_one_iff_deriv.mpr
    ⟨fun x => (reciprocalSquareHorizontal_hasDerivAt x).differentiableAt, ?_⟩
  rw [hDeriv]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases eq_or_ne x (0 : ℝ) with rfl | hx
  · have hC : ContinuousAt (fun t : ℝ => 3 * t ^ 2 / Real.pi) 0 := by fun_prop
    have hSmall : Tendsto (fun t : ℝ => 3 * t ^ 2 / Real.pi) (𝓝 0) (𝓝 0) := by
      simpa using hC.tendsto
    have hLin : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0) := by
      have hId : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
      simpa only [mul_zero] using hId.const_mul 2
    have hSin := tendsto_zero_mul_of_abs_le_one hSmall (fun t => Real.abs_sin_le_one (2 * Real.pi / t))
    have hCos := tendsto_zero_mul_of_abs_le_one hLin (fun t => Real.abs_cos_le_one (2 * Real.pi / t))
    simpa [ContinuousAt, reciprocalSquareHorizontalDerivative] using (hLin.add hSin).sub hCos
  · have hArgument : ContinuousAt (fun t : ℝ => 2 * Real.pi / t) x :=
      continuousAt_const.div continuousAt_id hx
    have hSin := Real.continuous_sin.continuousAt.comp hArgument
    have hCos := Real.continuous_cos.continuousAt.comp hArgument
    have hLinear : ContinuousAt (fun t : ℝ => 2 * t) x := continuousAt_const.mul continuousAt_id
    have hSquare : ContinuousAt (fun t : ℝ => 3 * t ^ 2 / Real.pi) x :=
      (continuousAt_const.mul (continuousAt_id.pow 2)).div_const Real.pi
    exact (hLinear.add (hSquare.mul hSin)).sub (hLinear.mul hCos)

/-- The concrete extension has the prescribed square values and horizontal
tangents at every node, including zero. -/
theorem reciprocal_square_horizontal_extension_data :
    EqOn reciprocalSquareHorizontalExtension (fun x => x ^ 2) reciprocalWhitneySet ∧
    EqOn (deriv reciprocalSquareHorizontalExtension) (fun _ => 0) reciprocalWhitneySet := by
  have hPhase (n : ℕ) : 2 * Real.pi / reciprocalWhitneyNode n = ((↑(n + 1) : ℝ) * (2 * Real.pi)) := by
    simp only [reciprocalWhitneyNode, div_div_eq_mul_div, div_one, Nat.cast_add, Nat.cast_one]
    ring
  have hSin (n : ℕ) : Real.sin (2 * Real.pi / reciprocalWhitneyNode n) = 0 := by
    rw [hPhase]
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 (n + 1)
  have hCos (n : ℕ) : Real.cos (2 * Real.pi / reciprocalWhitneyNode n) = 1 := by
    rw [hPhase, Real.cos_nat_mul_two_pi]
  constructor
  · rintro x (rfl | ⟨n, rfl⟩)
    · simp
    · simp [reciprocalSquareHorizontalExtension, hSin n]
  · rintro x (rfl | ⟨n, rfl⟩)
    · exact reciprocalSquareHorizontal_hasDerivAt_zero.deriv
    · rw [(reciprocalSquareHorizontal_hasDerivAt _).deriv]
      simp [reciprocalSquareHorizontalDerivative, hSin n, hCos n]

/-- Prescribing the zero slopes precludes agreement with the square
function on the entire positive half-axis. -/
theorem reciprocal_zero_slopes_not_positive_square {F : ℝ → ℝ}
    (hSlopes : EqOn (deriv F) (fun _ => 0) reciprocalWhitneySet) :
    ¬ EqOn F (fun x => x ^ 2) (Ioi 0) := by
  intro hEq
  let t := reciprocalWhitneyNode 0
  have ht : 0 < t := reciprocalWhitneyNode_pos 0
  have hNear : F =ᶠ[𝓝 t] fun x => x ^ 2 := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact hEq hy
  have hD := hNear.deriv_eq
  rw [(hasDerivAt_pow 2 t).deriv, hSlopes (reciprocalWhitneyNode_mem 0)] at hD
  norm_num [t, reciprocalWhitneyNode] at hD

private theorem linear_zero_slope_quotient {x y : ℝ} (hxy : 0 < |y - x|) :
    whitneyRemainderQuotient id (fun _ => 0) x y = 1 := by
  simp [whitneyRemainderQuotient, div_self hxy.ne']

/-- The pairs (0, 1/n) witness failure at every positive scale. -/
theorem reciprocal_linear_zero_slope_modulus {δ : ℝ} (hδ : 0 < δ) :
    whitneyRemainderModulus reciprocalWhitneySet id (fun _ => 0) δ = 1 := by
  obtain ⟨n, hn⟩ := (reciprocalWhitneyNode_tendsto.eventually (Iio_mem_nhds hδ)).exists
  have hn' : reciprocalWhitneyNode n < δ := hn
  have hPos : 0 < |reciprocalWhitneyNode n - 0| := by
    simpa only [sub_zero, abs_of_pos (reciprocalWhitneyNode_pos n)] using reciprocalWhitneyNode_pos n
  have hNear : |reciprocalWhitneyNode n - 0| ≤ δ := by
    simpa only [sub_zero, abs_of_pos (reciprocalWhitneyNode_pos n)] using hn'.le
  rw [← ENNReal.ofReal_one]
  refine le_antisymm ((whitney_modulus_le_ofReal_iff zero_le_one).mpr ?_) ?_
  · intro _ _ _ _ hxy _
    rw [linear_zero_slope_quotient hxy]
  · have h := whitney_remainder_le_modulus (f := id) (g := fun _ => 0)
      zero_mem_reciprocalWhitneySet (reciprocalWhitneyNode_mem n) hPos hNear
    rwa [linear_zero_slope_quotient hPos] at h

/-- The linear data fail the necessary uniform condition. -/
theorem reciprocal_linear_zero_slope_incompatible :
    ¬ Tendsto (whitneyRemainderModulus reciprocalWhitneySet id (fun _ => 0)) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨δ, hδ, hPairs⟩ := tendsto_whitneyRemainderModulus_iff.mp h (1 / 2) hε
  have hBound := (whitney_modulus_le_ofReal_iff hε.le).mpr hPairs
  rw [reciprocal_linear_zero_slope_modulus hδ, ← ENNReal.ofReal_one] at hBound
  have hBad := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hBound
  norm_num at hBad

/-- Any derivative of an extension of the linear values must equal one at
zero, as follows from the difference quotients along the reciprocal nodes. -/
theorem derivative_at_zero_of_reciprocal_linear_values {F : ℝ → ℝ} {d : ℝ}
    (hVal : EqOn F id reciprocalWhitneySet) (hd : HasDerivAt F d 0) : d = 1 := by
  have hNodes : Tendsto reciprocalWhitneyNode atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨reciprocalWhitneyNode_tendsto,
      Filter.Eventually.of_forall fun n => (reciprocalWhitneyNode_pos n).ne'⟩
  have hSlope := (hasDerivAt_iff_tendsto_slope.mp hd).comp hNodes
  have hEq : slope F 0 ∘ reciprocalWhitneyNode = fun _ => (1 : ℝ) := by
    funext n
    rw [Function.comp_apply, slope_def_field, hVal (reciprocalWhitneyNode_mem n),
      hVal zero_mem_reciprocalWhitneySet]
    simp only [id_eq, sub_zero, div_self (reciprocalWhitneyNode_pos n).ne']
  rw [hEq] at hSlope
  exact tendsto_nhds_unique hSlope tendsto_const_nhds

/-- The prescribed linear values and zero slopes cannot have a global C¹ extension. -/
theorem reciprocal_linear_zero_slope_no_extension :
    ¬ ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ EqOn F id reciprocalWhitneySet ∧
      EqOn (deriv F) (fun _ => 0) reciprocalWhitneySet := by
  rintro ⟨F, hC, hVal, hSlopes⟩
  exact reciprocal_linear_zero_slope_incompatible
    (whitney_compatibility_necessary reciprocalWhitneySet_isCompact hC hVal hSlopes)

end MathLibrary.Analysis.Whitney
