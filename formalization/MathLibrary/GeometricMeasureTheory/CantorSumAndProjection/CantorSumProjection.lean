import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection

open Filter Set
open scoped Pointwise Topology

namespace MathLibrary.GeometricMeasureTheory

/-- A doubled ternary expansion uses digits (0,2,4). Its tails stay in ([0,2]),
satisfy the stated rescaling, and give the exact finite prefixes and a vanishing remainder.

Math Workspace anchor: h-7e1065888a96fc23
-/
theorem cantorSumFinitePrefixes {z : ℝ} (hz : z ∈ Icc 0 2) :
    ∃ (a : ℕ → Fin 3) (r : ℕ → ℝ), Real.ofDigits a = z / 2 ∧ r 0 = z ∧
      (∀ n, r n ∈ Icc 0 2) ∧
      (∀ n, r (n+1) = 3 * r n - 2 * (a n : ℝ)) ∧
      (∀ n, r n ∈ Icc (2 * (a n : ℝ) / 3) ((2 * (a n : ℝ) + 2) / 3)) ∧
      (∀ n, z = (∑ j ∈ Finset.range n, 2 * (a j : ℝ) / (3 : ℝ)^(j+1)) + r n / (3 : ℝ)^n) ∧
      Tendsto (fun n => r n / (3 : ℝ)^n) atTop (𝓝 0) := by
  have hHalf : z/2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn (b := 3) (by norm_num) hHalf
  let r (n : ℕ) := 2 * Real.ofDigits (fun i => a (i+n))
  have hOrigin : r 0 = z := by
    simp only [r, Nat.add_zero]
    linarith only [ha]
  have hr (n : ℕ) : r n ∈ Icc 0 2 :=
    ⟨by dsimp [r]; linarith [Real.ofDigits_nonneg (fun i => a (i+n))],
      by dsimp [r]; linarith [Real.ofDigits_le_one (fun i => a (i+n))]⟩
  have hStep (n : ℕ) : r (n+1) = 3 * r n - 2 * (a n : ℝ) := by
    have hShift : (fun i => a (i+1+n)) = fun i => a (i+(n+1)) := by
      funext i
      congr 1
      omega
    have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => a (i+n)) 1
    simp only [Finset.sum_range_one, Real.ofDigitsTerm, Nat.cast_ofNat, Nat.zero_add, pow_one, hShift] at h
    dsimp only [r]
    linarith only [h]
  refine ⟨a, r, ha, hOrigin, hr, hStep, ?_, ?_, ?_⟩
  · intro n
    exact ⟨by linarith only [hStep n, (hr (n+1)).1], by linarith only [hStep n, (hr (n+1)).2]⟩
  · intro n
    calc
      z = 2 * Real.ofDigits a := by linarith only [ha]
      _ = 2 * ((∑ j ∈ Finset.range n, Real.ofDigitsTerm a j) +
          ((3 : ℝ)^n)⁻¹ * Real.ofDigits (fun j => a (j+n))) := by
        simp only [Real.ofDigits_eq_sum_add_ofDigits a n, Nat.cast_ofNat]
      _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          simp only [Real.ofDigitsTerm, Nat.cast_ofNat, div_eq_mul_inv]
          ring
        · rw [div_eq_mul_inv]
          dsimp only [r]
          ring
  · have hGeometric : Tendsto (fun n : ℕ => ((3 : ℝ)⁻¹)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hUpper : Tendsto (fun n : ℕ => 2 * ((3 : ℝ)⁻¹)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hGeometric
    refine squeeze_zero (fun n => div_nonneg (hr n).1 (by positivity)) (fun n => ?_) hUpper
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hr n).2 (by positivity)

/-- Every element of ([0,2]) is the sum of two elements of the actual
middle-thirds Cantor set.

Math Workspace anchor: h-7e1065888a96fc23
-/
theorem cantorSet_add_self : cantorSet + cantorSet = Icc (0 : ℝ) 2 := by
  apply Subset.antisymm
  · rintro z ⟨x, hx, y, hy, rfl⟩
    have hX := cantorSet_subset_unitInterval hx
    have hY := cantorSet_subset_unitInterval hy
    exact ⟨by linarith only [hX.1, hY.1], by linarith only [hX.2, hY.2]⟩
  · intro z hz
    obtain ⟨a, -, ha, -⟩ := cantorSumFinitePrefixes hz
    let left (i : ℕ) := decide (a i ≠ 0)
    let right (i : ℕ) := decide (a i = 2)
    let x (i : ℕ) := cond (left i) (2 : Fin 3) 0
    let y (i : ℕ) := cond (right i) (2 : Fin 3) 0
    have hSplit (d : Fin 3) : (cond (decide (d ≠ 0)) (2 : Fin 3) 0).val +
        (cond (decide (d = 2)) (2 : Fin 3) 0).val = 2 * d.val := by
      fin_cases d <;> decide
    have hDigits (i : ℕ) : ((x i).val : ℝ) + ((y i).val : ℝ) = 2 * ((a i).val : ℝ) := by
      dsimp only [x, y, left, right]
      exact_mod_cast hSplit (a i)
    have hTerm (i : ℕ) : Real.ofDigitsTerm x i + Real.ofDigitsTerm y i = 2 * Real.ofDigitsTerm a i := by
      simp only [Real.ofDigitsTerm, ← add_mul, hDigits, mul_assoc]
    refine ⟨Real.ofDigits x, ofDigits_bool_to_fin_three_mem_cantorSet left,
      Real.ofDigits y, ofDigits_bool_to_fin_three_mem_cantorSet right, ?_⟩
    calc
      _ = ∑' i, (Real.ofDigitsTerm x i + Real.ofDigitsTerm y i) :=
        (Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm).symm
      _ = ∑' i, 2 * Real.ofDigitsTerm a i := tsum_congr hTerm
      _ = 2 * Real.ofDigits a := by rw [tsum_mul_left, Real.ofDigits]
      _ = z := by linarith only [ha]

/-- The true scalar Euclidean projection in direction (pi/4) is the sum of the two
coordinates divided by (sqrt{2}).

Math Workspace anchor: h-7e1065888a96fc23
-/
theorem planeScalarProjection_pi_div_four (w : EuclideanSpace ℝ (Fin 2)) :
    planeScalarProjection (Real.pi/4) w = (w 0 + w 1) / √2 := by
  rw [planeScalarProjection_eq_coordinates, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hPos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hInv : √(2 : ℝ) / 2 = (√(2 : ℝ))⁻¹ := by
    rw [inv_eq_one_div, eq_div_iff_mul_eq hPos.ne', div_mul_eq_mul_div,
      Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  rw [hInv, div_eq_mul_inv, add_mul]

/-- The image of the actual Cantor square under scalar projection in direction
(pi/4) is exactly the closed interval ([0,sqrt{2}]).

Math Workspace anchor: h-7e1065888a96fc23
-/
theorem cantorSquare_projection_pi_div_four :
    planeScalarProjection (Real.pi/4) ''
      {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ cantorSet ∧ w 1 ∈ cantorSet} = Icc (0 : ℝ) (√2) := by
  have hPos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hSq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  apply Subset.antisymm
  · rintro z ⟨w, ⟨hx, hy⟩, rfl⟩
    have hSum : w 0 + w 1 ∈ cantorSet + cantorSet := ⟨w 0, hx, w 1, hy, rfl⟩
    rw [cantorSet_add_self] at hSum
    rw [planeScalarProjection_pi_div_four]
    refine ⟨div_nonneg hSum.1 hPos.le, (div_le_iff₀ hPos).2 ?_⟩
    rw [hSq]
    exact hSum.2
  · intro z hz
    have hSum : z * √2 ∈ cantorSet + cantorSet := by
      rw [cantorSet_add_self]
      refine ⟨mul_nonneg hz.1 hPos.le, ?_⟩
      exact (mul_le_mul_of_nonneg_right hz.2 hPos.le).trans_eq hSq
    obtain ⟨x, hx, y, hy, hxy⟩ := hSum
    refine ⟨WithLp.toLp 2 ![x, y], ⟨hx, hy⟩, ?_⟩
    rw [planeScalarProjection_pi_div_four]
    change (x+y) / √2 = z
    change x+y = z * √2 at hxy
    rw [hxy, mul_div_cancel_right₀ z hPos.ne']

end MathLibrary.GeometricMeasureTheory
