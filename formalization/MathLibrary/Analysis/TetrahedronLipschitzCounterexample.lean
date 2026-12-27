import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An obstruction to same-constant extension into three-dimensional ℓ¹

The input vertices form a Euclidean tetrahedron. The output coordinates
carry the actual `PiLp 1` metric. Their distances cannot all stay within the
original radius after the origin is added to the input set.
-/

namespace MathLibrary.Analysis

open Set
open scoped BigOperators NNReal

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "L₁₃" => PiLp 1 (fun _ : Fin 3 => ℝ)

/-- The four sign rows used in both the Euclidean input and the ℓ¹ output. -/
def tetrahedronSigns : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The Euclidean input vertices have scale `√2`. -/
noncomputable def tetrahedronInput (i : Fin 4) : E₃ :=
  Real.sqrt 2 • WithLp.toLp 2 (tetrahedronSigns i)

/-- The same signs, at scale one in the ℓ¹ target. -/
def tetrahedronOutput (i : Fin 4) : L₁₃ :=
  WithLp.toLp 1 (tetrahedronSigns i)

theorem tetrahedron_input_dist {i j : Fin 4} (hij : i ≠ j) :
    dist (tetrahedronInput i) (tetrahedronInput j) = 4 := by
  let u (k : Fin 4) : E₃ := WithLp.toLp 2 (tetrahedronSigns k)
  have hSquare : ‖u i - u j‖ ^ 2 = 8 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | (simp [u, tetrahedronSigns, PiLp.sub_apply]; norm_num)
  have hNorm : ‖u i - u j‖ = Real.sqrt 8 := by
    rw [← hSquare, Real.sqrt_sq (norm_nonneg _)]
  change dist (Real.sqrt 2 • u i) (Real.sqrt 2 • u j) = 4
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    hNorm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem tetrahedron_input_dist_zero (i : Fin 4) : dist (0 : E₃) (tetrahedronInput i) = Real.sqrt 6 := by
  let u : E₃ := WithLp.toLp 2 (tetrahedronSigns i)
  have hSquare : ‖u‖ ^ 2 = 3 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [u, tetrahedronSigns] <;> norm_num
  have hNorm : ‖u‖ = Real.sqrt 3 := by rw [← hSquare, Real.sqrt_sq (norm_nonneg _)]
  change dist (0 : E₃) (Real.sqrt 2 • u) = Real.sqrt 6
  rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    hNorm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem tetrahedron_output_dist {i j : Fin 4} (hij : i ≠ j) :
    dist (tetrahedronOutput i) (tetrahedronOutput j) = 4 := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | (simp [tetrahedronOutput, tetrahedronSigns, Real.dist_eq]; norm_num)

theorem tetrahedron_output_dist_zero (i : Fin 4) : dist (0 : L₁₃) (tetrahedronOutput i) = 3 := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_three]
  fin_cases i <;> simp [tetrahedronOutput, tetrahedronSigns, Real.dist_eq] <;> norm_num

private theorem tetrahedron_input_injective : Function.Injective tetrahedronInput := by
  intro i j h
  by_contra hij
  have hDist := tetrahedron_input_dist hij
  rw [h, dist_self] at hDist
  norm_num at hDist

private theorem tetrahedron_zero_not_mem_inputs : (0 : E₃) ∉ range tetrahedronInput := by
  rintro ⟨i, hi⟩
  have hDist := tetrahedron_input_dist_zero i
  rw [hi, dist_self] at hDist
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne' hDist.symm

/-- Assign the prescribed target values at the vertices and zero at the origin. -/
noncomputable def tetrahedronZeroFill : E₃ → L₁₃ :=
  Function.extend tetrahedronInput tetrahedronOutput (fun _ => 0)

@[simp] theorem tetrahedronZeroFill_input (i : Fin 4) :
    tetrahedronZeroFill (tetrahedronInput i) = tetrahedronOutput i :=
  tetrahedron_input_injective.extend_apply _ _ i

@[simp] theorem tetrahedronZeroFill_zero : tetrahedronZeroFill 0 = 0 :=
  Function.extend_apply' _ _ _ tetrahedron_zero_not_mem_inputs

/-- On the four vertices, the minimum Lipschitz constant is exactly one.

Math Workspace anchor: h-eeaf0c5e99c1c9e8 ℓ¹ 目标空间的四点反例
-/
theorem tetrahedron_data_lipschitz_iff (L : ℝ≥0) :
    LipschitzOnWith L tetrahedronZeroFill (range tetrahedronInput) ↔ 1 ≤ L := by
  constructor
  · intro hLip
    have h := hLip.dist_le_mul (tetrahedronInput 0) (mem_range_self 0)
      (tetrahedronInput 1) (mem_range_self 1)
    rw [tetrahedronZeroFill_input, tetrahedronZeroFill_input,
      tetrahedron_input_dist (by decide : (0 : Fin 4) ≠ 1),
      tetrahedron_output_dist (by decide : (0 : Fin 4) ≠ 1)] at h
    have hL : (1 : ℝ) ≤ (L : ℝ) := by linarith only [h]
    exact_mod_cast hL
  · intro hL
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · simp [hij]
    · rw [tetrahedronZeroFill_input, tetrahedronZeroFill_input, tetrahedron_input_dist hij,
        tetrahedron_output_dist hij]
      have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith only [hL']

/-- The maximum of the four actual ℓ¹ distances from a proposed origin value. -/
noncomputable def tetrahedronMaxDistance (y : L₁₃) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => dist y (tetrahedronOutput i))

theorem tetrahedron_dist_le_max (y : L₁₃) (i : Fin 4) :
    dist y (tetrahedronOutput i) ≤ tetrahedronMaxDistance y :=
  Finset.le_sup' (fun j => dist y (tetrahedronOutput j)) (Finset.mem_univ i)

/-- Each coordinate sees two plus signs and two minus signs, giving the
coordinate expression for the average ℓ¹ distance. -/
theorem tetrahedron_average_dist (y : L₁₃) :
    (∑ i : Fin 4, dist y (tetrahedronOutput i)) / 4 =
      ∑ j : Fin 3, (|y j - 1| + |y j + 1|) / 2 := by
  simp [PiLp.dist_eq_of_L1, Real.dist_eq, tetrahedronOutput, tetrahedronSigns,
    Fin.sum_univ_four, Fin.sum_univ_three]
  ring

private theorem one_le_coordinate_distance_average (s : ℝ) :
    1 ≤ (|s - 1| + |s + 1|) / 2 := by
  linarith only [neg_le_abs (s - 1), le_abs_self (s + 1)]

private theorem abs_le_coordinate_distance_average (s : ℝ) :
    |s| ≤ (|s - 1| + |s + 1|) / 2 := by
  apply abs_le.mpr
  constructor
  · linarith only [neg_le_abs (s - 1), neg_le_abs (s + 1)]
  · linarith only [le_abs_self (s - 1), le_abs_self (s + 1)]

theorem tetrahedron_three_le_average (y : L₁₃) :
    3 ≤ (∑ i : Fin 4, dist y (tetrahedronOutput i)) / 4 := by
  rw [tetrahedron_average_dist, Fin.sum_univ_three]
  linarith only [one_le_coordinate_distance_average (y 0), one_le_coordinate_distance_average (y 1),
    one_le_coordinate_distance_average (y 2)]

theorem tetrahedron_average_le_max (y : L₁₃) :
    (∑ i : Fin 4, dist y (tetrahedronOutput i)) / 4 ≤ tetrahedronMaxDistance y := by
  rw [Fin.sum_univ_four]
  linarith only [tetrahedron_dist_le_max y 0, tetrahedron_dist_le_max y 1,
    tetrahedron_dist_le_max y 2, tetrahedron_dist_le_max y 3]

theorem tetrahedron_three_le_max (y : L₁₃) : 3 ≤ tetrahedronMaxDistance y :=
  (tetrahedron_three_le_average y).trans (tetrahedron_average_le_max y)

private theorem tetrahedron_dist_affine_of_cube (y : L₁₃) (hy : ∀ j, |y j| ≤ 1) (i : Fin 4) :
    dist y (tetrahedronOutput i) = 3 - ∑ j : Fin 3, tetrahedronSigns i j * y j := by
  have hPlus (j : Fin 3) : |y j + 1| = y j + 1 := by
    exact abs_of_nonneg (by linarith only [(abs_le.mp (hy j)).1])
  have hMinus (j : Fin 3) : |y j - 1| = 1 - y j := by
    rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (hy j)).2), neg_sub]
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> simp [tetrahedronOutput, tetrahedronSigns, Real.dist_eq, hPlus, hMinus] <;> ring

/-- Zero is the unique target point within distance three of all four
vertices. -/
theorem tetrahedron_max_le_three_iff (y : L₁₃) : tetrahedronMaxDistance y ≤ 3 ↔ y = 0 := by
  constructor
  · intro hMax
    let c (j : Fin 3) := (|y j - 1| + |y j + 1|) / 2
    have hSum : c 0 + c 1 + c 2 ≤ 3 := by
      have h := (tetrahedron_average_le_max y).trans hMax
      rw [tetrahedron_average_dist, Fin.sum_univ_three] at h
      exact h
    have hOne (j : Fin 3) : 1 ≤ c j := one_le_coordinate_distance_average _
    have hCube (j : Fin 3) : |y j| ≤ 1 := by
      apply (abs_le_coordinate_distance_average (y j)).trans
      change c j ≤ 1
      fin_cases j
      · change c 0 ≤ 1
        linarith only [hSum, hOne 1, hOne 2]
      · change c 1 ≤ 1
        linarith only [hSum, hOne 0, hOne 2]
      · change c 2 ≤ 1
        linarith only [hSum, hOne 0, hOne 1]
    have hDot (i : Fin 4) : 0 ≤ ∑ j : Fin 3, tetrahedronSigns i j * y j := by
      have h := (tetrahedron_dist_le_max y i).trans hMax
      rw [tetrahedron_dist_affine_of_cube y hCube i] at h
      linarith only [h]
    have h₀ := hDot 0
    have h₁ := hDot 1
    have h₂ := hDot 2
    have h₃ := hDot 3
    simp only [Fin.sum_univ_three] at h₀ h₁ h₂ h₃
    change 0 ≤ 1 * y 0 + 1 * y 1 + 1 * y 2 at h₀
    change 0 ≤ 1 * y 0 + (-1) * y 1 + (-1) * y 2 at h₁
    change 0 ≤ (-1) * y 0 + 1 * y 1 + (-1) * y 2 at h₂
    change 0 ≤ (-1) * y 0 + (-1) * y 1 + 1 * y 2 at h₃
    ext j
    rw [PiLp.zero_apply]
    fin_cases j
    · change y 0 = 0
      linarith only [h₀, h₁, h₂, h₃]
    · change y 1 = 0
      linarith only [h₀, h₁, h₂, h₃]
    · change y 2 = 0
      linarith only [h₀, h₁, h₂, h₃]
  · rintro rfl
    exact Finset.sup'_le _ _ fun i _ => (tetrahedron_output_dist_zero i).le

/-- The optimal bound after adjoining the origin is `3 / √6`. -/
noncomputable def tetrahedronOriginConstant : ℝ≥0 :=
  ⟨3 / Real.sqrt 6, by positivity⟩

theorem tetrahedron_origin_constant_eq_sqrt :
    (tetrahedronOriginConstant : ℝ) = Real.sqrt (3 / 2) := by
  change 3 / Real.sqrt 6 = Real.sqrt (3 / 2)
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / Real.sqrt 6), div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

private theorem tetrahedron_origin_constant_gt_one : (1 : ℝ≥0) < tetrahedronOriginConstant := by
  change (1 : ℝ) < 3 / Real.sqrt 6
  rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 6), one_mul, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]
  norm_num

private theorem tetrahedron_origin_constant_mul_sqrt :
    (tetrahedronOriginConstant : ℝ) * Real.sqrt 6 = 3 :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'

/-- Filling the origin with zero realizes the optimal bound on the
five-point domain. -/
theorem tetrahedron_zero_fill_lipschitz :
    LipschitzOnWith tetrahedronOriginConstant tetrahedronZeroFill (insert 0 (range tetrahedronInput)) := by
  have hOld := (tetrahedron_data_lipschitz_iff tetrahedronOriginConstant).mpr
    tetrahedron_origin_constant_gt_one.le
  have hCross (x : E₃) (hx : x ∈ range tetrahedronInput) :
      dist (tetrahedronZeroFill 0) (tetrahedronZeroFill x) ≤ tetrahedronOriginConstant * dist 0 x := by
    obtain ⟨i, rfl⟩ := hx
    rw [tetrahedronZeroFill_zero, tetrahedronZeroFill_input, tetrahedron_output_dist_zero,
      tetrahedron_input_dist_zero, tetrahedron_origin_constant_mul_sqrt]
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  rcases mem_insert_iff.mp hp with hp₀ | hpA
  · subst p
    rcases mem_insert_iff.mp hq with hq₀ | hqA
    · simp [hq₀]
    · exact hCross q hqA
  · rcases mem_insert_iff.mp hq with hq₀ | hqA
    · subst q
      simpa only [dist_comm] using hCross p hpA
    · exact hOld.dist_le_mul p hpA q hqA

private theorem tetrahedron_origin_distance_bound {L : ℝ≥0} {F : E₃ → L₁₃}
    (hF : LipschitzOnWith L F (insert 0 (range tetrahedronInput)))
    (hData : ∀ i, F (tetrahedronInput i) = tetrahedronOutput i) (i : Fin 4) :
    dist (F 0) (tetrahedronOutput i) ≤ (L : ℝ) * Real.sqrt 6 := by
  have h := hF.dist_le_mul 0 (mem_insert _ _) (tetrahedronInput i)
    (mem_insert_of_mem _ (mem_range_self i))
  simpa only [hData i, tetrahedron_input_dist_zero] using h

/-- Every Lipschitz filling of the origin must have constant at least
`3 / √6`. -/
theorem tetrahedron_origin_constant_le {L : ℝ≥0} {F : E₃ → L₁₃}
    (hF : LipschitzOnWith L F (insert 0 (range tetrahedronInput)))
    (hData : ∀ i, F (tetrahedronInput i) = tetrahedronOutput i) : tetrahedronOriginConstant ≤ L := by
  have hMax : tetrahedronMaxDistance (F 0) ≤ (L : ℝ) * Real.sqrt 6 :=
    Finset.sup'_le _ _ fun i _ => tetrahedron_origin_distance_bound hF hData i
  change (3 : ℝ) / Real.sqrt 6 ≤ (L : ℝ)
  exact (div_le_iff₀ (by positivity)).mpr ((tetrahedron_three_le_max (F 0)).trans hMax)

/-- At the original constant one, even a filling at the origin alone is
impossible.

Math Workspace anchor: h-eeaf0c5e99c1c9e8 ℓ¹ 目标空间的四点反例
-/
theorem tetrahedron_no_constant_one_origin :
    ¬ ∃ F : E₃ → L₁₃, LipschitzOnWith 1 F (insert 0 (range tetrahedronInput)) ∧
      ∀ i, F (tetrahedronInput i) = tetrahedronOutput i := by
  rintro ⟨F, hF, hData⟩
  exact tetrahedron_origin_constant_gt_one.not_ge (tetrahedron_origin_constant_le hF hData)

/-- Precisely the constants at least `3 / √6` occur on the five-point
domain.

Math Workspace anchor: h-59657b990ce9182e 四面体的最优补点
-/
theorem tetrahedron_origin_extension_iff (L : ℝ≥0) :
    (∃ F : E₃ → L₁₃, LipschitzOnWith L F (insert 0 (range tetrahedronInput)) ∧
      ∀ i, F (tetrahedronInput i) = tetrahedronOutput i) ↔ tetrahedronOriginConstant ≤ L := by
  constructor
  · rintro ⟨F, hF, hData⟩
    exact tetrahedron_origin_constant_le hF hData
  · intro hL
    exact ⟨tetrahedronZeroFill, tetrahedron_zero_fill_lipschitz.weaken hL, tetrahedronZeroFill_input⟩

/-- The complete set of origin values at the optimal constant is the
singleton containing zero.

Math Workspace anchor: h-59657b990ce9182e 四面体的最优补点
-/
theorem tetrahedron_optimal_origin_value_iff (y : L₁₃) :
    (∃ F : E₃ → L₁₃, LipschitzOnWith tetrahedronOriginConstant F (insert 0 (range tetrahedronInput)) ∧
      (∀ i, F (tetrahedronInput i) = tetrahedronOutput i) ∧ F 0 = y) ↔ y = 0 := by
  constructor
  · rintro ⟨F, hF, hData, hOrigin⟩
    refine (tetrahedron_max_le_three_iff y).mp (Finset.sup'_le _ _ fun i _ => ?_)
    simpa only [hOrigin, tetrahedron_origin_constant_mul_sqrt] using
      tetrahedron_origin_distance_bound hF hData i
  · rintro rfl
    exact ⟨tetrahedronZeroFill, tetrahedron_zero_fill_lipschitz, tetrahedronZeroFill_input,
      tetrahedronZeroFill_zero⟩

private theorem tetrahedron_output_sum_zero : (∑ i : Fin 4, tetrahedronOutput i) = 0 := by
  rw [Fin.sum_univ_four]
  ext j
  simp only [PiLp.add_apply, PiLp.zero_apply]
  fin_cases j <;> norm_num [tetrahedronOutput, tetrahedronSigns, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- At the origin, the uniform-weight squared barycenter identity from the
Hilbert case fails for these actual ℓ¹ distances.

Math Workspace anchor: h-eeaf0c5e99c1c9e8 ℓ¹ 目标空间的四点反例
-/
theorem tetrahedron_l1_squared_barycenter_fails :
    (∑ i : Fin 4, (1 / 4 : ℝ) * ‖tetrahedronOutput i‖ ^ 2) ≠
      ‖∑ i : Fin 4, (1 / 4 : ℝ) • tetrahedronOutput i‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
          (1 / 4 : ℝ) * (1 / 4 : ℝ) * ‖tetrahedronOutput i - tetrahedronOutput j‖ ^ 2) := by
  have hNorm (i : Fin 4) : ‖tetrahedronOutput i‖ ^ 2 = 9 := by
    rw [← dist_zero_left, tetrahedron_output_dist_zero]
    norm_num
  have hPair (i j : Fin 4) : ‖tetrahedronOutput i - tetrahedronOutput j‖ ^ 2 =
      if i = j then 0 else 16 := by
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, ← dist_eq_norm, tetrahedron_output_dist hij]
      norm_num
  rw [← Finset.smul_sum, tetrahedron_output_sum_zero, smul_zero, norm_zero]
  simp only [hNorm, hPair, Fin.sum_univ_four]
  norm_num [Fin.ext_iff]

end MathLibrary.Analysis
