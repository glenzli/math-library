import MathLibrary.GeometricMeasureTheory.OscillatingGridProduct.RapidBinaryBlocks

namespace MathLibrary.GeometricMeasureTheory

open Set Filter
open scoped Topology

/-- The prescribed block endpoints, including the exceptional initial endpoint
zero followed by the double exponential values.

Math Workspace anchor: h-f9b136a38aa9340b
-/
def oscillatingTernaryEndpoint : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (2 ^ (k+1))

theorem oscillatingTernaryEndpoint_of_pos {k : ℕ} (hk : 0 < k) :
    oscillatingTernaryEndpoint k = 2 ^ (2 ^ k) := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k => rfl

private theorem oscillatingTernaryEndpoint_strictMono : StrictMono oscillatingTernaryEndpoint := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases hk : k = 0
  · subst k
    decide
  · rw [oscillatingTernaryEndpoint_of_pos (Nat.pos_of_ne_zero hk), oscillatingTernaryEndpoint_of_pos (Nat.succ_pos k)]
    exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))

private theorem oscillatingTernaryEndpoint_ge_index (k : ℕ) : k ≤ oscillatingTernaryEndpoint k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact (Nat.succ_le_succ ih).trans
      (Nat.succ_le_of_lt (oscillatingTernaryEndpoint_strictMono (Nat.lt_succ_self k)))

/-- The actual positive digit positions in block `k`.

Math Workspace anchor: h-f9b136a38aa9340b
-/
def oscillatingTernaryBlock (k : ℕ) : Set ℕ :=
  Ioc (oscillatingTernaryEndpoint (k-1)) (oscillatingTernaryEndpoint k)

/-- The free positions for the ternary set are exactly those in the odd blocks.

Math Workspace anchor: h-f9b136a38aa9340b
-/
def oscillatingTernaryFreePositions : Set ℕ := {j | ∃ k, Odd k ∧ j ∈ oscillatingTernaryBlock k}

private theorem oscillatingTernaryBlock_index_eq {i j k : ℕ} (hj : i ∈ oscillatingTernaryBlock j)
    (hk : i ∈ oscillatingTernaryBlock k) : j = k := by
  have hNot {j k : ℕ} (ha : i ∈ oscillatingTernaryBlock j) (hb : i ∈ oscillatingTernaryBlock k) :
      ¬ j < k := by
    intro h
    have hEnd := oscillatingTernaryEndpoint_strictMono.monotone (show j ≤ k - 1 by omega)
    exact hb.1.not_ge (ha.2.trans hEnd)
  exact le_antisymm (Nat.le_of_not_gt (hNot hk hj)) (Nat.le_of_not_gt (hNot hj hk))

/-- Each positive position belongs to exactly one prescribed block.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem existsUnique_oscillatingTernaryBlock {i : ℕ} (hi : 0 < i) :
    ∃! j, i ∈ oscillatingTernaryBlock j := by
  let P (j : ℕ) := i ≤ oscillatingTernaryEndpoint j
  have hP : ∃ j, P j := ⟨i, oscillatingTernaryEndpoint_ge_index i⟩
  let j := Nat.find hP
  have hj : i ≤ oscillatingTernaryEndpoint j := Nat.find_spec hP
  have hjPos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega] at hj
    exact hi.not_ge hj
  have hBlock : i ∈ oscillatingTernaryBlock j :=
    ⟨lt_of_not_ge (Nat.find_min hP (show j-1 < Nat.find hP by change j-1 < j; omega)), hj⟩
  exact ⟨j, hBlock, fun _ hk => oscillatingTernaryBlock_index_eq hk hBlock⟩

/-- Inside a block, a position is free exactly when the block index is odd.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem mem_oscillatingTernaryFreePositions_iff_odd {i k : ℕ} (hi : i ∈ oscillatingTernaryBlock k) :
    i ∈ oscillatingTernaryFreePositions ↔ Odd k := by
  constructor
  · rintro ⟨j, hOdd, hj⟩
    rwa [oscillatingTernaryBlock_index_eq hj hi] at hOdd
  · exact fun hOdd => ⟨k, hOdd, hi⟩

/-- At an odd block endpoint, every position in the last block has contributed.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_positionCount_lower {k : ℕ} (hk : Odd k) :
    oscillatingTernaryEndpoint k - oscillatingTernaryEndpoint (k-1) ≤
      restrictedBinaryPositionCount oscillatingTernaryFreePositions (oscillatingTernaryEndpoint k) := by
  have hSubset : oscillatingTernaryBlock k ⊆ oscillatingTernaryFreePositions ∩ Icc 1 (oscillatingTernaryEndpoint k) := by
    intro i hi
    exact ⟨(mem_oscillatingTernaryFreePositions_iff_odd hi).2 hk, (Nat.zero_le _).trans_lt hi.1, hi.2⟩
  simpa only [oscillatingTernaryBlock, Set.ncard_Ioc_nat, restrictedBinaryPositionCount] using
    Set.ncard_le_ncard hSubset

/-- At an even block endpoint, all the free positions are within the preceding
blocks.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_positionCount_upper {k : ℕ} (hk : Even k) :
    restrictedBinaryPositionCount oscillatingTernaryFreePositions (oscillatingTernaryEndpoint k) ≤
      oscillatingTernaryEndpoint (k-1) := by
  have hSubset : oscillatingTernaryFreePositions ∩ Icc 1 (oscillatingTernaryEndpoint k) ⊆
      Icc 1 (oscillatingTernaryEndpoint (k-1)) := by
    rintro i ⟨hFree, hi⟩
    refine ⟨hi.1, le_of_not_gt fun hLt => ?_⟩
    have hBlock : i ∈ oscillatingTernaryBlock k := ⟨hLt, hi.2⟩
    exact Nat.not_odd_iff_even.2 hk ((mem_oscillatingTernaryFreePositions_iff_odd hBlock).1 hFree)
  simpa only [restrictedBinaryPositionCount, Set.ncard_Icc_nat, Nat.add_sub_cancel] using
    Set.ncard_le_ncard hSubset

private theorem oscillatingTernaryEndpoint_succ_eq_sq {k : ℕ} (hk : 0 < k) :
    oscillatingTernaryEndpoint (k+1) = oscillatingTernaryEndpoint k ^ 2 := by
  rw [oscillatingTernaryEndpoint_of_pos (Nat.succ_pos k), oscillatingTernaryEndpoint_of_pos hk,
    ← pow_mul, ← pow_succ]

private theorem oscillatingTernaryEndpoint_ratio_eq {k : ℕ} (hk : 2 ≤ k) :
    (oscillatingTernaryEndpoint (k-1) : ℝ) / (oscillatingTernaryEndpoint k : ℝ) =
      (2⁻¹ : ℝ)^(2^(k-1)) := by
  have hEq := oscillatingTernaryEndpoint_succ_eq_sq (show 0 < k-1 by omega)
  rw [show k-1+1 = k by omega] at hEq
  rw [hEq, Nat.cast_pow, oscillatingTernaryEndpoint_of_pos (by omega : 0 < k-1), Nat.cast_pow,
    Nat.cast_ofNat, inv_pow]
  field_simp

/-- The preceding block is asymptotically negligible at the stated actual
endpoints.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernaryEndpoint_ratio_tendsto_zero :
    Tendsto (fun k : ℕ => (oscillatingTernaryEndpoint (k-1) : ℝ) / (oscillatingTernaryEndpoint k : ℝ))
      atTop (𝓝 0) := by
  have hIndex : Tendsto (fun k : ℕ => (2 : ℕ)^(k-1)) atTop atTop := by
    refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N+1, fun k hk => ?_⟩
    exact (show N ≤ k-1 by omega).trans (show k-1 < (2 : ℕ)^(k-1) from Nat.lt_two_pow_self).le
  have hPow : Tendsto (fun i : ℕ => (2⁻¹ : ℝ)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (hPow.comp hIndex).congr' ((eventually_ge_atTop 2).mono fun _ hk =>
    (oscillatingTernaryEndpoint_ratio_eq hk).symm)

private theorem tendsto_even_block_index : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  omega

private theorem tendsto_odd_block_index : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  omega

private theorem endpoint_ratio_le_odd_position_ratio {k : ℕ} (hk : Odd k) :
    1 - (oscillatingTernaryEndpoint (k-1) : ℝ) / (oscillatingTernaryEndpoint k : ℝ) ≤
      restrictedBinaryPositionRatio oscillatingTernaryFreePositions (oscillatingTernaryEndpoint k) := by
  have hPos : 0 < (oscillatingTernaryEndpoint k : ℝ) := by
    exact_mod_cast hk.pos.trans_le (oscillatingTernaryEndpoint_ge_index k)
  have hMon := oscillatingTernaryEndpoint_strictMono.monotone (Nat.sub_le k 1)
  have hBound : ((oscillatingTernaryEndpoint k - oscillatingTernaryEndpoint (k-1) : ℕ) : ℝ) ≤
      (restrictedBinaryPositionCount oscillatingTernaryFreePositions (oscillatingTernaryEndpoint k) : ℝ) :=
    Nat.cast_le.2 (oscillatingTernary_positionCount_lower hk)
  rw [Nat.cast_sub hMon] at hBound
  simpa only [restrictedBinaryPositionRatio, sub_div, div_self hPos.ne'] using
    div_le_div_of_nonneg_right hBound hPos.le

private theorem even_position_ratio_le_endpoint_ratio {k : ℕ} (hk : Even k) :
    restrictedBinaryPositionRatio oscillatingTernaryFreePositions (oscillatingTernaryEndpoint k) ≤
      (oscillatingTernaryEndpoint (k-1) : ℝ) / (oscillatingTernaryEndpoint k : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (oscillatingTernary_positionCount_upper hk)) (by positivity)

/-- The free-position density tends to zero at the even endpoints, and to one
at the odd endpoints.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_endpoint_positionRatios :
    Tendsto (fun k : ℕ => restrictedBinaryPositionRatio oscillatingTernaryFreePositions
      (oscillatingTernaryEndpoint (2*k))) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => restrictedBinaryPositionRatio oscillatingTernaryFreePositions
      (oscillatingTernaryEndpoint (2*k+1))) atTop (𝓝 1) := by
  refine ⟨squeeze_zero (fun _ => restrictedBinaryPositionRatio_nonneg _ _) (fun k =>
    even_position_ratio_le_endpoint_ratio (Nat.even_iff.2 (by omega)))
      (oscillatingTernaryEndpoint_ratio_tendsto_zero.comp tendsto_even_block_index), ?_⟩
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hBefore := hOne.sub (oscillatingTernaryEndpoint_ratio_tendsto_zero.comp tendsto_odd_block_index)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hBefore)
    tendsto_const_nhds (fun k => endpoint_ratio_le_odd_position_ratio (Nat.odd_iff.2 (by omega)))
    (fun _ => restrictedBinaryPositionRatio_le_one _ _)

theorem tendsto_oscillatingTernary_evenEndpoint :
    Tendsto (fun k : ℕ => oscillatingTernaryEndpoint (2*k)) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  exact (show N ≤ 2*k by omega).trans (oscillatingTernaryEndpoint_ge_index _)

theorem tendsto_oscillatingTernary_oddEndpoint :
    Tendsto (fun k : ℕ => oscillatingTernaryEndpoint (2*k+1)) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  exact (show N ≤ 2*k+1 by omega).trans (oscillatingTernaryEndpoint_ge_index _)

private theorem oscillatingTernaryEndpoint_double_le_succ (k : ℕ) :
    2 * oscillatingTernaryEndpoint k ≤ oscillatingTernaryEndpoint (k+1) := by
  by_cases hk : k = 0
  · subst k
    decide
  have hTwo : 2 ≤ oscillatingTernaryEndpoint k :=
    (by decide : 2 ≤ oscillatingTernaryEndpoint 1).trans
      (oscillatingTernaryEndpoint_strictMono.monotone (Nat.pos_of_ne_zero hk))
  rw [oscillatingTernaryEndpoint_succ_eq_sq (Nat.pos_of_ne_zero hk), pow_two, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hTwo

/-- Ratios between consecutive scales in the even block subsequence tend to
zero, so this subsequence has no fixed positive geometric ratio.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_evenScaleRatio_tendsto_zero :
    Tendsto (fun k : ℕ => (3⁻¹ : ℝ)^oscillatingTernaryEndpoint (2*(k+1)) /
      (3⁻¹ : ℝ)^oscillatingTernaryEndpoint (2*k)) atTop (𝓝 0) := by
  let gap (k : ℕ) := oscillatingTernaryEndpoint (2*(k+1)) - oscillatingTernaryEndpoint (2*k)
  have hGap : Tendsto gap atTop atTop := by
    refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun k hk => ?_⟩
    have hDouble := (oscillatingTernaryEndpoint_double_le_succ (2*k)).trans
      (oscillatingTernaryEndpoint_strictMono.monotone (show 2*k+1 ≤ 2*(k+1) by omega))
    have hIndex := oscillatingTernaryEndpoint_ge_index (2*k)
    change N ≤ oscillatingTernaryEndpoint (2*(k+1)) - oscillatingTernaryEndpoint (2*k)
    omega
  have hPow : Tendsto (fun i : ℕ => (3⁻¹ : ℝ)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply (hPow.comp hGap).congr
  intro k
  have hMon := oscillatingTernaryEndpoint_strictMono.monotone (show 2*k ≤ 2*(k+1) by omega)
  have hEq : oscillatingTernaryEndpoint (2*(k+1)) = oscillatingTernaryEndpoint (2*k) + gap k := by
    dsimp only [gap]
    omega
  change (3⁻¹ : ℝ)^gap k = (3⁻¹ : ℝ)^oscillatingTernaryEndpoint (2*(k+1)) /
    (3⁻¹ : ℝ)^oscillatingTernaryEndpoint (2*k)
  conv_rhs =>
    arg 1
    rw [hEq, pow_add]
  field_simp

end MathLibrary.GeometricMeasureTheory
