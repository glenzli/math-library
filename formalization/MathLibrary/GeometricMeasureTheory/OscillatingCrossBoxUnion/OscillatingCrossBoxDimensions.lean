import MathLibrary.GeometricMeasureTheory.OscillatingCrossBoxUnion.OscillatingCrossGridCount

/-!
# A crossing of the dyadic digit densities
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

local notation "oddRatio" => restrictedBinaryPositionRatio oscillatingBinaryOddPositions
local notation "crossExponent" => sampledCoveringExponent 2 (fun r => gridCoverCount r oscillatingCrossUnion)

private theorem restrictedBinaryPositionCount_succ_cases (S : Set ℕ) (k : ℕ) :
    restrictedBinaryPositionCount S (k + 1) = restrictedBinaryPositionCount S k ∨
      restrictedBinaryPositionCount S (k + 1) = restrictedBinaryPositionCount S k + 1 := by
  have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
    ext n
    simp only [mem_Icc, mem_insert_iff]
    omega
  simp only [restrictedBinaryPositionCount]
  rw [hIcc]
  by_cases hk : k + 1 ∈ S
  · right
    rw [inter_insert_of_mem hk, ncard_insert_of_notMem]
    · intro h
      exact (Nat.not_succ_le_self k) h.2.2
  · left
    rw [inter_insert_of_notMem hk]

/-- The position ratio changes by the exact one-digit recurrence.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem restrictedBinaryPositionRatio_succ_sub (S : Set ℕ) {k : ℕ} (hk : 0 < k) :
    restrictedBinaryPositionRatio S (k + 1) - restrictedBinaryPositionRatio S k =
      ((restrictedBinaryPositionCount S (k + 1) : ℝ) -
        restrictedBinaryPositionCount S k - restrictedBinaryPositionRatio S k) / ((k : ℝ) + 1) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  simp only [restrictedBinaryPositionRatio, Nat.cast_add, Nat.cast_one]
  field_simp [hkR.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  ring

/-- A single added binary position changes the normalized density by at
most the reciprocal of the new index.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem abs_restrictedBinaryPositionRatio_succ_sub (S : Set ℕ) {k : ℕ} (hk : 0 < k) :
    |restrictedBinaryPositionRatio S (k + 1) - restrictedBinaryPositionRatio S k| ≤ 1 / ((k : ℝ) + 1) := by
  have hInc : 0 ≤ (restrictedBinaryPositionCount S (k + 1) : ℝ) - restrictedBinaryPositionCount S k ∧
      (restrictedBinaryPositionCount S (k + 1) : ℝ) - restrictedBinaryPositionCount S k ≤ 1 := by
    rcases restrictedBinaryPositionCount_succ_cases S k with h | h
    · simp only [h, sub_self, le_refl, zero_le_one, and_self]
    · simp only [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, zero_le_one, le_refl, and_self]
  have hq0 := restrictedBinaryPositionRatio_nonneg S k
  have hq1 := restrictedBinaryPositionRatio_le_one S k
  have hDen : 0 ≤ (k : ℝ) + 1 := by positivity
  rw [restrictedBinaryPositionRatio_succ_sub S hk, abs_div, abs_of_nonneg hDen]
  apply div_le_div_of_nonneg_right _ hDen
  exact abs_le.2 ⟨by linarith only [hInc.1, hq1], by linarith only [hInc.2, hq0]⟩

private theorem oddRatio_lower_at_odd {j : ℕ} (hj : Odd j) (hjPos : 0 < j) :
    1 - (rapidBinaryEndpoint (j - 1) : ℝ) / rapidBinaryEndpoint j ≤ oddRatio (rapidBinaryEndpoint j) := by
  have hM : 0 < (rapidBinaryEndpoint j : ℝ) := by
    exact_mod_cast hjPos.trans_le (rapidBinaryEndpoint_ge_index j)
  have hDiff : (rapidBinaryEndpoint j : ℝ) - rapidBinaryEndpoint (j - 1) ≤
      (restrictedBinaryPositionCount oscillatingBinaryOddPositions (rapidBinaryEndpoint j) : ℝ) := by
    rw [← Nat.cast_sub (rapidBinaryEndpoint_strictMono.monotone (Nat.sub_le _ _))]
    exact_mod_cast rapidBinary_positionCount_lower hj
  calc
    _ = ((rapidBinaryEndpoint j : ℝ) - rapidBinaryEndpoint (j - 1)) / rapidBinaryEndpoint j := by
      field_simp [hM.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hDiff hM.le

private theorem oddRatio_upper_at_even {j : ℕ} (hj : Even j) :
    oddRatio (rapidBinaryEndpoint j) ≤ (rapidBinaryEndpoint (j - 1) : ℝ) / rapidBinaryEndpoint j := by
  have hA := rapidBinary_positionCount_upper (q := Odd) (Nat.not_odd_iff_even.2 hj)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hA) (Nat.cast_nonneg _)

private theorem twice_add_tendsto_atTop (b : ℕ) : Tendsto (fun j : ℕ => 2 * j + b) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun j hj => ?_⟩
  omega

/-- The odd block endpoints carry density tending to one. -/
theorem oddRatio_oddEndpoints_tendsto_one :
    Tendsto (fun j : ℕ => oddRatio (rapidBinaryEndpoint (2 * j + 1))) atTop (𝓝 1) := by
  have hError := rapidBinaryEndpoint_ratio_tendsto_zero.comp (twice_add_tendsto_atTop 1)
  have hLow : Tendsto
      (fun j : ℕ => 1 - (rapidBinaryEndpoint (2 * j + 1 - 1) : ℝ) / rapidBinaryEndpoint (2 * j + 1))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hError
  exact hLow.squeeze tendsto_const_nhds (fun j =>
    oddRatio_lower_at_odd (Nat.odd_iff.2 (by omega)) (by omega))
    (fun _ => restrictedBinaryPositionRatio_le_one _ _)

/-- The immediately following even block endpoints carry density tending to zero. -/
theorem oddRatio_evenEndpoints_tendsto_zero :
    Tendsto (fun j : ℕ => oddRatio (rapidBinaryEndpoint (2 * j + 2))) atTop (𝓝 0) := by
  have hError := rapidBinaryEndpoint_ratio_tendsto_zero.comp (twice_add_tendsto_atTop 2)
  exact squeeze_zero (fun _ => restrictedBinaryPositionRatio_nonneg _ _)
    (fun j => oddRatio_upper_at_even (Nat.even_iff.2 (by omega))) hError

private theorem exists_first_oddRatio_half_crossing {l u : ℕ}
    (hlu : l ≤ u) (hl : 1 / 2 < oddRatio l) (hu : oddRatio u ≤ 1 / 2) :
    ∃ k, l < k ∧ k ≤ u ∧ oddRatio k ≤ 1 / 2 ∧ 1 / 2 < oddRatio (k - 1) := by
  have hExists : ∃ k, l ≤ k ∧ k ≤ u ∧ oddRatio k ≤ 1 / 2 := ⟨u, hlu, le_rfl, hu⟩
  let k := Nat.find hExists
  have hk : l ≤ k ∧ k ≤ u ∧ oddRatio k ≤ 1 / 2 := Nat.find_spec hExists
  have hlk : l < k := hk.1.lt_of_ne (fun h => (not_lt_of_ge (h ▸ hk.2.2)) hl)
  have hBefore : 1 / 2 < oddRatio (k - 1) := by
    by_contra! h
    have hEarlier : k - 1 < Nat.find hExists := by
      change k - 1 < k
      omega
    exact (Nat.find_min hExists hEarlier) ⟨by omega, by omega, h⟩
  exact ⟨k, hlk, hk.2.1, hk.2.2, hBefore⟩

/-- The first crossing between each sufficiently late odd block endpoint
and the following even endpoint is within one reciprocal index of one half.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem exists_oddRatio_half_crossing_scales :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ (∀ j, 0 < K j) ∧
      ∀ j, 0 ≤ 1 / 2 - oddRatio (K j) ∧ 1 / 2 - oddRatio (K j) ≤ 1 / (K j : ℝ) := by
  have hOdd := oddRatio_oddEndpoints_tendsto_one.eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hEven := oddRatio_evenEndpoints_tendsto_zero.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hOdd.and hEven)
  let start (j : ℕ) := rapidBinaryEndpoint (2 * (j₀ + j) + 1)
  let stop (j : ℕ) := rapidBinaryEndpoint (2 * (j₀ + j) + 2)
  have hChoice (j : ℕ) : ∃ k, start j < k ∧ k ≤ stop j ∧
      oddRatio k ≤ 1 / 2 ∧ 1 / 2 < oddRatio (k - 1) := by
    have h := hj₀ (j₀ + j) (Nat.le_add_right _ _)
    have hOrder : start j ≤ stop j := rapidBinaryEndpoint_strictMono.monotone (by omega)
    exact exists_first_oddRatio_half_crossing hOrder h.1 h.2.le
  choose K hStart hStop hBelow hPrior using hChoice
  have hDepth (j : ℕ) : 2 * (j₀ + j) + 1 < K j :=
    (rapidBinaryEndpoint_ge_index _).trans_lt (hStart j)
  have hKT : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun j hj => ?_⟩
    have hd := hDepth j
    omega
  refine ⟨K, hKT, fun j => by have h := hDepth j; omega, ?_⟩
  intro j
  have hd := hDepth j
  have hkPrev : 0 < K j - 1 := by omega
  have hkSucc : K j - 1 + 1 = K j := by omega
  have hkR : ((K j - 1 : ℕ) : ℝ) + 1 = (K j : ℝ) := by exact_mod_cast hkSucc
  have hStep := abs_restrictedBinaryPositionRatio_succ_sub oscillatingBinaryOddPositions hkPrev
  rw [hkSucc, hkR] at hStep
  exact ⟨sub_nonneg.2 (hBelow j), by linarith only [(abs_le.1 hStep).1, hPrior j]⟩

private theorem crossExponent_tendsto_along {K : ℕ → ℕ} (hKT : Tendsto K atTop atTop)
    (hK : ∀ j, 0 < K j) {a : ℝ}
    (hq : Tendsto (fun j => oddRatio (K j)) atTop (𝓝 a)) :
    Tendsto (fun j => crossExponent (K j)) atTop (𝓝 (1 + max a (1 - a))) := by
  have hComplement : Tendsto (fun j => 1 - oddRatio (K j)) atTop (𝓝 (1 - a)) :=
    tendsto_const_nhds.sub hq
  have hLow := (tendsto_const_nhds (x := (1 : ℝ))).add (hq.max hComplement)
  have hError : Tendsto (fun j => 1 / (K j : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hKT
  have hUp : Tendsto (fun j => 1 + max (oddRatio (K j)) (1 - oddRatio (K j)) +
      1 / (K j : ℝ)) atTop (𝓝 (1 + max a (1 - a))) := by
    simpa only [add_zero] using hLow.add hError
  exact hLow.squeeze hUp (fun j => (oscillatingCross_sampledExponent_bounds (hK j)).1)
    (fun j => (oscillatingCross_sampledExponent_bounds (hK j)).2)

/-- The true all-scale lower and upper dimensions of the specified union.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem oscillatingCrossUnion_boxDimensions :
    lowerBoxDimension oscillatingCrossUnion = 3 / 2 ∧ upperBoxDimension oscillatingCrossUnion = 2 := by
  obtain ⟨hDimLo, hDimHi⟩ := euclidean_boxDimensions_eq_geometric_gridCount (a := 2)
    (by decide : 0 < (2 : ℕ)) (by norm_num) oscillatingCrossUnion_isBounded oscillatingCrossUnion_nonempty
  rw [hDimLo, hDimHi]
  have hBound : ∀ᶠ k : ℕ in atTop, (3 / 2 : ℝ) ≤ crossExponent k ∧
      crossExponent k ≤ 2 + 1 / (k : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    obtain ⟨h₁, h₂⟩ := oscillatingCross_sampledExponent_bounds hk
    have hmax₀ : (1 / 2 : ℝ) ≤ max (oddRatio k) (1 - oddRatio k) := by
      linarith only [le_max_left (oddRatio k) (1 - oddRatio k),
        le_max_right (oddRatio k) (1 - oddRatio k)]
    have hmax₁ : max (oddRatio k) (1 - oddRatio k) ≤ 1 :=
      max_le (restrictedBinaryPositionRatio_le_one _ _)
        (by linarith only [restrictedBinaryPositionRatio_nonneg oscillatingBinaryOddPositions k])
    exact ⟨by linarith only [hmax₀, h₁], by linarith only [hmax₁, h₂]⟩
  have hErrorT : Tendsto (fun k : ℕ => 2 + 1 / (k : ℝ)) atTop (𝓝 2) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hAbove : ∀ᶠ k : ℕ in atTop, crossExponent k ≤ 3 :=
    (hBound.and (hErrorT.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)))).mono fun _ h =>
      h.1.2.trans h.2.le
  have hBelow : ∀ᶠ k : ℕ in atTop, (3 / 2 : ℝ) ≤ crossExponent k := hBound.mono fun _ h => h.1
  have hBddLo := isBoundedUnder_of_eventually_ge hBelow
  have hBddHi := isBoundedUnder_of_eventually_le hAbove
  have hLoLower := le_liminf_of_le hBddHi.isCoboundedUnder_ge hBelow
  have hHiUpper : limsup crossExponent atTop ≤ 2 := by
    have h := limsup_le_limsup (hBound.mono fun _ h => h.2) hBddLo.isCoboundedUnder_le
      hErrorT.isBoundedUnder_le
    exact h.trans_eq hErrorT.limsup_eq
  obtain ⟨K, hKT, hK, hClose⟩ := exists_oddRatio_half_crossing_scales
  have hErrK := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hKT
  have hL : Tendsto (fun j => 1 / 2 - 1 / (K j : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hErrK
  have hqK : Tendsto (fun j => oddRatio (K j)) atTop (𝓝 (1 / 2)) :=
    hL.squeeze tendsto_const_nhds (fun j => by linarith only [(hClose j).2])
      (fun j => by linarith only [(hClose j).1])
  have hLoT : Tendsto (fun j => crossExponent (K j)) atTop (𝓝 (3 / 2)) := by
    simpa only [show 1 + max (1 / 2 : ℝ) (1 - 1 / 2) = 3 / 2 by norm_num] using
      crossExponent_tendsto_along hKT hK hqK
  have hKAbove : (map K atTop).IsBoundedUnder (· ≤ ·) crossExponent :=
    isBoundedUnder_of_eventually_le (hKT hAbove)
  have hLoUpper := liminf_le_liminf_of_le hKT hBddLo hKAbove.isCoboundedUnder_ge
  rw [← liminf_comp] at hLoUpper
  have hOddT : Tendsto (fun j : ℕ => rapidBinaryEndpoint (2 * j + 1)) atTop atTop :=
    rapidBinaryEndpoint_strictMono.tendsto_atTop.comp (twice_add_tendsto_atTop 1)
  have hHiT : Tendsto (fun j : ℕ => crossExponent (rapidBinaryEndpoint (2 * j + 1))) atTop (𝓝 2) := by
    simpa only [show 1 + max (1 : ℝ) (1 - 1) = 2 by norm_num] using
      crossExponent_tendsto_along hOddT
        (fun j => (by omega : 0 < 2 * j + 1).trans_le (rapidBinaryEndpoint_ge_index _))
        oddRatio_oddEndpoints_tendsto_one
  have hOddBelow : (map (fun j : ℕ => rapidBinaryEndpoint (2 * j + 1)) atTop).IsBoundedUnder (· ≥ ·)
      crossExponent := isBoundedUnder_of_eventually_ge (hOddT hBelow)
  have hHiLower := limsup_le_limsup_of_le hOddT hOddBelow.isCoboundedUnder_le hBddHi
  rw [← limsup_comp] at hHiLower
  exact ⟨le_antisymm (hLoUpper.trans_eq hLoT.liminf_eq) hLoLower,
    le_antisymm hHiUpper (hHiT.limsup_eq.symm.trans_le hHiLower)⟩

end MathLibrary.GeometricMeasureTheory
