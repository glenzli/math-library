import MathLibrary.GeometricMeasureTheory.DyadicContentComparison.DyadicCoverCosts
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set Metric Filter
open scoped ENNReal Topology

/-- The `3^d` possible coordinate choices used to cover one piece. -/
abbrev DyadicCoverSlot (d : ℕ) := Fin d → Fin 3

/-- The upper coefficient in the comparison, with the stated dimension and
exponent dependence.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
noncomputable def dyadicUpperFactor (d : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ)^d * (2 : ℝ)^s)

private theorem dyadicUpperFactor_one_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ dyadicUpperFactor d s :=
  ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_rpow (by norm_num) hs))

private theorem floor_coord_bounds {x y r : ℝ} (hr : 0 < r) (hxy : |x-y| ≤ r) :
    ⌊y/r⌋-1 ≤ ⌊x/r⌋ ∧ ⌊x/r⌋ ≤ ⌊y/r⌋+1 := by
  obtain ⟨hLo, hHi⟩ := abs_le.1 hxy
  have hDivLo := (div_le_div_iff_of_pos_right hr).2 (show y-r ≤ x by linarith)
  have hDivHi := (div_le_div_iff_of_pos_right hr).2 (show x ≤ y+r by linarith)
  rw [sub_div, div_self hr.ne'] at hDivLo
  rw [add_div, div_self hr.ne'] at hDivHi
  exact ⟨by simpa only [Int.floor_sub_one] using Int.floor_mono hDivLo,
    by simpa only [Int.floor_add_one] using Int.floor_mono hDivHi⟩

private def nearbyGridIndex {d : ℕ} (center : Fin d → ℤ) (a : DyadicCoverSlot d) : Fin d → ℤ :=
  fun i => center i + ((a i).val : ℤ)-1

private theorem exists_nearbyGridSlot {d : ℕ} (q : DyadicEuclideanCube d)
    {r : ℝ} (hr : 0 < r) {x y : EuclideanSpace ℝ (Fin d)} (hxy : dist x y ≤ r) :
    ∃ a : DyadicCoverSlot d, halfOpenGridIndex r (x - q.origin) =
      nearbyGridIndex (halfOpenGridIndex r (y - q.origin)) a := by
  let ix := halfOpenGridIndex r (x - q.origin)
  let iy := halfOpenGridIndex r (y - q.origin)
  have hBounds (i : Fin d) : iy i - 1 ≤ ix i ∧ ix i ≤ iy i + 1 := by
    apply floor_coord_bounds hr
    simp only [PiLp.sub_apply]
    rw [show x i - q.origin i - (y i - q.origin i) = x i - y i by ring, ← Real.dist_eq]
    exact (PiLp.dist_apply_le x y i).trans hxy
  let a (i : Fin d) : Fin 3 := ⟨(ix i - iy i + 1).toNat, by
    obtain ⟨hlo,hhi⟩ := hBounds i
    omega⟩
  refine ⟨a, funext fun i => ?_⟩
  change ix i = iy i + ((ix i - iy i + 1).toNat : ℤ) - 1
  obtain ⟨hlo,hhi⟩ := hBounds i
  omega

/-- At a level whose side length is at least the diameter of a nonempty piece,
at most three coordinate choices per axis suffice. Every selected cell is an
actual subcube of the given root at the chosen scale.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem exists_dyadicCover_three_per_coordinate {d : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hRoot : U ⊆ q.cell) (hNonempty : U.Nonempty) (n : ℕ)
    (hDiam : ediam U ≤ ENNReal.ofReal (q.side * (2⁻¹ : ℝ)^n)) :
    ∃ W : DyadicCoverSlot d → Option (DyadicSubcubeCode d),
      U ⊆ ⋃ a, dyadicCoverPiece q (W a) ∧
      ∀ a, dyadicCoverCost s q (W a) ≤ ENNReal.ofReal ((q.side * (2⁻¹ : ℝ)^n)^s) := by
  classical
  obtain ⟨y, hy⟩ := hNonempty
  let r := q.side * (2⁻¹ : ℝ)^n
  have hr : 0 < r := by dsimp [r]; positivity [q.side_pos]
  let key := nearbyGridIndex (halfOpenGridIndex r (y - q.origin))
  let slotMatches (a : DyadicCoverSlot d) (p : DyadicSubcubeCode d) :=
    (dyadicSubcube q p).side = r ∧ (dyadicSubcube q p).index = key a
  let W (a : DyadicCoverSlot d) : Option (DyadicSubcubeCode d) :=
    if h : ∃ p, slotMatches a p then some h.choose else none
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    have hd := (edist_le_ediam_of_mem hx hy).trans hDiam
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hd
    obtain ⟨a, ha⟩ := exists_nearbyGridSlot q hr hd
    obtain ⟨p, hpSide, hpMem⟩ := exists_dyadicSubcube_at_level q (hRoot hx) n
    have hpIndex := (mem_dyadicEuclideanCube_iff_gridIndex _).1 hpMem
    rw [hpSide, dyadicSubcube_origin] at hpIndex
    have hMatch : ∃ p, slotMatches a p := ⟨p, hpSide, hpIndex.symm.trans ha⟩
    refine mem_iUnion.2 ⟨a, ?_⟩
    rw [show W a = some hMatch.choose from dif_pos hMatch]
    change x ∈ (dyadicSubcube q hMatch.choose).cell
    rw [mem_dyadicEuclideanCube_iff_gridIndex, dyadicSubcube_origin,
      hMatch.choose_spec.1, hMatch.choose_spec.2]
    exact ha
  · intro a
    by_cases h : ∃ p, slotMatches a p
    · rw [show W a = some h.choose from dif_pos h]
      change ENNReal.ofReal ((dyadicSubcube q h.choose).side ^ s) ≤ ENNReal.ofReal (r^s)
      rw [h.choose_spec.1]
    · rw [show W a = none from dif_neg h]
      exact zero_le _

private theorem exists_single_dyadicCoverReplacement {d : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    (p : DyadicSubcubeCode d) :
    ∃ W : DyadicCoverSlot d → Option (DyadicSubcubeCode d),
      (dyadicSubcube q p).cell ⊆ ⋃ a, dyadicCoverPiece q (W a) ∧
      (∑ a, dyadicCoverCost s q (W a)) = ENNReal.ofReal ((dyadicSubcube q p).side ^ s) := by
  classical
  let a₀ : DyadicCoverSlot d := fun _ => 0
  let W (a : DyadicCoverSlot d) := if a = a₀ then some p else none
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.2 ⟨a₀, by simpa only [W, if_pos rfl, dyadicCoverPiece] using hx⟩
  · calc
      _ = ∑ a : DyadicCoverSlot d, if a = a₀ then ENNReal.ofReal ((dyadicSubcube q p).side ^ s) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = a₀ <;> simp only [W, ha, if_true, if_false, dyadicCoverCost]
      _ = _ := by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- A zero-diameter piece in the root can be replaced with total cost below
any given positive error. In the nonempty case the replacement uses one
arbitrarily deep subcube containing the single point.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem exists_dyadicCover_zero_diameter {d : ℕ} {s : ℝ} (hs : 0 < s) (q : DyadicEuclideanCube d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hRoot : U ⊆ q.cell) (hZero : ediam U = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : DyadicCoverSlot d → Option (DyadicSubcubeCode d),
      U ⊆ ⋃ a, dyadicCoverPiece q (W a) ∧ ∑ a, dyadicCoverCost s q (W a) < ε := by
  rcases U.eq_empty_or_nonempty with hEmpty | ⟨x, hx⟩
  · exact ⟨fun _ => none, by simp [hEmpty], by simpa only [dyadicCoverCost, Finset.sum_const_zero] using hε⟩
  have hSub := ediam_eq_zero_iff.1 hZero
  have hPow : Tendsto (fun n : ℕ => (2⁻¹ : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hConst : Tendsto (fun _ : ℕ => q.side) atTop (𝓝 q.side) := tendsto_const_nhds
  have hSide : Tendsto (fun n : ℕ => q.side * (2⁻¹ : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hConst.mul hPow
  have hCost : Tendsto (fun n : ℕ => ENNReal.ofReal ((q.side * (2⁻¹ : ℝ)^n)^s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.zero_rpow hs.ne', ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const 0 s (Or.inr hs.le))).tendsto.comp hSide
  obtain ⟨n, hn⟩ := (hCost.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨p, hp, hpMem⟩ := exists_dyadicSubcube_at_level q (hRoot hx) n
  obtain ⟨W, hCover, hSum⟩ := exists_single_dyadicCoverReplacement s q p
  refine ⟨W, fun y hy => hCover ((hSub hy hx).symm ▸ hpMem), ?_⟩
  rw [hSum, hp]
  exact hn

/-- At diameters at least the root side, the original root cube itself has
cost no more than the diameter power of the piece.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem dyadicRoot_cost_le_diameter {d : ℕ} {s : ℝ} (hs : 0 < s) (q : DyadicEuclideanCube d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hLarge : ENNReal.ofReal q.side ≤ ediam U) :
    dyadicCoverCost s q (some ⟨0, ()⟩) ≤ (ediam U)^s := by
  change ENNReal.ofReal (q.side ^ s) ≤ (ediam U)^s
  rw [← ENNReal.ofReal_rpow_of_nonneg q.side_pos.le hs.le]
  exact ENNReal.rpow_le_rpow hLarge hs.le

private theorem exists_dyadicCover_large {d : ℕ} {s : ℝ} (hs : 0 < s) (q : DyadicEuclideanCube d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hRoot : U ⊆ q.cell) (hLarge : ENNReal.ofReal q.side ≤ ediam U) :
    ∃ W : DyadicCoverSlot d → Option (DyadicSubcubeCode d),
      U ⊆ ⋃ a, dyadicCoverPiece q (W a) ∧ ∑ a, dyadicCoverCost s q (W a) ≤ (ediam U)^s := by
  obtain ⟨W, hCover, hSum⟩ := exists_single_dyadicCoverReplacement s q ⟨0, ()⟩
  rw [dyadicSubcube_root] at hCover hSum
  rw [← ENNReal.ofReal_rpow_of_nonneg q.side_pos.le hs.le] at hSum
  exact ⟨W, hRoot.trans hCover, hSum.le.trans (ENNReal.rpow_le_rpow hLarge hs.le)⟩

private theorem exists_near_side_length {d : ℕ} (q : DyadicEuclideanCube d) {t : ℝ}
    (ht : 0 < t) (htL : t ≤ q.side) :
    ∃ n : ℕ, t ≤ q.side * (2⁻¹ : ℝ)^n ∧ q.side * (2⁻¹ : ℝ)^n < 2 * t := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one (div_pos ht q.side_pos)
    ((div_le_one q.side_pos).2 htL) (by norm_num : 0 < (2⁻¹ : ℝ)) (by norm_num)
  refine ⟨n, by rw [mul_comm]; exact (div_le_iff₀ q.side_pos).1 hhi, ?_⟩
  calc
    _ = 2 * ((2⁻¹ : ℝ)^(n+1) * q.side) := by rw [pow_succ]; ring
    _ < _ := mul_lt_mul_of_pos_left ((lt_div_iff₀ q.side_pos).1 hlo) (by norm_num)

private theorem exists_dyadicCover_small {d : ℕ} {s : ℝ} (hs : 0 < s) (q : DyadicEuclideanCube d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hRoot : U ⊆ q.cell) (hNonempty : U.Nonempty)
    (hPos : 0 < ediam U) (hSmall : ediam U ≤ ENNReal.ofReal q.side) :
    ∃ W : DyadicCoverSlot d → Option (DyadicSubcubeCode d),
      U ⊆ ⋃ a, dyadicCoverPiece q (W a) ∧
      ∑ a, dyadicCoverCost s q (W a) ≤ dyadicUpperFactor d s * (ediam U)^s := by
  classical
  let t := (ediam U).toReal
  have hFin : ediam U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSmall
  have ht : 0 < t := ENNReal.toReal_pos hPos.ne' hFin
  have htL : t ≤ q.side := ENNReal.toReal_le_of_le_ofReal q.side_pos.le hSmall
  obtain ⟨n, hnLo, hnHi⟩ := exists_near_side_length q ht htL
  have hD : ediam U ≤ ENNReal.ofReal (q.side * (2⁻¹ : ℝ)^n) := by
    rw [← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hnLo
  obtain ⟨W, hCover, hBound⟩ := exists_dyadicCover_three_per_coordinate s q hRoot hNonempty n hD
  refine ⟨W, hCover, ?_⟩
  have hCast : ((3^d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ)^d) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ENNReal.ofReal_natCast (3^d)).symm
  have hTot := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hBound a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, hCast] at hTot
  calc
    _ ≤ _ := hTot
    _ ≤ ENNReal.ofReal ((3 : ℝ)^d) * ENNReal.ofReal ((2*t)^s) := by
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity [q.side_pos]) hnHi.le hs.le)) _
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ)^d), dyadicUpperFactor,
        ← ENNReal.ofReal_rpow_of_nonneg ht.le hs.le, ENNReal.ofReal_toReal hFin]

/-- A piece clipped to the root has a finite replacement with the stated
factor. A positive error is sufficient even when the original diameter is
zero.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem exists_dyadicCoverReplacement {d : ℕ} {s : ℝ} (hs : 0 < s) (q : DyadicEuclideanCube d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hRoot : U ⊆ q.cell) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : DyadicCoverSlot d → Option (DyadicSubcubeCode d),
      U ⊆ ⋃ a, dyadicCoverPiece q (W a) ∧
      ∑ a, dyadicCoverCost s q (W a) ≤ dyadicUpperFactor d s * (ediam U)^s + ε := by
  by_cases hZero : ediam U = 0
  · obtain ⟨W, hCover, hCost⟩ := exists_dyadicCover_zero_diameter hs q hRoot hZero hε
    exact ⟨W, hCover, hCost.le.trans (le_add_of_nonneg_left bot_le)⟩
  by_cases hSmall : ediam U ≤ ENNReal.ofReal q.side
  · have hNonempty : U.Nonempty := by by_contra! h; exact hZero (by simp [h])
    obtain ⟨W, hCover, hCost⟩ := exists_dyadicCover_small hs q hRoot hNonempty (pos_iff_ne_zero.2 hZero) hSmall
    exact ⟨W, hCover, hCost.trans le_self_add⟩
  · obtain ⟨W, hCover, hCost⟩ := exists_dyadicCover_large hs q hRoot (le_of_not_ge hSmall)
    have hCoeff : (ediam U)^s ≤ dyadicUpperFactor d s * (ediam U)^s := by
      nth_rw 1 [← one_mul ((ediam U)^s)]
      exact mul_le_mul_left (dyadicUpperFactor_one_le d hs.le) _
    exact ⟨W, hCover, hCost.trans (hCoeff.trans le_self_add)⟩

end MathLibrary.GeometricMeasureTheory
