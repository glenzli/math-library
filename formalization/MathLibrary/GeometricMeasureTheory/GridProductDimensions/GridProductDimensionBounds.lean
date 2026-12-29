import MathLibrary.GeometricMeasureTheory.GridProducts.AlignedGridProducts
import MathLibrary.GeometricMeasureTheory.GridDiameterComparison.GridBoxDimensions

/-!
# Box dimension bounds of aligned Cartesian products
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Metric Set
open scoped Topology

theorem alignedEuclideanProduct_nonempty {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A.Nonempty) (hB : B.Nonempty) : (alignedEuclideanProduct A B).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  refine ⟨WithLp.toLp 2 (Fin.append x.ofLp y.ofLp), ?_⟩
  change WithLp.toLp 2 (fun i => Fin.append x.ofLp y.ofLp (Fin.castAdd n i)) ∈ A ∧
    WithLp.toLp 2 (fun i => Fin.append x.ofLp y.ofLp (Fin.natAdd m i)) ∈ B
  exact ⟨by simpa only [Fin.append_left, WithLp.toLp_ofLp] using hx,
    by simpa only [Fin.append_right, WithLp.toLp_ofLp] using hy⟩

theorem alignedEuclideanProduct_isBounded {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) : IsBounded (alignedEuclideanProduct A B) := by
  obtain ⟨R, hR, hRa⟩ := hA.exists_pos_norm_le
  obtain ⟨S, _, hSb⟩ := hB.exists_pos_norm_le
  let M := max R S
  have hM : 0 ≤ M := hR.le.trans (le_max_left _ _)
  refine (isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + n)))).2
    ⟨Real.sqrt (m + n) * M, ?_⟩
  intro z hz
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => z (Fin.castAdd n i))
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => z (Fin.natAdd m i))
  have hx : x ∈ A := hz.1
  have hy : y ∈ B := hz.2
  have hCoords (i : Fin (m + n)) : ‖z i‖ ≤ M := by
    induction i using Fin.addCases with
    | left i => exact (PiLp.norm_apply_le x i).trans ((hRa x hx).trans (le_max_left _ _))
    | right i => exact (PiLp.norm_apply_le y i).trans ((hSb y hy).trans (le_max_right _ _))
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt ((↑(m + n) : ℝ) * M^2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _ : Fin (m + n), M^2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hCoords i) _
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg (m + n)), Real.sqrt_sq hM, Nat.cast_add]

/-- The grid exponent of the actual Cartesian product is the sum of the
factor exponents at the same positive scale.

Math Workspace anchor: h-7ff5214c1921a027
-/
theorem gridCoveringExponent_alignedEuclideanProduct {m n : ℕ} {r : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty) :
    gridCoveringExponent (alignedEuclideanProduct A B) r =
      gridCoveringExponent A r + gridCoveringExponent B r := by
  have hMA : 0 < (gridCoverCount r A : ℝ) := by exact_mod_cast gridCoverCount_pos hr hA hneA
  have hMB : 0 < (gridCoverCount r B : ℝ) := by exact_mod_cast gridCoverCount_pos hr hB hneB
  simp only [gridCoveringExponent, gridCoverCount_alignedEuclideanProduct hr, Nat.cast_mul,
    Real.log_mul hMA.ne' hMB.ne', add_div]

private theorem gridCoveringExponent_eventually_bounded {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    boxScaleFilter.IsBoundedUnder (· ≤ ·) (gridCoveringExponent E) ∧
      boxScaleFilter.IsBoundedUnder (· ≥ ·) (gridCoveringExponent E) := by
  obtain ⟨R, hR, _, hCover⟩ := euclidean_diameterCoveringNumber_estimate hd hE hne
  let C₀ := (2 * R * Real.sqrt d + 1)^d
  let C := (2 : ℝ)^d * C₀
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hC : 0 < C := by
    dsimp [C, C₀]
    positivity
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hLogPos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < Real.log (1 / r) :=
    Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))
  have hLogT : Tendsto (fun r : ℝ => Real.log (1 / r)) boxScaleFilter atTop := by
    rw [show boxScaleFilter = 𝓝[>] (0 : ℝ) from nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hBig : ∀ᶠ r in boxScaleFilter, Real.log C < Real.log (1 / r) :=
    hLogT.eventually (eventually_gt_atTop (Real.log C))
  have hBelow : ∀ᶠ r in boxScaleFilter, 0 ≤ gridCoveringExponent E r := by
    filter_upwards [hScales] with r hr
    have hM : (1 : ℝ) ≤ (gridCoverCount r E : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (gridCoverCount_pos hr.1 hE hne)
    exact div_nonneg (Real.log_nonneg hM) (hLogPos hr).le
  have hAbove : ∀ᶠ r in boxScaleFilter, gridCoveringExponent E r ≤ (d : ℝ) + 1 := by
    filter_upwards [hScales, hBig] with r hr hBig
    have hrpos := hr.1
    have hM : 0 < (gridCoverCount r E : ℝ) := by exact_mod_cast gridCoverCount_pos hrpos hE hne
    have hN : (diameterCoveringNumber r E : ℝ) ≤ C₀ * (1 / r)^d :=
      (Nat.cast_le.2 (hCover r hr).2.1).trans (hCover r hr).2.2
    have hMUpper : (gridCoverCount r E : ℝ) ≤ C * (1 / r)^d := by
      calc
        _ ≤ (2 : ℝ)^d * (diameterCoveringNumber r E : ℝ) := (gridCoveringNumber_two_sided hd hrpos hE).2
        _ ≤ (2 : ℝ)^d * (C₀ * (1 / r)^d) := mul_le_mul_of_nonneg_left hN (by positivity)
        _ = _ := by
          dsimp only [C]
          rw [mul_assoc]
    have h := Real.log_le_log hM hMUpper
    rw [Real.log_mul hC.ne' (by positivity : (1 / r)^d ≠ 0), Real.log_pow (1 / r) d] at h
    apply (div_le_iff₀ (hLogPos hr)).2
    rw [add_mul, one_mul]
    linarith only [h, hBig]
  exact ⟨isBoundedUnder_of_eventually_le hAbove, isBoundedUnder_of_eventually_ge hBelow⟩

/-- All four product bounds for the actual lower and upper box dimensions,
including both terms of each mixed bound.

Math Workspace anchor: h-7ff5214c1921a027
-/
theorem boxDimensions_alignedEuclideanProduct_bounds {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty) :
    lowerBoxDimension A + lowerBoxDimension B ≤ lowerBoxDimension (alignedEuclideanProduct A B) ∧
    lowerBoxDimension (alignedEuclideanProduct A B) ≤
      min (lowerBoxDimension A + upperBoxDimension B) (upperBoxDimension A + lowerBoxDimension B) ∧
    max (lowerBoxDimension A + upperBoxDimension B) (upperBoxDimension A + lowerBoxDimension B) ≤
      upperBoxDimension (alignedEuclideanProduct A B) ∧
    upperBoxDimension (alignedEuclideanProduct A B) ≤ upperBoxDimension A + upperBoxDimension B := by
  letI : NeBot boxScaleFilter := by
    rw [show boxScaleFilter = 𝓝[>] (0 : ℝ) from nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    infer_instance
  let P := alignedEuclideanProduct A B
  have hP : IsBounded P := alignedEuclideanProduct_isBounded hA hB
  have hneP : P.Nonempty := alignedEuclideanProduct_nonempty hneA hneB
  have hdimP := gridBoxDimensions_eq_boxDimensions (Nat.add_pos_left hm _) hP hneP
  let f := gridCoveringExponent A
  let g := gridCoveringExponent B
  have hEq : gridCoveringExponent P =ᶠ[boxScaleFilter] f + g := by
    have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
    exact hScales.mono fun _ hr => gridCoveringExponent_alignedEuclideanProduct hr.1 hA hB hneA hneB
  have hLP : liminf (f + g) boxScaleFilter = lowerBoxDimension P :=
    (liminf_congr hEq).symm.trans hdimP.1
  have hUP : limsup (f + g) boxScaleFilter = upperBoxDimension P :=
    (limsup_congr hEq).symm.trans hdimP.2
  have hLA : liminf f boxScaleFilter = lowerBoxDimension A :=
    (gridBoxDimensions_eq_boxDimensions hm hA hneA).1
  have hUA : limsup f boxScaleFilter = upperBoxDimension A :=
    (gridBoxDimensions_eq_boxDimensions hm hA hneA).2
  have hLB : liminf g boxScaleFilter = lowerBoxDimension B :=
    (gridBoxDimensions_eq_boxDimensions hn hB hneB).1
  have hUB : limsup g boxScaleFilter = upperBoxDimension B :=
    (gridBoxDimensions_eq_boxDimensions hn hB hneB).2
  have ⟨hfAbove, hfBelow⟩ := gridCoveringExponent_eventually_bounded hm hA hneA
  have ⟨hgAbove, hgBelow⟩ := gridCoveringExponent_eventually_bounded hn hB hneB
  change lowerBoxDimension A + lowerBoxDimension B ≤ lowerBoxDimension P ∧
    lowerBoxDimension P ≤ min (lowerBoxDimension A + upperBoxDimension B)
      (upperBoxDimension A + lowerBoxDimension B) ∧
    max (lowerBoxDimension A + upperBoxDimension B) (upperBoxDimension A + lowerBoxDimension B) ≤
      upperBoxDimension P ∧ upperBoxDimension P ≤ upperBoxDimension A + upperBoxDimension B
  rw [← hLA, ← hUA, ← hLB, ← hUB, ← hLP, ← hUP]
  refine ⟨le_liminf_add (u := f) (v := g) hfBelow hfAbove hgBelow hgAbove.isCoboundedUnder_ge,
    le_min ?_ (liminf_add_le (u := f) (v := g) hfBelow hfAbove hgBelow hgAbove.isCoboundedUnder_ge),
    max_le ?_ (le_limsup_add (u := f) (v := g) hfAbove hfBelow.isCoboundedUnder_le hgAbove hgBelow),
    limsup_add_le (u := f) (v := g) hfBelow hfAbove hgBelow.isCoboundedUnder_le hgAbove⟩
  · have h := liminf_add_le (u := g) (v := f) hgBelow hgAbove hfBelow hfAbove.isCoboundedUnder_ge
    simpa only [add_comm g f, add_comm (limsup g boxScaleFilter)] using h
  · have h := le_limsup_add (u := g) (v := f) hgAbove hgBelow.isCoboundedUnder_le hfAbove hfBelow
    simpa only [add_comm g f, add_comm (limsup g boxScaleFilter)] using h

end MathLibrary.GeometricMeasureTheory
