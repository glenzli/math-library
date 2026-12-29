import MathLibrary.GeometricMeasureTheory.CommonExtremalScales.DecreasingBoxScales
import MathLibrary.GeometricMeasureTheory.GridProductDimensions.GridProductDimensionBounds

/-!
# Equality in the product bounds and common extremal scales
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

private instance : NeBot boxScaleFilter := by
  rw [show boxScaleFilter = 𝓝[>] (0 : ℝ) from nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  infer_instance

/-- A single strictly decreasing sequence of positive grid scales approaches
the two indicated factor exponents.

Math Workspace anchor: h-8bfc0fbccc1dc14c
-/
def CommonBoxScaleLimit {m n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin m))) (B : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) : Prop :=
  ∃ δ : ℕ → ℝ, DecreasingBoxScales δ ∧
    Tendsto (fun j => gridCoveringExponent A (δ j)) atTop (𝓝 a) ∧
    Tendsto (fun j => gridCoveringExponent B (δ j)) atTop (𝓝 b)

private theorem gridExponentFacts {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsBounded E) (hne : E.Nonempty) :
    boxScaleFilter.IsBoundedUnder (· ≤ ·) (gridCoveringExponent E) ∧
    boxScaleFilter.IsBoundedUnder (· ≥ ·) (gridCoveringExponent E) ∧
    lowerGridBoxDimension E = lowerBoxDimension E ∧ upperGridBoxDimension E = upperBoxDimension E := by
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst d
    letI : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      ⟨fun _ _ => by
        apply WithLp.ofLp_injective
        funext i
        exact Fin.elim0 i⟩
    have hDim : HasBoxDimension E 0 := hasBoxDimension_zero_of_finite (Set.toFinite E) hne
    have hGrid : gridCoveringExponent E =ᶠ[boxScaleFilter] fun _ => (0 : ℝ) := by
      filter_upwards [hScales] with r hr
      obtain ⟨k, hk⟩ := hne.image (halfOpenGridIndex r)
      have hSingleton : halfOpenGridIndex r '' E = {k} := by
        ext w
        have hw : w = k := funext fun i => Fin.elim0 i
        rw [hw]
        exact ⟨fun _ => mem_singleton k, fun _ => hk⟩
      rw [gridCoveringExponent, gridCoverCount, occupiedGridIndices_eq_image hr.1,
        hSingleton, ncard_singleton]
      norm_num
    have hT : Tendsto (gridCoveringExponent E) boxScaleFilter (𝓝 0) :=
      tendsto_const_nhds.congr' hGrid.symm
    exact ⟨(isBounded_le_nhds (0 : ℝ)).mono hT, (isBounded_ge_nhds (0 : ℝ)).mono hT,
      hT.liminf_eq.trans hDim.1.symm, hT.limsup_eq.trans hDim.2.symm⟩
  · obtain ⟨R, hR, _, hCover⟩ := euclidean_diameterCoveringNumber_estimate hd hE hne
    let C₀ := (2 * R * Real.sqrt d + 1)^d
    let C := (2 : ℝ)^d * C₀
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    have hC : 0 < C := by
      dsimp [C, C₀]
      positivity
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
          _ = _ := by dsimp only [C]; rw [mul_assoc]
      have h := Real.log_le_log hM hMUpper
      rw [Real.log_mul hC.ne' (by positivity : (1 / r)^d ≠ 0), Real.log_pow (1 / r) d] at h
      apply (div_le_iff₀ (hLogPos hr)).2
      rw [add_mul, one_mul]
      linarith only [h, hBig]
    exact ⟨isBoundedUnder_of_eventually_le hAbove, isBoundedUnder_of_eventually_ge hBelow,
      gridBoxDimensions_eq_boxDimensions hd hE hne⟩

private theorem tendsto_left_of_sum_with_lower_guards {f g : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ ⦃c⦄, c < a → ∀ᶠ j in atTop, c < f j)
    (hg : ∀ ⦃c⦄, c < b → ∀ᶠ j in atTop, c < g j)
    (hs : Tendsto (fun j => f j + g j) atTop (𝓝 (a + b))) :
    Tendsto f atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨fun _ h => hf h, ?_⟩
  intro c hc
  let ε := (c - a) / 2
  have hε : 0 < ε := div_pos (sub_pos.2 hc) (by norm_num)
  have hLower := hg (sub_lt_self b hε)
  have hUpper := hs.eventually (Iio_mem_nhds (lt_add_of_pos_right (a + b) hε))
  filter_upwards [hLower, hUpper] with j hLower hUpper
  dsimp only [ε] at hLower hUpper
  linarith only [hLower, hUpper]

private theorem tendsto_both_of_sum_with_lower_guards {f g : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ ⦃c⦄, c < a → ∀ᶠ j in atTop, c < f j)
    (hg : ∀ ⦃c⦄, c < b → ∀ᶠ j in atTop, c < g j)
    (hs : Tendsto (fun j => f j + g j) atTop (𝓝 (a + b))) :
    Tendsto f atTop (𝓝 a) ∧ Tendsto g atTop (𝓝 b) := by
  have hgSum : Tendsto (fun j => g j + f j) atTop (𝓝 (b + a)) := by
    rw [add_comm b a]
    exact hs.congr' (Eventually.of_forall fun j => add_comm (f j) (g j))
  exact ⟨tendsto_left_of_sum_with_lower_guards hf hg hs,
    tendsto_left_of_sum_with_lower_guards hg hf hgSum⟩

private theorem tendsto_both_of_sum_with_upper_guards {f g : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ ⦃c⦄, a < c → ∀ᶠ j in atTop, f j < c)
    (hg : ∀ ⦃c⦄, b < c → ∀ᶠ j in atTop, g j < c)
    (hs : Tendsto (fun j => f j + g j) atTop (𝓝 (a + b))) :
    Tendsto f atTop (𝓝 a) ∧ Tendsto g atTop (𝓝 b) := by
  have hfNeg ⦃c : ℝ⦄ (hc : c < -a) : ∀ᶠ j in atTop, c < -f j :=
    (hf (by linarith only [hc] : a < -c)).mono fun _ h => by linarith only [h]
  have hgNeg ⦃c : ℝ⦄ (hc : c < -b) : ∀ᶠ j in atTop, c < -g j :=
    (hg (by linarith only [hc] : b < -c)).mono fun _ h => by linarith only [h]
  have hSumNeg : Tendsto (fun j => -f j + -g j) atTop (𝓝 (-a + -b)) := by
    simpa only [neg_add] using hs.neg
  obtain ⟨hfn, hgn⟩ := tendsto_both_of_sum_with_lower_guards hfNeg hgNeg hSumNeg
  exact ⟨by simpa only [neg_neg] using hfn.neg, by simpa only [neg_neg] using hgn.neg⟩

private theorem lower_guard_along {δ : ℕ → ℝ} (hδ : DecreasingBoxScales δ) {f : ℝ → ℝ}
    (hBelow : boxScaleFilter.IsBoundedUnder (· ≥ ·) f) {a c : ℝ}
    (ha : liminf f boxScaleFilter = a) (hc : c < a) : ∀ᶠ j in atTop, c < f (δ j) := by
  have h' : c < liminf f boxScaleFilter := by rwa [ha]
  exact hδ.tendsto_boxScaleFilter.eventually (eventually_lt_of_lt_liminf h' hBelow)

private theorem upper_guard_along {δ : ℕ → ℝ} (hδ : DecreasingBoxScales δ) {f : ℝ → ℝ}
    (hAbove : boxScaleFilter.IsBoundedUnder (· ≤ ·) f) {a c : ℝ}
    (ha : limsup f boxScaleFilter = a) (hc : a < c) : ∀ᶠ j in atTop, f (δ j) < c := by
  have h' : limsup f boxScaleFilter < c := by rwa [ha]
  exact hδ.tendsto_boxScaleFilter.eventually (eventually_lt_of_limsup_lt h' hAbove)

/-- The exact lower sum equality and the exact upper sum equality are each
equivalent to convergence of both factor exponents on a common sequence
of positive scales decreasing to zero.

Math Workspace anchor: h-8bfc0fbccc1dc14c
-/
theorem boxDimensions_alignedEuclideanProduct_extremal_iff {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty) :
    (lowerBoxDimension (alignedEuclideanProduct A B) = lowerBoxDimension A + lowerBoxDimension B ↔
      CommonBoxScaleLimit A B (lowerBoxDimension A) (lowerBoxDimension B)) ∧
    (upperBoxDimension (alignedEuclideanProduct A B) = upperBoxDimension A + upperBoxDimension B ↔
      CommonBoxScaleLimit A B (upperBoxDimension A) (upperBoxDimension B)) := by
  let P := alignedEuclideanProduct A B
  have hP : IsBounded P := alignedEuclideanProduct_isBounded hA hB
  have hneP : P.Nonempty := alignedEuclideanProduct_nonempty hneA hneB
  obtain ⟨hAAbove, hABelow, hAL, hAU⟩ := gridExponentFacts hA hneA
  obtain ⟨hBAbove, hBBelow, hBL, hBU⟩ := gridExponentFacts hB hneB
  obtain ⟨hPAbove, hPBelow, hPL, hPU⟩ := gridExponentFacts hP hneP
  have hSumAt {r : ℝ} (hr : 0 < r) :
      gridCoveringExponent P r = gridCoveringExponent A r + gridCoveringExponent B r :=
    gridCoveringExponent_alignedEuclideanProduct hr hA hB hneA hneB
  have hOneSided : lowerBoxDimension A + lowerBoxDimension B ≤ lowerBoxDimension P ∧
      upperBoxDimension P ≤ upperBoxDimension A + upperBoxDimension B := by
    by_cases hd : 0 < m ∧ 0 < n
    · have h := boxDimensions_alignedEuclideanProduct_bounds hd.1 hd.2 hA hB hneA hneB
      exact ⟨h.1, h.2.2.2⟩
    · have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
      have hEq : gridCoveringExponent P =ᶠ[boxScaleFilter] gridCoveringExponent A + gridCoveringExponent B :=
        hScales.mono fun _ hr => hSumAt hr.1
      rw [← hAL, ← hBL, ← hPL, ← hAU, ← hBU, ← hPU]
      unfold lowerGridBoxDimension upperGridBoxDimension
      rw [liminf_congr hEq, limsup_congr hEq]
      exact ⟨le_liminf_add hABelow hAAbove hBBelow hBAbove.isCoboundedUnder_ge,
        limsup_add_le hABelow hAAbove hBBelow.isCoboundedUnder_le hBAbove⟩
  constructor
  · constructor
    · intro hEq
      obtain ⟨δ, hδ, _, hT⟩ := exists_decreasing_boxScales_tendsto_liminf hPAbove hPBelow
      change Tendsto (fun j => gridCoveringExponent P (δ j)) atTop (𝓝 (lowerGridBoxDimension P)) at hT
      rw [hPL, hEq] at hT
      have hs := hT.congr' (Eventually.of_forall fun j => hSumAt (hδ.mem_scales j).1)
      exact ⟨δ, hδ, tendsto_both_of_sum_with_lower_guards
        (fun _ hc => lower_guard_along hδ hABelow hAL hc)
        (fun _ hc => lower_guard_along hδ hBBelow hBL hc) hs⟩
    · rintro ⟨δ, hδ, hTA, hTB⟩
      have h := (hTA.add hTB).congr' (Eventually.of_forall fun j => (hSumAt (hδ.mem_scales j).1).symm)
      have hh := boxScale_liminf_le_of_tendsto hδ hPBelow h
      change lowerGridBoxDimension P ≤ lowerBoxDimension A + lowerBoxDimension B at hh
      rw [hPL] at hh
      exact le_antisymm hh hOneSided.1
  · constructor
    · intro hEq
      obtain ⟨δ, hδ, _, hT⟩ := exists_decreasing_boxScales_tendsto_limsup hPAbove hPBelow
      change Tendsto (fun j => gridCoveringExponent P (δ j)) atTop (𝓝 (upperGridBoxDimension P)) at hT
      rw [hPU, hEq] at hT
      have hs := hT.congr' (Eventually.of_forall fun j => hSumAt (hδ.mem_scales j).1)
      exact ⟨δ, hδ, tendsto_both_of_sum_with_upper_guards
        (fun _ hc => upper_guard_along hδ hAAbove hAU hc)
        (fun _ hc => upper_guard_along hδ hBAbove hBU hc) hs⟩
    · rintro ⟨δ, hδ, hTA, hTB⟩
      have h := (hTA.add hTB).congr' (Eventually.of_forall fun j => (hSumAt (hδ.mem_scales j).1).symm)
      have hh := le_boxScale_limsup_of_tendsto hδ hPAbove h
      change upperBoxDimension A + upperBoxDimension B ≤ upperGridBoxDimension P at hh
      rw [hPU] at hh
      exact le_antisymm hOneSided.2 hh

end MathLibrary.GeometricMeasureTheory
