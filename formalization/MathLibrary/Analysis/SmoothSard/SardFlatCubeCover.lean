import MathLibrary.Analysis.SmoothSard.SardFlatEuclideanImage
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace MathLibrary.Analysis

private noncomputable def sardCubeCellCorner {m N : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) (w : ℝ) (index : Fin m → Fin (N + 1)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ a i + ((index i).val : ℝ) * w)

private theorem sardAxisCube_eq_iUnion_cells {m N : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) {δ : ℝ} (hδ : 0 < δ) :
    sardAxisCube a δ = ⋃ index : Fin m → Fin (N + 1),
      sardAxisCube (sardCubeCellCorner a (δ / (N + 1 : ℝ)) index) (δ / (N + 1 : ℝ)) := by
  classical
  let w := δ / (N + 1 : ℝ)
  have hw : 0 < w := by positivity
  have htotal : (N + 1 : ℝ) * w = δ := by
    dsimp [w]
    field_simp
  ext x
  constructor
  · intro hx
    have hfind (i : Fin m) : ∃ j : Fin (N + 1),
        a i + (j.val : ℝ) * w ≤ x i ∧ x i ≤ a i + (j.val : ℝ) * w + w := by
      let z := (x i - a i) / w
      have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.2 (hx i).1) hw.le
      have hzN : z ≤ (N + 1 : ℝ) := (div_le_iff₀ hw).2 (by rw [htotal]; linarith [(hx i).2])
      let j : Fin (N + 1) := ⟨min ⌊z⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩
      have hj₀ : (j.val : ℝ) ≤ z :=
        (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hz₀)
      have hj₁ : z ≤ (j.val : ℝ) + 1 := by
        change z ≤ (min ⌊z⌋₊ N : ℕ) + (1 : ℝ)
        by_cases h : ⌊z⌋₊ ≤ N
        · rw [min_eq_left h]
          exact (Nat.lt_floor_add_one z).le
        · rwa [min_eq_right (Nat.le_of_not_ge h)]
      have hlo := (le_div_iff₀ hw).1 hj₀
      have hhi := (div_le_iff₀ hw).1 hj₁
      rw [add_mul, one_mul] at hhi
      exact ⟨j, by linarith, by linarith⟩
    choose index hindex using hfind
    exact mem_iUnion.2 ⟨index, fun i ↦ hindex i⟩
  · intro hx
    obtain ⟨index, hindex⟩ := mem_iUnion.1 hx
    intro i
    have hi := hindex i
    change a i + ((index i).val : ℝ) * w ≤ x i ∧
      x i ≤ a i + ((index i).val : ℝ) * w + w at hi
    have hindex_le : ((index i).val : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.2 (Nat.le_of_lt_succ (index i).isLt)
    have hprod := mul_le_mul_of_nonneg_right hindex_le hw.le
    have hnonneg : 0 ≤ ((index i).val : ℝ) * w := by positivity
    rw [add_mul, one_mul] at htotal
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- The `(N+1)^m` actual subcubes of a cube provide a finite cover of the flat image
by balls of radius `C * (√m * δ/(N+1))^(k+1)`. Empty subcubes impose no coverage condition.

Math Workspace anchor: h-bee0aa4bd3ed1214
-/
theorem sard_flat_image_axisCube_finite_ball_cover {m n k N : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U K : Set (EuclideanSpace ℝ (Fin m))} {C : ℝ≥0}
    {a : EuclideanSpace ℝ (Fin m)} {δ : ℝ} (hδ : 0 < δ)
    (hCube : sardAxisCube a δ ⊆ K)
    (hTaylor : ∀ x ∈ sardFlatSet F U k ∩ K, ∀ y ∈ K,
      dist (F y) (F x) ≤ C * dist y x ^ (k + 1)) :
    ∃ centers : (Fin m → Fin (N + 1)) → EuclideanSpace ℝ (Fin n),
      F '' (sardAxisCube a δ ∩ sardFlatSet F U k) ⊆
        ⋃ index, closedBall (centers index)
          (C * (Real.sqrt (m : ℝ) * (δ / (N + 1 : ℝ))) ^ (k + 1)) := by
  classical
  let w := δ / (N + 1 : ℝ)
  let Cell := fun index : Fin m → Fin (N + 1) ↦ sardAxisCube (sardCubeCellCorner a w index) w
  have hCells : sardAxisCube a δ = ⋃ index, Cell index := sardAxisCube_eq_iUnion_cells a hδ
  have hCellK (index : Fin m → Fin (N + 1)) : Cell index ⊆ K := by
    intro x hx
    apply hCube
    rw [hCells]
    exact mem_iUnion.2 ⟨index, hx⟩
  have hLocal (index : Fin m → Fin (N + 1)) : ∃ center : EuclideanSpace ℝ (Fin n),
      F '' (Cell index ∩ sardFlatSet F U k) ⊆
        closedBall center (C * (Real.sqrt (m : ℝ) * w) ^ (k + 1)) := by
    by_cases h : (Cell index ∩ sardFlatSet F U k).Nonempty
    · obtain ⟨x, hx⟩ := h
      exact ⟨F x, sard_flat_image_axisCube_subset_closedBall (by positivity) (hCellK index) hTaylor hx⟩
    · exact ⟨0, by simp [Set.not_nonempty_iff_eq_empty.mp h]⟩
  choose center hcenter using hLocal
  refine ⟨center, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_iUnion.1 (hCells ▸ hx.1) with ⟨index, hindex⟩
  exact mem_iUnion.2 ⟨index, hcenter index ⟨x, ⟨hindex, hx.2⟩, rfl⟩⟩

/-- Subadditivity and Euclidean ball scaling give the finite-grid bound for outer volume.

Math Workspace anchor: h-bee0aa4bd3ed1214
-/
theorem volume_image_sardFlatSet_inter_axisCube_le {m n k N : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U K : Set (EuclideanSpace ℝ (Fin m))} {C : ℝ≥0}
    {a : EuclideanSpace ℝ (Fin m)} {δ : ℝ} (hδ : 0 < δ)
    (hCube : sardAxisCube a δ ⊆ K)
    (hTaylor : ∀ x ∈ sardFlatSet F U k ∩ K, ∀ y ∈ K,
      dist (F y) (F x) ≤ C * dist y x ^ (k + 1)) :
    volume (F '' (sardAxisCube a δ ∩ sardFlatSet F U k)) ≤
      ((N + 1 : ℕ) : ℝ≥0∞) ^ m *
        ENNReal.ofReal (((C : ℝ) * (Real.sqrt (m : ℝ) * (δ / (N + 1 : ℝ))) ^ (k + 1)) ^ n) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨center, hCover⟩ := sard_flat_image_axisCube_finite_ball_cover (N := N) hδ hCube hTaylor
  let R := (C : ℝ) * (Real.sqrt (m : ℝ) * (δ / (N + 1 : ℝ))) ^ (k + 1)
  have hR : 0 ≤ R := by positivity
  change _ ≤ ((N + 1 : ℕ) : ℝ≥0∞) ^ m * ENNReal.ofReal (R ^ n) * _
  refine (measure_mono hCover).trans ((measure_iUnion_le _).trans_eq ?_)
  have hBall (i : Fin m → Fin (N + 1)) :
      volume (closedBall (center i) R) =
        ENNReal.ofReal (R ^ n) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.addHaar_closedBall' volume _ hR, finrank_euclideanSpace_fin]
  change (∑' i, volume (closedBall (center i) R)) = _
  simp only [hBall, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]

end MathLibrary.Analysis
