import MathLibrary.GeometricMeasureTheory.GridProductDimensions.GridProductDimensionBounds

/-!
# Exact product exponents when either factor has a box dimension
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Set

/-- When the left factor has box dimension s, both product exponents are
the corresponding right-factor exponents shifted by s.

Math Workspace anchor: h-eaf24a8fd1105c24
-/
theorem boxDimensions_alignedEuclideanProduct_of_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    {s : ℝ} (ha : HasBoxDimension A s) :
    lowerBoxDimension (alignedEuclideanProduct A B) = s + lowerBoxDimension B ∧
      upperBoxDimension (alignedEuclideanProduct A B) = s + upperBoxDimension B := by
  obtain ⟨hLL, hLm, hUm, hUU⟩ := boxDimensions_alignedEuclideanProduct_bounds hm hn hA hB hneA hneB
  obtain ⟨haL, haU⟩ := ha
  simp only [haL, haU] at hLL hLm hUm hUU
  exact ⟨le_antisymm (hLm.trans (min_le_right _ _)) hLL,
    le_antisymm hUU ((le_max_left _ _).trans hUm)⟩

/-- When the right factor has box dimension t, both product exponents are
the corresponding left-factor exponents shifted by t.

Math Workspace anchor: h-eaf24a8fd1105c24
-/
theorem boxDimensions_alignedEuclideanProduct_of_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    {t : ℝ} (hb : HasBoxDimension B t) :
    lowerBoxDimension (alignedEuclideanProduct A B) = lowerBoxDimension A + t ∧
      upperBoxDimension (alignedEuclideanProduct A B) = upperBoxDimension A + t := by
  obtain ⟨hLL, hLm, hUm, hUU⟩ := boxDimensions_alignedEuclideanProduct_bounds hm hn hA hB hneA hneB
  obtain ⟨hbL, hbU⟩ := hb
  simp only [hbL, hbU] at hLL hLm hUm hUU
  exact ⟨le_antisymm (hLm.trans (min_le_left _ _)) hLL,
    le_antisymm hUU ((le_max_right _ _).trans hUm)⟩

private theorem hasBoxDimension_iff_of_shifted_exponents {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Set X} {B : Set Y} {s t : ℝ}
    (hl : lowerBoxDimension A = s + lowerBoxDimension B)
    (hu : upperBoxDimension A = s + upperBoxDimension B) :
    HasBoxDimension A (s + t) ↔ HasBoxDimension B t := by
  simp [HasBoxDimension, hl, hu]

/-- The numerical value of the product dimension when the left factor has
a box dimension. The equality holds in both directions.

Math Workspace anchor: h-eaf24a8fd1105c24
-/
theorem hasBoxDimension_alignedEuclideanProduct_iff_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    {s t : ℝ} (ha : HasBoxDimension A s) :
    HasBoxDimension (alignedEuclideanProduct A B) (s + t) ↔ HasBoxDimension B t := by
  obtain ⟨hl, hu⟩ := boxDimensions_alignedEuclideanProduct_of_left hm hn hA hB hneA hneB ha
  exact hasBoxDimension_iff_of_shifted_exponents hl hu

/-- The numerical value of the product dimension when the right factor has
a box dimension, in both directions.

Math Workspace anchor: h-eaf24a8fd1105c24
-/
theorem hasBoxDimension_alignedEuclideanProduct_iff_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    {s t : ℝ} (hb : HasBoxDimension B t) :
    HasBoxDimension (alignedEuclideanProduct A B) (s + t) ↔ HasBoxDimension A s := by
  obtain ⟨hl, hu⟩ := boxDimensions_alignedEuclideanProduct_of_right hm hn hA hB hneA hneB hb
  rw [add_comm s t]
  exact hasBoxDimension_iff_of_shifted_exponents
    (hl.trans (add_comm _ t)) (hu.trans (add_comm _ t))

/-- With a stable left factor, the actual product has a box dimension
exactly when the right factor does.

Math Workspace anchor: h-eaf24a8fd1105c24
-/
theorem exists_hasBoxDimension_alignedEuclideanProduct_iff_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    {s : ℝ} (ha : HasBoxDimension A s) :
    (∃ t, HasBoxDimension (alignedEuclideanProduct A B) t) ↔ ∃ t, HasBoxDimension B t := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u - s, (hasBoxDimension_alignedEuclideanProduct_iff_left hm hn hA hB hneA hneB ha).1 ?_⟩
    simpa only [add_comm s, sub_add_cancel] using hu
  · rintro ⟨t, ht⟩
    exact ⟨s + t, (hasBoxDimension_alignedEuclideanProduct_iff_left hm hn hA hB hneA hneB ha).2 ht⟩

/-- With a stable right factor, the actual product has a box dimension
exactly when the left factor does.

Math Workspace anchor: h-eaf24a8fd1105c24
-/
theorem exists_hasBoxDimension_alignedEuclideanProduct_iff_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsBounded A) (hB : IsBounded B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    {t : ℝ} (hb : HasBoxDimension B t) :
    (∃ s, HasBoxDimension (alignedEuclideanProduct A B) s) ↔ ∃ s, HasBoxDimension A s := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u - t, (hasBoxDimension_alignedEuclideanProduct_iff_right hm hn hA hB hneA hneB hb).1 ?_⟩
    simpa only [sub_add_cancel] using hu
  · rintro ⟨s, hs⟩
    exact ⟨s + t, (hasBoxDimension_alignedEuclideanProduct_iff_right hm hn hA hB hneA hneB hb).2 hs⟩

end MathLibrary.GeometricMeasureTheory
