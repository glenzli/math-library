import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped Topology

/-- Rational lower and upper endpoints for the coordinate boxes in a fixed dimension. -/
abbrev RationalMinkowskiBox (d : ℕ) := (Fin d → ℚ) × (Fin d → ℚ)

/-- The actual open coordinate box described by its rational endpoints. -/
def minkowskiRationalOpenBox {d : ℕ} (q : RationalMinkowskiBox d) : Set (Fin d → ℝ) :=
  Set.pi univ fun i => Ioo ((q.1 i : ℚ) : ℝ) ((q.2 i : ℚ) : ℝ)

/-- The corresponding closed coordinate box, used to certify compact containment. -/
def minkowskiRationalClosedBox {d : ℕ} (q : RationalMinkowskiBox d) : Set (Fin d → ℝ) :=
  Set.pi univ fun i => Icc ((q.1 i : ℚ) : ℝ) ((q.2 i : ℚ) : ℝ)

/-- A finite union of the selected actual open boxes. -/
def minkowskiRationalBoxUnion {d : ℕ} (F : Finset (RationalMinkowskiBox d)) : Set (Fin d → ℝ) :=
  ⋃ b ∈ F, minkowskiRationalOpenBox b

private theorem minkowski_rational_openBox_subset_closedBox {d : ℕ} (b : RationalMinkowskiBox d) :
    minkowskiRationalOpenBox b ⊆ minkowskiRationalClosedBox b :=
  fun _ hx i hi => Ioo_subset_Icc_self (hx i hi)

theorem isOpen_minkowskiRationalOpenBox {d : ℕ} (q : RationalMinkowskiBox d) :
    IsOpen (minkowskiRationalOpenBox q) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isOpen_minkowskiRationalBoxUnion {d : ℕ} (F : Finset (RationalMinkowskiBox d)) :
    IsOpen (minkowskiRationalBoxUnion F) :=
  isOpen_iUnion fun b => isOpen_iUnion fun _ => isOpen_minkowskiRationalOpenBox b

theorem minkowski_rational_box_union_mono {d : ℕ} :
    Monotone (minkowskiRationalBoxUnion : Finset (RationalMinkowskiBox d) → Set (Fin d → ℝ)) := by
  intro F G hFG x hx
  obtain ⟨b, hb⟩ := mem_iUnion.mp hx
  obtain ⟨hF, hBox⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hFG hF, hBox⟩⟩

/-- A point of an open set lies in an open rational box whose full closed
box is contained in the open set. -/
theorem exists_minkowski_rational_inner_box {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {x : Fin d → ℝ} (hx : x ∈ U) :
    ∃ q : RationalMinkowskiBox d, x ∈ minkowskiRationalOpenBox q ∧ minkowskiRationalClosedBox q ⊆ U := by
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hU x hx
  have hLower (i : Fin d) : x i - ε < x i := sub_lt_self _ hε
  have hUpper (i : Fin d) : x i < x i + ε := lt_add_of_pos_right _ hε
  choose l hl₁ hl₂ using fun i => exists_rat_btwn (hLower i)
  choose u hu₁ hu₂ using fun i => exists_rat_btwn (hUpper i)
  refine ⟨(l, u), fun i _ => ⟨hl₂ i, hu₁ i⟩, ?_⟩
  intro y hy
  apply hBall
  rw [mem_ball, dist_pi_lt_iff hε]
  intro i
  have hCoord : y i ∈ Icc ((l i : ℚ) : ℝ) ((u i : ℚ) : ℝ) := hy i (mem_univ i)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hCoord.1, hl₁ i], by linarith [hCoord.2, hu₂ i]⟩

/-- Retaining the positive-sided rational boxes whose full closed boxes lie in
an open set yields an increasing finite-box exhaustion and continuity from
below of actual Lebesgue volume.

Math Workspace anchor: h-586324c83632d895
-/
theorem exists_minkowski_rational_box_exhaustion {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U) :
    ∃ F : ℕ → Finset (RationalMinkowskiBox d), Monotone F ∧
      (∀ n b, b ∈ F n → (∀ i, b.1 i < b.2 i) ∧ minkowskiRationalClosedBox b ⊆ U) ∧
      (⋃ n, minkowskiRationalBoxUnion (F n)) = U ∧
      Tendsto (fun n => volume (minkowskiRationalBoxUnion (F n))) atTop (𝓝 (volume U)) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (RationalMinkowskiBox d)
  let F (n : ℕ) : Finset (RationalMinkowskiBox d) :=
    ((Finset.range n).image e).filter fun b => (∀ i, b.1 i < b.2 i) ∧ minkowskiRationalClosedBox b ⊆ U
  have hFMono : Monotone F := by
    intro n m hnm b hb
    obtain ⟨hImage, hSub⟩ := Finset.mem_filter.mp hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hImage
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,
      Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hnm), rfl⟩, hSub⟩
  have hFInner (n : ℕ) (b : RationalMinkowskiBox d) (hb : b ∈ F n) :
      (∀ i, b.1 i < b.2 i) ∧ minkowskiRationalClosedBox b ⊆ U := (Finset.mem_filter.mp hb).2
  have hUnion : (⋃ n, minkowskiRationalBoxUnion (F n)) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hn
      obtain ⟨hbF, hBox⟩ := mem_iUnion.mp hb
      exact (hFInner n b hbF).2 (minkowski_rational_openBox_subset_closedBox b hBox)
    · intro hx
      obtain ⟨b, hb, hInner⟩ := exists_minkowski_rational_inner_box hU hx
      obtain ⟨n, rfl⟩ := he b
      have hSides (i : Fin d) : (e n).1 i < (e n).2 i := by
        have hi : x i ∈ Ioo (((e n).1 i : ℚ) : ℝ) (((e n).2 i : ℚ) : ℝ) := hb i (mem_univ i)
        exact_mod_cast hi.1.trans hi.2
      have hSelected : e n ∈ F (n + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩,
          hSides, hInner⟩
      exact mem_iUnion.mpr ⟨n + 1, mem_iUnion.mpr ⟨e n, mem_iUnion.mpr ⟨hSelected, hb⟩⟩⟩
  refine ⟨F, hFMono, hFInner, hUnion, ?_⟩
  simpa only [Function.comp_apply, hUnion] using
    tendsto_measure_iUnion_atTop (μ := volume) (minkowski_rational_box_union_mono.comp hFMono)

end MathLibrary.GeometricMeasureTheory
