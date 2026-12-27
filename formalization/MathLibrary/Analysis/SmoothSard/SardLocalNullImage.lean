import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Compactness.Lindelof

namespace MathLibrary.Analysis.SmoothSard

open Set MeasureTheory

/-- Local null-image estimates over open neighborhoods imply a global null
image in a hereditarily Lindelöf source. No measurability of the source set
is required. -/
theorem measure_image_eq_zero_of_open_local {X Y : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace Y] {ν : Measure Y}
    {S : Set X} {f : X → Y}
    (hLocal : ∀ x ∈ S, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ν (f '' (S ∩ W)) = 0) :
    ν (f '' S) = 0 := by
  classical
  choose W hOpen hMem hNull using fun x : S => hLocal x x.property
  have hCover : S ⊆ ⋃ x, W x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  obtain ⟨A, hA, hSubcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover W hOpen hCover
  letI : Countable A := hA.to_subtype
  apply measure_mono_null _ (measure_iUnion_null (fun a : A => hNull a.val))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hSubcover hx)
  obtain ⟨haA, hxW⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a, haA⟩, x, ⟨hx, hxW⟩, rfl⟩

end MathLibrary.Analysis.SmoothSard
