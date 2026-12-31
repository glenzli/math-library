import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens

/-! # Locally constant functions in the three-point topology of Exercise 1.3 -/

namespace MathLibrary.SheafTheory.ThreePointExample

universe v

/-- The three distinct points named in Exercise 1.3.

Math Workspace anchor: h-37336c2e1c669e1f -/
inductive Point
  | a | b | c
  deriving DecidableEq

open Point

instance instTopologicalSpacePoint : TopologicalSpace Point where
  IsOpen s := b ∈ s → a ∈ s
  isOpen_univ := fun _ => Set.mem_univ a
  isOpen_inter s t hs ht hb := ⟨hs hb.1, ht hb.2⟩
  isOpen_sUnion S hS hb := by
    obtain ⟨s, hs, hb⟩ := Set.mem_sUnion.mp hb
    exact Set.mem_sUnion.mpr ⟨s, hs, hS s hs hb⟩

/-- The constructed topology has precisely the six open sets listed by the exercise.

Math Workspace anchor: h-37336c2e1c669e1f -/
theorem isOpen_iff (s : Set Point) :
    IsOpen s ↔ s = ∅ ∨ s = {a} ∨ s = {a, b} ∨ s = {c} ∨ s = {a, c} ∨ s = Set.univ := by
  classical
  change (b ∈ s → a ∈ s) ↔ _
  constructor
  · intro h
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · by_cases hc : c ∈ s
        · right; right; right; right; right
          ext p
          cases p <;> simp_all
        · right; right; left
          ext p
          cases p <;> simp_all
      · by_cases hc : c ∈ s
        · right; right; right; right; left
          ext p
          cases p <;> simp_all
        · right; left
          ext p
          cases p <;> simp_all
    · have hb : b ∉ s := fun hB => ha (h hB)
      by_cases hc : c ∈ s
      · right; right; right; left
        ext p
        cases p <;> simp_all
      · left
        ext p
        cases p <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- Because every open containing `b` contains `a`, a locally constant section takes the same value there.

Math Workspace anchor: h-37336c2e1c669e1f -/
theorem apply_b_eq_apply_a {A : Type v} (f : LocallyConstant Point A) : f b = f a := by
  have hopen := f.isLocallyConstant.isOpen_fiber (f b)
  change (b ∈ {x | f x = f b}) → a ∈ {x | f x = f b} at hopen
  exact (hopen rfl).symm

/-- Evaluation at the first and third points identifies all locally constant sections
of the whole space with two independent values.

Math Workspace anchor: h-37336c2e1c669e1f -/
def fullSectionEquiv (A : Type v) : LocallyConstant Point A ≃ A × A where
  toFun f := (f a, f c)
  invFun p :=
    ⟨fun x => match x with
      | a | b => p.1
      | c => p.2, IsLocallyConstant.iff_isOpen_fiber.mpr (fun _ => id)⟩
  left_inv f := by
    apply LocallyConstant.ext
    intro x
    cases x
    · rfl
    · exact (apply_b_eq_apply_a f).symm
    · rfl
  right_inv _ := rfl

/-- The open subset made up of the first and third points.

Math Workspace anchor: h-37336c2e1c669e1f -/
def acOpen : TopologicalSpace.Opens Point := ⟨{a, c}, (isOpen_iff _).mpr (by simp)⟩

private def aPoint : ↥acOpen := ⟨a, by change a ∈ ({a, c} : Set Point); simp⟩

private def cPoint : ↥acOpen := ⟨c, by change c ∈ ({a, c} : Set Point); simp⟩

/-- The induced topology on the open subset is discrete.

Math Workspace anchor: h-37336c2e1c669e1f -/
instance instDiscreteTopologyAcOpen : DiscreteTopology ↥acOpen := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have h : x.1 = a ∨ x.1 = c := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using x.2
  have ho : IsOpen ({x.1} : Set Point) := by
    rcases h with ha | hc
    · rw [ha]
      exact (isOpen_iff _).mpr (by simp)
    · rw [hc]
      exact (isOpen_iff _).mpr (by simp)
  have hp := ho.preimage (continuous_subtype_val : Continuous (Subtype.val : ↥acOpen → Point))
  convert hp using 1
  ext y
  exact Set.mem_singleton_iff.trans <| Subtype.ext_iff.trans Set.mem_singleton_iff.symm

/-- On the two-point open subset, sections are specified by their values at its two points.

Math Workspace anchor: h-37336c2e1c669e1f -/
def acSectionEquiv (A : Type v) : LocallyConstant ↥acOpen A ≃ A × A where
  toFun f := (f aPoint, f cPoint)
  invFun p :=
    ⟨fun x => if x.1 = a then p.1 else p.2, IsLocallyConstant.of_discrete _⟩
  left_inv f := by
    apply LocallyConstant.ext
    rintro ⟨x, hx⟩
    change x ∈ ({a, c} : Set Point) at hx
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · rfl
    · have hx' : x = c := Set.mem_singleton_iff.mp hx
      subst x
      rfl
  right_inv _ := rfl

/-- With both identifications ordered by `a,c`, restriction is the identity on pairs.

Math Workspace anchor: h-37336c2e1c669e1f -/
theorem restriction_coordinates (A : Type v) (f : LocallyConstant Point A) :
    acSectionEquiv A (LocallyConstant.comap ⟨Subtype.val, continuous_subtype_val⟩ f) =
      fullSectionEquiv A f := rfl

end MathLibrary.SheafTheory.ThreePointExample
