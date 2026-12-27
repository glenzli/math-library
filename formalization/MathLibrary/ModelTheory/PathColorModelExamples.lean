import MathLibrary.ModelTheory.ColoringTheory

/-!
# Equal colors and distinct names in a path model

Two names can denote the same point or different points with one color.
In the three-vertex path both endpoints must have the same color in every
model of the two-color theory.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

private def coloringThreePointPath (v w : Fin 3) : Prop :=
  v.val+1 = w.val ∨ w.val+1 = v.val

private def alternatingPathColors (v : Fin 3) : Fin 2 :=
  ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem alternatingPathColors_proper :
    ProperVertexColoring coloringThreePointPath alternatingPathColors := by
  intro v w edge equal
  have values := congrArg Fin.val equal
  change v.val % 2 = w.val % 2 at values
  rcases edge with edge | edge <;> omega

/-- Math Workspace anchor: h-bd87122fb734e447 (The two explicit models).
The two endpoints can share their denotation, or denote distinct points of the same color. -/
theorem three_point_path_models_merge_or_separate_endpoint_names :
    (letI := coloringPartitionStructure alternatingPathColors id
     (Fin 2) ⊨ coloringTheory coloringThreePointPath 2 ∧
       (namedPoint (k := 2) (0 : Fin 3) : Fin 2) = namedPoint (k := 2) (2 : Fin 3)) ∧
    (letI := coloringPartitionStructure id alternatingPathColors
     (Fin 3) ⊨ coloringTheory coloringThreePointPath 2 ∧
       (namedPoint (k := 2) (0 : Fin 3) : Fin 3) ≠ namedPoint (k := 2) (2 : Fin 3)) := by
  constructor
  · letI := coloringPartitionStructure alternatingPathColors id
    exact ⟨(coloringPartitionStructure_model _ alternatingPathColors id).mpr alternatingPathColors_proper,
      rfl⟩
  · letI := coloringPartitionStructure id alternatingPathColors
    exact ⟨(coloringPartitionStructure_model _ id alternatingPathColors).mpr alternatingPathColors_proper,
      by decide⟩

/-- Math Workspace anchor: h-bd87122fb734e447 (Equal endpoint colors).
Every model of the two-color theory of the path gives its endpoints a common color. -/
theorem endpoints_same_color_in_every_two_color_path_model {N : Type}
    [(coloringLanguage (Fin 3) 2).Structure N] (model : N ⊨ coloringTheory coloringThreePointPath 2) :
    ∃ i : Fin 2, hasColor (V := Fin 3) i (namedPoint (k := 2) (0 : Fin 3) : N) ∧
      hasColor (V := Fin 3) i (namedPoint (k := 2) (2 : Fin 3) : N) := by
  have all := (realize_exactlyOneColor (V := Fin 3) (k := 2) (N := N)).mp
    (model.realize_of_mem _ (Or.inl rfl))
  obtain ⟨a,ha,_⟩ := all (namedPoint (k := 2) (0 : Fin 3))
  obtain ⟨b,hb,_⟩ := all (namedPoint (k := 2) (1 : Fin 3))
  obtain ⟨c,hc,_⟩ := all (namedPoint (k := 2) (2 : Fin 3))
  have adjacent01 : coloringThreePointPath 0 1 := Or.inl rfl
  have adjacent12 : coloringThreePointPath 1 2 := Or.inl rfl
  have separates {v w : Fin 3} (edge : coloringThreePointPath v w) :
      ∀ i : Fin 2, ¬ (hasColor (V := Fin 3) i (namedPoint (k := 2) v : N) ∧
        hasColor (V := Fin 3) i (namedPoint (k := 2) w : N)) :=
    (realize_edgeColorSentence v w (N := N) (k := 2)).mp
      (model.realize_of_mem _ (Or.inr ⟨⟨(v,w),edge⟩,rfl⟩))
  have ab : a.val ≠ b.val := fun same => separates adjacent01 a ⟨ha,(Fin.ext same).symm ▸ hb⟩
  have bc : b.val ≠ c.val := fun same => separates adjacent12 b ⟨hb,(Fin.ext same).symm ▸ hc⟩
  have aSize := a.isLt
  have bSize := b.isLt
  have cSize := c.isLt
  have equal : c = a := Fin.ext (by omega)
  exact ⟨a,ha,equal ▸ hc⟩

end MathLibrary.ModelTheory
