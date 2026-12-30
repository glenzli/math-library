import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import MathLibrary.AlgebraicTopology.ClosedCoverHomotopy
import MathLibrary.AlgebraicTopology.MappingCylinder

namespace MathLibrary.AlgebraicTopology

open unitInterval

noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem mapOfEq_comp (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) :
    (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) =
      FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  change FundamentalGroup.fromPath (.mk p) = a at hp
  rw [← hp]
  simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

private theorem mapOfEq_id_of_eq {f : C(X, X)} (hf : f = ContinuousMap.id X)
    {x : X} (hx : f x = x) : FundamentalGroup.mapOfEq f hx = MonoidHom.id (FundamentalGroup X x) := by
  subst f
  apply MonoidHom.ext
  intro a
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  change FundamentalGroup.fromPath (.mk p) = a at hp
  rw [← hp, FundamentalGroup.mapOfEq_apply]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

/-- A homotopy fixing the basepoint induces equality on the based fundamental group. -/
theorem fundamentalGroup_mapOfEq_eq_of_relative_homotopy {f g : C(X, Y)} {A : Set X}
    (H : f.HomotopyRel g A) {x : X} {y : Y} (hx : x ∈ A) (hf : f x = y) (hg : g x = y) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  apply MonoidHom.ext
  intro a
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  change FundamentalGroup.fromPath (.mk p) = a at hp
  rw [← hp, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  apply congrArg FundamentalGroup.fromPath
  rw [Path.Homotopic.Quotient.eq]
  let onLoop := homotopyRel_precomp H p.toContinuousMap
  refine ⟨{ toHomotopy := onLoop.toHomotopy, prop' := ?_ }⟩
  intro t s hs
  have atBasepoint : p s = x := by
    rcases Set.mem_insert_iff.mp hs with hzero | hone
    · rw [hzero, p.source]
    · rw [Set.mem_singleton_iff.mp hone, p.target]
  exact onLoop.eq_fst t (show p s ∈ A by rwa [atBasepoint])

namespace MappingCylinder

variable (f : C(X, Y)) (y : Y)

/-- The map induced by the target summand of the cylinder. -/
def base_induced : FundamentalGroup Y y →* FundamentalGroup (MappingCylinder f) (base f y) :=
  FundamentalGroup.mapOfEq (base f) rfl

/-- The map induced by the retraction at the image of the basepoint. -/
def retraction_induced : FundamentalGroup (MappingCylinder f) (base f y) →* FundamentalGroup Y y :=
  FundamentalGroup.mapOfEq (retraction f) (show retraction f (base f y) = y from rfl)

theorem retraction_induced_comp_base :
    (retraction_induced f y).comp (base_induced f y) = MonoidHom.id (FundamentalGroup Y y) := by
  rw [retraction_induced, base_induced, mapOfEq_comp]
  exact mapOfEq_id_of_eq (retraction_comp_base f) _

theorem base_induced_comp_retraction :
    (base_induced f y).comp (retraction_induced f y) =
      MonoidHom.id (FundamentalGroup (MappingCylinder f) (base f y)) := by
  rw [base_induced, retraction_induced, mapOfEq_comp]
  calc
    FundamentalGroup.mapOfEq _ _ = FundamentalGroup.mapOfEq (ContinuousMap.id _) rfl :=
      (fundamentalGroup_mapOfEq_eq_of_relative_homotopy (deformation f) ⟨y, rfl⟩ rfl _).symm
    _ = _ := mapOfEq_id_of_eq rfl rfl

/-- Math Workspace anchor: h-86b1e93dddf80d45. The target inclusion and retraction induce
inverse isomorphisms on the fundamental groups of the mapping cylinder and its target.
The opposite groups use the left-to-right traversal convention of the textbook. -/
def base_fundamental_group_equiv :
    (FundamentalGroup Y y)ᵐᵒᵖ ≃* (FundamentalGroup (MappingCylinder f) (base f y))ᵐᵒᵖ :=
  (show FundamentalGroup Y y ≃* FundamentalGroup (MappingCylinder f) (base f y) from
    { toFun := base_induced f y
      invFun := retraction_induced f y
      left_inv := fun a => DFunLike.congr_fun (retraction_induced_comp_base f y) a
      right_inv := fun a => DFunLike.congr_fun (base_induced_comp_retraction f y) a
      map_mul' := (base_induced f y).map_mul }).op

end MappingCylinder

end

end MathLibrary.AlgebraicTopology
