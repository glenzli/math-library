import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Geometry.RingedSpace.Basic
import Mathlib.Topology.Sheaves.Functors

namespace MathLibrary.SheafTheory

open AlgebraicGeometry CategoryTheory TopCat TopologicalSpace

universe u

noncomputable section

variable {X Y : RingedSpace.{u, u}}

/-- The structure map of a ringed-space morphism, as a morphism of sheaves of rings.

Math Workspace anchor: h-df512686ec9838b1 -/
def ringedSpaceStructureMap (f : X ⟶ Y) :
    Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.hom.base).obj X.sheaf :=
  ObjectProperty.homMk f.hom.c

/-- A ringed-space morphism is a continuous map together with a morphism from the target
structure sheaf to the direct image of the source structure sheaf.

Math Workspace anchor: h-df512686ec9838b1 -/
def ringedSpaceHomPushforwardEquiv : (X ⟶ Y) ≃
    (Σ f : X.carrier ⟶ Y.carrier,
      Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f).obj X.sheaf) where
  toFun f := ⟨f.hom.base, ringedSpaceStructureMap f⟩
  invFun data := InducedCategory.homMk ⟨data.1, data.2.hom⟩
  left_inv := fun ⟨⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- The equivalent description by a morphism from the inverse image of the target
structure sheaf to the source structure sheaf.

Math Workspace anchor: h-df512686ec9838b1 -/
def ringedSpaceHomEquiv : (X ⟶ Y) ≃
    (Σ f : X.carrier ⟶ Y.carrier,
      (TopCat.Sheaf.pullback CommRingCat.{u} f).obj Y.sheaf ⟶ X.sheaf) :=
  ringedSpaceHomPushforwardEquiv.trans (Equiv.sigmaCongrRight fun f =>
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f).homEquiv
      Y.sheaf X.sheaf).symm)

end

end MathLibrary.SheafTheory
