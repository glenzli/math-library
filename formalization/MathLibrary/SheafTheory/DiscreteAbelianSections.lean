import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Epimorphisms of abelian sheaves on a discrete space -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

variable {X : TopCat.{u}} [DiscreteTopology X]

private def singletonOpen (x : X) : Opens X := ⟨{x}, isOpen_discrete _⟩

/-- An epimorphism of abelian-group sheaves on a discrete space is surjective on
every open set, in particular for the two-point space of Exercise 3.2.

Math Workspace anchor: h-ae5d0e4558e15417 -/
theorem epi_app_surjective_discrete {F G : X.Sheaf AddCommGrpCat.{u}}
    (φ : F ⟶ G) [Epi φ] (U : Opens X) :
    Function.Surjective (φ.1.app (op U)) := by
  intro t
  let V : U → Opens X := fun x => singletonOpen x.1
  let i : ∀ x, V x ⟶ U := fun x => homOfLE (fun y hy => (show y = x.1 from hy).symm ▸ x.2)
  have hcover : U ≤ iSup V := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, rfl⟩
  have hloc := (TopCat.Presheaf.isLocallySurjective_iff φ.1).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi φ).mpr inferInstance)
  have hlocal : ∀ x : U, ∃ s : F.presheaf.obj (op (V x)),
      φ.1.app (op (V x)) s = G.presheaf.map (i x).op t := by
    intro x
    obtain ⟨W, hWU, ⟨s, hs⟩, hxW⟩ := hloc U t x.1 x.2
    let j : V x ⟶ W := homOfLE (fun y hy => (show y = x.1 from hy).symm ▸ hxW)
    let k : W ⟶ U := homOfLE hWU
    refine ⟨F.presheaf.map j.op s, ?_⟩
    have hs' : φ.1.app (op W) s = G.presheaf.map k.op t := hs
    calc
      φ.1.app (op (V x)) (F.presheaf.map j.op s) = G.presheaf.map j.op (φ.1.app (op W) s) :=
        ConcreteCategory.congr_hom (φ.1.naturality j.op) s
      _ = G.presheaf.map j.op (G.presheaf.map k.op t) :=
        congrArg (fun a => G.presheaf.map j.op a) hs'
      _ = G.presheaf.map (i x).op t := by
        rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp, ← op_comp,
          Subsingleton.elim (j ≫ k) (i x)]
  choose s hs using hlocal
  have hmatch : F.presheaf.IsCompatible V s := by
    intro x y
    by_cases h : x = y
    · subst y
      rw [Subsingleton.elim (Opens.infLELeft (V x) (V x)) (Opens.infLERight (V x) (V x))]
    · have hdisjoint : V x ⊓ V y = ⊥ := by
        ext z
        change (z = x.1 ∧ z = y.1) ↔ False
        exact ⟨fun hz => h (Subtype.ext (hz.1.symm.trans hz.2)), False.elim⟩
      let W : PEmpty.{u + 1} → Opens X := fun j => isEmptyElim j
      have hW : V x ⊓ V y ≤ iSup W := by
        rw [hdisjoint]
        exact fun _ hz => False.elim hz
      exact F.eq_of_locally_eq' W (V x ⊓ V y) (fun j => isEmptyElim j) hW _
        _ (fun j => isEmptyElim j)
  obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' V U i hcover s hmatch
  refine ⟨a, G.eq_of_locally_eq' V U i hcover _ _ ?_⟩
  intro x
  calc
    G.presheaf.map (i x).op (φ.1.app (op U) a) =
        φ.1.app (op (V x)) (F.presheaf.map (i x).op a) :=
      (ConcreteCategory.congr_hom (φ.1.naturality (i x).op) a).symm
    _ = φ.1.app (op (V x)) (s x) := congrArg (fun b => φ.1.app (op (V x)) b) (ha x)
    _ = G.presheaf.map (i x).op t := hs x

end MathLibrary.SheafTheory
