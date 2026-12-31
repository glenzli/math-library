import MathLibrary.SheafTheory.OpenExtensionByZero

/-! # The support criterion for extension by zero -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

variable {X : TopCat.{u}} {U : Opens X}

private abbrev subspace := (Opens.toTopCat X).obj U
private abbrev preimage (V : Opens X) := (Opens.map U.inclusion').obj V

variable (F : (subspace (U := U)).Sheaf AddCommGrpCat.{u})

/-- The support inside the ambient open consists of the points of the open subspace
at which the germ of the section is nonzero.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
def nonzeroGermSupport (V : Opens X)
    (s : F.presheaf.obj (op (preimage (U := U) V))) : Set V :=
  { x | ∃ hx : x.1 ∈ U, F.presheaf.germ (preimage V) ⟨x.1, hx⟩ x.2 s ≠ 0 }

private theorem isClosed_nonzeroGermSet {Y : TopCat.{u}} (H : Y.Sheaf AddCommGrpCat.{u})
    (W : Opens Y) (s : H.presheaf.obj (op W)) :
    IsClosed {x : W | H.presheaf.germ W x.1 x.2 s ≠ 0} := by
  let P := H.presheaf
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hz : P.germ W x.1 x.2 s = 0 := Classical.not_not.mp hx
  obtain ⟨T, hT, i, j, ht⟩ := P.germ_eq x.1 x.2 x.2 s 0 (hz.trans (map_zero _).symm)
  rw [map_zero] at ht
  let N := (Subtype.val : W → Y) ⁻¹' (T : Set Y)
  have ho : IsOpen N := T.isOpen.preimage continuous_subtype_val
  refine Filter.mem_of_superset (ho.mem_nhds hT) ?_
  intro y hy hn
  apply hn
  have he := P.germ_res_apply i y.1 hy s
  rw [ht, map_zero] at he
  exact he.symm

/-- The nonzero-germ set is closed relative to the intersection with the open subspace.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
theorem isClosed_nonzeroGermSupport_inside (V : Opens X)
    (s : F.presheaf.obj (op (preimage (U := U) V))) :
    IsClosed {x : preimage (U := U) V | ⟨x.1.1, x.2⟩ ∈ nonzeroGermSupport F V s} := by
  have h :
      {x : preimage (U := U) V | ⟨x.1.1, x.2⟩ ∈ nonzeroGermSupport F V s} =
        {x : preimage (U := U) V | F.presheaf.germ (preimage V) x.1 x.2 s ≠ 0} := by
    ext x
    exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨x.1.2, hz⟩⟩
  rw [h]
  exact isClosed_nonzeroGermSet F _ s

/-- The zero-extension condition is equivalent to having the closure of the nonzero-germ
support, taken in the ambient open, contained in the original open subspace.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
theorem vanishesNearOpenComplement_iff_closure_support_subset (V : Opens X)
    (s : F.presheaf.obj (op (preimage (U := U) V))) :
    vanishesNearOpenComplement F s ↔ closure (nonzeroGermSupport F V s) ⊆ {x | x.1 ∈ U} := by
  let S := nonzeroGermSupport F V s
  let P := F.presheaf
  constructor
  · intro h x hx
    by_contra hxU
    obtain ⟨W, hW, i, hi⟩ := h x.1 x.2 hxU
    let N := (Subtype.val : V → X) ⁻¹' (W : Set X)
    have ho : IsOpen N := W.isOpen.preimage continuous_subtype_val
    obtain ⟨y, hyN, hyS⟩ := (mem_closure_iff.mp hx) N ho hW
    obtain ⟨hyU, hy⟩ := hyS
    let j := (Opens.map U.inclusion').map i
    have he := P.germ_res_apply j ⟨y.1, hyU⟩ hyN s
    change P.map j.op s = 0 at hi
    rw [hi, map_zero] at he
    exact hy he.symm
  · intro h x hxV hxU
    let C := (closure S)ᶜ
    let W : Opens X := ⟨Subtype.val '' C, V.isOpen.isOpenMap_subtype_val _ isClosed_closure.isOpen_compl⟩
    let i : W ⟶ V := homOfLE (by
      rintro _ ⟨y, _, rfl⟩
      exact y.2)
    have hxC : (⟨x, hxV⟩ : V) ∈ C := fun hc => hxU (h hc)
    refine ⟨W, ⟨⟨x, hxV⟩, hxC, rfl⟩, i, ?_⟩
    let j := (Opens.map U.inclusion').map i
    change P.map j.op s = 0
    apply Presheaf.section_ext F (preimage W)
    intro y hy
    rw [P.germ_res_apply j y hy, map_zero]
    obtain ⟨z, hz, he⟩ := (show y.1 ∈ W from hy)
    by_contra hn
    have hs : (⟨y.1, i.le hy⟩ : V) ∈ S := ⟨y.2, hn⟩
    have hzy : (⟨y.1, i.le hy⟩ : V) = z := Subtype.ext he.symm
    rw [hzy] at hs
    exact hz (subset_closure hs)

end MathLibrary.SheafTheory
