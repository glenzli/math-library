import MathLibrary.Topology.LocallyCompactDenseOpen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Quotient compactifications obtained by identifying remainder points
-/

open Set Filter Topology TopologicalSpace Function
open MathLibrary.Topology.LocallyCompactDenseOpen

namespace MathLibrary.Topology.RemainderQuotientCompactification

/-- The real extension of a setoid on the complement: add only diagonal pairs. -/
def remainderSetoid {K : Type*} (S : Set K) (r : Setoid (↥Sᶜ)) : Setoid K where
  r x y := x = y ∨ ∃ a b : (↥Sᶜ), a.val = x ∧ b.val = y ∧ r.r a b
  iseqv := {
    refl := fun x => Or.inl rfl
    symm := by
      rintro x y (h | ⟨a, b, ha, hb, hab⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨b, a, hb, ha, r.symm hab⟩
    trans := by
      rintro x y z (hxy | ⟨a, b, ha, hb, hab⟩) (hyz | ⟨c, d, hc, hd, hcd⟩)
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr ⟨c, d, hc.trans hxy.symm, hd, hcd⟩
      · exact Or.inr ⟨a, b, ha, hb.trans hyz, hab⟩
      · have hbc : b = c := Subtype.ext (hb.trans hc.symm)
        exact Or.inr ⟨a, d, ha, hd, r.trans hab (hbc.symm ▸ hcd)⟩
  }

/-- Math Workspace anchor: h-cdd088dc14438ce7
Each point of the original open image remains a singleton equivalence class. -/
theorem remainderSetoid_eq_of_mem {K : Type*} {S : Set K}
    {r : Setoid (↥Sᶜ)} {x y : K} (hx : x ∈ S) (hxy : (remainderSetoid S r).r x y) :
    x = y := by
  rcases hxy with h | ⟨a, b, ha, hb, hab⟩
  · exact h
  · exact False.elim (a.property (ha ▸ hx : a.val ∈ S))

/-- Math Workspace anchor: h-cdd088dc14438ce7
The extension restricted to the actual remainder is exactly the given relation. -/
theorem remainderSetoid_restrict {K : Type*} {S : Set K} {r : Setoid (↥Sᶜ)}
    (a b : (↥Sᶜ)) : (remainderSetoid S r).r a.val b.val ↔ r.r a b := by
  constructor
  · rintro (h | ⟨c,d,hc,hd,hcd⟩)
    · have h' : a = b := Subtype.ext h
      subst b
      exact r.refl a
    · have hc' : c = a := Subtype.ext hc
      have hd' : d = b := Subtype.ext hd
      simpa only [hc',hd'] using hcd
  · intro h
    exact Or.inr ⟨a,b,rfl,rfl,h⟩

/-- Math Workspace anchor: h-cdd088dc14438ce7
The graph of the extended equivalence relation is closed in the compact
Hausdorff domain. -/
theorem remainderSetoid_isClosed {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {S : Set K} (hS : IsOpen S)
    {r : Setoid (↥Sᶜ)} (hr : IsClosed {p : (↥Sᶜ) × (↥Sᶜ) | r.r p.1 p.2}) :
    IsClosed {p : K × K | (remainderSetoid S r).r p.1 p.2} := by
  letI : CompactSpace (↥Sᶜ) := isCompact_iff_compactSpace.mp hS.isClosed_compl.isCompact
  let f : (↥Sᶜ) × (↥Sᶜ) → K × K := Prod.map Subtype.val Subtype.val
  have hf : Continuous f := continuous_subtype_val.prodMap continuous_subtype_val
  have hc : IsClosed (f '' {p : (↥Sᶜ) × (↥Sᶜ) | r.r p.1 p.2}) :=
    (hr.isCompact.image hf).isClosed
  have heq : {p : K × K | (remainderSetoid S r).r p.1 p.2} =
      {p : K × K | p.1 = p.2} ∪ f '' {p : (↥Sᶜ) × (↥Sᶜ) | r.r p.1 p.2} := by
    ext p
    constructor
    · rintro (h | ⟨a, b, ha, hb, hab⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(a,b), hab, Prod.ext ha hb⟩
    · rintro (h | ⟨⟨a,b⟩, hab, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,b, congrArg Prod.fst h, congrArg Prod.snd h, hab⟩
  rw [heq]
  exact (isClosed_eq continuous_fst continuous_snd).union hc

/-- A quotient by a closed equivalence relation on a compact space is closed. -/
theorem closedRelation_quotient_isClosedMap {K : Type*}
    [TopologicalSpace K] [CompactSpace K] {s : Setoid K}
    (hs : IsClosed {p : K × K | s.r p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  intro F hF
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  have heq : (Quotient.mk s) ⁻¹' ((Quotient.mk s) '' F) =
      Prod.fst '' ({p : K × K | s.r p.1 p.2} ∩ Prod.snd ⁻¹' F) := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨(x,y), ⟨Quotient.exact hyx.symm, hy⟩, rfl⟩
    · rintro ⟨⟨a,b⟩, ⟨hab,hb⟩, rfl⟩
      exact ⟨b, hb, (Quotient.sound hab).symm⟩
  change IsClosed ((Quotient.mk s) ⁻¹' ((Quotient.mk s) '' F))
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (hs.inter (hF.preimage continuous_snd))

/-- A closed relation on a compact Hausdorff space has Hausdorff quotient. -/
theorem closedRelation_quotient_t2 {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] {s : Setoid K}
    (hs : IsClosed {p : K × K | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  let q : K → Quotient s := Quotient.mk s
  have hq : IsClosedMap q := closedRelation_quotient_isClosedMap hs
  have hqcont : Continuous q := continuous_quot_mk
  have hfiber (a : Quotient s) : IsClosed (q ⁻¹' {a}) := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
    have hc : IsClosed ({q x} : Set (Quotient s)) := by
      simpa only [image_singleton] using hq {x} isClosed_singleton
    exact hc.preimage hqcont
  refine ⟨fun a b hab => ?_⟩
  have hd : Disjoint (q ⁻¹' {a}) (q ⁻¹' {b}) := by
    rw [disjoint_left]
    intro x hx hy
    exact hab (hx.symm.trans hy)
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation (hfiber a) (hfiber b) hd
  let P : Set (Quotient s) := (q '' Uᶜ)ᶜ
  let Q : Set (Quotient s) := (q '' Vᶜ)ᶜ
  have hp : IsOpen P := (hq _ hU.isClosed_compl).isOpen_compl
  have hq' : IsOpen Q := (hq _ hV.isClosed_compl).isOpen_compl
  have ha : a ∈ P := by
    rintro ⟨z,hz,hza⟩
    exact hz (hAU hza)
  have hb : b ∈ Q := by
    rintro ⟨z,hz,hzb⟩
    exact hz (hBV hzb)
  refine ⟨P,Q,hp,hq',ha,hb, ?_⟩
  rw [disjoint_left]
  intro y hyP hyQ
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
  apply disjoint_left.mp hUV
  · by_contra hz
    exact hyP ⟨z,hz,rfl⟩
  · by_contra hz
    exact hyQ ⟨z,hz,rfl⟩

/-- Math Workspace anchor: h-cdd088dc14438ce7
Identifying remainder points only gives an actual compact Hausdorff
quotient, and the original source embeds openly and densely. -/
theorem remainderQuotient_compactification {X K : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {e : X → K} (he : IsDenseEmbedding e) {r : Setoid (↥(range e)ᶜ)}
    (hr : IsClosed {p : (↥(range e)ᶜ) × (↥(range e)ᶜ) | r.r p.1 p.2}) :
    let s := remainderSetoid (range e) r
    T2Space (Quotient s) ∧ CompactSpace (Quotient s) ∧
      IsOpenEmbedding ((Quotient.mk s) ∘ e) ∧ IsDenseEmbedding ((Quotient.mk s) ∘ e) := by
  dsimp only
  let s := remainderSetoid (range e) r
  let q : K → Quotient s := Quotient.mk s
  have hq : Continuous q := continuous_quot_mk
  have hE := locallyCompact_dense_isOpenEmbedding he
  have hs : IsClosed {p : K × K | s.r p.1 p.2} := remainderSetoid_isClosed hE.isOpen_range hr
  have hqi : Injective (q ∘ e) := by
    intro x y h
    exact he.isEmbedding.injective (remainderSetoid_eq_of_mem (mem_range_self x) (Quotient.exact h))
  have hqo : IsOpenMap (q ∘ e) := by
    intro U hU
    have hsat : q ⁻¹' (q '' (e '' U)) = e '' U := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩
        have hxz := remainderSetoid_eq_of_mem (mem_range_self x) (Quotient.exact heq)
        exact ⟨x,hx,hxz⟩
      · intro hz
        exact ⟨z,hz,rfl⟩
    rw [image_comp]
    apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
    change IsOpen (q ⁻¹' (q '' (e '' U)))
    rw [hsat]
    exact hE.isOpenMap U hU
  have hoe : IsOpenEmbedding (q ∘ e) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.comp he.continuous) hqi hqo
  have hd : DenseRange (q ∘ e) := Quotient.mk_surjective.denseRange.comp he.dense hq
  exact ⟨closedRelation_quotient_t2 hs, inferInstance, hoe, ⟨⟨hoe.isEmbedding.isInducing, hd⟩, hoe.isEmbedding.injective⟩⟩

end MathLibrary.Topology.RemainderQuotientCompactification
