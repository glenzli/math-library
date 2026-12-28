import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Bases
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Topology TopologicalSpace Function Cardinal

namespace MathLibrary.Topology.PerfectImageBasis

universe u v
variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- Largest set of target points whose entire fibers lie in U. -/
def saturatedCore (f : E → B) (U : Set E) : Set B :=
  (f '' Uᶜ)ᶜ

omit [TopologicalSpace E] [TopologicalSpace B] in
@[simp] theorem mem_saturatedCore_iff (f : E → B) (U : Set E) (b : B) :
    b ∈ saturatedCore f U ↔ f ⁻¹' {b} ⊆ U := by
  simp only [saturatedCore, mem_compl_iff, mem_image, subset_def, mem_preimage,
    mem_singleton_iff]
  constructor
  · intro h x hx
    by_contra hxu
    exact h ⟨x,hxu,hx⟩
  · intro h ⟨x,hxu,hx⟩
    exact hxu (h x hx)

theorem saturatedCore_isOpen (f : E → B) (hcl : IsClosedMap f) {U : Set E}
    (hU : IsOpen U) : IsOpen (saturatedCore f U) :=
  (hcl _ hU.isClosed_compl).isOpen_compl

omit [TopologicalSpace E] [TopologicalSpace B] in
theorem preimage_saturatedCore_subset (f : E → B) (U : Set E) :
    f ⁻¹' saturatedCore f U ⊆ U := by
  intro x hx
  exact ((mem_saturatedCore_iff f U (f x)).mp hx) rfl

omit [TopologicalSpace E] [TopologicalSpace B] in
private theorem saturatedCore_subset_of_le_preimage (f : E → B) (hs : Surjective f)
    {U : Set E} {O : Set B} (hU : U ⊆ f ⁻¹' O) : saturatedCore f U ⊆ O := by
  intro b hb
  obtain ⟨x,hx⟩ := hs b
  have hxu := (mem_saturatedCore_iff f U b).mp hb (show x ∈ f ⁻¹' {b} from hx)
  simpa only [mem_preimage,hx] using hU hxu

/-- The literal finite union of actual source basis members. -/
def finiteUnion {A : Set (Set E)} (T : Finset A) : Set E :=
  ⋃ U ∈ T, (U : Set E)

/-- The basis obtained by applying W to every finite union of actual source
basis members, not an arbitrary unrelated choice of target basis. -/
def imageBasis (f : E → B) (A : Set (Set E)) : Set (Set B) :=
  range (fun T : Finset A => saturatedCore f (finiteUnion T))

/-- Math Workspace anchor: h-22281067c4d0a3f9
A closed continuous surjection with compact fibers carries any topological
basis to the explicitly saturated family of finite unions. -/
theorem isTopologicalBasis_imageBasis (f : E → B) (hp : IsProperMap f)
    (hs : Surjective f) {A : Set (Set E)} (hA : IsTopologicalBasis A) :
    IsTopologicalBasis (imageBasis f A) := by
  classical
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro W ⟨T,rfl⟩
    exact saturatedCore_isOpen f hp.isClosedMap (isOpen_biUnion fun U _ => hA.isOpen U.property)
  · intro b O hb hO
    let A' := {U : A // (U : Set E) ⊆ f ⁻¹' O}
    have hcover : f ⁻¹' {b} ⊆ ⋃ U : A', ((U.val : A) : Set E) := by
      intro x hx
      have hfx : f x = b := hx
      have hxo : x ∈ f ⁻¹' O := by simpa only [mem_preimage,hfx] using hb
      obtain ⟨U,hU,hxU,hsub⟩ := hA.exists_subset_of_mem_open hxo (hO.preimage hp.continuous)
      exact mem_iUnion.mpr ⟨⟨⟨U,hU⟩,hsub⟩,hxU⟩
    obtain ⟨T,hT⟩ := (hp.isCompact_preimage isCompact_singleton : IsCompact (f ⁻¹' {b})).elim_finite_subcover
      (fun U : A' => ((U.val : A) : Set E))
      (fun U => hA.isOpen U.val.property) hcover
    let S : Finset A := T.map ⟨Subtype.val,Subtype.val_injective⟩
    have hSub : f ⁻¹' {b} ⊆ finiteUnion S := by
      intro x hx
      obtain ⟨U,hU,hxU⟩ := mem_iUnion₂.mp (hT hx)
      exact mem_iUnion₂.mpr ⟨U.val,Finset.mem_map.mpr ⟨U,hU,rfl⟩,hxU⟩
    have hPre : finiteUnion S ⊆ f ⁻¹' O := by
      intro x hx
      obtain ⟨U,hU,hxU⟩ := mem_iUnion₂.mp hx
      obtain ⟨V,_,hVU⟩ := Finset.mem_map.mp hU
      rw [← hVU] at hxU
      exact V.property hxU
    exact ⟨saturatedCore f (finiteUnion S),mem_range_self S,
      (mem_saturatedCore_iff f _ _).mpr hSub,
      saturatedCore_subset_of_le_preimage f hs hPre⟩

omit [TopologicalSpace E] [TopologicalSpace B] in
/-- Math Workspace anchor: h-22281067c4d0a3f9
The textbook cardinal bound holds for the very same finite-union basis,
including when the original basis is finite. Cardinal lifts compare
independently universe-polymorphic spaces. -/
theorem imageBasis_cardinal (f : E → B) (A : Set (Set E))
    (κ : Cardinal.{max u v}) (hκ : ℵ₀ ≤ κ) (hA : Cardinal.lift.{v} #A ≤ κ) :
    Cardinal.lift.{u} #(imageBasis f A) ≤ κ := by
  classical
  have hfin : #(Finset A) ≤ max ℵ₀ #A :=
    (mk_le_of_surjective List.toFinset_surjective).trans (mk_list_le_max A)
  have hfin' : Cardinal.lift.{v} #(Finset A) ≤ κ := by
    have h : Cardinal.lift.{v} #(Finset A) ≤ Cardinal.lift.{v} (max ℵ₀ #A) :=
      Cardinal.lift_le.mpr hfin
    rw [lift_max,lift_aleph0] at h
    exact h.trans (max_le hκ hA)
  exact (mk_range_le_lift (f := fun T : Finset A => saturatedCore f (finiteUnion T))).trans hfin'

/-- Math Workspace anchor: h-22281067c4d0a3f9
A perfect image has a basis bounded by the same infinite cardinal. -/
theorem exists_basis_cardinal (f : E → B) (hc : Continuous f) (hcl : IsClosedMap f)
    (hs : Surjective f) (hK : ∀ b : B, IsCompact (f ⁻¹' {b}))
    {A : Set (Set E)} (hA : IsTopologicalBasis A)
    (κ : Cardinal.{max u v}) (hκ : ℵ₀ ≤ κ) (hcard : Cardinal.lift.{v} #A ≤ κ) :
    ∃ C : Set (Set B), IsTopologicalBasis C ∧ Cardinal.lift.{u} #C ≤ κ := by
  have hp := isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc,hcl,hK⟩
  exact ⟨imageBasis f A, isTopologicalBasis_imageBasis f hp hs hA,
    imageBasis_cardinal f A κ hκ hcard⟩

/-- Math Workspace anchor: h-22281067c4d0a3f9
Second countability is preserved by a perfect surjection. -/
theorem secondCountable_of_perfect [SecondCountableTopology E] (f : E → B)
    (hp : IsProperMap f) (hs : Surjective f) : SecondCountableTopology B := by
  let A := countableBasis E
  haveI : Countable A := (countable_countableBasis E).to_subtype
  have hc : (imageBasis f A).Countable := countable_range _
  exact ⟨⟨imageBasis f A,hc,
    (isTopologicalBasis_imageBasis f hp hs (isBasis_countableBasis E)).eq_generateFrom⟩⟩

end MathLibrary.Topology.PerfectImageBasis
