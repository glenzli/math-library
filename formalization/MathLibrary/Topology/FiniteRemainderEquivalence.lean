import Mathlib.Data.Set.SymmDiff
import Mathlib.Topology.Homeomorph.Lemmas
import MathLibrary.Topology.FiniteRemainderSectors

/-!
# Finite-remainder sector compactifications agree exactly up to compact changes
-/

open Set Filter Topology TopologicalSpace Function
open scoped symmDiff
open MathLibrary.Topology.FiniteRemainderSectors

namespace MathLibrary.Topology.FiniteRemainderEquivalence

variable {X I J : Type*} [TopologicalSpace X]
    {U : I → Set X} {V : J → Set X}

/-- A label matching whose paired sectors differ only in compact subsets
of the original space. -/
def CompactMatching (U : I → Set X) (V : J → Set X) (p : I ≃ J) : Prop :=
  ∀ i, ∃ K : Set X, IsCompact K ∧ U i ∆ V (p i) ⊆ K

/-- Math Workspace anchor: h-5b6c1cac3ca61ddb
A compact-change matching induces a source-preserving homeomorphism
of the actual finite-remainder compactifications with the prescribed
matching on the new points. -/
theorem matching_homeomorph [T2Space X] [LocallyCompactSpace X] [Finite I] [Finite J]
    (hU : IsExteriorPartition U) (hV : IsExteriorPartition V)
    (p : I ≃ J) (hp : CompactMatching U V p) :
    ∃ H : SectorSpace U ≃ₜ SectorSpace V,
      (∀ x, H (old U x) = old V x) ∧ ∀ i, H (endpoint U i) = endpoint V (p i) := by
  classical
  let E : SectorSpace U ≃ SectorSpace V := Equiv.sumCongr (Equiv.refl X) p
  have hc : Continuous E := by
    refine continuous_def.mpr fun O hO => (open_iff _).mpr ⟨((open_iff O).mp hO).1,?_⟩
    intro i hi
    change endpoint V (p i) ∈ O at hi
    obtain ⟨K,hK,hKO⟩ := ((open_iff O).mp hO).2 (p i) hi
    obtain ⟨L,hL,hLD⟩ := hp i
    refine ⟨K ∪ L,hK.union hL,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hxV : x ∈ V (p i) := by
      by_contra hn
      exact hx.2 (Or.inr (hLD (mem_symmDiff.mpr (Or.inl ⟨hx.1,hn⟩))))
    exact hKO ⟨x,⟨hxV,fun hh => hx.2 (Or.inl hh)⟩,rfl⟩
  letI : CompactSpace (SectorSpace U) := (sector_compactification hU).1
  letI : T2Space (SectorSpace V) := (sector_compactification hV).2.1
  let H := Continuous.homeoOfEquivCompactToT2 (f := E) hc
  exact ⟨H,fun _ => rfl,fun _ => rfl⟩

private theorem label_match {H : SectorSpace U ≃ₜ SectorSpace V}
    (hH : ∀ x, H (old U x) = old V x) :
    ∃ p : I ≃ J, ∀ i, H (endpoint U i) = endpoint V (p i) := by
  classical
  have h (i : I) : ∃ j, H (endpoint U i) = endpoint V j := by
    rcases old_or_endpoint (H (endpoint U i)) with ⟨x,hx⟩ | ⟨j,hj⟩
    · have he : H (old U x) = H (endpoint U i) := (hH x).trans hx
      exact (old_ne_endpoint U x i (H.injective he)).elim
    · exact ⟨j,hj.symm⟩
  choose q hq using h
  have hi : Injective q := by
    intro i j hij
    apply endpoint_injective U
    apply H.injective
    rw [hq,hq,hij]
  have hs : Surjective q := by
    intro j
    rcases old_or_endpoint (H.symm (endpoint V j)) with ⟨x,hx⟩ | ⟨i,hi⟩
    · have he := congrArg H hx
      rw [H.apply_symm_apply,hH] at he
      exact (old_ne_endpoint V x j he).elim
    · have he := congrArg H hi
      rw [H.apply_symm_apply,hq] at he
      exact ⟨i,endpoint_injective V he⟩
  exact ⟨Equiv.ofBijective q ⟨hi,hs⟩,hq⟩

private theorem one_sided_compact [T2Space X]
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ j, IsOpen (V j))
    {H : SectorSpace U → SectorSpace V} (hH : Continuous H)
    (hold : ∀ x, H (old U x) = old V x)
    {i : I} {j : J} (hij : H (endpoint U i) = endpoint V j) :
    ∃ K : Set X, IsCompact K ∧ U i \ V j ⊆ K := by
  have ho := (basic_isOpen hV j isCompact_empty).preimage hH
  have hm : endpoint U i ∈ H ⁻¹' basic V j ∅ := by
    change H (endpoint U i) ∈ basic V j ∅
    rw [hij]
    exact endpoint_mem_basic j ∅
  obtain ⟨K,hK,hsub⟩ := (endpoint_hasBasis hU i).mem_iff.mp (ho.mem_nhds hm)
  refine ⟨K,hK,?_⟩
  intro x hx
  by_contra hn
  have hz := hsub (old_mem_basic.mpr ⟨hx.1,hn⟩)
  change H (old U x) ∈ basic V j ∅ at hz
  rw [hold] at hz
  exact hx.2 (old_mem_basic.mp hz).1

/-- Math Workspace anchor: h-5b6c1cac3ca61ddb
Every source-preserving homeomorphism induces a bijective label matching
under which the paired sectors differ by subsets of compact sets. -/
theorem homeomorph_matching [T2Space X] (hU : IsExteriorPartition U)
    (hV : IsExteriorPartition V) (H : SectorSpace U ≃ₜ SectorSpace V)
    (hH : ∀ x, H (old U x) = old V x) :
    ∃ p : I ≃ J, (∀ i, H (endpoint U i) = endpoint V (p i)) ∧ CompactMatching U V p := by
  obtain ⟨p,hp⟩ := label_match hH
  refine ⟨p,hp,?_⟩
  intro i
  obtain ⟨K,hK,hsub⟩ := one_sided_compact hU.isOpen hV.isOpen H.continuous hH (hp i)
  have hi : H.symm (endpoint V (p i)) = endpoint U i := by
    rw [← hp i,H.symm_apply_apply]
  have hold (x : X) : H.symm (old V x) = old U x := by
    rw [← hH x,H.symm_apply_apply]
  obtain ⟨L,hL,hsub'⟩ := one_sided_compact hV.isOpen hU.isOpen H.symm.continuous hold hi
  refine ⟨K ∪ L,hK.union hL,?_⟩
  rw [Set.symmDiff_def]
  exact union_subset_union hsub hsub'

/-- Math Workspace anchor: h-5b6c1cac3ca61ddb
The actual source-preserving homeomorphism type is exactly characterized
by a bijection of remainder labels and compact symmetric differences. -/
theorem sector_equivalent_iff [T2Space X] [LocallyCompactSpace X] [Finite I] [Finite J]
    (hU : IsExteriorPartition U) (hV : IsExteriorPartition V) :
    (∃ H : SectorSpace U ≃ₜ SectorSpace V, ∀ x, H (old U x) = old V x) ↔
      ∃ p : I ≃ J, CompactMatching U V p := by
  constructor
  · rintro ⟨H,hH⟩
    obtain ⟨p,_,hp⟩ := homeomorph_matching hU hV H hH
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    obtain ⟨H,hH,_⟩ := matching_homeomorph hU hV p hp
    exact ⟨H,hH⟩

/-- Math Workspace anchor: h-5b6c1cac3ca61ddb
The bijection in the criterion forces the equality of the finite numbers
of remainder points. -/
theorem sector_equivalent_same_card [Finite I] [Finite J]
    (h : ∃ H : SectorSpace U ≃ₜ SectorSpace V, ∀ x, H (old U x) = old V x) :
    Nat.card I = Nat.card J := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨p,_⟩ := label_match hH
  exact Nat.card_congr p

end MathLibrary.Topology.FiniteRemainderEquivalence
