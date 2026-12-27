import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of the nonempty compact hyperspace

Finite nonempty compact sets lie in a common connected component, which is
closed. A finite net inside each compact set then proves density.
-/

open Set Filter Topology TopologicalSpace Metric

namespace MathLibrary.Topology.HyperspaceConnectedness

variable {X : Type*} [MetricSpace X]

private theorem dense_finite_compacts :
    Dense {K : NonemptyCompacts X | (K : Set X).Finite} := by
  intro A
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, hsA, hsfin, hcover⟩ := A.isCompact.finite_cover_balls (half_pos hε)
  obtain ⟨a, ha⟩ := A.nonempty
  obtain ⟨b, hb, _⟩ := Set.mem_iUnion₂.mp (hcover ha)
  let B : NonemptyCompacts X := ⟨⟨s, hsfin.isCompact⟩, ⟨b, hb⟩⟩
  refine ⟨B, hsfin, ?_⟩
  rw [NonemptyCompacts.dist_eq]
  have hadd : hausdorffDist (A : Set X) (B : Set X) ≤ ε / 2 := by
    apply hausdorffDist_le_of_mem_dist (le_of_lt (half_pos hε))
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact ⟨y, hy, le_of_lt hxy⟩
    · intro y hy
      exact ⟨y, hsA hy, by simpa only [dist_self] using le_of_lt (half_pos hε)⟩
  exact hadd.trans_lt (half_lt_self hε)

private theorem singleton_compacts_mem_component [ConnectedSpace X] (x₀ : X) (x : X) :
    ({x} : NonemptyCompacts X) ∈ connectedComponent ({x₀} : NonemptyCompacts X) :=
  (isConnected_range NonemptyCompacts.isometry_singleton.continuous)
    |>.subset_connectedComponent ⟨x₀, rfl⟩ ⟨x, rfl⟩

private theorem sup_mem_component (x₀ : X) {A B : NonemptyCompacts X}
    (hA : A ∈ connectedComponent ({x₀} : NonemptyCompacts X))
    (hB : B ∈ connectedComponent ({x₀} : NonemptyCompacts X)) :
    A ⊔ B ∈ connectedComponent ({x₀} : NonemptyCompacts X) := by
  let O : NonemptyCompacts X := {x₀}
  let C : Set (NonemptyCompacts X) := connectedComponent O
  have hC : IsConnected C := isConnected_connectedComponent
  let g : NonemptyCompacts X × NonemptyCompacts X → NonemptyCompacts X :=
    fun p => p.1 ⊔ p.2
  have hg : Continuous g := NonemptyCompacts.lipschitz_sup.continuous
  have hI : IsConnected (g '' (C ×ˢ C)) := (hC.prod hC).image g hg.continuousOn
  apply hI.subset_connectedComponent
  · exact ⟨(O,O), ⟨mem_connectedComponent,mem_connectedComponent⟩, sup_idem O⟩
  · exact ⟨(A,B), ⟨hA,hB⟩, rfl⟩

private theorem finite_mem_component [ConnectedSpace X] (x₀ : X)
    (K : NonemptyCompacts X) (hf : (K : Set X).Finite) :
    K ∈ connectedComponent ({x₀} : NonemptyCompacts X) := by
  have aux : ∀ (s : Set X), s.Finite → ∀ L : NonemptyCompacts X, (L : Set X) = s →
      L ∈ connectedComponent ({x₀} : NonemptyCompacts X) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      intro L hL
      exact (L.nonempty.ne_empty hL).elim
    | @insert a s ha hs ih =>
      intro L hL
      by_cases hne : s.Nonempty
      · let K' : NonemptyCompacts X := ⟨⟨s, hs.isCompact⟩, hne⟩
        have he : L = ({a} : NonemptyCompacts X) ⊔ K' := by
          apply NonemptyCompacts.ext
          rw [NonemptyCompacts.coe_sup, hL]
          rfl
        rw [he]
        exact sup_mem_component x₀ (singleton_compacts_mem_component x₀ a) (ih K' rfl)
      · have hz := Set.not_nonempty_iff_eq_empty.mp hne
        have he : L = ({a} : NonemptyCompacts X) := by
          apply NonemptyCompacts.ext
          rw [hL, hz]
          ext x
          simp
        rw [he]
        exact singleton_compacts_mem_component x₀ a
  exact aux _ hf K rfl

private theorem connectedSpace_compacts [ConnectedSpace X] :
    ConnectedSpace (NonemptyCompacts X) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨({x₀} : NonemptyCompacts X), eq_univ_of_univ_subset ?_⟩
  intro K _
  have hsub : {A : NonemptyCompacts X | (A : Set X).Finite} ⊆
      connectedComponent ({x₀} : NonemptyCompacts X) := fun A hA => finite_mem_component x₀ A hA
  exact (isClosed_connectedComponent.closure_subset_iff.mpr hsub) (dense_finite_compacts K)

/-- Math Workspace anchor: h-827923dcad380675
A nonempty metric space is connected exactly when its Hausdorff hyperspace of
nonempty compact subsets is connected. This includes compact ambient spaces. -/
theorem connectedSpace_nonemptyCompacts_iff [Nonempty X] :
    ConnectedSpace (NonemptyCompacts X) ↔ ConnectedSpace X := by
  constructor
  · intro h
    letI := h
    refine connectedSpace_iff_clopen.mpr ⟨inferInstance, ?_⟩
    intro U hU
    let V : Set (NonemptyCompacts X) := {K | (K : Set X) ⊆ U}
    have hV : IsClopen V :=
      ⟨NonemptyCompacts.isClosed_subsets_of_isClosed hU.isClosed,
        NonemptyCompacts.isOpen_subsets_of_isOpen hU.isOpen⟩
    have hsing (x : X) : ({x} : NonemptyCompacts X) ∈ V ↔ x ∈ U := by
      change ({x} : Set X) ⊆ U ↔ x ∈ U
      simp
    rcases isClopen_iff.mp hV with he | hu
    · left
      ext x
      simp only [← hsing x, he, Set.mem_empty_iff_false]
    · right
      ext x
      simp only [← hsing x, hu, Set.mem_univ]
  · intro h
    letI := h
    exact connectedSpace_compacts

end MathLibrary.Topology.HyperspaceConnectedness
