import MathLibrary.Combinatorics.NormalizedMatching.Transport.UniformTransport
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Finite bipartite matching and vertex cover

Add enough universal dummy right vertices to meet all Hall inequalities.
A set maximizing the original neighborhood deficit gives a cover and the
restriction of a Hall injection gives a matching of the same size.
-/

namespace MathLibrary.Combinatorics.ChainDecompositions

open MathLibrary.Combinatorics.NormalizedMatching (neighbors mem_neighbors)

universe u v

variable {L : Type u} {R : Type v}

/-- A finite set of edges with distinct endpoints on each side. -/
structure BipartiteMatching (E : L → R → Prop) where
  edges : Finset (L × R)
  supported : ∀ {x y}, (x, y) ∈ edges → E x y
  unique_right : ∀ {x y z}, (x, y) ∈ edges → (x, z) ∈ edges → y = z
  unique_left : ∀ {x y z}, (x, z) ∈ edges → (y, z) ∈ edges → x = y

/-- A cover includes at least one endpoint of every edge. -/
structure BipartiteCover (E : L → R → Prop) where
  left : Finset L
  right : Finset R
  covers : ∀ {x y}, E x y → x ∈ left ∨ y ∈ right

variable {E : L → R → Prop}

namespace BipartiteCover

/-- The two sides are disjoint when counting selected vertices. -/
def size (C : BipartiteCover E) : ℕ := C.left.card + C.right.card

private noncomputable def selectedEndpoint (C : BipartiteCover E) (M : BipartiteMatching E)
    (e : M.edges) : C.left ⊕ C.right := by
  classical
  exact if h : e.val.1 ∈ C.left then .inl ⟨e.val.1, h⟩
    else .inr ⟨e.val.2, (C.covers (M.supported e.property)).resolve_left h⟩

private theorem selectedEndpoint_injective (C : BipartiteCover E) (M : BipartiteMatching E) :
    Function.Injective (C.selectedEndpoint M) := by
  classical
  intro e f same
  by_cases he : e.val.1 ∈ C.left <;> by_cases hf : f.val.1 ∈ C.left
  · have h : e.val.1 = f.val.1 := by simpa [selectedEndpoint, he, hf] using same
    have converted : (e.val.1, f.val.2) ∈ M.edges := h.symm ▸ f.property
    exact Subtype.ext (Prod.ext h (M.unique_right e.property converted))
  · simp [selectedEndpoint, he, hf] at same
  · simp [selectedEndpoint, he, hf] at same
  · have h : e.val.2 = f.val.2 := by simpa [selectedEndpoint, he, hf] using same
    have converted : (f.val.1, e.val.2) ∈ M.edges := h.symm ▸ f.property
    exact Subtype.ext (Prod.ext (M.unique_left e.property converted) h)

/-- Distinct matched edges choose distinct endpoints of any cover. -/
theorem matching_le_cover (C : BipartiteCover E) (M : BipartiteMatching E) :
    M.edges.card ≤ C.size := by
  simpa only [Fintype.card_coe, Fintype.card_sum, size] using
    Fintype.card_le_of_injective (C.selectedEndpoint M) (C.selectedEndpoint_injective M)

end BipartiteCover

section Finite

variable [Fintype L] [Fintype R]

/-- For `x`, keep the original neighbors and add `d` right vertices adjacent to every left vertex. -/
noncomputable def augmentedOptions (E : L → R → Prop) (d : ℕ) (x : L) : Finset (R ⊕ Fin d) := by
  classical
  exact (Finset.univ.filter (E x)).disjSum Finset.univ

omit [Fintype L] in
private theorem augmented_neighborhood [DecidableEq R] (d : ℕ) {S : Finset L} (nonempty : S.Nonempty) :
    S.biUnion (augmentedOptions E d) = (neighbors E S).disjSum (Finset.univ : Finset (Fin d)) := by
  classical
  ext y
  cases y with
  | inl y => simp [Finset.mem_biUnion, augmentedOptions, mem_neighbors]
  | inr j =>
    obtain ⟨x, hx⟩ := nonempty
    have right : Sum.inr j ∈ augmentedOptions E d x := by simp [augmentedOptions]
    exact ⟨fun _ => Finset.inr_mem_disjSum.mpr (Finset.mem_univ _),
      fun _ => Finset.mem_biUnion.mpr ⟨x, hx, right⟩⟩

/-- The augmented graph satisfies Hall's condition when `d` bounds every deficit. -/
theorem exists_augmented_injection {d : ℕ}
    (bound : ∀ S : Finset L, S.card - (neighbors E S).card ≤ d) :
    ∃ f : L → R ⊕ Fin d, Function.Injective f ∧ ∀ x, f x ∈ augmentedOptions E d x := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' _).1
  intro S
  rcases S.eq_empty_or_nonempty with equal | nonempty
  · simp [equal]
  · rw [augmented_neighborhood (E := E) d nonempty, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    have h := bound S
    omega

private noncomputable def originalMatching {d : ℕ} (f : L → R ⊕ Fin d) (injective : Function.Injective f)
    (allowed : ∀ x, f x ∈ augmentedOptions E d x) : BipartiteMatching E := by
  classical
  let edges := Finset.univ.filter (fun e : L × R => f e.1 = Sum.inl e.2)
  have edge_eq {x y} (edge : (x, y) ∈ edges) : f x = Sum.inl y := (Finset.mem_filter.mp edge).2
  refine { edges := edges, supported := ?_, unique_right := ?_, unique_left := ?_ }
  · intro x y edge
    simpa [edge_eq edge, augmentedOptions] using allowed x
  · intro x y z first next
    exact Sum.inl.inj ((edge_eq first).symm.trans (edge_eq next))
  · intro x y z first next
    exact injective ((edge_eq first).trans (edge_eq next).symm)

private theorem original_matching_card {d : ℕ} (f : L → R ⊕ Fin d) (injective : Function.Injective f)
    (allowed : ∀ x, f x ∈ augmentedOptions E d x) :
    Fintype.card L ≤ (originalMatching f injective allowed).edges.card + d := by
  classical
  let M := originalMatching f injective allowed
  let encode (x : L) : M.edges ⊕ Fin d :=
    match h : f x with
    | .inl y => .inl ⟨(x, y), by simp [M, originalMatching, h]⟩
    | .inr j => .inr j
  have recovers (x : L) : Sum.map (fun e : M.edges => e.val.2) id (encode x) = f x := by
    unfold encode
    split <;> simp_all
  have inj : Function.Injective encode := by
    intro x y equal
    apply injective
    rw [← recovers x, ← recovers y, equal]
  simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, M] using Fintype.card_le_of_injective encode inj

/-- Cover the remaining left vertices and the whole neighborhood of the selected left set. -/
noncomputable def coverFromLeft (E : L → R → Prop) (S : Finset L) : BipartiteCover E := by
  classical
  refine ⟨Finset.univ \ S, neighbors E S, ?_⟩
  intro x y edge
  by_cases member : x ∈ S
  · exact Or.inr ((mem_neighbors E).2 ⟨x, member, edge⟩)
  · exact Or.inl (by simp [member])

private theorem maximum_deficit (E : L → R → Prop) :
    ∃ S : Finset L, (neighbors E S).card ≤ S.card ∧
      ∀ T : Finset L, T.card - (neighbors E T).card ≤ S.card - (neighbors E S).card := by
  classical
  let admissible := (Finset.univ : Finset (Finset L)).filter (fun S => (neighbors E S).card ≤ S.card)
  let deficit (S : Finset L) := S.card - (neighbors E S).card
  let deficits := admissible.image deficit
  have empty : ∅ ∈ admissible := by simp [admissible, neighbors]
  have nonempty : deficits.Nonempty := ⟨deficit ∅, Finset.mem_image.mpr ⟨∅, empty, rfl⟩⟩
  obtain ⟨S, selected, maximal⟩ := Finset.mem_image.mp (deficits.max'_mem nonempty)
  refine ⟨S, (Finset.mem_filter.mp selected).2, ?_⟩
  intro T
  by_cases fits : (neighbors E T).card ≤ T.card
  · have member : T ∈ admissible := by simp [admissible, fits]
    have inDeficits : deficit T ∈ deficits := Finset.mem_image.mpr ⟨T, member, rfl⟩
    exact (deficits.le_max' _ inDeficits).trans_eq maximal.symm
  · have emptyDeficit : T.card - (neighbors E T).card = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [emptyDeficit]

/-- Kőnig's theorem: a maximum matching and a minimum vertex cover have the same size. -/
theorem konig_matching_cover (E : L → R → Prop) :
    ∃ M : BipartiteMatching E, ∃ C : BipartiteCover E, M.edges.card = C.size ∧
      (∀ M' : BipartiteMatching E, M'.edges.card ≤ M.edges.card) ∧
      (∀ C' : BipartiteCover E, C.size ≤ C'.size) := by
  classical
  obtain ⟨S, fits, bound⟩ := maximum_deficit E
  let d := S.card - (neighbors E S).card
  obtain ⟨f, injective, allowed⟩ := exists_augmented_injection (d := d) bound
  let M := originalMatching f injective allowed
  let C := coverFromLeft E S
  have hCover : C.size + d = Fintype.card L := by
    have sizes := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at sizes
    change (Finset.univ \ S).card + (neighbors E S).card + (S.card - (neighbors E S).card) = _
    omega
  have hMatch : Fintype.card L ≤ M.edges.card + d := original_matching_card f injective allowed
  have lower : C.size ≤ M.edges.card := by omega
  have same := le_antisymm (C.matching_le_cover M) lower
  exact ⟨M, C, same, fun other => (C.matching_le_cover other).trans_eq same.symm,
    fun other => same.symm.le.trans (other.matching_le_cover M)⟩

end Finite

end MathLibrary.Combinatorics.ChainDecompositions
