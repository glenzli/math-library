import MathLibrary.Topology.SimplicialPrism.Orientation
import MathLibrary.Topology.SimplicialPrism.WordExpansion
import MathLibrary.Topology.Rips.Filtration

/-!
# The normalized prism stays in the target simplicial complex
-/

namespace MathLibrary.Topology.SimplicialPrism

variable {V W : Type*}

/-- The empty word represents the augmentation; every other word must use a face. -/
def supportedWord [DecidableEq V] (K : PreAbstractSimplicialComplex V) (xs : List V) : Prop :=
  xs = [] ∨ xs.toFinset ∈ K.faces

theorem supportedWord_sublist [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    {xs ys : List V} (hx : supportedWord K xs) (hy : List.Sublist ys xs) :
    supportedWord K ys := by
  by_cases hn : ys = []
  · exact Or.inl hn
  · have hs : ys.toFinset ⊆ xs.toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr (hy.subset (List.mem_toFinset.mp hv))
    have nx : xs ≠ [] := by
      intro n
      subst xs
      exact hn (by simpa using hy)
    exact Or.inr ((K.isRelLowerSet_faces (hx.resolve_left nx)).2 hs
      ((List.toFinset_nonempty_iff ys).2 hn))

/-- The normalized chains of a prescribed word length supported on faces of the complex. -/
def orientedFaceChains [DecidableEq V] (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    AddSubgroup (OrientedChains V) :=
  AddSubgroup.closure {c | ∃ xs : List V, xs.length = m ∧ supportedWord K xs ∧ normalize (word xs) = c}

private theorem oriented_word_in_faces [DecidableEq V] (K : PreAbstractSimplicialComplex V) (m : ℕ)
    {xs : List V} (size : xs.length = m) (support : supportedWord K xs) :
    normalize (word xs) ∈ orientedFaceChains K m :=
  AddSubgroup.subset_closure ⟨xs, size, support, rfl⟩

/-- The alternating face differential lowers the length while keeping simplex support. -/
theorem orientedBoundary_mem_faces [DecidableEq V] (K : PreAbstractSimplicialComplex V) (m : ℕ)
    {c : OrientedChains V} (hc : c ∈ orientedFaceChains K (m + 1)) :
    orientedBoundary c ∈ orientedFaceChains K m := by
  have respects : orientedFaceChains K (m + 1) ≤ (orientedFaceChains K m).comap orientedBoundary := by
    apply (AddSubgroup.closure_le _).2
    rintro c ⟨xs, size, support, rfl⟩
    change orientedBoundary (normalize (word xs)) ∈ orientedFaceChains K m
    rw [orientedBoundary_normalize, boundary_word, boundaryOn_alternating, ← alternating_map normalize]
    apply alternating_mem
    intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hw
    obtain ⟨sub, smaller⟩ := faceWords_sublist_length hys
    exact oriented_word_in_faces K m (Nat.add_right_cancel (smaller.trans size))
      (supportedWord_sublist K support sub)
  exact respects hc

section Contiguous

variable [LinearOrder V] [DecidableEq W]
variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- The source chains have one increasing word for each oriented simplex. -/
def orderedFaceChains (K : PreAbstractSimplicialComplex V) (m : ℕ) : AddSubgroup (Chains V) :=
  AddSubgroup.closure {c | ∃ xs : List V,
    xs.length = m ∧ xs.Pairwise (· < ·) ∧ supportedWord K xs ∧ word xs = c}

private theorem ordered_word_in_faces (K : PreAbstractSimplicialComplex V) (m : ℕ)
    {xs : List V} (size : xs.length = m) (order : xs.Pairwise (· < ·)) (support : supportedWord K xs) :
    word xs ∈ orderedFaceChains K m :=
  AddSubgroup.subset_closure ⟨xs, size, order, support, rfl⟩

/-- The canonical increasing representatives are preserved by deleting vertices. -/
theorem boundary_mem_ordered_faces (m : ℕ) {c : Chains V} (hc : c ∈ orderedFaceChains K (m + 1)) :
    boundary c ∈ orderedFaceChains K m := by
  have respects : orderedFaceChains K (m + 1) ≤ (orderedFaceChains K m).comap boundary := by
    apply (AddSubgroup.closure_le _).2
    rintro c ⟨xs, size, order, support, rfl⟩
    change boundary (word xs) ∈ orderedFaceChains K m
    rw [boundary_word, boundaryOn_alternating]
    apply alternating_mem
    intro y hy
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hy
    obtain ⟨sub, smaller⟩ := faceWords_sublist_length hys
    exact ordered_word_in_faces K m (Nat.add_right_cancel (smaller.trans size))
      (order.sublist sub) (supportedWord_sublist K support sub)
  exact respects hc

/-- The union condition ensures that each summand of the prism is a target face word.

Math Workspace anchor: h-18bcd464a6bffbb1 -/
theorem prismWords_supports {f g : V → W} (contiguous : Rips.Contiguous K L f g)
    {xs : List V} (support : supportedWord K xs) {ys : List W}
    (term : ys ∈ prismWords f g xs) : supportedWord L ys := by
  have nx : xs ≠ [] := by
    intro h
    subst xs
    simp [prismWords] at term
  have ny : ys ≠ [] := by
    intro h
    have hsize := prismWords_term_length f g xs term
    simp [h] at hsize
  have union := contiguous xs.toFinset (support.resolve_left nx)
  have contained : ys.toFinset ⊆ xs.toFinset.image f ∪ xs.toFinset.image g := by
    intro v hv
    rcases prismWords_vertices f g xs term (List.mem_toFinset.mp hv) with hf | hg
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩)
  exact Or.inr ((L.isRelLowerSet_faces union).2 contained ((List.toFinset_nonempty_iff ys).2 ny))

/-- The normalized prism raises length by one and keeps the support in the target complex.

Math Workspace anchor: h-18bcd464a6bffbb1 -/
theorem prism_mem_faces {f g : V → W} (contiguous : Rips.Contiguous K L f g) (m : ℕ)
    {c : Chains V} (hc : c ∈ orderedFaceChains K m) :
    normalize (prism f g c) ∈ orientedFaceChains L (m + 1) := by
  have respects : orderedFaceChains K m ≤
      (orientedFaceChains L (m + 1)).comap (normalize.comp (prism f g)) := by
    apply (AddSubgroup.closure_le _).2
    rintro c ⟨xs, size, _, support, rfl⟩
    change normalize (prism f g (word xs)) ∈ orientedFaceChains L (m + 1)
    rw [prism_word, prismOn_alternating, ← alternating_map normalize]
    apply alternating_mem
    intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hw
    exact oriented_word_in_faces L (m + 1) ((prismWords_term_length f g xs hys).trans (congrArg (· + 1) size))
      (prismWords_supports contiguous support hys)
  exact respects hc

/-- A simplicial vertex map takes supported source chains into normalized target chains. -/
theorem vertex_map_mem_faces {f : V → W}
    (simplicial : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) (m : ℕ)
    {c : Chains V} (hc : c ∈ orderedFaceChains K m) :
    normalize (mapWord f c) ∈ orientedFaceChains L m := by
  have respects : orderedFaceChains K m ≤
      (orientedFaceChains L m).comap (normalize.comp (mapWord f)) := by
    apply (AddSubgroup.closure_le _).2
    rintro c ⟨xs, size, _, support, rfl⟩
    change normalize (mapWord f (word xs)) ∈ orientedFaceChains L m
    rw [mapWord_word]
    apply oriented_word_in_faces L m (by simpa using size)
    rcases support with h | hx
    · exact Or.inl (by simp [h])
    · right
      convert simplicial xs.toFinset hx using 1
      ext v
      simp [List.mem_map]
  exact respects hc

/-- The images of a source cycle under contiguous simplicial maps differ by the
boundary of an actual normalized target chain of the next degree. -/
theorem contiguous_cycles_differ_by_boundary {f g : V → W}
    (contiguous : Rips.Contiguous K L f g) (m : ℕ)
    {c : Chains V} (hc : c ∈ orderedFaceChains K m) (cycle : boundary c = 0) :
    ∃ p ∈ orientedFaceChains L (m + 1),
      orientedBoundary p = normalize (mapWord g c) - normalize (mapWord f c) := by
  refine ⟨normalize (prism f g c), prism_mem_faces contiguous m hc, ?_⟩
  simpa [cycle] using normalized_prism_chain_identity f g c

end Contiguous

end MathLibrary.Topology.SimplicialPrism
