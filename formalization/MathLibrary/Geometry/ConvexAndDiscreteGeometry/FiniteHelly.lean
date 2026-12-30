import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set

/--
In Euclidean dimension d, a finite convex family intersects if and only if every
subfamily of at most d + 1 members intersects.
Math Workspace anchor: h-2e5bf1ffa7f94595
-/
theorem finite_helly_euclidean {ι : Type*} {d : ℕ} {F : ι → Set (EuclideanSpace ℝ (Fin d))}
    {s : Finset ι} (hconv : ∀ i ∈ s, Convex ℝ (F i)) :
    (⋂ i ∈ s, F i).Nonempty ↔
      ∀ t ⊆ s, t.card ≤ d + 1 → (⋂ i ∈ t, F i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ t hts _
    exact ⟨x, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i (hts hi)⟩
  · intro h
    apply Convex.helly_theorem' hconv
    simpa using h

/--
An empty intersection of finitely many convex sets has a subfamily of at most
d + 1 members whose intersection is already empty.
Math Workspace anchor: h-2e5bf1ffa7f94595
-/
theorem finite_helly_empty_iff {ι : Type*} {d : ℕ} {F : ι → Set (EuclideanSpace ℝ (Fin d))}
    {s : Finset ι} (hconv : ∀ i ∈ s, Convex ℝ (F i)) :
    (⋂ i ∈ s, F i) = ∅ ↔ ∃ t ⊆ s, t.card ≤ d + 1 ∧ (⋂ i ∈ t, F i) = ∅ := by
  rw [← not_nonempty_iff_eq_empty, finite_helly_euclidean hconv]
  push Not
  rfl

/--
When the sets lie in a common affine subspace of direction dimension at most r,
the finite Helly bound is r + 1.
Math Workspace anchor: h-2e5bf1ffa7f94595
-/
theorem finite_helly_affineSubspace {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {F : ι → Set E} {s : Finset ι} (hs : s.Nonempty)
    {S : AffineSubspace ℝ E} {r : ℕ} (hS : Module.finrank ℝ S.direction ≤ r)
    (hcontain : ∀ i ∈ s, F i ⊆ S) (hconv : ∀ i ∈ s, Convex ℝ (F i)) :
    (⋂ i ∈ s, F i).Nonempty ↔
      ∀ t ⊆ s, t.card ≤ r + 1 → (⋂ i ∈ t, F i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ t hts _
    exact ⟨x, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i (hts hi)⟩
  · intro hsmall
    classical
    obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨a, ha⟩ := hsmall {i₀} (Finset.singleton_subset_iff.mpr hi₀) (by simp)
    have haS : a ∈ S := hcontain i₀ hi₀ (mem_iInter₂.mp ha i₀ (Finset.mem_singleton_self _))
    let shift : S.direction →ᵃ[ℝ] E := S.direction.subtype.toAffineMap + AffineMap.const ℝ _ a
    let G (i : ι) := shift ⁻¹' F i
    have hG (i : ι) (hi : i ∈ s) : Convex ℝ (G i) := (hconv i hi).affine_preimage shift
    have hGsmall (t : Finset ι) (hts : t ⊆ s) (htcard : t.card ≤ Module.finrank ℝ S.direction + 1) :
        (⋂ i ∈ t, G i).Nonempty := by
      obtain ht | ht := t.eq_empty_or_nonempty
      · subst t
        simp
      · obtain ⟨j, hj⟩ := ht
        obtain ⟨y, hy⟩ := hsmall t hts (htcard.trans (Nat.add_le_add_right hS 1))
        have hyS : y ∈ S := hcontain j (hts hj) (mem_iInter₂.mp hy j hj)
        let w : S.direction := ⟨y - a, AffineSubspace.vsub_mem_direction hyS haS⟩
        have hshift : shift w = y := sub_add_cancel y a
        refine ⟨w, mem_iInter₂.mpr ?_⟩
        intro i hi
        change shift w ∈ F i
        rw [hshift]
        exact mem_iInter₂.mp hy i hi
    obtain ⟨w, hw⟩ := Convex.helly_theorem' hG hGsmall
    exact ⟨shift w, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hw i hi⟩

/--
The same r + 1 bound applies to an empty-intersection certificate in the affine subspace.
Math Workspace anchor: h-2e5bf1ffa7f94595
-/
theorem finite_helly_affineSubspace_empty_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {F : ι → Set E} {s : Finset ι} (hs : s.Nonempty)
    {S : AffineSubspace ℝ E} {r : ℕ} (hS : Module.finrank ℝ S.direction ≤ r)
    (hcontain : ∀ i ∈ s, F i ⊆ S) (hconv : ∀ i ∈ s, Convex ℝ (F i)) :
    (⋂ i ∈ s, F i) = ∅ ↔ ∃ t ⊆ s, t.card ≤ r + 1 ∧ (⋂ i ∈ t, F i) = ∅ := by
  rw [← not_nonempty_iff_eq_empty, finite_helly_affineSubspace hs hS hcontain hconv]
  push Not
  rfl

/--
For a closed convex family with the small-subfamily intersection property, a compact
intersection of some finite subfamily suffices for the full intersection to be nonempty.
Math Workspace anchor: h-bb4c0cfe1fa4f08a
-/
theorem helly_of_compact_finite_intersection {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] (F : ι → Set E)
    (hconv : ∀ i, Convex ℝ (F i)) (hclosed : ∀ i, IsClosed (F i))
    (hsmall : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E + 1 → (⋂ i ∈ t, F i).Nonempty)
    (s : Finset ι) (hcompact : IsCompact (⋂ i ∈ s, F i)) :
    (⋂ i, F i).Nonempty := by
  classical
  refine (hcompact.inter_iInter_nonempty F hclosed ?_).mono inter_subset_right
  intro u
  have hfinite : (⋂ i ∈ s ∪ u, F i).Nonempty :=
    Convex.helly_theorem' (fun i _ => hconv i) (fun t _ ht => hsmall t ht)
  have hEq : (⋂ i ∈ s ∪ u, F i) = (⋂ i ∈ s, F i) ∩ ⋂ i ∈ u, F i := by
    ext x
    simp only [mem_iInter, Finset.mem_union, or_imp, forall_and, mem_inter_iff]
  exact hEq ▸ hfinite

/--
A single compact member gives the compact anchor for the closed convex family.
Math Workspace anchor: h-bb4c0cfe1fa4f08a
-/
theorem helly_of_compact_member {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] (F : ι → Set E)
    (hconv : ∀ i, Convex ℝ (F i)) (hclosed : ∀ i, IsClosed (F i))
    (hsmall : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E + 1 → (⋂ i ∈ t, F i).Nonempty)
    (i₀ : ι) (hcompact : IsCompact (F i₀)) : (⋂ i, F i).Nonempty := by
  apply helly_of_compact_finite_intersection F hconv hclosed hsmall {i₀}
  simpa using hcompact

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
