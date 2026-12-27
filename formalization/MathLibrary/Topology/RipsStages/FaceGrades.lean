import MathLibrary.Topology.RipsStages.CriticalLevels
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Prod.Lex

/-!
# Face labels and their first Rips stages

Each nonempty finite face has one increasing word. Its first threshold is the largest
pairwise distance in the face. The ordered critical levels turn this threshold into
an index, and deletion of vertices cannot increase the index.
-/

namespace MathLibrary.Topology.RipsStages

open Finset
open MathLibrary.Topology.Rips (rips mem_rips_faces)

/-- A nonempty strictly increasing word is the canonical label of its vertex set. -/
abbrev FaceLabel (V : Type*) [LinearOrder V] :=
  {xs : List V // xs ≠ [] ∧ xs.Pairwise (· < ·)}

namespace FaceLabel

variable {V : Type*} [LinearOrder V]

/-- The vertex set of an increasing word. -/
def vertices (σ : FaceLabel V) : Finset V := σ.val.toFinset

theorem vertices_nonempty (σ : FaceLabel V) : σ.vertices.Nonempty :=
  (List.toFinset_nonempty_iff _).mpr σ.property.1

/-- Form the canonical increasing word of a nonempty vertex set. -/
def of_vertices (s : Finset V) (h : s.Nonempty) : FaceLabel V :=
  ⟨s.sort, (List.toFinset_nonempty_iff _).mp (by simpa using h), s.sortedLT_sort.pairwise⟩

@[simp] theorem vertices_of_vertices (s : Finset V) (h : s.Nonempty) :
    (of_vertices s h).vertices = s := Finset.sort_toFinset _ _

theorem vertices_injective : Function.Injective (vertices : FaceLabel V → Finset V) := by
  intro σ τ h
  apply Subtype.ext
  apply List.Pairwise.eq_of_mem_iff σ.property.2 τ.property.2
  intro v
  simpa only [vertices, List.mem_toFinset] using Iff.of_eq (congrArg (fun s : Finset V => v ∈ s) h)

/-- The increasing words index exactly all nonempty finite vertex sets. -/
def vertices_equiv : FaceLabel V ≃ {s : Finset V // s.Nonempty} where
  toFun σ := ⟨σ.vertices, σ.vertices_nonempty⟩
  invFun s := of_vertices s.val s.property
  left_inv σ := vertices_injective (vertices_of_vertices σ.vertices σ.vertices_nonempty)
  right_inv s := Subtype.ext (vertices_of_vertices s.val s.property)

noncomputable instance [Fintype V] : Fintype (FaceLabel V) :=
  Fintype.ofEquiv {s : Finset V // s.Nonempty} (vertices_equiv (V := V)).symm

/-- The simplicial degree is the length of the nonempty word minus one. -/
def degree (σ : FaceLabel V) : ℕ := σ.val.length - 1

theorem length_pos (σ : FaceLabel V) : 0 < σ.val.length := by
  cases h : σ.val with
  | nil => exact (σ.property.1 h).elim
  | cons a s => simp

theorem length_eq_degree_add_one (σ : FaceLabel V) : σ.val.length = σ.degree + 1 :=
  (Nat.sub_add_cancel (Nat.succ_le_iff.mpr σ.length_pos)).symm

theorem vertices_subset_of_sublist {σ τ : FaceLabel V} (h : σ.val.Sublist τ.val) :
    σ.vertices ⊆ τ.vertices := by
  intro v hv
  exact List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hv))

theorem degree_le_of_sublist {σ τ : FaceLabel V} (h : σ.val.Sublist τ.val) :
    σ.degree ≤ τ.degree :=
  Nat.sub_le_sub_right h.length_le 1

theorem degree_lt_of_length_lt {σ τ : FaceLabel V} (h : σ.val.length < τ.val.length) :
    σ.degree < τ.degree := by
  have h' : σ.degree + 1 < τ.degree + 1 := by
    simpa only [← length_eq_degree_add_one] using h
  exact Nat.lt_of_add_lt_add_right h'

theorem degree_succ_of_length {σ τ : FaceLabel V} (h : σ.val.length + 1 = τ.val.length) :
    σ.degree + 1 = τ.degree := by
  have h' : σ.degree + 1 + 1 = τ.degree + 1 := by
    rw [← length_eq_degree_add_one σ, ← length_eq_degree_add_one τ]
    exact h
  exact Nat.add_right_cancel h'

noncomputable section

variable (d : V → V → ℝ)

/-- The distances of the ordered vertex pairs in one face, including diagonal pairs. -/
def face_pair_thresholds (σ : FaceLabel V) : Finset ℝ :=
  (σ.vertices ×ˢ σ.vertices).image (fun p => d p.1 p.2)

theorem mem_face_pair_thresholds (σ : FaceLabel V) {a : ℝ} :
    a ∈ face_pair_thresholds d σ ↔ ∃ u ∈ σ.vertices, ∃ v ∈ σ.vertices, d u v = a := by
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, hpair, he⟩ := Finset.mem_image.mp h
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpair
    exact ⟨u, hu, v, hv, he⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mk_mem_product hu hv)

theorem face_pair_thresholds_nonempty (σ : FaceLabel V) :
    (face_pair_thresholds d σ).Nonempty := by
  obtain ⟨v, hv⟩ := σ.vertices_nonempty
  exact ⟨d v v, (mem_face_pair_thresholds d σ).mpr ⟨v, hv, v, hv, rfl⟩⟩

/-- The first real threshold of a face is the maximum distance of its vertex pairs. -/
def threshold (σ : FaceLabel V) : ℝ :=
  (face_pair_thresholds d σ).max' (face_pair_thresholds_nonempty d σ)

theorem threshold_mem (σ : FaceLabel V) : threshold d σ ∈ face_pair_thresholds d σ :=
  Finset.max'_mem _ _

theorem threshold_le_iff (σ : FaceLabel V) (t : ℝ) :
    threshold d σ ≤ t ↔ ∀ u ∈ σ.vertices, ∀ v ∈ σ.vertices, d u v ≤ t := by
  constructor
  · intro ht u hu v hv
    have hp : d u v ∈ face_pair_thresholds d σ :=
      (mem_face_pair_thresholds d σ).mpr ⟨u, hu, v, hv, rfl⟩
    exact (Finset.le_max' _ _ hp).trans ht
  · intro h
    refine Finset.max'_le _ _ _ ?_
    intro a ha
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_face_pair_thresholds d σ).mp ha
    exact h u hu v hv

theorem mem_rips_iff_threshold_le (σ : FaceLabel V) (t : ℝ) :
    σ.vertices ∈ (rips d t).faces ↔ threshold d σ ≤ t := by
  rw [mem_rips_faces, threshold_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨σ.vertices_nonempty, h⟩⟩

theorem threshold_le_of_vertices_subset {σ τ : FaceLabel V} (h : σ.vertices ⊆ τ.vertices) :
    threshold d σ ≤ threshold d τ := by
  apply (threshold_le_iff d σ _).mpr
  exact fun u hu v hv => (threshold_le_iff d τ _).mp le_rfl u (h hu) v (h hv)

variable [Fintype V]

theorem threshold_mem_pairwise (σ : FaceLabel V) :
    threshold d σ ∈ pairwise_thresholds d := by
  obtain ⟨u, _, v, _, he⟩ := (mem_face_pair_thresholds d σ).mp (threshold_mem d σ)
  exact (mem_pairwise_thresholds d).mpr ⟨u, v, he⟩

/-- The index of the actual pairwise threshold at which the face first enters. -/
def grade (σ : FaceLabel V) : Fin (critical_levels d).card :=
  (ordered_levels d).symm ⟨threshold d σ, Finset.mem_insert_of_mem (threshold_mem_pairwise d σ)⟩

@[simp] theorem grade_level (σ : FaceLabel V) :
    (ordered_levels d (grade d σ)).val = threshold d σ := by
  unfold grade
  rw [OrderIso.apply_symm_apply]

theorem grade_level_mem_pairwise (σ : FaceLabel V) :
    (ordered_levels d (grade d σ)).val ∈ pairwise_thresholds d := by
  rw [grade_level]
  exact threshold_mem_pairwise d σ

theorem initial_level_lt_grade_level (σ : FaceLabel V) :
    initial_level d < (ordered_levels d (grade d σ)).val :=
  initial_level_lt d (grade_level_mem_pairwise d σ)

/-- Math Workspace anchor: h-9f38e920c4522c52 -/
theorem mem_finite_stage_iff_grade_le (σ : FaceLabel V) (i : Fin (critical_levels d).card) :
    σ.vertices ∈ (finite_stages d i).faces ↔ grade d σ ≤ i := by
  change σ.vertices ∈ (rips d (ordered_levels d i).val).faces ↔ grade d σ ≤ i
  rw [mem_rips_iff_threshold_le]
  rw [← grade_level d σ]
  exact (ordered_levels d).le_iff_le

theorem grade_le_of_sublist {σ τ : FaceLabel V} (h : σ.val.Sublist τ.val) :
    grade d σ ≤ grade d τ := by
  apply (ordered_levels d).le_iff_le.mp
  change (ordered_levels d (grade d σ)).val ≤ (ordered_levels d (grade d τ)).val
  simpa only [grade_level] using threshold_le_of_vertices_subset d (vertices_subset_of_sublist h)

/-- A lexicographic key orders faces by grade, then by degree, then by a finite injective code. -/
def grade_key (σ : FaceLabel V) :
    Fin (critical_levels d).card ×ₗ (ℕ ×ₗ Fin (Fintype.card (FaceLabel V))) :=
  toLex (grade d σ, toLex (σ.degree, Fintype.equivFin (FaceLabel V) σ))

theorem grade_key_injective : Function.Injective (grade_key d) := by
  intro σ τ h
  apply (Fintype.equivFin (FaceLabel V)).injective
  exact congrArg (fun p => (ofLex (ofLex p).2).2) h

theorem grade_le_of_grade_key_le {σ τ : FaceLabel V} (h : grade_key d σ ≤ grade_key d τ) :
    grade d σ ≤ grade d τ := by
  rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

theorem grade_key_lt_of_sublist_of_length_lt {σ τ : FaceLabel V} (h : σ.val.Sublist τ.val)
    (hlen : σ.val.length < τ.val.length) : grade_key d σ < grade_key d τ := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_or_eq_of_le (grade_le_of_sublist d h) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Prod.Lex.toLex_lt_toLex.mpr (Or.inl (degree_lt_of_length_lt hlen))⟩

end

end FaceLabel

end MathLibrary.Topology.RipsStages
