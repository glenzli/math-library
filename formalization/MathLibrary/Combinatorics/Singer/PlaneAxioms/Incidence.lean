import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace MathLibrary.Combinatorics.Singer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two different one-dimensional subspaces have a two-dimensional join,
which is the unique plane containing both. -/
theorem distinct_lines_span_unique_plane [FiniteDimensional K V] {P Q : Submodule K V}
    (hP : Module.finrank K P = 1) (hQ : Module.finrank K Q = 1) (hPQ : P ≠ Q) :
    Module.finrank K (P ⊔ Q : Submodule K V) = 2 ∧
      ∃! W : Submodule K V, Module.finrank K W = 2 ∧ P ≤ W ∧ Q ≤ W := by
  have hinter_lt : (P ⊓ Q : Submodule K V) < P := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have hle : P ≤ Q := h ▸ inf_le_right
    exact hPQ (Submodule.eq_of_le_of_finrank_le hle (by rw [hP, hQ]))
  have hinter := Submodule.finrank_lt_finrank_of_lt hinter_lt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hjoin : Module.finrank K (P ⊔ Q : Submodule K V) = 2 := by omega
  refine ⟨hjoin, ⟨P ⊔ Q, ⟨hjoin, le_sup_left, le_sup_right⟩, ?_⟩⟩
  intro W hW
  exact (Submodule.eq_of_le_of_finrank_le (sup_le hW.2.1 hW.2.2)
    (by rw [hjoin, hW.1])).symm

/-- In an ambient space of dimension three, different planes intersect in a line. -/
theorem distinct_planes_intersect_in_line [FiniteDimensional K V]
    (hV : Module.finrank K V = 3) {P Q : Submodule K V}
    (hP : Module.finrank K P = 2) (hQ : Module.finrank K Q = 2) (hPQ : P ≠ Q) :
    Module.finrank K (P ⊓ Q : Submodule K V) = 1 := by
  have hjoin_gt : P < (P ⊔ Q : Submodule K V) := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    have hle : Q ≤ P := h.symm ▸ le_sup_right
    exact hPQ (Submodule.eq_of_le_of_finrank_le hle (by rw [hP, hQ])).symm
  have hgt := Submodule.finrank_lt_finrank_of_lt hjoin_gt
  have hle := Submodule.finrank_le (P ⊔ Q)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  omega

/-- The three basis vectors followed by their sum. -/
noncomputable def coordinate_quadrangle_vectors (b : Module.Basis (Fin 3) K V) : Fin 4 → V :=
  Fin.snoc (fun i ↦ b i) (∑ i, b i)

/-- Every selection of three distinct positions from the four specified vectors is independent. -/
theorem coordinate_quadrangle_any_three_independent (b : Module.Basis (Fin 3) K V)
    (f : Fin 3 → Fin 4) (hf : Function.Injective f) :
    LinearIndependent K (fun i ↦ coordinate_quadrangle_vectors b (f i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let w : Fin 4 → K := Function.extend f c (fun _ ↦ 0)
  have hat (i : Fin 3) : w (f i) = c i := hf.extend_apply _ _ i
  have hout (j : Fin 4) (hj : j ∉ Set.range f) : w j = 0 :=
    Function.extend_apply' _ _ _ hj
  have hfull : ∑ j, w j • coordinate_quadrangle_vectors b j = 0 := by
    have hsum := Fintype.sum_of_injective f hf
      (fun i ↦ c i • coordinate_quadrangle_vectors b (f i))
      (fun j ↦ w j • coordinate_quadrangle_vectors b j)
      (fun j hj ↦ by simp only [hout j hj, zero_smul])
      (fun i ↦ by simp only [hat i])
    exact hsum.symm.trans hc
  have hcoeff : ∀ i : Fin 3, w i.castSucc + w (Fin.last 3) = 0 := by
    apply Fintype.linearIndependent_iff.mp b.linearIndependent
    rw [Fin.sum_univ_castSucc] at hfull
    simp only [coordinate_quadrangle_vectors, Fin.snoc_castSucc, Fin.snoc_last] at hfull
    simpa only [add_smul, Finset.sum_add_distrib, Finset.smul_sum] using hfull
  have hnsurj : ¬ Function.Surjective f := by
    intro hs
    have hcard := Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj⟩ := not_forall.mp hnsurj
  have hlast : w (Fin.last 3) = 0 := by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · simpa only [hout _ hj, zero_add] using hcoeff k
    · exact hout _ hj
  have hzero (j : Fin 4) : w j = 0 := by
    refine Fin.lastCases hlast (fun k ↦ ?_) j
    simpa only [hlast, add_zero] using hcoeff k
  intro i
  exact (hat i).symm.trans (hzero (f i))

/-- No plane contains any three distinct positions from the coordinate quadrangle. -/
theorem coordinate_quadrangle_no_three_in_plane [FiniteDimensional K V]
    (b : Module.Basis (Fin 3) K V) (f : Fin 3 → Fin 4) (hf : Function.Injective f)
    (W : Submodule K V) (hW : Module.finrank K W = 2) :
    ¬ ∀ i, Submodule.span K {coordinate_quadrangle_vectors b (f i)} ≤ W := by
  intro h
  let v (i : Fin 3) := coordinate_quadrangle_vectors b (f i)
  have hspan : Submodule.span K (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i (Submodule.subset_span (Set.mem_singleton _))
  have hfin : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
    rw [finrank_span_eq_card (coordinate_quadrangle_any_three_independent b f hf), Fintype.card_fin]
  have hle := Submodule.finrank_mono hspan
  omega

/-- Each of the four specified vectors defines a one-dimensional point. -/
theorem coordinate_quadrangle_direction_finrank (b : Module.Basis (Fin 3) K V) (j : Fin 4) :
    Module.finrank K (Submodule.span K {coordinate_quadrangle_vectors b j}) = 1 := by
  apply finrank_span_singleton
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · intro hsum
    have h : (∑ i : Fin 3, (1 : K) • b i) = 0 := by
      simpa only [one_smul, coordinate_quadrangle_vectors, Fin.snoc_last] using hsum
    exact one_ne_zero (Fintype.linearIndependent_iff.mp b.linearIndependent _ h 0)
  · simpa only [coordinate_quadrangle_vectors, Fin.snoc_castSucc] using b.ne_zero i

/-- The four specified one-dimensional directions are pairwise distinct. -/
theorem coordinate_quadrangle_directions_injective (b : Module.Basis (Fin 3) K V) :
    Function.Injective (fun j ↦ Submodule.span K {coordinate_quadrangle_vectors b j}) := by
  intro i j hij_span
  by_contra hij
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset (Fin 4))) (t := Finset.univ) (by simp [hij])
  have hik : i ≠ k := fun h ↦ hk (by simp [← h])
  have hjk : j ≠ k := fun h ↦ hk (by simp [← h])
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hik
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hjk
  have hnot : i' ∉ ({j'} : Set (Fin 3)) := by
    intro h
    exact hij (hi'.symm.trans ((congrArg k.succAbove (Set.mem_singleton_iff.mp h)).trans hj'))
  have hli := coordinate_quadrangle_any_three_independent b k.succAbove Fin.succAbove_right_injective
  have h := hli.notMem_span_image hnot
  simp only [Set.image_singleton, hi', hj'] at h
  apply h
  change Submodule.span K {coordinate_quadrangle_vectors b i} =
    Submodule.span K {coordinate_quadrangle_vectors b j} at hij_span
  rw [← hij_span]
  exact Submodule.subset_span (Set.mem_singleton _)

/-- The projectivization of a subspace consists of the ambient one-dimensional
subspaces incident with it. -/
noncomputable def projective_points_on_subspace_equiv (W : Submodule K V) :
    Projectivization K W ≃ {P : Submodule K V // P ≤ W ∧ Module.finrank K P = 1} := by
  let e : Submodule K W ≃ Set.Iic W := W.mapIic.toEquiv
  have hdim (P : Submodule K W) : Module.finrank K (e P : Submodule K V) = Module.finrank K P :=
    Submodule.finrank_map_subtype_eq W P
  let f : {P : Submodule K W // Module.finrank K P = 1} ≃
      {P : Set.Iic W // Module.finrank K (P : Submodule K V) = 1} :=
    Equiv.subtypeEquiv e (fun P ↦ by rw [hdim P])
  refine (Projectivization.equivSubmodule K W).trans (f.trans ?_)
  exact {
    toFun := fun P ↦ ⟨P.val.val, P.val.property, P.property⟩
    invFun := fun P ↦ ⟨⟨P.val, P.property.1⟩, P.property.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
  }

/-- A two-dimensional subspace over a finite field of size `q` is incident with
`q + 1` one-dimensional subspaces. -/
theorem projective_line_point_count [Finite K] (W : Submodule K V)
    (hW : Module.finrank K W = 2) :
    Nat.card {P : Submodule K V // P ≤ W ∧ Module.finrank K P = 1} = Nat.card K + 1 := by
  rw [← Nat.card_congr (projective_points_on_subspace_equiv W)]
  exact Projectivization.card_of_finrank_two K W hW

end MathLibrary.Combinatorics.Singer
