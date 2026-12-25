import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace MathLibrary.Geometry

open Module Submodule

noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem span_triangle_side_rank (a : Fin 3 → V) (independent : LinearIndependent F a)
    {i j : Fin 3} (hij : i ≠ j) :
    finrank F (Submodule.span F ({a i, a j} : Set V)) = 2 := by
  classical
  let pts : Finset V := {a i, a j}
  have coe_pts : (↑pts : Set V) = a '' ({i, j} : Set (Fin 3)) := by simp [pts, Set.image_pair]
  have hin : LinearIndepOn F id (↑pts : Set V) := by
    rw [coe_pts]
    exact (independent.linearIndepOn _).id_image
  have h := finrank_span_finset_eq_card hin
  rw [coe_pts, Set.image_pair] at h
  simpa [pts, independent.injective.ne hij] using h

private theorem distinct_subspaces_sup_rank [FiniteDimensional F V] (A B : Submodule F V)
    (r : ℕ) (ha : finrank F A = r) (hb : finrank F B = r) (h : A ≠ B) :
    r + 1 ≤ finrank F (A ⊔ B : Submodule F V) := by
  by_contra hn
  have hu : finrank F (A ⊔ B : Submodule F V) ≤ r := Nat.le_of_lt_succ (lt_of_not_ge hn)
  have eqA : A = A ⊔ B := Submodule.eq_of_le_of_finrank_le le_sup_left (ha ▸ hu)
  have eqB : B = A ⊔ B := Submodule.eq_of_le_of_finrank_le le_sup_right (hb ▸ hu)
  exact h (eqA.trans eqB.symm)

/-- In a coordinate-projective plane, two distinct sides have a one-dimensional intersection. -/
theorem desargues_planar_side_intersection_rank [FiniteDimensional F V] (dim : finrank F V = 3)
    (A B : Submodule F V) (hA : finrank F A = 2) (hB : finrank F B = 2) (different : A ≠ B) :
    finrank F (A ⊓ B : Submodule F V) = 1 := by
  have hmax : finrank F (A ⊔ B : Submodule F V) ≤ finrank F V := Submodule.finrank_le _
  have hmin := distinct_subspaces_sup_rank A B 2 hA hB different
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- Spatial Desargues. The two planes meet in the axis, and each pair of
corresponding sides meets at a single projective point on it. -/
theorem desargues_spatial_intersections [FiniteDimensional F V] (dim : finrank F V = 4)
    (P Q : Submodule F V) (hp : finrank F P = 3) (hq : finrank F Q = 3) (planes_ne : P ≠ Q)
    (a b : Fin 3 → V) (independentA : LinearIndependent F a) (independentB : LinearIndependent F b)
    (inP : ∀ i, a i ∈ P) (inQ : ∀ i, b i ∈ Q) (center : V)
    (joins : ∀ i, b i ∈ Submodule.span F ({a i, center} : Set V))
    (different_sides : ∀ i j, i ≠ j →
      Submodule.span F ({a i, a j} : Set V) ≠ Submodule.span F ({b i, b j} : Set V)) :
    finrank F (P ⊓ Q : Submodule F V) = 2 ∧
      ∀ i j, i ≠ j →
        let A := Submodule.span F ({a i, a j} : Set V)
        let B := Submodule.span F ({b i, b j} : Set V)
        finrank F (A ⊓ B : Submodule F V) = 1 ∧ A ⊓ B ≤ P ⊓ Q := by
  classical
  have hmin := distinct_subspaces_sup_rank P Q 3 hp hq planes_ne
  have hmax : finrank F (P ⊔ Q : Submodule F V) ≤ finrank F V := Submodule.finrank_le _
  have hdimension := Submodule.finrank_sup_add_finrank_inf_eq P Q
  refine ⟨by omega, ?_⟩
  intro i j hij
  let A := Submodule.span F ({a i, a j} : Set V)
  let B := Submodule.span F ({b i, b j} : Set V)
  let generators : Finset V := {center, a i, a j}
  let W := Submodule.span F (↑generators : Set V)
  have cW : center ∈ W := Submodule.subset_span (by simp [generators])
  have aiW : a i ∈ W := Submodule.subset_span (by simp [generators])
  have ajW : a j ∈ W := Submodule.subset_span (by simp [generators])
  have haW : A ≤ W := Submodule.span_le.mpr
    (Set.insert_subset_iff.mpr ⟨aiW, Set.singleton_subset_iff.mpr ajW⟩)
  have biW : b i ∈ W :=
    (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨aiW, Set.singleton_subset_iff.mpr cW⟩)) (joins i)
  have bjW : b j ∈ W :=
    (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨ajW, Set.singleton_subset_iff.mpr cW⟩)) (joins j)
  have hbW : B ≤ W := Submodule.span_le.mpr
    (Set.insert_subset_iff.mpr ⟨biW, Set.singleton_subset_iff.mpr bjW⟩)
  have hA : finrank F A = 2 := span_triangle_side_rank a independentA hij
  have hB : finrank F B = 2 := span_triangle_side_rank b independentB hij
  have hlower := distinct_subspaces_sup_rank A B 2 hA hB (different_sides i j hij)
  have hupper : finrank F (A ⊔ B : Submodule F V) ≤ 3 := by
    exact (Submodule.finrank_mono (sup_le haW hbW)).trans
      ((finrank_span_finset_le_card (R := F) generators).trans Finset.card_le_three)
  have hcount := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hs : finrank F (A ⊔ B : Submodule F V) = 3 := Nat.le_antisymm hupper hlower
  rw [hA, hB, hs] at hcount
  change finrank F (A ⊓ B : Submodule F V) = 1 ∧ A ⊓ B ≤ P ⊓ Q
  refine ⟨by omega, le_inf ?_ ?_⟩
  · exact inf_le_left.trans (Submodule.span_le.mpr
      (Set.insert_subset_iff.mpr ⟨inP i, Set.singleton_subset_iff.mpr (inP j)⟩))
  · exact inf_le_right.trans (Submodule.span_le.mpr
      (Set.insert_subset_iff.mpr ⟨inQ i, Set.singleton_subset_iff.mpr (inQ j)⟩))

/-- For coincident triangle planes, the intersection is three-dimensional. -/
theorem desargues_coincident_plane_intersection (P Q : Submodule F V)
    (hp : finrank F P = 3) (h : P = Q) : finrank F (P ⊓ Q : Submodule F V) = 3 := by
  subst Q
  rwa [inf_idem]

/-- The invertible linear map sending the first basis to the lifted second basis. -/
def desarguesCentralEquiv (a b : Basis (Fin 3) F V) : V ≃ₗ[F] V := a.equiv b (Equiv.refl _)

/-- Under the normalized vertex equations, the collineation is the indicated rank-one change. -/
theorem desargues_central_equiv_formula (a b : Basis (Fin 3) F V) (center : V)
    (axis : Module.Dual F V) (h : ∀ i, b i = a i + axis (a i) • center) (v : V) :
    desarguesCentralEquiv a b v = v + axis v • center := by
  let t : V →ₗ[F] V := LinearMap.id + axis.smulRight center
  have eq : (desarguesCentralEquiv a b).toLinearMap = t := by
    apply a.ext
    intro i
    simpa [desarguesCentralEquiv, t] using h i
  change (desarguesCentralEquiv a b).toLinearMap v = _
  rw [eq]
  rfl

/-- A nonzero axis functional and a nonzero center give an actual rank-one change. -/
theorem desargues_central_change_rank (a b : Basis (Fin 3) F V) (center : V)
    (axis : Module.Dual F V) (h : ∀ i, b i = a i + axis (a i) • center)
    (hc : center ≠ 0) (haxis : axis ≠ 0) :
    let changeMap := (desarguesCentralEquiv a b).toLinearMap - LinearMap.id
    LinearMap.range changeMap = Submodule.span F ({center} : Set V) ∧
      finrank F (LinearMap.range changeMap) = 1 := by
  have heq : (desarguesCentralEquiv a b).toLinearMap - LinearMap.id = axis.smulRight center := by
    apply LinearMap.ext
    intro v
    change desarguesCentralEquiv a b v - v = axis v • center
    rw [desargues_central_equiv_formula a b center axis h]
    abel
  have hRange : LinearMap.range (axis.smulRight center) = Submodule.span F ({center} : Set V) := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨axis v, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨v, hv⟩ := LinearMap.surjective haxis c
      exact ⟨v, congrArg (fun r : F => r • center) hv⟩
  dsimp only
  rw [heq, hRange, finrank_span_singleton hc]
  exact ⟨rfl, rfl⟩

theorem desargues_central_fixes_axis (a b : Basis (Fin 3) F V) (center : V)
    (axis : Module.Dual F V) (h : ∀ i, b i = a i + axis (a i) • center)
    (v : V) (hv : v ∈ LinearMap.ker axis) : desarguesCentralEquiv a b v = v := by
  rw [desargues_central_equiv_formula a b center axis h, LinearMap.mem_ker.mp hv, zero_smul, add_zero]

/-- Every subspace containing the center is preserved, including each line through it. -/
theorem desargues_central_preserves_center_lines (a b : Basis (Fin 3) F V) (center : V)
    (axis : Module.Dual F V) (h : ∀ i, b i = a i + axis (a i) • center)
    (S : Submodule F V) (hS : center ∈ S) : S.map (desarguesCentralEquiv a b).toLinearMap = S := by
  letI : FiniteDimensional F V := a.finiteDimensional_of_finite
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, hv, rfl⟩
    change desarguesCentralEquiv a b v ∈ S
    rw [desargues_central_equiv_formula a b center axis h]
    exact S.add_mem hv (S.smul_mem _ hS)
  · rw [LinearEquiv.finrank_map_eq]

end
end MathLibrary.Geometry
