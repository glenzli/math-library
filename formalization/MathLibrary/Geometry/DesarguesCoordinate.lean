import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace MathLibrary.Geometry

open Module Submodule

noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem finrank_span_basis_pair (basis : Module.Basis (Fin 3) F V) (i j : Fin 3)
    (hij : i ≠ j) : finrank F (Submodule.span F ({basis i, basis j} : Set V)) = 2 := by
  classical
  let pair : Finset V := {basis i, basis j}
  have coe_pair : (↑pair : Set V) = basis '' ({i, j} : Set (Fin 3)) := by
    simp [pair, Set.image_pair]
  have independent : LinearIndepOn F id (↑pair : Set V) := by
    rw [coe_pair]
    exact (basis.linearIndepOn _).id_image
  have h := finrank_span_finset_eq_card independent
  rw [coe_pair, Set.image_pair] at h
  simpa [pair, basis.injective.ne hij] using h

/-- The coordinatized Desargues argument on homogeneous vector representatives.
The two bases are noncollinear triangles. A vector spanning the center lies in
all three joining lines, and neither end of such a line represents the center.
Opposite sides are distinct two-dimensional spans. Every nonzero intersection
of opposite sides represents a point on the same projective line. -/
theorem desargues_axis_of_bases (a b : Module.Basis (Fin 3) F V) (center : V)
    (concurrent : ∀ i, b i ∈ Submodule.span F ({a i, center} : Set V))
    (distinct_vertices : ∀ i, b i ∉ Submodule.span F ({a i} : Set V))
    (center_not_vertex : ∀ i, b i ∉ Submodule.span F ({center} : Set V))
    (distinct_sides : ∀ i j, i ≠ j →
      Submodule.span F ({a i, a j} : Set V) ≠ Submodule.span F ({b i, b j} : Set V)) :
    ∃ axis : V →ₗ[F] F, axis ≠ 0 ∧
      ∀ i j, i ≠ j →
        (∃ x : V, x ≠ 0 ∧ x ∈ Submodule.span F ({a i, a j} : Set V) ∧
          x ∈ Submodule.span F ({b i, b j} : Set V)) ∧
        (∀ x : V, x ∈ Submodule.span F ({a i, a j} : Set V) →
          x ∈ Submodule.span F ({b i, b j} : Set V) → axis x = 0) := by
  classical
  letI : FiniteDimensional F V := Module.Basis.finiteDimensional_of_finite a
  choose α β hrep using (fun i => Submodule.mem_span_pair.mp (concurrent i))
  have hα : ∀ i, α i ≠ 0 := by
    intro i hi
    apply center_not_vertex i
    rw [← hrep i, hi, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hβ : ∀ i, β i ≠ 0 := by
    intro i hi
    apply distinct_vertices i
    rw [← hrep i, hi, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  let axis := a.constr F (fun i => β i / α i)
  refine ⟨axis, ?_, ?_⟩
  · intro hzero
    have h := congrArg (fun f : V →ₗ[F] F => f (a 0)) hzero
    have h' : β 0 / α 0 = 0 := by simpa [axis] using h
    exact div_ne_zero (hβ 0) (hα 0) h'
  · intro i j hij
    let A : Submodule F V := Submodule.span F ({a i, a j} : Set V)
    let B : Submodule F V := Submodule.span F ({b i, b j} : Set V)
    have ai : a i ∈ A := Submodule.subset_span (by simp)
    have aj : a j ∈ A := Submodule.subset_span (by simp)
    have bi : b i ∈ B := Submodule.subset_span (by simp)
    have bj : b j ∈ B := Submodule.subset_span (by simp)
    have center_outside : center ∉ A := by
      intro hC
      apply distinct_sides i j hij
      change A = B
      symm
      apply Submodule.eq_of_le_of_finrank_le
      · apply Submodule.span_le.mpr
        intro v hv
        rcases (Set.mem_insert_iff.mp hv) with rfl | hv
        · rw [← hrep i]
          exact A.add_mem (A.smul_mem _ ai) (A.smul_mem _ hC)
        · obtain rfl := Set.mem_singleton_iff.mp hv
          rw [← hrep j]
          exact A.add_mem (A.smul_mem _ aj) (A.smul_mem _ hC)
      · change finrank F (Submodule.span F ({a i, a j} : Set V)) ≤
          finrank F (Submodule.span F ({b i, b j} : Set V))
        rw [finrank_span_basis_pair a i j hij, finrank_span_basis_pair b i j hij]
    refine ⟨?_, ?_⟩
    · let x : V := (β j * α i) • a i - (β i * α j) • a j
      have x_eq : x = β j • b i - β i • b j := by
        rw [← hrep i, ← hrep j]
        unfold x
        module
      refine ⟨x, ?_, A.sub_mem (A.smul_mem _ ai) (A.smul_mem _ aj), ?_⟩
      · intro hzero
        let coordinate := a.constr F (fun k => if k = i then (1 : F) else 0)
        have h := congrArg coordinate hzero
        have h' : β j * α i = 0 := by
          simpa [x, coordinate, smul_eq_mul, hij, Ne.symm hij] using h
        exact mul_ne_zero (hβ j) (hα i) h'
      · rw [x_eq]
        exact B.sub_mem (B.smul_mem _ bi) (B.smul_mem _ bj)
    · intro x hxA hxB
      obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hxB
      let y : V := (u * α i) • a i + (v * α j) • a j
      let c := u * β i + v * β j
      have x_eq : x = y + c • center := by
        rw [← huv, ← hrep i, ← hrep j]
        unfold y c
        module
      have hy : y ∈ A := A.add_mem (A.smul_mem _ ai) (A.smul_mem _ aj)
      have hc : c • center ∈ A := by
        have h := A.sub_mem hxA hy
        rw [x_eq, add_sub_cancel_left] at h
        exact h
      have hc0 : c = 0 := by
        by_contra hnz
        apply center_outside
        have h := A.smul_mem c⁻¹ hc
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h
      have hxy : x = y := by simpa [hc0] using x_eq
      have mul_div (k : Fin 3) : α k * (β k / α k) = β k := by
        field_simp [hα k]
      rw [hxy]
      simp only [y, axis, map_add, map_smul, Module.Basis.constr_basis, smul_eq_mul, mul_assoc, mul_div]
      exact hc0

end
end MathLibrary.Geometry
