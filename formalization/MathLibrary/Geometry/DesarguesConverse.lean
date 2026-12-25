import MathLibrary.Geometry.DesarguesCoordinate
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

namespace MathLibrary.Geometry

open Module Submodule

noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem opposite_pair_rank (x y : V) (hx : x ≠ 0)
    (hxy : y ∉ Submodule.span F ({x} : Set V)) :
    finrank F (Submodule.span F ({x, y} : Set V)) = 2 := by
  classical
  let p : Finset V := {x, y}
  have hp : (↑p : Set V) = {x, y} := by simp only [p, Finset.coe_insert, Finset.coe_singleton]
  have hind : LinearIndepOn F id (↑p : Set V) := by
    rw [hp]
    exact linearIndepOn_id_pair hx fun c hc => hxy (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  have hne : x ≠ y := fun h => hxy (Submodule.subset_span (by simp [← h]))
  have h := finrank_span_finset_eq_card hind
  rw [hp] at h
  simpa [p, hne] using h

private theorem pair_span_eq_ker [FiniteDimensional F V] (dim : finrank F V = 3) (x y : V)
    (hx : x ≠ 0) (hxy : y ∉ Submodule.span F ({x} : Set V)) (f : Module.Dual F V)
    (hf : f ≠ 0) (fx : f x = 0) (fy : f y = 0) :
    Submodule.span F ({x, y} : Set V) = LinearMap.ker f := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hker : finrank F (LinearMap.ker f) = 2 := by omega
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨LinearMap.mem_ker.mpr fx, Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr fy)⟩)
  · rw [hker, opposite_pair_rank x y hx hxy]

private theorem basis_coord_pair_not_proportional (b : Basis (Fin 3) F V) {i j : Fin 3}
    (hij : i ≠ j) : b j ∉ Submodule.span F ({b i} : Set V) := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have he := congrArg (b.dualBasis j) hc
  simp [Ne.symm hij] at he

private theorem proportional_reverse {x y : V} (hy : y ≠ 0)
    (h : y ∈ Submodule.span F ({x} : Set V)) : x ∈ Submodule.span F ({y} : Set V) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have hcn : c ≠ 0 := by intro hz; apply hy; simpa [hz] using hc.symm
  refine Submodule.mem_span_singleton.mpr ⟨c⁻¹, ?_⟩
  rw [← hc, smul_smul, inv_mul_cancel₀ hcn, one_smul]

private theorem evaluation_nonzero [FiniteDimensional F V] {x : V} (hx : x ≠ 0) :
    Module.Dual.eval F V x ≠ 0 := by
  simpa only [Module.evalEquiv_apply, map_zero] using (Module.evalEquiv F V).injective.ne hx

private theorem dual_pair_eval_kernel [FiniteDimensional F V] (b : Basis (Fin 3) F V)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Submodule.span F ({b.dualBasis i, b.dualBasis j} : Set (Module.Dual F V)) =
      LinearMap.ker (Module.Dual.eval F V (b k)) := by
  refine pair_span_eq_ker (by rw [finrank_eq_card_basis b.dualBasis]; simp)
    _ _ (b.dualBasis.ne_zero i) (basis_coord_pair_not_proportional b.dualBasis hij)
    _ (evaluation_nonzero (b.ne_zero k)) ?_ ?_
  · simp [hik]
  · simp [hjk]

private theorem coords_only_one (b : Basis (Fin 3) F V) (v : V) {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hi : b.dualBasis i v = 0) (hj : b.dualBasis j v = 0) :
    v ∈ Submodule.span F ({b k} : Set V) := by
  have remaining : ∀ t : Fin 3, t ≠ i → t ≠ j → t = k :=
    (by decide : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
      ∀ t, t ≠ i → t ≠ j → t = k) i j k hij hki hkj
  refine Submodule.mem_span_singleton.mpr ⟨b.repr v k, ?_⟩
  have hzero : ∑ t ∈ Finset.univ.erase k, b.repr v t • b t = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have htne := (Finset.mem_erase.mp ht).1
    by_cases hti : t = i
    · rw [hti, ← b.dualBasis_apply, hi, zero_smul]
    · have htj : t = j := by by_contra h; exact htne (remaining t hti h)
      rw [htj, ← b.dualBasis_apply, hj, zero_smul]
  calc
    _ = ∑ t, b.repr v t • b t := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hzero, zero_add]
    _ = v := b.sum_repr v

/-- A Desargues axis through the three proper opposite-side intersections of
two noncollinear triangles determines a common point of the three vertex joins. -/
theorem desargues_center_of_axis (a b : Basis (Fin 3) F V) (axis : Module.Dual F V)
    (axis_nonzero : axis ≠ 0) (intersection : Fin 3 → V)
    (intersection_nonzero : ∀ i, intersection i ≠ 0)
    (on_axis : ∀ i, axis (intersection i) = 0)
    (on_first_side : ∀ i, a.dualBasis i (intersection i) = 0)
    (on_second_side : ∀ i, b.dualBasis i (intersection i) = 0)
    (no_first_vertex : ∀ i j, intersection i ∉ Submodule.span F ({a j} : Set V))
    (no_second_vertex : ∀ i j, intersection i ∉ Submodule.span F ({b j} : Set V))
    (distinct_vertices : ∀ i, b i ∉ Submodule.span F ({a i} : Set V))
    (distinct_sides : ∀ i, LinearMap.ker (a.dualBasis i) ≠ LinearMap.ker (b.dualBasis i)) :
    ∃ center : V, center ≠ 0 ∧ ∀ i, center ∈ Submodule.span F ({a i, b i} : Set V) := by
  classical
  letI : FiniteDimensional F V := a.finiteDimensional_of_finite
  let A := a.dualBasis
  let B := b.dualBasis
  have dim : finrank F V = 3 := by rw [finrank_eq_card_basis a]; simp
  have dimDual : finrank F (Module.Dual F V) = 3 := by rw [finrank_eq_card_basis A]; simp
  have haxis (basis : Basis (Fin 3) F V) (hs : ∀ i, basis.dualBasis i (intersection i) = 0)
      (hno : ∀ i j, intersection i ∉ Submodule.span F ({basis j} : Set V))
      (i : Fin 3) : axis ∉ Submodule.span F ({basis.dualBasis i} : Set (Module.Dual F V)) := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have hcn : c ≠ 0 := by intro hz; apply axis_nonzero; simpa [hz] using hc.symm
    have h₁ : i ≠ i + 1 := (by decide : ∀ i : Fin 3, i ≠ i + 1) i
    have h₂ : i + 2 ≠ i := (by decide : ∀ i : Fin 3, i + 2 ≠ i) i
    have h₃ : i + 2 ≠ i + 1 := (by decide : ∀ i : Fin 3, i + 2 ≠ i + 1) i
    have hz := on_axis (i + 1)
    rw [← hc, LinearMap.smul_apply, smul_eq_mul] at hz
    exact hno (i + 1) (i + 2) (coords_only_one basis _ h₁ h₂ h₃
      ((mul_eq_zero.mp hz).resolve_left hcn) (hs (i + 1)))
  have hd (i : Fin 3) : B i ∉ Submodule.span F ({A i} : Set (Module.Dual F V)) := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have hc0 : c ≠ 0 := by intro hz; exact B.ne_zero i (by simpa [hz] using hc.symm)
    apply distinct_sides i
    change LinearMap.ker (A i) = LinearMap.ker (B i)
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hc, LinearMap.smul_apply, smul_eq_mul]
    exact (mul_eq_zero_iff_left hc0).symm
  have dualCenter (i : Fin 3) : B i ∈ Submodule.span F ({A i, axis} : Set (Module.Dual F V)) := by
    have eqKer := pair_span_eq_ker dimDual (A i) axis (A.ne_zero i) (haxis a on_first_side no_first_vertex i)
      (Module.Dual.eval F V (intersection i)) (evaluation_nonzero (intersection_nonzero i))
      (on_first_side i) (on_axis i)
    rw [eqKer, LinearMap.mem_ker]
    exact on_second_side i
  have dualCenterNotVertex (i : Fin 3) : B i ∉ Submodule.span F ({axis} : Set (Module.Dual F V)) := by
    intro h
    exact haxis b on_second_side no_second_vertex i (proportional_reverse (B.ne_zero i) h)
  have dualSides (i j : Fin 3) (hij : i ≠ j) :
      Submodule.span F ({A i, A j} : Set (Module.Dual F V)) ≠ Submodule.span F ({B i, B j} : Set (Module.Dual F V)) := by
    intro heq
    obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j) i j hij
    have Ha : Submodule.span F ({A i, A j} : Set (Module.Dual F V)) =
        LinearMap.ker (Module.Dual.eval F V (a k)) := dual_pair_eval_kernel a hij hki.symm hkj.symm
    have hi : B i ∈ LinearMap.ker (Module.Dual.eval F V (a k)) := by
      rw [← Ha, heq]
      exact Submodule.subset_span (by simp)
    have hj : B j ∈ LinearMap.ker (Module.Dual.eval F V (a k)) := by
      rw [← Ha, heq]
      exact Submodule.subset_span (by simp)
    exact distinct_vertices k (proportional_reverse (a.ne_zero k)
      (coords_only_one b _ hij hki hkj (LinearMap.mem_ker.mp hi) (LinearMap.mem_ker.mp hj)))
  obtain ⟨dualAxis, hdNonzero, hdAxis⟩ :=
    desargues_axis_of_bases A B axis dualCenter hd dualCenterNotVertex dualSides
  let center := (Module.evalEquiv F V).symm dualAxis
  refine ⟨center, ?_, ?_⟩
  · simpa [center] using (Module.evalEquiv F V).symm.injective.ne hdNonzero
  · intro i
    have h₁ : i + 1 ≠ i + 2 := (by decide : ∀ i : Fin 3, i + 1 ≠ i + 2) i
    have h₂ : i + 1 ≠ i := (by decide : ∀ i : Fin 3, i + 1 ≠ i) i
    have h₃ : i + 2 ≠ i := (by decide : ∀ i : Fin 3, i + 2 ≠ i) i
    obtain ⟨⟨x, hxn, hxA, hxB⟩, haxis⟩ := hdAxis (i + 1) (i + 2) h₁
    have ax : x (a i) = 0 := by
      have he : Submodule.span F ({A (i + 1), A (i + 2)} : Set (Module.Dual F V)) =
          LinearMap.ker (Module.Dual.eval F V (a i)) := dual_pair_eval_kernel a h₁ h₂ h₃
      rw [he, LinearMap.mem_ker] at hxA
      exact hxA
    have bx : x (b i) = 0 := by
      have he : Submodule.span F ({B (i + 1), B (i + 2)} : Set (Module.Dual F V)) =
          LinearMap.ker (Module.Dual.eval F V (b i)) := dual_pair_eval_kernel b h₁ h₂ h₃
      rw [he, LinearMap.mem_ker] at hxB
      exact hxB
    rw [pair_span_eq_ker dim (a i) (b i) (a.ne_zero i) (distinct_vertices i) x hxn ax bx,
      LinearMap.mem_ker, Module.apply_evalEquiv_symm_apply]
    exact haxis x hxA hxB

/-- The Desargues axis is unique as a projective line. Two explicit intersections
have independent representatives, forcing the kernels of any two axes to agree. -/
theorem desargues_axis_unique_of_bases (a b : Basis (Fin 3) F V) (center : V)
    (concurrent : ∀ i, b i ∈ Submodule.span F ({a i, center} : Set V))
    (distinct_vertices : ∀ i, b i ∉ Submodule.span F ({a i} : Set V))
    (center_not_vertex : ∀ i, b i ∉ Submodule.span F ({center} : Set V))
    (f g : Module.Dual F V) (hf : f ≠ 0) (hg : g ≠ 0)
    (axes : ∀ i j, i ≠ j → ∀ x : V,
      x ∈ Submodule.span F ({a i, a j} : Set V) →
      x ∈ Submodule.span F ({b i, b j} : Set V) → f x = 0 ∧ g x = 0) :
    LinearMap.ker f = LinearMap.ker g := by
  classical
  letI : FiniteDimensional F V := a.finiteDimensional_of_finite
  have dim : finrank F V = 3 := by rw [finrank_eq_card_basis a]; simp
  choose α β h using fun i => Submodule.mem_span_pair.mp (concurrent i)
  have hα (i : Fin 3) : α i ≠ 0 := by
    intro hz
    apply center_not_vertex i
    rw [← h i, hz, zero_smul, zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨β i, rfl⟩
  have hβ (i : Fin 3) : β i ≠ 0 := by
    intro hz
    apply distinct_vertices i
    rw [← h i, hz, zero_smul, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨α i, rfl⟩
  let x (i j : Fin 3) : V := (β j * α i) • a i - (β i * α j) • a j
  have onAxes (i j : Fin 3) (hn : i ≠ j) : f (x i j) = 0 ∧ g (x i j) = 0 := by
    apply axes i j hn
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have hx : x i j = β j • b i - β i • b j := by
        rw [← h i, ← h j]
        unfold x
        module
      rw [hx]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hx : x 0 1 ≠ 0 := by
    intro hz
    have he := congrArg (a.dualBasis 1) hz
    have hprod : β 0 * α 1 = 0 := by simpa [x] using he
    exact (mul_ne_zero (hβ 0) (hα 1)) hprod
  have hy : x 0 2 ∉ Submodule.span F ({x 0 1} : Set V) := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have he := congrArg (a.dualBasis 2) hc
    have hprod : β 0 * α 2 = 0 := by simpa [x] using he.symm
    exact (mul_ne_zero (hβ 0) (hα 2)) hprod
  obtain ⟨h₀, h₁⟩ := onAxes 0 1 (by decide)
  obtain ⟨h₂, h₃⟩ := onAxes 0 2 (by decide)
  exact (pair_span_eq_ker dim _ _ hx hy f hf h₀ h₂).symm.trans
    (pair_span_eq_ker dim _ _ hx hy g hg h₁ h₃)

end
end MathLibrary.Geometry
