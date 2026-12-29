import MathLibrary.OpticalCoherence.TreePathMatrixGaugeAndSplit
import Mathlib.GroupTheory.Perm.Cycle.Basic

open Matrix SimpleGraph Equiv
open scoped ComplexConjugate BigOperators
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-55a4a526a357766a。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
def cycleMatrixProduct (K : Matrix ι ι ℂ) (σ : Equiv.Perm ι) : ℂ :=
  ∏ i ∈ σ.support, K (σ i) i

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
def cycleSignedMatrixProduct (K : Matrix ι ι ℂ) (σ : Equiv.Perm ι) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * cycleMatrixProduct K σ

/-- Math Workspace anchor: h-55a4a526a357766a。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_matrix_product_inv (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (σ : Equiv.Perm ι) : cycleMatrixProduct K σ⁻¹ = conj (cycleMatrixProduct K σ) := by
  unfold cycleMatrixProduct
  rw [Equiv.Perm.support_inv, map_prod]
  apply Finset.prod_equiv σ⁻¹
  · intro i
    simpa only [Equiv.Perm.support_inv] using ((σ⁻¹).apply_mem_support (x:=i)).symm
  · intro i hi
    change K (σ.symm i) i = conj (K (σ (σ.symm i)) (σ.symm i))
    rw [Equiv.apply_symm_apply]
    exact (hK.apply (σ.symm i) i).symm

/-- Math Workspace anchor: h-55a4a526a357766a。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_matrix_product_support_nonzero (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (σ : Equiv.Perm ι) :
    cycleMatrixProduct K σ ≠ 0 ↔ ∀ i ∈ σ.support, (coherenceSupportGraph K hK).Adj (σ i) i := by
  unfold cycleMatrixProduct
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h i hi
    exact ⟨Equiv.Perm.mem_support.mp hi,h i hi⟩
  · intro h i hi
    exact (h i hi).2

/-- Math Workspace anchor: h-55a4a526a357766a。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_matrix_product_gauge (K : Matrix ι ι ℂ) (σ : Equiv.Perm ι)
    (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    cycleMatrixProduct (finiteDiagonalGauge d K) σ = cycleMatrixProduct K σ := by
  have hp : (∏ i ∈ σ.support, conj (d (σ i))) = ∏ i ∈ σ.support, conj (d i) :=
    Finset.prod_equiv σ (fun i => (σ.apply_mem_support).symm) (fun _ _ => rfl)
  unfold cycleMatrixProduct
  simp_rw [finite_diagonal_gauge_entry, Finset.prod_mul_distrib, hp]
  calc
    _ = (∏ i ∈ σ.support, K (σ i) i) * ((∏ i ∈ σ.support, conj (d i)) * ∏ i ∈ σ.support, d i) := by ring
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      simp [(tree_gauge_unit_products d hd _).2]

omit [Fintype ι] [DecidableEq ι] in
/-- Math Workspace anchor: h-55a4a526a357766a。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem coherence_walk_product_nonzero (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    {i j : ι} (w : (coherenceSupportGraph K hK).Walk i j) :
    treeEdgeProduct K w ≠ 0 := by
  induction w with
  | nil => simp [treeEdgeProduct]
  | @cons u v z huv w ih =>
    exact mul_ne_zero huv.2 ih

/-- Math Workspace anchor: h-55a4a526a357766a。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem coherence_closed_walk_cycle_product (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    {i : ι} (w : (coherenceSupportGraph K hK).Walk i i)
    (d : ι → ℂ) (hd : ∀ j, ‖d j‖ = 1) :
    treeEdgeProduct K w ≠ 0 ∧
    treeEdgeProduct K w.reverse = conj (treeEdgeProduct K w) ∧
    treeEdgeProduct (finiteDiagonalGauge d K) w = treeEdgeProduct K w := by
  refine ⟨coherence_walk_product_nonzero K hK w, ?_, ?_⟩
  · exact tree_edge_product_reverse K (fun u v _ => (hK.apply v u).symm) w
  · have he : (fun u v => finiteDiagonalGauge d K u v) = treeEdgeGauge d K := by
      funext u v
      exact finite_diagonal_gauge_entry d K u v
    rw [show (finiteDiagonalGauge d K : ι → ι → ℂ) = treeEdgeGauge d K from he,
      tree_gauge_walk_product K d hd w]
    calc
      _ = (conj (d i) * d i) * treeEdgeProduct K w := by ring
      _ = _ := by rw [(tree_gauge_unit_products d hd i).2, one_mul]

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_matrix_det_term (K : Matrix ι ι ℂ) (σ : Equiv.Perm ι) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, K (σ i) i) =
      cycleSignedMatrixProduct K σ * (∏ i ∈ σ.supportᶜ, K i i) := by
  unfold cycleSignedMatrixProduct cycleMatrixProduct
  rw [← Finset.prod_mul_prod_compl σ.support (fun i => K (σ i) i), mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hi)]

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_long_distinct_inverse (σ : Equiv.Perm ι) (hc : σ.IsCycle)
    (hm : 3 ≤ σ.support.card) : σ⁻¹ ≠ σ := by
  intro he
  have h : σ^2 = 1 := by
    calc
      σ^2 = σ⁻¹ * σ := by rw [pow_two,he]
      _ = 1 := inv_mul_cancel σ
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [hc.orderOf] at hd
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_long_sign (σ : Equiv.Perm ι) (hc : σ.IsCycle)
    (hm : 3 ≤ σ.support.card) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) = (-1:ℂ)^(σ.support.card-1) := by
  rw [hc.sign]
  push_cast
  have h : σ.support.card = (σ.support.card-1)+1 := by omega
  conv_lhs => rw [h, pow_succ]
  ring

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_long_pair_contribution (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (σ : Equiv.Perm ι) (hc : σ.IsCycle) (hm : 3 ≤ σ.support.card) :
    cycleSignedMatrixProduct K σ + cycleSignedMatrixProduct K σ⁻¹ =
      (-1:ℂ)^(σ.support.card-1) * (2*(cycleMatrixProduct K σ).re) := by
  unfold cycleSignedMatrixProduct
  rw [Equiv.Perm.sign_inv, cycle_matrix_product_inv K hK, cycle_long_sign σ hc hm, ← mul_add]
  congr 1
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, two_mul]

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_long_pair_actual_det_terms (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (σ : Equiv.Perm ι) (hc : σ.IsCycle) (hm : 3 ≤ σ.support.card) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, K (σ i) i) +
      ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℂ) * (∏ i, K (σ⁻¹ i) i) =
      (-1:ℂ)^(σ.support.card-1) * (2*(cycleMatrixProduct K σ).re) *
        (∏ i ∈ σ.supportᶜ, K i i) := by
  rw [cycle_matrix_det_term K σ, cycle_matrix_det_term K σ⁻¹, Equiv.Perm.support_inv,
    ← add_mul, cycle_long_pair_contribution K hK σ hc hm]

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_swap_signed_contribution (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (i j : ι) (hij : i ≠ j) :
    cycleSignedMatrixProduct K (Equiv.swap i j) = -(‖K i j‖^2 : ℝ) := by
  rw [cycleSignedMatrixProduct, cycleMatrixProduct, Equiv.Perm.sign_swap hij,
    Equiv.Perm.support_swap hij, Finset.prod_insert (by simpa using hij), Finset.prod_singleton,
    Equiv.swap_apply_left, Equiv.swap_apply_right, ← hK.apply j i]
  push_cast
  change -(1:ℂ) * (conj (K i j) * K i j) = -((‖K i j‖:ℂ)^2)
  rw [mul_comm (conj (K i j)) (K i j), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  ring

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_matrix_product_disjoint_mul (K : Matrix ι ι ℂ)
    (σ τ : Equiv.Perm ι) (hd : σ.Disjoint τ) :
    cycleMatrixProduct K (σ*τ) = cycleMatrixProduct K σ * cycleMatrixProduct K τ := by
  unfold cycleMatrixProduct
  rw [hd.support_mul, Finset.prod_union hd.disjoint_support]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp (hd.mem_imp hi)]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp (hd.symm.mem_imp (τ.apply_mem_support.mpr hi))]

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_signed_disjoint_mul (K : Matrix ι ι ℂ)
    (σ τ : Equiv.Perm ι) (hd : σ.Disjoint τ) :
    cycleSignedMatrixProduct K (σ*τ) = cycleSignedMatrixProduct K σ * cycleSignedMatrixProduct K τ := by
  unfold cycleSignedMatrixProduct
  rw [cycle_matrix_product_disjoint_mul K σ τ hd, map_mul]
  push_cast
  ring

/-- Math Workspace anchor: h-76df41ea7cfd9a27。真实有限复Hermitian矩阵的循环乘积与实际行列式项。 -/
theorem cycle_signed_disjoint_list (K : Matrix ι ι ℂ)
    (l : List (Equiv.Perm ι)) (hd : l.Pairwise Equiv.Perm.Disjoint) :
    cycleSignedMatrixProduct K l.prod = (l.map (cycleSignedMatrixProduct K)).prod := by
  induction l with
  | nil => simp [cycleSignedMatrixProduct, cycleMatrixProduct]
  | cons σ l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.prod_cons, cycle_signed_disjoint_mul K σ l.prod
      (Equiv.Perm.disjoint_prod_right l hd.1), ih hd.2, List.map_cons, List.prod_cons]

end MathLibrary.OpticalCoherence
