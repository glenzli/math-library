import MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Freeness over the enveloping algebra

The outer-action tensor terms of the tensor-algebra cut resolution are
isomorphic to the regular enveloping-algebra module and its base change
along the generating vector space. This equips the published k-linear
exact sequence with its actual left enveloping-algebra module structure.
-/

set_option autoImplicit false
open scoped TensorProduct
open MulOpposite
open Module
namespace MathLibrary.HomologicalAlgebra.FreeAlgebraBimoduleProjectivity
open FreeAlgebraWordCutResolution

section General
variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
variable (V : Type*) [AddCommGroup V] [Module k V]

abbrev Envelop := A ⊗[k] Aᵐᵒᵖ
abbrev Cut := A ⊗[k] A
abbrev Mark := A ⊗[k] (V ⊗[k] A)

noncomputable def cut_coordinates : Cut k A ≃ₗ[k] Envelop k A :=
  TensorProduct.congr (LinearEquiv.refl k A) (opLinearEquiv k)

noncomputable def mark_coordinates : Mark k A V ≃ₗ[k] (Envelop k A ⊗[k] V) :=
  (TensorProduct.congr (LinearEquiv.refl k A)
    ((TensorProduct.comm k V A).trans
      (TensorProduct.congr (opLinearEquiv k) (LinearEquiv.refl k V)))).trans
    (TensorProduct.assoc k A Aᵐᵒᵖ V).symm

@[simp] lemma cut_coordinates_tmul (a c : A) :
    cut_coordinates k A (a ⊗ₜ[k] c) = a ⊗ₜ[k] op c := by
  simp [cut_coordinates]

@[simp] lemma mark_coordinates_tmul (a c : A) (v : V) :
    mark_coordinates k A V (a ⊗ₜ[k] (v ⊗ₜ[k] c)) =
      (a ⊗ₜ[k] op c) ⊗ₜ[k] v := by
  simp [mark_coordinates]

noncomputable scoped instance cutModule : Module (Envelop k A) (Cut k A) :=
  (cut_coordinates k A).toAddEquiv.module (Envelop k A)

noncomputable scoped instance markModule : Module (Envelop k A) (Mark k A V) :=
  (mark_coordinates k A V).toAddEquiv.module (Envelop k A)

noncomputable def cut_equiv : Cut k A ≃ₗ[Envelop k A] Envelop k A :=
  (cut_coordinates k A).toAddEquiv.linearEquiv (Envelop k A)

noncomputable def mark_equiv : Mark k A V ≃ₗ[Envelop k A] (Envelop k A ⊗[k] V) :=
  (mark_coordinates k A V).toAddEquiv.linearEquiv (Envelop k A)

@[simp] theorem cut_smul_tmul (a c l r : A) :
    (a ⊗ₜ[k] op c : Envelop k A) • (l ⊗ₜ[k] r : Cut k A) =
      (a*l) ⊗ₜ[k] (r*c) := by
  apply (cut_coordinates k A).injective
  change cut_coordinates k A ((cut_equiv k A).symm
    ((a ⊗ₜ[k] op c) • cut_equiv k A (l ⊗ₜ[k] r))) = _
  change cut_equiv k A ((cut_equiv k A).symm
    ((a ⊗ₜ[k] op c) • cut_equiv k A (l ⊗ₜ[k] r))) = _
  rw [LinearEquiv.apply_symm_apply]
  change (a ⊗ₜ[k] op c) * (cut_coordinates k A (l ⊗ₜ[k] r)) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]

@[simp] theorem mark_smul_tmul (a c l r : A) (v : V) :
    (a ⊗ₜ[k] op c : Envelop k A) • (l ⊗ₜ[k] (v ⊗ₜ[k] r) : Mark k A V) =
      (a*l) ⊗ₜ[k] (v ⊗ₜ[k] (r*c)) := by
  apply (mark_coordinates k A V).injective
  change mark_equiv k A V ((mark_equiv k A V).symm
    ((a ⊗ₜ[k] op c) • mark_equiv k A V (l ⊗ₜ[k] (v ⊗ₜ[k] r)))) = _
  rw [LinearEquiv.apply_symm_apply]
  change (a ⊗ₜ[k] op c : Envelop k A) •
    mark_coordinates k A V (l ⊗ₜ[k] (v ⊗ₜ[k] r)) = _
  simp only [mark_coordinates_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]

noncomputable def cut_basis : Basis Unit (Envelop k A) (Cut k A) :=
  (Basis.singleton Unit (Envelop k A)).map (cut_equiv k A).symm

noncomputable def mark_basis {ι : Type*} (b : Basis ι k V) :
    Basis ι (Envelop k A) (Mark k A V) :=
  (b.baseChange (Envelop k A)).map (mark_equiv k A V).symm

@[simp] theorem cut_basis_apply (i : Unit) :
    cut_basis k A i = (1 : A) ⊗ₜ[k] (1 : A) := by
  apply (cut_coordinates k A).injective
  change cut_equiv k A ((cut_equiv k A).symm
    (Basis.singleton Unit (Envelop k A) i)) = _
  rw [LinearEquiv.apply_symm_apply, Basis.singleton_apply, cut_coordinates_tmul]
  exact Algebra.TensorProduct.one_def

@[simp] theorem mark_basis_apply {ι : Type*} (b : Basis ι k V) (i : ι) :
    mark_basis k A V b i = (1 : A) ⊗ₜ[k] (b i ⊗ₜ[k] (1 : A)) := by
  apply (mark_coordinates k A V).injective
  change mark_equiv k A V ((mark_equiv k A V).symm
    (b.baseChange (Envelop k A) i)) = _
  rw [LinearEquiv.apply_symm_apply, Basis.baseChange_apply, mark_coordinates_tmul]
  rw [Algebra.TensorProduct.one_def]
  rfl

theorem cut_free : Module.Free (Envelop k A) (Cut k A) :=
  Module.Free.of_basis (cut_basis k A)

theorem mark_free {ι : Type*} (b : Basis ι k V) :
    Module.Free (Envelop k A) (Mark k A V) :=
  Module.Free.of_basis (mark_basis k A V b)

theorem cut_projective : Module.Projective (Envelop k A) (Cut k A) := by
  letI := cut_free k A
  infer_instance

theorem mark_projective {ι : Type*} (b : Basis ι k V) :
    Module.Projective (Envelop k A) (Mark k A V) := by
  letI := mark_free k A V b
  infer_instance

noncomputable scoped instance algebraModule : Module (Envelop k A) A :=
  TensorProduct.Algebra.module

@[simp] theorem regular_bimodule_smul_tmul (a c x : A) :
    (a ⊗ₜ[k] op c : Envelop k A) • x = a*x*c := by
  change TensorProduct.Algebra.moduleAux (a ⊗ₜ[k] op c) x = _
  rw [TensorProduct.Algebra.moduleAux_apply]
  change a*(x*c) = a*x*c
  rw [mul_assoc]

end General

section TensorAlgebra
variable (k : Type*) [Field k] (α V : Type*) [AddCommGroup V] [Module k V]
variable (b : Basis α k V)

local notation "A" => TensorAlgebra k V
local notation "E" => Envelop k A

lemma cut_smul_eq_outer (a c : A) (x : Cut k A) :
    (a ⊗ₜ[k] op c : E) • x = algebra_cut_outer_action k a c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l r =>
    simp [algebra_cut_outer_action, TensorProduct.map_tmul]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy]

lemma mark_smul_eq_outer (a c : A) (x : Mark k A V) :
    (a ⊗ₜ[k] op c : E) • x = algebra_mark_outer_action k a c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v r =>
      simp [algebra_mark_outer_action, TensorProduct.map_tmul]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, smul_add, map_add, hx, hy]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy]

/-- The actual differential of the cut resolution, now over the enveloping
algebra rather than just over the base field. The explicit RingHom.id
selects the semiring projection of the enveloping algebra, avoiding the
separate non-associative semiring instance during elaboration. -/
noncomputable def bimodule_boundary :
    LinearMap (@RingHom.id E (inferInstance : Semiring E).toNonAssocSemiring)
      (Mark k A V) (Cut k A) where
  toFun := algebra_boundary k α b
  map_add' := map_add _
  map_smul' e x := by
    change algebra_boundary k α b (e • x) = e • algebra_boundary k α b x
    induction e using TensorProduct.induction_on with
    | zero => rw [(markModule k A V).zero_smul, map_zero, (cutModule k A).zero_smul]
    | tmul a c =>
      let d := unop c
      change algebra_boundary k α b ((a ⊗ₜ[k] op d : E) • x) =
        (a ⊗ₜ[k] op d : E) • algebra_boundary k α b x
      rw [mark_smul_eq_outer, cut_smul_eq_outer]
      exact LinearMap.congr_fun (algebra_boundary_outer k α b a d) x
    | add p q hp hq =>
      rw [(markModule k A V).add_smul, map_add, hp, hq, (cutModule k A).add_smul]

/-- The multiplication augmentation is linear for the usual left-right
enveloping-algebra action on the tensor algebra. -/
noncomputable def bimodule_multiplication :
    LinearMap (@RingHom.id E (inferInstance : Semiring E).toNonAssocSemiring)
      (Cut k A) A where
  toFun := algebra_multiplication k α b
  map_add' := map_add _
  map_smul' e x := by
    change algebra_multiplication k α b (e • x) = e • algebra_multiplication k α b x
    induction e using TensorProduct.induction_on with
    | zero => rw [(cutModule k A).zero_smul, map_zero, (algebraModule k A).zero_smul]
    | tmul a c =>
      let d := unop c
      change algebra_multiplication k α b ((a ⊗ₜ[k] op d : E) • x) =
        (a ⊗ₜ[k] op d : E) • algebra_multiplication k α b x
      rw [cut_smul_eq_outer, regular_bimodule_smul_tmul]
      exact LinearMap.congr_fun (algebra_multiplication_outer k α b a d) x
    | add p q hp hq =>
      rw [(cutModule k A).add_smul, map_add, hp, hq, (algebraModule k A).add_smul]

theorem bimodule_boundary_tmul (a : A) (v : V) (c : A) :
    bimodule_boundary k α V b (a ⊗ₜ[k] (v ⊗ₜ[k] c)) =
      (a * TensorAlgebra.ι k v) ⊗ₜ[k] c - a ⊗ₜ[k] (TensorAlgebra.ι k v * c) :=
  algebra_boundary_tmul k α b a v c

theorem bimodule_multiplication_tmul (a c : A) :
    bimodule_multiplication k α V b (a ⊗ₜ[k] c) = a*c :=
  algebra_multiplication_tmul k α b a c

/-- The augmented sequence of actual enveloping-algebra modules is exact
and both terms to the left of A are projective, with the explicit bases
described above. Here even the basis need not be finite. -/
theorem tensor_algebra_projective_bimodule_resolution :
    Module.Projective E (Mark k A V) ∧ Module.Projective E (Cut k A) ∧
      Function.Injective (bimodule_boundary k α V b) ∧
      LinearMap.range (bimodule_boundary k α V b) =
        LinearMap.ker (bimodule_multiplication k α V b) ∧
      Function.Surjective (bimodule_multiplication k α V b) := by
  obtain ⟨hinj, hexact, hsurj⟩ := tensor_algebra_two_term_resolution_exact k α b
  refine ⟨mark_projective k A V b, cut_projective k A, hinj, ?_, hsurj⟩
  ext z
  change (∃ y, algebra_boundary k α b y = z) ↔ algebra_multiplication k α b z = 0
  exact SetLike.ext_iff.mp hexact z

end TensorAlgebra
end MathLibrary.HomologicalAlgebra.FreeAlgebraBimoduleProjectivity
