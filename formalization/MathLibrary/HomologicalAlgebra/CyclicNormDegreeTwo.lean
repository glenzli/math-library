import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Basic

/-! The unnormalised degree-two cyclic norm identity, with actual linear
maps on tensor powers of an arbitrary associative, not necessarily
commutative, algebra. -/
set_option autoImplicit false
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.CyclicNormDegreeTwo

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

abbrev C1 := A ⊗[k] A
abbrev C2 := A ⊗[k] (A ⊗[k] A)

noncomputable def t1 : C1 k A →ₗ[k] C1 k A :=
  -(TensorProduct.comm k A A).toLinearMap

noncomputable def t2 : C2 k A →ₗ[k] C2 k A :=
  ((TensorProduct.assoc k A A A).symm.trans
    (TensorProduct.comm k (A ⊗[k] A) A)).toLinearMap

@[simp] theorem t1_tmul (a b : A) :
    t1 k A (a ⊗ₜ[k] b) = -(b ⊗ₜ[k] a) := by
  simp [t1]

@[simp] theorem t2_tmul (a b c : A) :
    t2 k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = c ⊗ₜ[k] (a ⊗ₜ[k] b) := by
  simp [t2]

noncomputable def N1 : C1 k A →ₗ[k] C1 k A := LinearMap.id + t1 k A
noncomputable def N2 : C2 k A →ₗ[k] C2 k A :=
  LinearMap.id + t2 k A + (t2 k A).comp (t2 k A)

@[simp] theorem N1_tmul (a b : A) :
    N1 k A (a ⊗ₜ[k] b) = a ⊗ₜ[k] b - b ⊗ₜ[k] a := by
  simp [N1, sub_eq_add_neg]

@[simp] theorem N2_tmul (a b c : A) :
    N2 k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      a ⊗ₜ[k] (b ⊗ₜ[k] c) + c ⊗ₜ[k] (a ⊗ₜ[k] b) +
      b ⊗ₜ[k] (c ⊗ₜ[k] a) := by
  simp [N2]

noncomputable def leftFace : C2 k A →ₗ[k] C1 k A :=
  (TensorProduct.map (LinearMap.mul' k A) LinearMap.id).comp
    (TensorProduct.assoc k A A A).symm.toLinearMap

noncomputable def middleFace : C2 k A →ₗ[k] C1 k A :=
  TensorProduct.map LinearMap.id (LinearMap.mul' k A)

noncomputable def cyclicFace : C2 k A →ₗ[k] C1 k A :=
  (leftFace k A).comp (t2 k A)

@[simp] theorem leftFace_tmul (a b c : A) :
    leftFace k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a*b) ⊗ₜ[k] c := by
  simp [leftFace, LinearMap.mul'_apply]

@[simp] theorem middleFace_tmul (a b c : A) :
    middleFace k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = a ⊗ₜ[k] (b*c) := by
  simp [middleFace, LinearMap.mul'_apply]

@[simp] theorem cyclicFace_tmul (a b c : A) :
    cyclicFace k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (c*a) ⊗ₜ[k] b := by
  simp [cyclicFace]

noncomputable def bPrime : C2 k A →ₗ[k] C1 k A := leftFace k A - middleFace k A
noncomputable def b : C2 k A →ₗ[k] C1 k A := bPrime k A + cyclicFace k A

@[simp] theorem bPrime_tmul (a b c : A) :
    bPrime k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a*b) ⊗ₜ[k] c - a ⊗ₜ[k] (b*c) := by
  simp [bPrime]

@[simp] theorem b_tmul (a x c : A) :
    b k A (a ⊗ₜ[k] (x ⊗ₜ[k] c)) =
      (a*x) ⊗ₜ[k] c - a ⊗ₜ[k] (x*c) + (c*a) ⊗ₜ[k] x := by
  simp [b]

theorem primeNorm_expansion (a x c : A) :
    bPrime k A (N2 k A (a ⊗ₜ[k] (x ⊗ₜ[k] c))) =
      (a*x) ⊗ₜ[k] c - a ⊗ₜ[k] (x*c) +
      (c*a) ⊗ₜ[k] x - c ⊗ₜ[k] (a*x) +
      (x*c) ⊗ₜ[k] a - x ⊗ₜ[k] (c*a) := by
  simp
  abel

theorem normBoundary_expansion (a x c : A) :
    N1 k A (b k A (a ⊗ₜ[k] (x ⊗ₜ[k] c))) =
      (a*x) ⊗ₜ[k] c - a ⊗ₜ[k] (x*c) +
      (c*a) ⊗ₜ[k] x - c ⊗ₜ[k] (a*x) +
      (x*c) ⊗ₜ[k] a - x ⊗ₜ[k] (c*a) := by
  simp
  abel

theorem cyclic_norm_identity_tmul (a x c : A) :
    bPrime k A (N2 k A (a ⊗ₜ[k] (x ⊗ₜ[k] c))) =
    N1 k A (b k A (a ⊗ₜ[k] (x ⊗ₜ[k] c))) :=
  (primeNorm_expansion k A a x c).trans (normBoundary_expansion k A a x c).symm

theorem cyclic_norm_identity : (bPrime k A).comp (N2 k A) =
    (N1 k A).comp (b k A) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro v
  change bPrime k A (N2 k A (a ⊗ₜ[k] v)) = N1 k A (b k A (a ⊗ₜ[k] v))
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => exact cyclic_norm_identity_tmul k A a x c
  | add v w hv hw =>
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hv hw

end MathLibrary.HomologicalAlgebra.CyclicNormDegreeTwo
