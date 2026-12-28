import MathLibrary.HomologicalAlgebra.CyclicNormDegreeTwo
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The first two actual unnormalised bar differentials and a contracting
map over the ground field. The contracting map is not left algebra-linear:
two concrete polynomial tensors are separated by a linear coefficient probe. -/
set_option autoImplicit false
open scoped TensorProduct Polynomial
namespace MathLibrary.HomologicalAlgebra.RawBarLowContraction

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

abbrev B0 := A ⊗[k] A
abbrev B1 := A ⊗[k] B0 k A
abbrev B2 := A ⊗[k] B1 k A

noncomputable def d1 : B1 k A →ₗ[k] B0 k A :=
  CyclicNormDegreeTwo.bPrime k A

noncomputable def face20 : B2 k A →ₗ[k] B1 k A :=
  (TensorProduct.map (LinearMap.mul' k A) LinearMap.id).comp
    (TensorProduct.assoc k A A (B0 k A)).symm.toLinearMap

noncomputable def face21 : B2 k A →ₗ[k] B1 k A :=
  TensorProduct.map LinearMap.id (CyclicNormDegreeTwo.leftFace k A)

noncomputable def face22 : B2 k A →ₗ[k] B1 k A :=
  TensorProduct.map LinearMap.id (CyclicNormDegreeTwo.middleFace k A)

noncomputable def d2 : B2 k A →ₗ[k] B1 k A := face20 k A - face21 k A + face22 k A

@[simp] theorem d1_tmul (a b c : A) :
    d1 k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a*b) ⊗ₜ[k] c - a ⊗ₜ[k] (b*c) :=
  CyclicNormDegreeTwo.bPrime_tmul k A a b c

@[simp] theorem face20_tmul (a b c d : A) :
    face20 k A (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))) = (a*b) ⊗ₜ[k] (c ⊗ₜ[k] d) := by
  simp [face20, LinearMap.mul'_apply]

@[simp] theorem face21_tmul (a b c d : A) :
    face21 k A (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))) = a ⊗ₜ[k] ((b*c) ⊗ₜ[k] d) := by
  simp [face21]

@[simp] theorem face22_tmul (a b c d : A) :
    face22 k A (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))) = a ⊗ₜ[k] (b ⊗ₜ[k] (c*d)) := by
  simp [face22]

@[simp] theorem d2_tmul (a b c d : A) :
    d2 k A (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))) =
      (a*b) ⊗ₜ[k] (c ⊗ₜ[k] d) - a ⊗ₜ[k] ((b*c) ⊗ₜ[k] d) +
      a ⊗ₜ[k] (b ⊗ₜ[k] (c*d)) := by
  simp [d2]

def s0 : B0 k A →ₗ[k] B1 k A := TensorProduct.mk k A (B0 k A) 1
def s1 : B1 k A →ₗ[k] B2 k A := TensorProduct.mk k A (B1 k A) 1

@[simp] theorem s0_apply (v : B0 k A) : s0 k A v = (1 : A) ⊗ₜ[k] v := rfl
@[simp] theorem s1_apply (v : B1 k A) : s1 k A v = (1 : A) ⊗ₜ[k] v := rfl

theorem contraction_tmul (a b c : A) :
    d2 k A (s1 k A (a ⊗ₜ[k] (b ⊗ₜ[k] c))) +
    s0 k A (d1 k A (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
      a ⊗ₜ[k] (b ⊗ₜ[k] c) := by
  simp [TensorProduct.tmul_sub]

/-- The identity on all actual triple tensors, not just pure tensors. -/
theorem contraction :
    (d2 k A).comp (s1 k A) + (s0 k A).comp (d1 k A) = LinearMap.id := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro v
  change d2 k A (s1 k A (a ⊗ₜ[k] v)) + s0 k A (d1 k A (a ⊗ₜ[k] v)) = a ⊗ₜ[k] v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => exact contraction_tmul k A a b c
  | add p q hp hq =>
    simp only [TensorProduct.tmul_add, map_add]
    calc
      _ = (d2 k A (s1 k A (a ⊗ₜ[k] p)) + s0 k A (d1 k A (a ⊗ₜ[k] p))) +
          (d2 k A (s1 k A (a ⊗ₜ[k] q)) + s0 k A (d1 k A (a ⊗ₜ[k] q))) := by abel
      _ = _ := congrArg₂ (· + ·) hp hq

theorem square_tmul (a b c d : A) :
    d1 k A (d2 k A (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = 0 := by
  simp [mul_assoc]

theorem square :
    (d1 k A).comp (d2 k A) = 0 := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro v
  change d1 k A (d2 k A (a ⊗ₜ[k] v)) = 0
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul b w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => exact square_tmul k A a b c d
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq, zero_add]
  | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq, zero_add]

/-- The actual low-degree kernel and image coincide. -/
theorem exact_mid : LinearMap.range (d2 k A) = LinearMap.ker (d1 k A) := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact LinearMap.congr_fun (square k A) w
  · intro h
    have hz : d1 k A v = 0 := h
    have hc := LinearMap.congr_fun (contraction k A) v
    change d2 k A (s1 k A v) + s0 k A (d1 k A v) = v at hc
    rw [hz, map_zero, add_zero] at hc
    exact ⟨s1 k A v, hc⟩

noncomputable def left0 (a : A) : B0 k A →ₗ[k] B0 k A :=
  TensorProduct.map (LinearMap.mul k A a) LinearMap.id

noncomputable def left1 (a : A) : B1 k A →ₗ[k] B1 k A :=
  TensorProduct.map (LinearMap.mul k A a) LinearMap.id

@[simp] theorem left0_tmul (a b c : A) :
    left0 k A a (b ⊗ₜ[k] c) = (a*b) ⊗ₜ[k] c := by
  simp [left0]

@[simp] theorem left1_tmul (a b : A) (v : B0 k A) :
    left1 k A a (b ⊗ₜ[k] v) = (a*b) ⊗ₜ[k] v := by
  simp [left1]

/-- An actual linear functional extracting the monomial coordinate (1,X,1). -/
noncomputable def probe : B1 k k[X] →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Polynomial.lcoeff k 0)
    (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Polynomial.lcoeff k 1)
      (Polynomial.lcoeff k 0))))

@[simp] theorem probe_tmul (f g h : k[X]) :
    probe k (f ⊗ₜ[k] (g ⊗ₜ[k] h)) = f.coeff 0 * (g.coeff 1 * h.coeff 0) := by
  simp [probe]

theorem s0_left_first :
    s0 k k[X] (left0 k k[X] Polynomial.X ((1 : k[X]) ⊗ₜ[k] (1 : k[X]))) =
       (1 : k[X]) ⊗ₜ[k] (Polynomial.X ⊗ₜ[k] (1 : k[X])) := by simp

theorem s0_left_second :
    left1 k k[X] Polynomial.X (s0 k k[X] ((1 : k[X]) ⊗ₜ[k] (1 : k[X]))) =
      Polynomial.X ⊗ₜ[k] ((1 : k[X]) ⊗ₜ[k] (1 : k[X])) := by simp

theorem nonleft_linear_witness :
    s0 k k[X] (left0 k k[X] Polynomial.X ((1 : k[X]) ⊗ₜ[k] (1 : k[X]))) ≠
    left1 k k[X] Polynomial.X (s0 k k[X] ((1 : k[X]) ⊗ₜ[k] (1 : k[X]))) := by
  intro h
  have hp := congrArg (probe k) h
  rw [s0_left_first, s0_left_second] at hp
  simp at hp

theorem nonleft_linear_maps :
    (s0 k k[X]).comp (left0 k k[X] Polynomial.X) ≠
      (left1 k k[X] Polynomial.X).comp (s0 k k[X]) := by
  intro h
  exact nonleft_linear_witness k (LinearMap.congr_fun h
    ((1 : k[X]) ⊗ₜ[k] (1 : k[X])))


end MathLibrary.HomologicalAlgebra.RawBarLowContraction
