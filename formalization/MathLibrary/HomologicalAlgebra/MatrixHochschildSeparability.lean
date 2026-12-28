import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! The actual separability element of a full matrix algebra splits the
augmentation of its enveloping ring. Positive Ext then vanishes for all
actual enveloping-module coefficients. -/
set_option autoImplicit false
open scoped TensorProduct
open MulOpposite CategoryTheory
namespace MathLibrary.HomologicalAlgebra.MatrixHochschildSeparability

noncomputable section
universe u
variable (k ι : Type u) [Field k] [DecidableEq ι] [Fintype ι]

abbrev A := Matrix ι ι k
abbrev E := A k ι ⊗[k] (A k ι)ᵐᵒᵖ

local instance regularBimodule : Module (E k ι) (A k ι) :=
  TensorProduct.Algebra.module

@[simp] theorem action_tmul (a b z : A k ι) :
    (a ⊗ₜ[k] op b : E k ι) • z = a*z*b := by
  change TensorProduct.Algebra.moduleAux (a ⊗ₜ[k] op b) z = _
  rw [TensorProduct.Algebra.moduleAux_apply]
  change a*(z*b) = a*z*b
  rw [mul_assoc]

def unitMatrix (i j : ι) : A k ι := Matrix.single i j 1

@[simp] theorem unitMatrix_mul_same (i j l : ι) :
    unitMatrix k ι i j * unitMatrix k ι j l = unitMatrix k ι i l := by
  simp [unitMatrix]

theorem unitMatrix_mul_ne (i j l m : ι) (h : j ≠ l) :
    unitMatrix k ι i j * unitMatrix k ι l m = 0 := by
  simp [unitMatrix, h]

def separability (t : ι) : E k ι :=
  ∑ i : ι, unitMatrix k ι i t ⊗ₜ[k] op (unitMatrix k ι t i)

def mu : E k ι →ₗ[E k ι] A k ι :=
  LinearMap.toSpanSingleton (E k ι) (A k ι) 1

@[simp] theorem mu_tmul (a b : A k ι) :
    mu k ι (a ⊗ₜ[k] op b) = a*b := by
  change (a ⊗ₜ[k] op b : E k ι) • (1 : A k ι) = _
  simp

theorem mu_e (t : ι) : mu k ι (separability k ι t) = 1 := by
  simp [separability, unitMatrix, Matrix.sum_single_one]

theorem e_central_unit (t u v : ι) :
    (unitMatrix k ι u v ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t =
    ((1 : A k ι) ⊗ₜ[k] op (unitMatrix k ι u v)) * separability k ι t := by
  unfold separability
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]
  have hL : (∑ i : ι, (unitMatrix k ι u v * unitMatrix k ι i t) ⊗ₜ[k]
      op (unitMatrix k ι t i)) = unitMatrix k ι u t ⊗ₜ[k] op (unitMatrix k ι t v) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hi
      rw [unitMatrix_mul_ne k ι u v i t (Ne.symm hi)]
      simp
    · simp
  have hR : (∑ i : ι, unitMatrix k ι i t ⊗ₜ[k]
      op (unitMatrix k ι t i * unitMatrix k ι u v)) =
      unitMatrix k ι u t ⊗ₜ[k] op (unitMatrix k ι t v) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hi
      rw [unitMatrix_mul_ne k ι t i u v hi]
      simp
    · simp
  exact hL.trans hR.symm

theorem e_central (t : ι) (a : A k ι) :
    (a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t =
    ((1 : A k ι) ⊗ₜ[k] op a) * separability k ι t := by
  induction a using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b ha hb =>
    simp [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, ha, hb]
  | h_std_basis i j d =>
    have h : Matrix.single i j d = d • unitMatrix k ι i j := by
      simp [unitMatrix, Matrix.smul_single, smul_eq_mul]
    rw [h]
    rw [op_smul, ← TensorProduct.smul_tmul' d (unitMatrix k ι i j) (1 : (A k ι)ᵐᵒᵖ),
      TensorProduct.tmul_smul d (1 : A k ι) (op (unitMatrix k ι i j))]
    change (d • (unitMatrix k ι i j ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ) : E k ι)) * separability k ι t =
      (d • ((1 : A k ι) ⊗ₜ[k] op (unitMatrix k ι i j) : E k ι)) * separability k ι t
    exact (smul_mul_assoc d _ _).trans ((congrArg (fun z : E k ι => d • z)
      (e_central_unit k ι t i j)).trans (smul_mul_assoc d _ _).symm)

def sigma (t : ι) : A k ι →ₗ[E k ι] E k ι where
  toFun a := (a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t
  map_add' a b := by rw [TensorProduct.add_tmul, add_mul]
  map_smul' r a := by
    change ((r • a) ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t =
      r * ((a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t)
    induction r using TensorProduct.induction_on with
    | zero => rw [(regularBimodule k ι).zero_smul]; simp
    | add p q hp hq => simp [add_smul, TensorProduct.add_tmul, add_mul, hp, hq]
    | tmul l r =>
      let b := unop r
      change (((l ⊗ₜ[k] op b : E k ι) • a) ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) *
          separability k ι t =
        (l ⊗ₜ[k] op b) * ((a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t)
      rw [action_tmul]
      calc
        ((l*a*b) ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t =
            ((l*a) ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) *
              ((b ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t) := by
                rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        _ = ((l*a) ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) *
              (((1 : A k ι) ⊗ₜ[k] op b) * separability k ι t) := by
                rw [e_central k ι t b]
        _ = ((l*a) ⊗ₜ[k] op b) * separability k ι t := by
                rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = (l ⊗ₜ[k] op b) * ((a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) *
                separability k ι t) := by
                rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem sigma_apply (t : ι) (a : A k ι) :
    sigma k ι t a = (a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ)) * separability k ι t := rfl

theorem split (t : ι) : (mu k ι).comp (sigma k ι t) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply, sigma_apply]
  change (((a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ) : E k ι) * separability k ι t) • (1 : A k ι)) = a
  rw [mul_smul]
  change (a ⊗ₜ[k] (1 : (A k ι)ᵐᵒᵖ) : E k ι) • mu k ι (separability k ι t) = a
  rw [mu_e]
  change (a ⊗ₜ[k] op (1 : A k ι) : E k ι) • (1 : A k ι) = a
  exact (action_tmul k ι a 1 1).trans (by simp)

theorem projective (t : ι) : Module.Projective (E k ι) (A k ι) :=
  Module.Projective.of_split (sigma k ι t) (mu k ι) (split k ι t)

theorem positive_HH_vanish (t : ι) (M : ModuleCat.{u} (E k ι)) (n : ℕ) :
    Subsingleton (Abelian.Ext (ModuleCat.of (E k ι) (A k ι)) M (n+1)) := by
  letI : Module.Projective (E k ι) (A k ι) := projective k ι t
  letI : CategoryTheory.Projective (ModuleCat.of (E k ι) (A k ι)) :=
    (IsProjective.iff_projective (A k ι)).mp (projective k ι t)
  exact Abelian.Ext.subsingleton_of_projective _ _ n

theorem center_scalar :
    Set.center (A k ι) = Set.range (Matrix.scalar ι : k → A k ι) :=
  Matrix.center_eq_range k


def scalarEnd (r : k) : A k ι →ₗ[E k ι] A k ι where
  toFun a := r • a
  map_add' := smul_add r
  map_smul' p a := by
    change r • (p • a) = p • (r • a)
    induction p using TensorProduct.induction_on with
    | zero => rw [(regularBimodule k ι).zero_smul, (regularBimodule k ι).zero_smul, smul_zero]
    | add p q hp hq => rw [add_smul, smul_add, hp, hq, add_smul]
    | tmul l b =>
      let b' := unop b
      change r • ((l ⊗ₜ[k] op b' : E k ι) • a) =
        (l ⊗ₜ[k] op b' : E k ι) • (r • a)
      rw [action_tmul, action_tmul]
      rw [mul_smul_comm, smul_mul_assoc]

theorem end_left (d : A k ι →ₗ[E k ι] A k ι) (a : A k ι) :
    d a = a * d 1 := by
  calc
    d a = d ((a ⊗ₜ[k] op (1 : A k ι) : E k ι) • (1 : A k ι)) :=
      (congrArg d ((action_tmul k ι a 1 1).trans (by simp))).symm
    _ = (a ⊗ₜ[k] op (1 : A k ι) : E k ι) • d 1 := map_smul d _ _
    _ = a * d 1 := (action_tmul k ι a 1 (d 1)).trans (by simp)

theorem end_right (d : A k ι →ₗ[E k ι] A k ι) (a : A k ι) :
    d a = d 1 * a := by
  calc
    d a = d (((1 : A k ι) ⊗ₜ[k] op a : E k ι) • (1 : A k ι)) :=
      (congrArg d ((action_tmul k ι 1 a 1).trans (by simp))).symm
    _ = ((1 : A k ι) ⊗ₜ[k] op a : E k ι) • d 1 := map_smul d _ _
    _ = d 1 * a := (action_tmul k ι 1 a (d 1)).trans (by simp)

theorem end_center (d : A k ι →ₗ[E k ι] A k ι) :
    d 1 ∈ Set.center (A k ι) :=
  Semigroup.mem_center_iff.mpr fun a => (end_left k ι d a).symm.trans (end_right k ι d a)

def evalEnd (t : ι) : (A k ι →ₗ[E k ι] A k ι) →+ k where
  toFun d := d 1 t t
  map_zero' := rfl
  map_add' _ _ := rfl

def endEquiv (t : ι) : (A k ι →ₗ[E k ι] A k ι) ≃+ k :=
  AddEquiv.ofBijective (evalEnd k ι t) ⟨by
    intro d e h
    obtain ⟨r, hr⟩ := (center_scalar k ι ▸ end_center k ι d)
    obtain ⟨s, hs⟩ := (center_scalar k ι ▸ end_center k ι e)
    have hd : d 1 t t = r := by rw [← hr, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    have he : e 1 t t = s := by rw [← hs, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    change d 1 t t = e 1 t t at h
    rw [hd, he] at h
    have hz : d 1 = e 1 := by rw [← hr, ← hs, h]
    apply LinearMap.ext
    intro a
    rw [end_left k ι d a, end_left k ι e a, hz],
    by intro r
       refine ⟨scalarEnd k ι r, ?_⟩
       change (r • (1 : A k ι)) t t = r
       simp⟩

/-- The actual Ext-zero group agrees with the one-dimensional center. -/
def HH0Equiv (t : ι) : Abelian.Ext (ModuleCat.of (E k ι) (A k ι))
    (ModuleCat.of (E k ι) (A k ι)) 0 ≃+ k :=
  Abelian.Ext.addEquiv₀.trans (ModuleCat.homAddEquiv.trans (endEquiv k ι t))


end
end MathLibrary.HomologicalAlgebra.MatrixHochschildSeparability
