import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.AbelianKoszulHomotopy

open scoped TensorProduct Matrix
open Matrix MvPolynomial
noncomputable section
variable (k : Type*) [Field k]

abbrev P := MvPolynomial (Fin 2) k
abbrev V := Fin 2 → k
abbrev W (n : ℕ) := ⋀[k]^n (V k)
abbrev K1 := P k ⊗[k] V k
abbrev K2 := P k ⊗[k] W k 2
def e : V k := ![1,0]
def f : V k := ![0,1]
def Xp : P k := X 0
def Yp : P k := X 1

theorem abelian_bracket (u v : V k) : ⁅u,v⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket,mul_comm,sub_self]

theorem basis_decomp (u : V k) : u = u 0 • e k + u 1 • f k := by
  funext i
  fin_cases i <;> simp [e,f]

theorem basis_coords (a b : k) : (a • e k + b • f k) 0 = a ∧
    (a • e k + b • f k) 1 = b := by simp [e,f]

def wedge (u v : V k) : W k 2 := exteriorPower.ιMulti k 2 ![u,v]

/-- The actual linear polynomial assigned to a vector in the abelian Lie algebra. -/
def linPoly : V k →ₗ[k] P k where
  toFun u := u 0 • Xp k + u 1 • Yp k
  map_add' u v := by simp [add_smul]; abel
  map_smul' a u := by simp [smul_add,SemigroupAction.mul_smul]

theorem linPoly_e : linPoly k (e k) = Xp k := by simp [linPoly,e]
theorem linPoly_f : linPoly k (f k) = Yp k := by simp [linPoly,f]

/-- First Koszul differential on actual tensor products. -/
def d1 : K1 k →ₗ[k] P k := TensorProduct.lift
  (LinearMap.mk₂ k (fun p u => p * linPoly k u)
    (fun p q u => add_mul p q _) (fun a p u => smul_mul_assoc a p _)
    (fun p u v => by simp [mul_add])
    (fun a p u => by simp))

theorem d1_tmul (p : P k) (u : V k) :
    d1 k (p ⊗ₜ[k] u) = p * linPoly k u := rfl

/-- Alternating degree-two multiplication differential at unit polynomial coefficient. -/
def unitBilinear : V k →ₗ[k] V k →ₗ[k] K1 k :=
  (TensorProduct.mk k (P k) (V k)).comp (linPoly k)

def unitAlt1 : V k →ₗ[k] V k [⋀^Fin 1]→ₗ[k] K1 k where
  toFun u := AlternatingMap.ofSubsingleton k (V k) (K1 k) 0 (unitBilinear k u)
  map_add' u v := by ext w; simp [unitBilinear]
  map_smul' a u := by ext w; simp [unitBilinear]

def unitAlt2 : V k [⋀^Fin 2]→ₗ[k] K1 k :=
  AlternatingMap.alternatizeUncurryFin (unitAlt1 k)

def unitD2 : W k 2 →ₗ[k] K1 k :=
  exteriorPower.alternatingMapLinearEquiv (unitAlt2 k)

theorem unitD2_wedge (u v : V k) :
    unitD2 k (wedge k u v) = (linPoly k u ⊗ₜ[k] v) - (linPoly k v ⊗ₜ[k] u) := by
  rw [unitD2,wedge,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp [unitAlt2,AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    unitAlt1,unitBilinear,Fin.removeNth,sub_eq_add_neg]
  exact _root_.neg_one_mul (linPoly k v ⊗ₜ[k] u)

/-- Degree-two genuine Koszul differential from polynomial multiplication and
the universal alternating map on the actual exterior square. -/
def d2 : K2 k →ₗ[k] K1 k :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun p w => TensorProduct.map (LinearMap.mulLeft k p) LinearMap.id (unitD2 k w))
    (fun p q w => by
      dsimp only
      have h : LinearMap.mulLeft k (p+q) = LinearMap.mulLeft k p + LinearMap.mulLeft k q := by
        ext x; simp [LinearMap.mulLeft_apply,add_mul]
      rw [h,TensorProduct.map_add_left]; rfl)
    (fun a p w => by
      dsimp only
      have h : LinearMap.mulLeft k (a • p) = a • LinearMap.mulLeft k p := by
        ext x; simp [LinearMap.mulLeft_apply]
      rw [h,TensorProduct.map_smul_left]; rfl)
    (fun p u v => by simp) (fun a p w => by simp))

theorem d2_tmul_wedge (p : P k) (u v : V k) :
    d2 k (p ⊗ₜ[k] wedge k u v) =
      ((p * linPoly k u) ⊗ₜ[k] v) - ((p * linPoly k v) ⊗ₜ[k] u) := by
  change TensorProduct.map (LinearMap.mulLeft k p) LinearMap.id (unitD2 k (wedge k u v)) = _
  rw [unitD2_wedge,map_sub]
  rfl

theorem d_square_wedge (p : P k) (u v : V k) :
    d1 k (d2 k (p ⊗ₜ[k] wedge k u v)) = 0 := by
  rw [d2_tmul_wedge,map_sub,d1_tmul,d1_tmul]
  ring

theorem d_square : (d1 k).comp (d2 k) = 0 := by
  apply TensorProduct.ext'
  intro p w
  have he : ((d1 k).comp ((d2 k).comp (TensorProduct.mk k (P k) (W k 2) p))) =
      (0 : W k 2 →ₗ[k] P k) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    change d1 k (d2 k (p ⊗ₜ[k] exteriorPower.ιMulti k 2 a)) = 0
    have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [ha]
    exact d_square_wedge k p (a 0) (a 1)
  exact congrArg (fun g : W k 2 →ₗ[k] P k => g w) he

/-- Exterior left-wedge map is the actual alternating map curried at the vector. -/
def wedgeLeft (u : V k) : V k →ₗ[k] W k 2 :=
  (AlternatingMap.ofSubsingleton k (V k) (W k 2) (0 : Fin 1)).symm
    ((exteriorPower.ιMulti k 2).curryLeft u)

theorem wedgeLeft_apply (u v : V k) : wedgeLeft k u v = wedge k u v := by
  rfl

theorem wedge_swap (u v : V k) : wedge k v u = -wedge k u v := by
  have h := (exteriorPower.ιMulti k 2).map_swap ![u,v] (i:=0) (j:=1) (by decide)
  convert h using 1

/-- Actual h = partial_X ⊗ (e∧-) + partial_Y ⊗ (f∧-), valid on every degree-one chain. -/
def h1 : K1 k →ₗ[k] K2 k :=
  TensorProduct.map (pderiv (R:=k) (0:Fin 2)).toLinearMap (wedgeLeft k (e k)) +
    TensorProduct.map (pderiv (R:=k) (1:Fin 2)).toLinearMap (wedgeLeft k (f k))

theorem h1_tmul (p : P k) (v : V k) :
    h1 k (p ⊗ₜ[k] v) =
      (pderiv 0 p ⊗ₜ[k] wedge k (e k) v) +
        (pderiv 1 p ⊗ₜ[k] wedge k (f k) v) := by
  simp [h1, wedgeLeft_apply]

def cycle : K1 k := (Xp k ⊗ₜ[k] f k) - (Yp k ⊗ₜ[k] e k)

theorem variables_degree_one :
    (Xp k).IsHomogeneous 1 ∧ (Yp k).IsHomogeneous 1 :=
  ⟨isHomogeneous_X k _,isHomogeneous_X k _⟩

theorem cycle_closed : d1 k (cycle k) = 0 := by
  simp [cycle,d1_tmul,linPoly_e,linPoly_f,mul_comm]

theorem h_Xf :
    h1 k (Xp k ⊗ₜ[k] f k) = 1 ⊗ₜ[k] wedge k (e k) (f k) := by
  simp [h1_tmul,Xp,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]

theorem h_Ye :
    h1 k (Yp k ⊗ₜ[k] e k) = -((1:P k) ⊗ₜ[k] wedge k (e k) (f k)) := by
  simp [h1_tmul,Yp,pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),wedge_swap k (e k) (f k),TensorProduct.tmul_neg]

variable [CharZero k]

def homotopyPreimage : K2 k := (2 : k)⁻¹ • h1 k (cycle k)

theorem preimage_formula : homotopyPreimage k = 1 ⊗ₜ[k] wedge k (e k) (f k) := by
  rw [homotopyPreimage,cycle,map_sub,h_Xf,h_Ye,sub_neg_eq_add,← two_smul k,smul_smul]
  have h : (2:k) ≠ 0 := by norm_num
  simp [h]

theorem preimage_boundary : d2 k (homotopyPreimage k) = cycle k := by
  rw [preimage_formula,d2_tmul_wedge,linPoly_e,linPoly_f,one_mul,one_mul]
  rfl

end
end MathLibrary.HomologicalAlgebra.AbelianKoszulHomotopy
