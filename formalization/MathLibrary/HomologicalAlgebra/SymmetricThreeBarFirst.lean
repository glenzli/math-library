import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The genuine homogeneous group resolution in degrees one and two,
and integral-linear coordinates on H¹(S₃, ℤ/6) for trivial coefficients. -/
set_option autoImplicit false
open CategoryTheory Finsupp Equiv
namespace MathLibrary.HomologicalAlgebra.SymmetricThreeBarFirst
noncomputable section

section Bar
variable {G : Type} [Group G]

abbrev P (n : ℕ) := (Fin (n+1) → G) →₀ ℤ
def vertex (a : G) : P (G := G) 0 := single ![a] 1
def edge (a b : G) : P (G := G) 1 := single ![a,b] 1
def triangle (a b c : G) : P (G := G) 2 := single ![a,b,c] 1
def d1 : P (G := G) 1 →ₗ[ℤ] P (G := G) 0 := Rep.standardComplex.d ℤ G 1
def d2 : P (G := G) 2 →ₗ[ℤ] P (G := G) 1 := Rep.standardComplex.d ℤ G 2

theorem d1_actual (x : P (G := G) 1) :
    ((Rep.standardComplex ℤ G).d 1 0).hom x = d1 x :=
  Rep.standardComplex.d_apply ℤ G x

theorem d2_actual (x : P (G := G) 2) :
    ((Rep.standardComplex ℤ G).d 2 1).hom x = d2 x :=
  Rep.standardComplex.d_apply ℤ G x

omit [Group G] in
theorem d1_edge (a b : G) : d1 (edge a b) = vertex b - vertex a := by
  rw [d1, edge, Rep.standardComplex.d_of]
  have e0 : (![a,b] : Fin 2 → G) ∘ (0 : Fin 2).succAbove = ![b] := by
    funext i; fin_cases i; rfl
  have e1 : (![a,b] : Fin 2 → G) ∘ (1 : Fin 2).succAbove = ![a] := by
    funext i; fin_cases i; rfl
  rw [Fin.sum_univ_two,e0,e1]
  simp [vertex, sub_eq_add_neg, ← Finsupp.single_neg]

omit [Group G] in
theorem d2_triangle (a b c : G) :
    d2 (triangle a b c) = edge b c - edge a c + edge a b := by
  rw [d2, triangle, Rep.standardComplex.d_of]
  have e0 : (![a,b,c] : Fin 3 → G) ∘ (0 : Fin 3).succAbove = ![b,c] := by
    funext i; fin_cases i <;> rfl
  have e1 : (![a,b,c] : Fin 3 → G) ∘ (1 : Fin 3).succAbove = ![a,c] := by
    funext i; fin_cases i <;> rfl
  have e2 : (![a,b,c] : Fin 3 → G) ∘ (2 : Fin 3).succAbove = ![a,b] := by
    funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three,e0,e1,e2]
  simp [edge, sub_eq_add_neg, ← Finsupp.single_neg]

theorem vertex_action (g a : G) :
    ((Rep.standardComplex ℤ G).X 0).ρ g (vertex a) = vertex (g*a) := by
  change Representation.ofMulAction ℤ G (Fin 1 → G) g (single ![a] 1) = vertex (g*a)
  rw [Representation.ofMulAction_single]
  congr
  funext i; fin_cases i; rfl

theorem edge_action (g a b : G) :
    ((Rep.standardComplex ℤ G).X 1).ρ g (edge a b) = edge (g*a) (g*b) := by
  change Representation.ofMulAction ℤ G (Fin 2 → G) g (single ![a,b] 1) = edge (g*a) (g*b)
  rw [Representation.ofMulAction_single]
  congr
  funext i; fin_cases i <;> rfl

theorem d1_generator (g : G) : d1 (edge 1 g) = vertex g - vertex 1 :=
  d1_edge _ _

theorem d2_generator (g h : G) :
    d2 (triangle 1 g (g*h)) = edge g (g*h) - edge 1 (g*h) + edge 1 g :=
  d2_triangle _ _ _

theorem d1_generator_action (g : G) :
    d1 (edge 1 g) = ((Rep.standardComplex ℤ G).X 0).ρ g (vertex 1) - vertex 1 := by
  rw [vertex_action, mul_one, d1_generator]
  rfl

theorem d2_generator_action (g h : G) :
    d2 (triangle 1 g (g*h)) =
      ((Rep.standardComplex ℤ G).X 1).ρ g (edge 1 h) - edge 1 (g*h) + edge 1 g := by
  rw [edge_action, mul_one, d2_generator]
  rfl

omit [Group G] in
theorem direct_boundary_cancel (a b c : G) : d1 (d2 (triangle a b c)) = 0 := by
  rw [d2_triangle, map_add, map_sub, d1_edge, d1_edge, d1_edge]
  abel

omit [Group G] in
theorem boundary_cancel_all : (d1 (G := G)).comp d2 = (0 : P (G := G) 2 →ₗ[ℤ] P (G := G) 0) := by
  ext v a
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv]
  change (d1 (d2 (triangle (v 0) (v 1) (v 2)))) a = 0
  rw [direct_boundary_cancel, Finsupp.zero_apply]

end Bar

abbrev S3 := Equiv.Perm (Fin 3)
abbrev Chars := Additive S3 →+ ZMod 6
abbrev coeff : Rep ℤ S3 := Rep.trivial ℤ S3 (ZMod 6)

def signModSix : ℤˣ →* Multiplicative (ZMod 6) where
  toFun u := Multiplicative.ofAdd (if u = 1 then 0 else 3)
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    all_goals decide

def signChar : Chars :=
  AddMonoidHom.toMultiplicativeRight.symm (signModSix.comp Perm.sign)

theorem signChar_swap (i j : Fin 3) (h : i ≠ j) :
    signChar (Additive.ofMul (Equiv.swap i j)) = 3 := by
  change (if Perm.sign (Equiv.swap i j) = 1 then 0 else 3) = (3 : ZMod 6)
  rw [Perm.sign_swap h, if_neg (by decide)]

theorem swap_values_equal (f : Chars) (i j : Fin 3) (h : i ≠ j) :
    f (Additive.ofMul (Equiv.swap i j)) = f (Additive.ofMul (Equiv.swap 0 1)) := by
  have hex : ∀ i j : Fin 3, i ≠ j → ∃ σ : S3, σ 0 = i ∧ σ 1 = j := by decide
  obtain ⟨σ, hi, hj⟩ := hex i j h
  have he := Equiv.mul_swap_eq_swap_mul σ (0 : Fin 3) 1
  rw [hi,hj] at he
  have hc := congrArg (fun g : S3 => f (Additive.ofMul g)) he
  change f (Additive.ofMul σ + Additive.ofMul (Equiv.swap 0 1)) =
    f (Additive.ofMul (Equiv.swap i j) + Additive.ofMul σ) at hc
  simp only [map_add] at hc
  rw [add_comm (f (Additive.ofMul σ))] at hc
  exact add_right_cancel hc.symm

theorem char_determined (f g : Chars)
    (h : f (Additive.ofMul (Equiv.swap 0 1)) = g (Additive.ofMul (Equiv.swap 0 1))) :
    f = g := by
  ext x
  change f (Additive.ofMul x) = g (Additive.ofMul x)
  induction x using Equiv.Perm.swap_induction_on with
  | one => exact (map_zero f).trans (map_zero g).symm
  | swap_mul σ i j hij ih =>
    change f (Additive.ofMul (Equiv.swap i j) + Additive.ofMul σ) =
      g (Additive.ofMul (Equiv.swap i j) + Additive.ofMul σ)
    simp only [map_add]
    rw [swap_values_equal f i j hij, swap_values_equal g i j hij, h, ih]

theorem char_eval_two_torsion (f : Chars) :
    f (Additive.ofMul (Equiv.swap 0 1)) + f (Additive.ofMul (Equiv.swap 0 1)) = 0 := by
  rw [← map_add]
  change f (Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 0 1 : S3)) = 0
  rw [Equiv.swap_mul_self]
  exact map_zero f

theorem two_torsion_cases (a : ZMod 6) (h : a+a = 0) : a = 0 ∨ a = 3 := by
  have ht : ∀ a : ZMod 6, a+a = 0 → a = 0 ∨ a = 3 := by decide
  exact ht a h

theorem char_cases (f : Chars) : f = 0 ∨ f = signChar := by
  rcases two_torsion_cases _ (char_eval_two_torsion f) with h | h
  · left; apply char_determined; exact h
  · right; apply char_determined; rw [h, signChar_swap _ _ (by decide)]

theorem signChar_ne_zero : signChar ≠ 0 := by
  intro h
  have hh := congrArg (fun f : Chars => f (Additive.ofMul (Equiv.swap 0 1))) h
  change signChar (Additive.ofMul (Equiv.swap 0 1)) = 0 at hh
  rw [signChar_swap _ _ (by decide)] at hh
  exact (by decide : (3 : ZMod 6) ≠ 0) hh

theorem signChar_add_self : signChar + signChar = 0 := by
  apply char_determined
  change signChar (Additive.ofMul (Equiv.swap 0 1)) +
    signChar (Additive.ofMul (Equiv.swap 0 1)) = 0
  exact char_eval_two_torsion signChar

def fromTwo : ZMod 2 →+ Chars where
  toFun a := if a = 0 then 0 else signChar
  map_zero' := by simp
  map_add' a b := by
    fin_cases a <;> fin_cases b
    · change (if (0+0 : ZMod 2) = 0 then 0 else signChar) = (if (0 : ZMod 2) = 0 then 0 else signChar) + (if (0 : ZMod 2) = 0 then 0 else signChar)
      simp
    · change (if (0+1 : ZMod 2) = 0 then 0 else signChar) = (if (0 : ZMod 2) = 0 then 0 else signChar) + (if (1 : ZMod 2) = 0 then 0 else signChar)
      simp
    · change (if (1+0 : ZMod 2) = 0 then 0 else signChar) = (if (1 : ZMod 2) = 0 then 0 else signChar) + (if (0 : ZMod 2) = 0 then 0 else signChar)
      simp
    · change (if (1+1 : ZMod 2) = 0 then 0 else signChar) =
        (if (1 : ZMod 2) = 0 then 0 else signChar) + (if (1 : ZMod 2) = 0 then 0 else signChar)
      rw [if_pos (by decide), if_neg (by decide), signChar_add_self]

theorem fromTwo_bijective : Function.Bijective fromTwo := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; exact signChar_ne_zero h.symm
    · exfalso; exact signChar_ne_zero h
    · rfl
  · intro f
    rcases char_cases f with rfl | rfl
    · exact ⟨0, by simp [fromTwo]⟩
    · exact ⟨1, rfl⟩

def characterCoordinates : Chars ≃ₗ[ℤ] ZMod 2 :=
  (LinearEquiv.ofBijective fromTwo.toIntLinearMap fromTwo_bijective).symm

def H1Coordinates : groupCohomology coeff 1 ≅ ModuleCat.of ℤ (ZMod 2) :=
  groupCohomology.H1IsoOfIsTrivial coeff ≪≫ characterCoordinates.toModuleIso

end
end MathLibrary.HomologicalAlgebra.SymmetricThreeBarFirst
