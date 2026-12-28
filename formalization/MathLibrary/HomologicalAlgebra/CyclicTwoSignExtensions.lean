import MathLibrary.HomologicalAlgebra.CyclicExtensionPowers
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

open groupCohomology
open MathLibrary.HomologicalAlgebra.GroupExtensionH2
open MathLibrary.HomologicalAlgebra.CyclicExtensionPowers
namespace MathLibrary.HomologicalAlgebra.CyclicTwoSignExtensions

abbrev G := Cyclic 2
abbrev N := Cyclic 4

/-- The real action of C2 by inversion of C4, corresponding to negation
in the source's additive coefficient notation. -/
def act (g : G) (x : N) : N := if g=1 then x else x⁻¹

theorem act_one : ∀ x : N, act 1 x = x := by decide
theorem act_mul : ∀ (g h : G) (x : N), act (g*h) x = act g (act h x) := by decide
theorem act_on_product : ∀ (g : G) (x y : N), act g (x*y) = act g x * act g y := by decide
theorem act_on_one : ∀ g : G, act g (1:N) = 1 := by decide

abbrev signAction : MulDistribMulAction G N where
  smul := act
  one_smul := act_one
  mul_smul := act_mul
  smul_mul := act_on_product
  smul_one := act_on_one

attribute [local instance] signAction

theorem generator_action (x : N) : generator 2 • x = x⁻¹ := by
  change act (generator 2) x = _
  rw [act,if_neg (by decide)]

def representative (a : G) : N :=
  Multiplicative.ofAdd (↑(2*a.toAdd.val) : ZMod 4)

theorem fixed_coefficients_exact : ∀ x : N,
    (∀ g : G, act g x = x) ↔ x = 1 ∨ x = Multiplicative.ofAdd (2 : ZMod 4) := by decide

theorem representative_fixed : ∀ (a g : G), act g (representative a) = representative a := by decide

theorem representative_mul : ∀ a b : G, representative (a*b) = representative a * representative b := by decide

theorem representative_cover : ∀ x : N, (∀ g : G, act g x = x) →
    ∃ a : G, representative a = x := by decide

theorem representative_inj : ∀ a b : G, representative a = representative b → a=b := by decide

/-- The true C2 of invariant elements {0,2}, with the actual inherited
subgroup law, before passing to cohomology. -/
def invariantHom : G →* invariants 2 N where
  toFun a := ⟨representative a, fun g => representative_fixed a g⟩
  map_one' := Subtype.ext (by decide)
  map_mul' a b := Subtype.ext (representative_mul a b)

theorem invariant_surjective : Function.Surjective invariantHom := by
  intro x
  obtain ⟨a,ha⟩ := representative_cover x (fun g => x.property g)
  exact ⟨a,Subtype.ext ha⟩

theorem invariant_injective : Function.Injective invariantHom := by
  intro a b h
  exact representative_inj a b (congrArg Subtype.val h)

theorem normProduct_zero : ∀ b : N, normProduct (n:=2) b 2 = 1 := by decide

/-- The genuine norm of this action is zero additively. -/
theorem norm_zero (b : N) : normHom (n:=2) b = 1 :=
  Subtype.ext (normProduct_zero b)

/-- The genuine H² group, not just the set of allowed factor sets. -/
noncomputable def classHom : G →* Cohomology 2 N :=
  (carryHom (n:=2)).comp invariantHom

theorem classHom_surjective : Function.Surjective classHom :=
  carryHom_surjective.comp invariant_surjective

theorem classHom_injective : Function.Injective classHom := by
  intro a b h
  apply invariant_injective
  have hk : invariantHom a / invariantHom b ∈ (carryHom (n:=2) (N:=N)).ker := by
    change carryHom (n:=2) (invariantHom a / invariantHom b) = 1
    rw [map_div,show carryHom (n:=2) (invariantHom a) =
      carryHom (n:=2) (invariantHom b) from h]
    exact div_self' _
  rw [← norm_range_eq_carry_ker] at hk
  obtain ⟨x,hx⟩ := hk
  rw [norm_zero] at hx
  exact div_eq_one.mp hx.symm

/-- Actual H²(C₂,Z/4 with sign action) is isomorphic as an additive group
to Z/2, translated into multiplicative notation. -/
noncomputable def twoClasses : G ≃* Cohomology 2 N :=
  MulEquiv.ofBijective classHom ⟨classHom_injective,classHom_surjective⟩

def factor (a : G) : NormalCocycle G N := carryCocycle (invariantHom a)

abbrev E (a : G) := Twisted (factor a)

def extension (a : G) : GroupExtension N (E a) G := Twisted.extension (factor a)

theorem extension_class (a : G) :
    extensionClass (extension a) (twisted_fixed_action (factor a)) = (classHom a).toAdd :=
  extensionClass_twisted (factor a)

theorem extension_inequivalent (a b : G) (h : a≠b) :
    ¬ Nonempty ((extension a).Equiv (extension b)) := by
  intro he
  have hc := (extensionClass_eq_iff (extension a) (extension b)
    (twisted_fixed_action (factor a)) (twisted_fixed_action (factor b))).2 he
  rw [extension_class,extension_class] at hc
  exact h (classHom_injective hc)

theorem allExtensionsCovered {H : Type} [Group H] (S : GroupExtension N H G)
    (HS : FixedAction S) : ∃ a : G, Nonempty ((extension a).Equiv S) := by
  obtain ⟨a,ha⟩ := classHom_surjective (Multiplicative.ofAdd (extensionClass S HS))
  refine ⟨a,(extensionClass_eq_iff _ _ (twisted_fixed_action (factor a)) HS).1 ?_⟩
  change extensionClass (extension a) (twisted_fixed_action (factor a)) = extensionClass S HS
  rw [extension_class]
  exact ha

def kernelGenerator (a : G) : E a := (extension a).inl (generator 4)

def liftGenerator (a : G) : E a := carryLift (invariantHom a)

theorem kernel_power_four (a : G) : kernelGenerator a ^ 4 = 1 := by
  rw [kernelGenerator,← map_pow,generator_pow_n,map_one]

theorem conjugation_relation (a : G) :
    liftGenerator a * kernelGenerator a * (liftGenerator a)⁻¹ = (kernelGenerator a)⁻¹ := by
  have h := (fixedAction_iff_conjugation (extension a)).1 (twisted_fixed_action (factor a))
    (liftGenerator a) (generator 4)
  change liftGenerator a * kernelGenerator a * (liftGenerator a)⁻¹ =
    (extension a).inl ((generator 2) • (generator 4)) at h
  rw [generator_action,map_inv] at h
  exact h

abbrev aZero : G := 1
abbrev aTwo : G := generator 2

theorem representative_zero : representative aZero = 1 := by decide
theorem representative_two : representative aTwo = generator 4^2 := by decide

theorem lift_square_zero : liftGenerator aZero ^ 2 = 1 := by
  calc
    _ = (extension aZero).inl (invariantHom aZero) := carryLift_power_n (invariantHom aZero)
    _ = (extension aZero).inl (1:N) := congrArg (extension aZero).inl representative_zero
    _ = 1 := map_one _

theorem lift_square_two : liftGenerator aTwo ^ 2 = kernelGenerator aTwo ^ 2 := by
  calc
    _ = (extension aTwo).inl (invariantHom aTwo) := carryLift_power_n (invariantHom aTwo)
    _ = (extension aTwo).inl (generator 4^2) := congrArg (extension aTwo).inl representative_two
    _ = _ := map_pow _ _ _

/-- The coordinate map sends r^m T^j to the standard actual dihedral
element, remembering that Mathlib uses sr^i rather than r^i s. -/
def mapDihedral (x : E aZero) : DihedralGroup 4 :=
  if x.base=1 then DihedralGroup.r x.kernel.toAdd else DihedralGroup.sr (-x.kernel.toAdd)

/-- The analogous map to the actual quaternion group Q8, whose generators
are a(1) and xa(0). -/
def mapQuaternion (x : E aTwo) : QuaternionGroup 2 :=
  if x.base=1 then QuaternionGroup.a x.kernel.toAdd else QuaternionGroup.xa (-x.kernel.toAdd)

def ofCoords (a : G) (p : N × G) : E a := ⟨p.1,p.2⟩

theorem dihedral_mul_coords : ∀ x y : N × G,
    mapDihedral (ofCoords aZero x * ofCoords aZero y) =
      mapDihedral (ofCoords aZero x) * mapDihedral (ofCoords aZero y) := by decide

theorem quaternion_mul_coords : ∀ x y : N × G,
    mapQuaternion (ofCoords aTwo x * ofCoords aTwo y) =
      mapQuaternion (ofCoords aTwo x) * mapQuaternion (ofCoords aTwo y) := by decide

theorem dihedral_inj_coords : ∀ x y : N × G,
    mapDihedral (ofCoords aZero x) = mapDihedral (ofCoords aZero y) → x=y := by decide

theorem quaternion_inj_coords : ∀ x y : N × G,
    mapQuaternion (ofCoords aTwo x) = mapQuaternion (ofCoords aTwo y) → x=y := by decide

theorem dihedral_surj_coords : ∀ z : DihedralGroup 4, ∃ x : N × G,
    mapDihedral (ofCoords aZero x) = z := by decide

theorem quaternion_surj_coords : ∀ z : QuaternionGroup 2, ∃ x : N × G,
    mapQuaternion (ofCoords aTwo x) = z := by decide

/-- Actual multiplication isomorphism from certified coordinate maps. -/
noncomputable def isoFromCoords (a : G) {H : Type} [Group H] (f : E a → H)
    (hOne : f 1 = 1)
    (hMul : ∀ x y : N × G, f (ofCoords a x * ofCoords a y) = f (ofCoords a x) * f (ofCoords a y))
    (hInj : ∀ x y : N × G, f (ofCoords a x) = f (ofCoords a y) → x=y)
    (hSurj : ∀ z : H, ∃ x : N × G, f (ofCoords a x) = z) :
    E a ≃* H := by
  let F : E a →* H := {
    toFun := f
    map_one' := hOne
    map_mul' x y := by
      obtain ⟨m,g⟩ := x
      obtain ⟨n,k⟩ := y
      exact hMul (m,g) (n,k) }
  apply MulEquiv.ofBijective F
  refine ⟨?_,?_⟩
  · intro x y h
    obtain ⟨m,g⟩ := x
    obtain ⟨n,k⟩ := y
    exact congrArg (ofCoords a) (hInj (m,g) (n,k) h)
  · intro z
    obtain ⟨x,h⟩ := hSurj z
    exact ⟨ofCoords a x,h⟩

noncomputable def middleDihedral : E aZero ≃* DihedralGroup 4 :=
  isoFromCoords aZero mapDihedral (by decide) dihedral_mul_coords dihedral_inj_coords dihedral_surj_coords

noncomputable def middleQuaternion : E aTwo ≃* QuaternionGroup 2 :=
  isoFromCoords aTwo mapQuaternion (by decide) quaternion_mul_coords quaternion_inj_coords quaternion_surj_coords

theorem dihedral_kernel_image : middleDihedral (kernelGenerator aZero) = DihedralGroup.r 1 := by
  change mapDihedral (kernelGenerator aZero) = _
  decide

theorem dihedral_lift_image : middleDihedral (liftGenerator aZero) = DihedralGroup.sr 0 := by
  change mapDihedral (liftGenerator aZero) = _
  decide

theorem quaternion_kernel_image : middleQuaternion (kernelGenerator aTwo) = QuaternionGroup.a 1 := by
  change mapQuaternion (kernelGenerator aTwo) = _
  decide

theorem quaternion_lift_image : middleQuaternion (liftGenerator aTwo) = QuaternionGroup.xa 0 := by
  change mapQuaternion (liftGenerator aTwo) = _
  decide

theorem two_extensions_inequivalent : ¬ Nonempty ((extension aZero).Equiv (extension aTwo)) :=
  extension_inequivalent aZero aTwo (by decide)

end MathLibrary.HomologicalAlgebra.CyclicTwoSignExtensions
