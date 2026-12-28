import MathLibrary.HomologicalAlgebra.CyclicExtensionPullback
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open groupCohomology
open MathLibrary.HomologicalAlgebra.GroupExtensionH2
open MathLibrary.HomologicalAlgebra.CyclicExtensionPowers
open MathLibrary.HomologicalAlgebra.CyclicExtensionPullback
namespace MathLibrary.HomologicalAlgebra.CyclicFourEightExtension

abbrev G := Cyclic 4
abbrev N := Cyclic 8

abbrev trivial : MulDistribMulAction G N := trivialAction G N
attribute [local instance] trivial

/-- The four exact representatives 0,1,2,3 in the coefficient group. -/
def representative (a : Fin 4) : N := Multiplicative.ofAdd (a.val : ZMod 8)

theorem norm_range_exact (x : N) : (∃ b : N, b^4 = x) ↔
    x = (1:N) ∨ x = Multiplicative.ofAdd (4 : ZMod 8) := by
  -- Every assertion here is a calculation in the actual finite coefficient group.
  revert x
  decide

theorem representative_cover : ∀ x : N, ∃ a : Fin 4, ∃ b : N,
    representative a / x = b^4 := by decide

theorem representative_distinct_mod_norm : ∀ a b : Fin 4, ∀ x : N,
    representative a / representative b = x^4 → a=b := by decide

/-- Actual four classes in Mathlib H², written multiplicatively by the
already verified cyclic carry comparison. -/
noncomputable def classOf (a : Fin 4) : Cohomology 4 N :=
  trivialCarry (n:=4) (representative a)

theorem classOf_surjective : Function.Surjective classOf := by
  intro z
  obtain ⟨x,hx⟩ := trivialCarry_surjective (n:=4) (N:=N) z
  obtain ⟨a,b,h⟩ := representative_cover x
  have hk : representative a / x ∈ (trivialCarry (n:=4) (N:=N)).ker := by
    rw [← trivialCarry_ker]
    exact ⟨b,h.symm⟩
  change trivialCarry (n:=4) (representative a / x) = 1 at hk
  rw [map_div] at hk
  exact ⟨a,(div_eq_one.mp hk).trans hx⟩

theorem classOf_injective : Function.Injective classOf := by
  intro a b h
  have hk : representative a / representative b ∈ (trivialCarry (n:=4) (N:=N)).ker := by
    change trivialCarry (n:=4) (representative a / representative b) = 1
    rw [map_div,show trivialCarry (n:=4) (representative a) =
      trivialCarry (n:=4) (representative b) from h]
    exact div_self' _
  rw [← trivialCarry_ker] at hk
  obtain ⟨x,hx⟩ := hk
  exact representative_distinct_mod_norm a b x hx.symm

noncomputable def fourClasses : Fin 4 ≃ Cohomology 4 N :=
  Equiv.ofBijective classOf ⟨classOf_injective,classOf_surjective⟩

/-- True carry extension for each of the four actual representatives. -/
def invariant (a : Fin 4) : invariants 4 N := invariantElem (n:=4) (representative a)

def factor (a : Fin 4) : NormalCocycle G N := carryCocycle (invariant a)

abbrev E (a : Fin 4) := Twisted (factor a)

def extension (a : Fin 4) : GroupExtension N (E a) G :=
  Twisted.extension (factor a)

theorem extension_class (a : Fin 4) :
    extensionClass (extension a) (twisted_fixed_action (factor a)) = (classOf a).toAdd :=
  extensionClass_twisted (factor a)

theorem extension_inequivalent (a b : Fin 4) (h : a≠b) :
    ¬ Nonempty ((extension a).Equiv (extension b)) := by
  intro he
  have hc := (extensionClass_eq_iff (extension a) (extension b)
    (twisted_fixed_action (factor a)) (twisted_fixed_action (factor b))).2 he
  rw [extension_class,extension_class] at hc
  exact h (classOf_injective hc)

def kernelGenerator (a : Fin 4) : E a :=
  (extension a).inl (generator 8)

def liftGenerator (a : Fin 4) : E a :=
  carryLift (invariant a)

theorem kernel_power_eight (a : Fin 4) : kernelGenerator a ^ 8 = 1 := by
  rw [kernelGenerator,← map_pow,generator_pow_n,map_one]

theorem lift_power_four (a : Fin 4) :
    liftGenerator a ^ 4 = kernelGenerator a ^ a.val := by
  calc
    liftGenerator a ^ 4 = (extension a).inl (invariant a) := carryLift_power_n (invariant a)
    _ = (extension a).inl (generator 8 ^ a.val) := by
      congr 1
      change (a.val : ZMod 8) = (generator 8 ^ a.val).toAdd
      rw [generator_pow]
    _ = kernelGenerator a ^ a.val := map_pow _ _ _

theorem commute_generators (a : Fin 4) :
    liftGenerator a * kernelGenerator a = kernelGenerator a * liftGenerator a := by
  exact (Twisted.extension_action (factor a) (liftGenerator a) (generator 8)).symm

/-- The underlying elements of each true 32-element twisted group, without
changing its existing group multiplication. -/
def ofCoords (a : Fin 4) (x : N × G) : E a := ⟨x.1,x.2⟩

def coords (a : Fin 4) : E a ≃ N × G where
  toFun x := (x.kernel,x.base)
  invFun := ofCoords a
  left_inv x := by cases x; rfl
  right_inv x := rfl



/-- All fixed-action actual group extensions occur among the four,
not only the explicitly constructed carry extensions. -/
theorem allExtensionsCovered {H : Type} [Group H] (S : GroupExtension N H G)
    (HS : FixedAction S) : ∃ a : Fin 4, Nonempty ((extension a).Equiv S) := by
  obtain ⟨a,ha⟩ := classOf_surjective (Multiplicative.ofAdd (extensionClass S HS))
  refine ⟨a,(extensionClass_eq_iff _ _ (twisted_fixed_action (factor a)) HS).1 ?_⟩
  change extensionClass (extension a) (twisted_fixed_action (factor a)) = extensionClass S HS
  rw [extension_class]
  exact ha

/-- The explicit group isomorphism for a=0, induced by r↦(0,1), T↦(1,0). -/
def mapZero (x : E 0) : G × N := (x.base,x.kernel)

/-- For a=1, r↦4, T↦1 in the additive coordinates of C32. -/
def mapOne (x : E 1) : Cyclic 32 :=
  Multiplicative.ofAdd (↑(4*x.kernel.toAdd.val+x.base.toAdd.val) : ZMod 32)

/-- For a=2, r↦(1,2), T↦(0,1) in C2×C16. -/
def mapTwo (x : E 2) : Cyclic 2 × Cyclic 16 :=
  (Multiplicative.ofAdd (x.kernel.toAdd.val : ZMod 2),
   Multiplicative.ofAdd (↑(2*x.kernel.toAdd.val+x.base.toAdd.val) : ZMod 16))

/-- For a=3, r↦12, T↦1 in C32; 3·12 ≡4 modulo 32. -/
def mapThree (x : E 3) : Cyclic 32 :=
  Multiplicative.ofAdd (↑(12*x.kernel.toAdd.val+x.base.toAdd.val) : ZMod 32)

/-- The finite certificates use only the actual 8×4 coordinate set, actual
carry multiplication of the previously verified group, and exact arithmetic
of finite cyclic groups. No abstract assumption of the desired isomorphisms. -/
theorem mapZero_mul_coords : ∀ x y : N × G,
    mapZero (ofCoords 0 x * ofCoords 0 y) = mapZero (ofCoords 0 x) * mapZero (ofCoords 0 y) := by decide

theorem mapOne_mul_coords : ∀ x y : N × G,
    mapOne (ofCoords 1 x * ofCoords 1 y) = mapOne (ofCoords 1 x) * mapOne (ofCoords 1 y) := by decide

theorem mapTwo_mul_coords : ∀ x y : N × G,
    mapTwo (ofCoords 2 x * ofCoords 2 y) = mapTwo (ofCoords 2 x) * mapTwo (ofCoords 2 y) := by decide

theorem mapThree_mul_coords : ∀ x y : N × G,
    mapThree (ofCoords 3 x * ofCoords 3 y) = mapThree (ofCoords 3 x) * mapThree (ofCoords 3 y) := by decide

theorem mapZero_inj_coords : ∀ x y : N × G,
    mapZero (ofCoords 0 x) = mapZero (ofCoords 0 y) → x=y := by decide

theorem mapOne_inj_coords : ∀ x y : N × G,
    mapOne (ofCoords 1 x) = mapOne (ofCoords 1 y) → x=y := by decide

theorem mapTwo_inj_coords : ∀ x y : N × G,
    mapTwo (ofCoords 2 x) = mapTwo (ofCoords 2 y) → x=y := by decide

theorem mapThree_inj_coords : ∀ x y : N × G,
    mapThree (ofCoords 3 x) = mapThree (ofCoords 3 y) → x=y := by decide

theorem mapZero_surj_coords : ∀ z : G × N, ∃ x : N × G,
    mapZero (ofCoords 0 x) = z := by decide

theorem mapOne_surj_coords : ∀ z : Cyclic 32, ∃ x : N × G,
    mapOne (ofCoords 1 x) = z := by decide

theorem mapTwo_surj_coords : ∀ z : Cyclic 2 × Cyclic 16, ∃ x : N × G,
    mapTwo (ofCoords 2 x) = z := by decide

theorem mapThree_surj_coords : ∀ z : Cyclic 32, ∃ x : N × G,
    mapThree (ofCoords 3 x) = z := by decide

/-- Converts verified concrete coordinate equations into an actual
multiplicative equivalence of the existing twisted group. -/
noncomputable def isoFromCoords (a : Fin 4) {H : Type} [Group H] (f : E a → H)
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
    have he := hInj (m,g) (n,k) h
    exact congrArg (ofCoords a) he
  · intro z
    obtain ⟨x,h⟩ := hSurj z
    exact ⟨ofCoords a x,h⟩

noncomputable def middleZero : E 0 ≃* (Cyclic 4 × Cyclic 8) :=
  isoFromCoords 0 mapZero (by decide) mapZero_mul_coords mapZero_inj_coords mapZero_surj_coords

noncomputable def middleOne : E 1 ≃* Cyclic 32 :=
  isoFromCoords 1 mapOne (by decide) mapOne_mul_coords mapOne_inj_coords mapOne_surj_coords

noncomputable def middleTwo : E 2 ≃* (Cyclic 2 × Cyclic 16) :=
  isoFromCoords 2 mapTwo (by decide) mapTwo_mul_coords mapTwo_inj_coords mapTwo_surj_coords

noncomputable def middleThree : E 3 ≃* Cyclic 32 :=
  isoFromCoords 3 mapThree (by decide) mapThree_mul_coords mapThree_inj_coords mapThree_surj_coords

/-- The two genuine C32 middle groups are isomorphic as groups but
inequivalent as extensions with the specified kernel and quotient. -/
noncomputable def oneThreeMiddleIso : E 1 ≃* E 3 := middleOne.trans middleThree.symm

theorem oneThreeInequivalent : ¬ Nonempty ((extension 1).Equiv (extension 3)) :=
  extension_inequivalent 1 3 (by decide)

end MathLibrary.HomologicalAlgebra.CyclicFourEightExtension
