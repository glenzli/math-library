import MathLibrary.HomologicalAlgebra.CyclicExtensionPullback
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 600000

open groupCohomology
open MathLibrary.HomologicalAlgebra.GroupExtensionH2
namespace MathLibrary.HomologicalAlgebra.KleinFactorSet

/-- Multiplicative translations of the Klein four-group and the order-two
additive coefficient group in Exercise 16.4. -/
abbrev V := Multiplicative (ZMod 2 × ZMod 2)
abbrev N := Multiplicative (ZMod 2)

abbrev trivial : MulDistribMulAction V N :=
  CyclicExtensionPullback.trivialAction V N

attribute [local instance] trivial

/-- The exact bilinear factor set c((x,y),(x',y')) = xy' in additive
coordinates. -/
def form (gh : V × V) : N :=
  Multiplicative.ofAdd (gh.1.toAdd.1 * gh.2.toAdd.2)

theorem form_cocycle : IsMulCocycle₂ form := by
  intro g h j
  change ((g.toAdd.1+h.toAdd.1)*j.toAdd.2) + g.toAdd.1*h.toAdd.2 =
    h.toAdd.1*j.toAdd.2 + g.toAdd.1*(h.toAdd.2+j.toAdd.2)
  ring

theorem form_left_one (g : V) : form (1,g) = 1 := by
  change (0:ZMod 2)*g.toAdd.2 = 0
  exact zero_mul _

theorem form_right_one (g : V) : form (g,1) = 1 := by
  change g.toAdd.1*(0:ZMod 2) = 0
  exact mul_zero _

def factorSet : NormalCocycle V N :=
  ⟨form,form_cocycle,form_left_one,form_right_one⟩

def v : V := Multiplicative.ofAdd (1,0)

def w : V := Multiplicative.ofAdd (0,1)

def nonzeroKernel : N := Multiplicative.ofAdd 1

theorem form_vw : form (v,w) = nonzeroKernel := by decide

theorem form_wv : form (w,v) = 1 := by decide

theorem nonzeroKernel_ne_one : nonzeroKernel ≠ 1 := by decide

/-- Every genuine coboundary on an abelian group with trivial coefficient
action is symmetric. -/
theorem coboundary_symmetric (a : V → N) (g h : V) :
    coboundary a (g,h) = coboundary a (h,g) := by
  change a h / a (g*h) * a g = a g / a (h*g) * a h
  rw [mul_comm h g,div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

theorem form_not_coboundary :
    ¬ ∃ a : V → N, ∀ g h, coboundary a (g,h) = form (g,h) := by
  rintro ⟨a,ha⟩
  have h := coboundary_symmetric a v w
  rw [ha,ha,form_vw,form_wv] at h
  exact nonzeroKernel_ne_one h

/-- The source's nonzero class in actual Mathlib H², not a formal symbol
standing for an unevaluated extension. -/
noncomputable def classH2 : H2 (coeff V N) :=
  cohomologyClass form form_cocycle

theorem classH2_ne_zero : classH2 ≠ 0 := by
  intro h
  have hh : cohomologyClass form form_cocycle =
    cohomologyClass (zeroCocycle (G:=V) (N:=N)).val zeroCocycle.cocycle :=
    h.trans zeroCocycle_class.symm
  obtain ⟨a,ha⟩ := (cohomologyClass_eq_iff _ _ _ _).1 hh
  apply form_not_coboundary
  refine ⟨a,?_⟩
  intro g j
  simpa [zeroCocycle] using ha g j

/-- The actual twisted group constructed by the established classification
and its genuine short exact extension. -/
abbrev E := Twisted factorSet

def extension : GroupExtension N E V := Twisted.extension factorSet

theorem extension_class : extensionClass extension (twisted_fixed_action factorSet) = classH2 :=
  extensionClass_twisted factorSet

theorem extension_nonsplit : ¬ Nonempty extension.Splitting := by
  intro hs
  apply classH2_ne_zero
  rw [← extension_class]
  exact (extensionClass_zero_iff_split extension (twisted_fixed_action factorSet)).2 hs

/-- The actual two specified lifts. -/
def U : E := ⟨1,v⟩

def W : E := ⟨1,w⟩

theorem U_lifts : extension.rightHom U = v := rfl

theorem W_lifts : extension.rightHom W = w := rfl

theorem UW_kernel : (U*W).kernel = nonzeroKernel := by
  rw [Twisted.kernel_mul]
  change (1:N)*1*form (v,w) = _
  rw [form_vw,one_mul,one_mul]

theorem WU_kernel : (W*U).kernel = 1 := by
  rw [Twisted.kernel_mul]
  change (1:N)*1*form (w,v) = _
  rw [form_wv,one_mul,one_mul]

theorem UW_base : (U*W).base = v*w := rfl

theorem WU_base : (W*U).base = v*w := by
  rw [Twisted.base_mul]
  exact mul_comm _ _

theorem UW_ne_WU : U*W ≠ W*U := by
  intro h
  have hh := congrArg Twisted.kernel h
  rw [UW_kernel,WU_kernel] at hh
  exact nonzeroKernel_ne_one hh

/-- The actual nonabelian intermediate group has the expected two distinct
lifts of order two. -/
theorem U_sq : U^2 = 1 := by
  rw [pow_two]
  apply Twisted.ext'
  · change (1:N)*1*form (v,v) = 1
    decide
  · change v*v = 1
    decide

theorem W_sq : W^2 = 1 := by
  rw [pow_two]
  apply Twisted.ext'
  · change (1:N)*1*form (w,w) = 1
    decide
  · change w*w = 1
    decide

theorem U_ne_one : U ≠ 1 := by
  intro h
  have hh := congrArg Twisted.base h
  change v = 1 at hh
  exact (by decide : v ≠ 1) hh

theorem W_ne_one : W ≠ 1 := by
  intro h
  have hh := congrArg Twisted.base h
  change w = 1 at hh
  exact (by decide : w ≠ 1) hh

theorem U_order : orderOf U = 2 := orderOf_eq_prime U_sq U_ne_one

theorem W_order : orderOf W = 2 := orderOf_eq_prime W_sq W_ne_one

theorem product_sq : (U*W)^2 = extension.inl nonzeroKernel := by
  rw [pow_two]
  apply Twisted.ext'
  · change ((U*W).kernel * (U*W).kernel * form ((U*W).base,(U*W).base)) = nonzeroKernel
    rw [UW_kernel,UW_base]
    decide
  · change (U*W).base * (U*W).base = 1
    rw [UW_base]
    decide

theorem product_sq_ne_one : (U*W)^2 ≠ 1 := by
  rw [product_sq]
  intro h
  have hh := congrArg Twisted.kernel h
  change nonzeroKernel = 1 at hh
  exact nonzeroKernel_ne_one hh

theorem kernel_nonzero_sq : (extension.inl nonzeroKernel)^2 = 1 := by
  rw [← map_pow]
  have h : nonzeroKernel^2 = 1 := by decide
  rw [h,map_one]

theorem product_fourth : (U*W)^4 = 1 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,product_sq,kernel_nonzero_sq]

theorem product_order : orderOf (U*W) = 4 := by
  exact orderOf_eq_prime_pow (p:=2) (n:=1) product_sq_ne_one product_fourth

end MathLibrary.HomologicalAlgebra.KleinFactorSet
