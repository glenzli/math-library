import MathLibrary.HomologicalAlgebra.GroupExtensionH2

set_option autoImplicit false

open groupCohomology
open MathLibrary.HomologicalAlgebra.GroupExtensionH2
namespace MathLibrary.HomologicalAlgebra.UnnormalizedFactorUnit

variable {G N : Type} [Group G] [CommGroup N] [MulDistribMulAction G N]

/-- Multiplicative notation for the source's fixed coefficient m₀ and
factor set c(g,h)=g·m₀. -/
def constantFactor (m₀ : N) (gh : G × G) : N := gh.1 • m₀

def constantCochain (m₀ : N) (_ : G) : N := m₀

/-- Literal cocycle identity: the four additive terms in the answer cancel
pairwise, expressed here as the corresponding multiplicative equality. -/
theorem constantFactor_closed (m₀ : N) : IsMulCocycle₂ (constantFactor (G:=G) m₀) := by
  intro g h j
  change (g*h) • m₀ * g • m₀ = g • (h • m₀) * g • m₀
  rw [mul_smul]

theorem constantCochain_coboundary (m₀ : N) (g h : G) :
    coboundary (constantCochain m₀) (g,h) = constantFactor m₀ (g,h) := by
  change (g • m₀ / m₀ * m₀) = g • m₀
  exact div_mul_cancel _ _

/-- Normalizing by this literal constant cochain produces the zero cocycle,
not just some equivalent unspecified normalized representative. -/
theorem normalized_value (m₀ : N) (g h : G) :
    (normalize (constantFactor (G:=G) m₀) (constantFactor_closed m₀)).val (g,h) = 1 := by
  change constantFactor m₀ (g,h) /
    coboundary (fun _ => constantFactor m₀ (1,1)) (g,h) = 1
  have h₁ : (constantFactor m₀ ((1:G),1)) = m₀ := one_smul _ _
  rw [h₁,show (fun _ : G => m₀) = constantCochain m₀ from rfl,constantCochain_coboundary]
  exact div_self' _

/-- In the actual Mathlib H² quotient, the given factor is the zero class. -/
noncomputable def constantFactorClass (m₀ : N) : H2 (coeff G N) :=
  cohomologyClass (constantFactor m₀) (constantFactor_closed m₀)

theorem constantFactorClass_zero (m₀ : N) : constantFactorClass (G:=G) m₀ = 0 := by
  have h : cohomologyClass (constantFactor (G:=G) m₀) (constantFactor_closed m₀) =
      cohomologyClass (zeroCocycle (G:=G) (N:=N)).val zeroCocycle.cocycle := by
    apply (cohomologyClass_eq_iff _ _ _ _).2
    refine ⟨constantCochain m₀,fun g h => ?_⟩
    rw [constantCochain_coboundary]
    simp [zeroCocycle]
  exact h.trans zeroCocycle_class

/-- The actual unnormalized multiplication on the original coordinate set.
This is deliberately not the previously normalized Twisted group with its
unit fixed at (1,1). -/
structure Raw (G N : Type) [Group G] [CommGroup N] [MulDistribMulAction G N] (m₀ : N) where
  kernel : N
  base : G

namespace Raw

variable {m₀ : N}

@[ext] theorem ext' {x y : Raw G N m₀} (hm : x.kernel=y.kernel) (hg : x.base=y.base) : x=y := by
  cases x; cases y; congr

instance rawMul : Mul (Raw G N m₀) :=
  ⟨fun x y => ⟨x.kernel * x.base • y.kernel * constantFactor m₀ (x.base,y.base),
    x.base*y.base⟩⟩

/-- The identity of the unnormalized multiplication is (-m₀,1) in the
source's additive kernel notation. -/
instance rawOne : One (Raw G N m₀) :=
  ⟨⟨m₀⁻¹,1⟩⟩

@[simp] theorem raw_mul_kernel (x y : Raw G N m₀) :
    (x*y).kernel = x.kernel * x.base • y.kernel * x.base • m₀ := rfl
@[simp] theorem raw_mul_base (x y : Raw G N m₀) : (x*y).base = x.base*y.base := rfl
@[simp] theorem raw_one_kernel : (1 : Raw G N m₀).kernel = m₀⁻¹ := rfl
@[simp] theorem raw_one_base : (1 : Raw G N m₀).base = 1 := rfl

/-- The left cancellation in the answer is a direct calculation in the
literal unnormalized product. -/
theorem direct_left_identity (x : Raw G N m₀) : 1*x=x := by
  apply ext'
  · change m₀⁻¹ * (1:G) • x.kernel * (1:G) • m₀ = x.kernel
    simp only [one_smul]
    rw [mul_comm m₀⁻¹ x.kernel,mul_assoc,inv_mul_cancel,mul_one]
  · exact one_mul _

/-- The right cancellation uses the actual group action on m₀⁻¹. -/
theorem direct_right_identity (x : Raw G N m₀) : x*1=x := by
  apply ext'
  · change x.kernel * x.base • m₀⁻¹ * x.base • m₀ = x.kernel
    rw [smul_inv',mul_assoc,inv_mul_cancel,mul_one]
  · exact mul_one _

/-- Normalization shifts the kernel coordinate by m₀, exactly converting
the actual unnormalized unit to the normalized unit. -/
def toNormalized : Raw G N m₀ ≃ Twisted (zeroCocycle (G:=G) (N:=N)) where
  toFun x := ⟨x.kernel*m₀,x.base⟩
  invFun x := ⟨x.kernel*m₀⁻¹,x.base⟩
  left_inv x := by apply ext' <;> simp [mul_assoc]
  right_inv x := by apply Twisted.ext' <;> simp [mul_assoc]

theorem toNormalized_one : toNormalized (G:=G) (N:=N) (m₀:=m₀) 1 = 1 := by
  apply Twisted.ext'
  · exact inv_mul_cancel m₀
  · rfl

theorem toNormalized_mul (x y : Raw G N m₀) :
    toNormalized (x*y) = toNormalized x * toNormalized y := by
  apply Twisted.ext'
  · change (x.kernel * x.base • y.kernel * x.base • m₀) * m₀ =
      (x.kernel*m₀) * x.base • (y.kernel*m₀) * (1:N)
    rw [smul_mul',mul_one]
    ac_rfl
  · rfl

instance rawInv : Inv (Raw G N m₀) :=
  ⟨fun x => toNormalized.symm ((toNormalized x)⁻¹)⟩

theorem toNormalized_inv (x : Raw G N m₀) :
    toNormalized x⁻¹ = (toNormalized x)⁻¹ :=
  toNormalized.apply_symm_apply _

/-- The raw coordinate multiplication is a genuine group, not just a
binary operation whose unit was guessed. Its associativity and inverse
laws follow from the explicit multiplicative normalization map. -/
instance rawGroup : Group (Raw G N m₀) where
  mul_assoc x y z := toNormalized.injective (by simp only [toNormalized_mul,mul_assoc])
  one_mul := direct_left_identity
  mul_one := direct_right_identity
  inv_mul_cancel x := toNormalized.injective (by
    rw [toNormalized_mul,toNormalized_inv,inv_mul_cancel,toNormalized_one])

def normalizedGroupIso : Raw G N m₀ ≃* Twisted (zeroCocycle (G:=G) (N:=N)) :=
  ⟨toNormalized,toNormalized_mul⟩

/-- The source's old coordinate (0,1) is the unit exactly for m₀=0.
Here zero of the additive kernel is written multiplicatively as 1. -/
theorem old_coordinate_eq_one_iff :
    (⟨1,1⟩ : Raw G N m₀) = 1 ↔ m₀=1 := by
  constructor
  · intro h
    have hh := congrArg Raw.kernel h
    change 1 = m₀⁻¹ at hh
    have hi := congrArg Inv.inv hh
    simpa using hi.symm
  · intro hm
    apply ext'
    · change 1 = m₀⁻¹
      simp [hm]
    · rfl

theorem actual_unit_coordinate : (1 : Raw G N m₀) = ⟨m₀⁻¹,1⟩ := rfl

/-- Any identity of the raw law is forced to equal the displayed unit. -/
theorem actual_unit_unique (u : Raw G N m₀) (h : ∀ x, u*x=x) :
    u = ⟨m₀⁻¹,1⟩ := by
  exact (mul_one u).symm.trans (h 1)

end Raw

end MathLibrary.HomologicalAlgebra.UnnormalizedFactorUnit
