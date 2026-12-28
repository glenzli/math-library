import MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
import Mathlib.Tactic

/-! # The length-six truncated block: nonzero cycle, square zero, true shift
Exercise 21.4, with actual odd cycles, quotient representatives and the
actual Yoneda multiplication by ζ. -/
namespace MathLibrary.HomologicalAlgebra.YonedaShiftKernelCokernel

open CategoryTheory CategoryTheory.Limits
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
open MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
open MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives
open MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

universe u
variable (k : Type u) [Field k]

local notation "R" => Trunc k 9
local notation "Xbar" => x k 9
local notation "A" => Block k 9 6
local notation "η" => eta k 9 6 3 (by decide)
local notation "ζ" => zeta k 9 6 3 (by decide)
local notation "E₁" => E k 9 6 6 1
local notation "E₂" => E k 9 6 6 2
local notation "E₃" => E k 9 6 6 3

theorem parameters : min 6 3=3 ∧ 6-3=3 ∧ 3-6=0 := by decide

theorem square_zero : (η).comp η rfl = 0 := by
  rw [eta_square_smul]
  exact zeta_annihilator k 9 6 3 (by decide)

theorem eta_nonzero : η ≠ 0 := eta_ne_zero k 9 6 3 (by decide) (by decide) (by decide)

/-- Genuine identification of Ext¹ with the kernel of multiplication by x³. -/
def oddCycleEquiv : E₁ ≃ₗ[R] BlockCycles k 9 3 6 :=
  firstSelfAnn k 9 6 3 (by decide)

theorem eta_cycle : (oddCycleEquiv k η).val = Xbar^3 • gen k 9 6 :=
  firstSelfAnn_eta k 9 6 3 (by decide)

theorem eta_cycle_nonzero : (oddCycleEquiv k η).val ≠ 0 := by
  rw [eta_cycle]
  exact power_gen_nonzero k 9 6 3 (by decide) (by decide)

/-- No incoming boundaries remain in this actual cyclic kernel. -/
theorem odd_boundary_zero : blockBoundaries k 9 3 6 6 = ⊥ := by
  have h : blockMul k 9 6 6 = 0 := by
    apply LinearMap.ext
    intro z
    exact power_annihilates k 9 6 6 (by decide) z
  apply Submodule.ext
  intro z
  change ((z.val ∈ LinearMap.range (blockMul k 9 6 6)) ↔ z = 0)
  rw [h]
  simp only [LinearMap.range_zero, Submodule.mem_bot]
  constructor
  · intro hz
    exact Subtype.ext hz
  · intro hz
    exact congrArg Subtype.val hz

/-- The odd cycle submodule is the actual image x³M₆. -/
theorem odd_cycle_image :
    LinearMap.ker (blockMul k 9 3 6) = LinearMap.range (blockMul k 9 3 6) := by
  ext z
  obtain ⟨p,rfl⟩ := block_proj_surj k 9 6 z
  rw [LinearMap.mem_ker,blockMul_kernel_proj k 9 3 6 (by decide),
    blockMul_range_proj k 9 3 6 (by decide)]
  rfl

/-- The natural block reduction M₆→M₃ of the original module,
the actual quotient by x³M₆. -/
def reduction : A →ₗ[R] Block k 9 3 := powerMap k 9 6 3 0 (by decide)

theorem reduction_proj (p : Polynomial k) :
    reduction k (blockProj k 9 6 p) = blockProj k 9 3 p := by
  change powerMap k 9 6 3 0 (by decide) (q k 9 6 (red k 9 p)) =
    q k 9 3 (red k 9 p)
  rw [powerMap_q,pow_zero,one_smul]

theorem reduction_surj : Function.Surjective (reduction k) := by
  intro z
  obtain ⟨p,rfl⟩ := block_proj_surj k 9 3 z
  exact ⟨blockProj k 9 6 p,reduction_proj k p⟩

theorem reduction_ker :
    LinearMap.ker (reduction k) = LinearMap.range (blockMul k 9 3 6) := by
  ext z
  obtain ⟨p,rfl⟩ := block_proj_surj k 9 6 z
  rw [LinearMap.mem_ker,reduction_proj,block_proj_zero k 9 3 (by decide),
    blockMul_range_proj k 9 3 6 (by decide)]
  rfl

/-- The actual A/x³A quotient is carried to the true Ext² class. -/
def evenQuotEquiv : (A ⧸ LinearMap.range (blockMul k 9 3 6)) ≃ₗ[R] E₂ :=
  ((Submodule.quotEquivOfEq _ _ (reduction_ker k).symm).trans
    ((reduction k).quotKerEquivOfSurjective (reduction_surj k))).trans
    (evenEquiv k 9 6 3 (by decide))

theorem evenQuotEquiv_proj (p : Polynomial k) :
    evenQuotEquiv k (Submodule.Quotient.mk (blockProj k 9 6 p)) =
      red k 9 p • ζ := by
  unfold evenQuotEquiv
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk,reduction_proj]
  exact evenCoefficient_q k 9 6 3 (by decide) (red k 9 p)

/-- The cycle representative x³ in the even quotient vanishes. -/
theorem square_even_representative :
    evenQuotEquiv k (Submodule.Quotient.mk (blockProj k 9 6 ((Polynomial.X : Polynomial k)^3))) =
      (η).comp η rfl := by
  rw [evenQuotEquiv_proj,eta_square_smul]
  rw [map_pow]
  rfl

theorem x3_even_quotient_zero :
    (Submodule.Quotient.mk (p := LinearMap.range (blockMul k 9 3 6))
      (blockProj k 9 6 ((Polynomial.X : Polynomial k)^3))) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero,blockMul_range_proj k 9 3 6 (by decide)]
  exact dvd_refl _

/-- Actual k-bases of the first, second and third Ext groups. -/
def firstBasis : Module.Basis (Fin 3) k (scalarObj k 9 (extObject k 9 6 1)) :=
  oddBasis k 9 6 3 (by decide) 0

def secondBasis : Module.Basis (Fin 3) k (scalarObj k 9 (extObject k 9 6 2)) :=
  evenBasis k 9 6 3 (by decide) 0

def thirdBasis : Module.Basis (Fin 3) k (scalarObj k 9 (extObject k 9 6 3)) :=
  oddBasis k 9 6 3 (by decide) 1

theorem firstBasis_cycle (i : Fin 3) :
    (oddCycleEquiv k (firstBasis k i)).val =
      Xbar^(3+(i : ℕ)) • gen k 9 6 := by
  change (oddCycleEquiv k (oddBasis k 9 6 3 (by decide) 0 i)).val = _
  rw [oddBasis_repr]
  change (oddCycleEquiv k (Xbar^(i : ℕ) • η)).val = _
  rw [map_smul]
  change Xbar^(i : ℕ) • (oddCycleEquiv k η).val = _
  rw [eta_cycle]
  change blockRed k 9 6 (Xbar^(i : ℕ) * (Xbar^3*1)) = blockRed k 9 6 (Xbar^(3+(i : ℕ))*1)
  rw [mul_one,mul_one,← pow_add]
  congr 2
  omega

theorem secondBasis_quotient (i : Fin 3) :
    evenQuotEquiv k (Submodule.Quotient.mk
      (blockProj k 9 6 ((Polynomial.X : Polynomial k)^(i : ℕ)))) =
        (secondBasis k i : E₂) := by
  rw [evenQuotEquiv_proj]
  change red k 9 ((Polynomial.X : Polynomial k)^(i : ℕ)) • ζ =
    (evenBasis k 9 6 3 (by decide) 0 i : E₂)
  rw [evenBasis_repr,map_pow]
  rfl

/-- Actual multiplication by ζ, not an artificially selected vector-space
isomorphism. -/
def shift : E₁ ≃ₗ[R] E₃ :=
  zetaShiftAt k 9 6 3 1 (by decide) (by decide)

theorem shift_apply (z : E₁) : shift k z = (ζ).comp z rfl :=
  zetaShiftAt_apply k 9 6 3 1 (by decide) (by decide) z

theorem shift_basis (i : Fin 3) :
    shift k (firstBasis k i) = (thirdBasis k i : E₃) := by
  change shift k (oddBasis k 9 6 3 (by decide) 0 i) =
      (oddBasis k 9 6 3 (by decide) 1 i : E₃)
  rw [oddBasis_repr,oddBasis_repr]
  change shift k (Xbar^(i : ℕ) • η) = Xbar^(i : ℕ) • (ζ).comp η rfl
  rw [map_smul,shift_apply]

theorem shift_kernel : LinearMap.ker (shift k).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (shift k).injective

theorem shift_range : LinearMap.range (shift k).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (shift k).surjective

/-- The actual algebraic cokernel module of the true multiplication map
is the zero module. -/
theorem shift_cokernel :
    Subsingleton (E₃ ⧸ LinearMap.range (shift k).toLinearMap) := by
  rw [shift_range]
  infer_instance

end
end MathLibrary.HomologicalAlgebra.YonedaShiftKernelCokernel
