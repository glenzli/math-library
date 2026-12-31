-- Exercise 15.2: exact standard spectral mapping, actual unilateral shift application.
import MathLibrary.FunctionalAnalysis.UnilateralShiftSpectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Algebra.Group.Commute.Units

set_option autoImplicit false
noncomputable section
open Set Polynomial Metric
namespace MathLibrary.FunctionalAnalysis

/-- Finite pairwise commuting factors in a possibly noncommutative monoid:
exact Mathlib two-factor unit criterion, extended to the finite list in the answer. -/
theorem commutingList_isUnit_iff {M:Type*} [Monoid M] (l:List M)
    (h:l.Pairwise Commute) : IsUnit l.prod ↔ ∀ a∈l,IsUnit a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.prod_cons,(Commute.list_prod_right l a h.1).isUnit_mul_iff,ih h.2,
      List.forall_mem_cons]

variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] [Nontrivial X]
local notation "Op" => X →L[ℂ] X

/-- The general polynomial mapping assertion is exact standard Mathlib reuse,
including constant polynomials, for the true complex Banach operator algebra. -/
example (T:Op) (p:Polynomial ℂ) :
    spectrum ℂ (Polynomial.aeval T p) = (fun z=>p.eval z) '' spectrum ℂ T :=
  spectrum.map_polynomial_aeval T p

local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2
local notation "L2Op" => ℓ₂ →L[ℂ] ℓ₂
local notation "S" => l2RightShift

local instance : Nontrivial ℓ₂ := by
  refine ⟨⟨l2CoordinateVector (𝕜:=ℂ) 0,0,?_⟩⟩
  intro h
  have he:=congrArg (fun x:ℓ₂=>x 0) h
  change l2CoordinateVector (𝕜:=ℂ) 0 0=0 at he
  rw [l2CoordinateVector,lp.single_apply] at he
  norm_num at he

/-- Squaring maps the real geometric closed complex unit disk onto itself. -/
theorem complex_square_closedUnitDisk :
    (fun z:ℂ=>z^2) '' closedBall (0:ℂ) 1 = closedBall (0:ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  · intro hw
    rw [mem_closedBall,dist_zero_right] at hw
    obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq w (n:=2) (by norm_num)
    refine ⟨z,?_ ,hz⟩
    rw [mem_closedBall,dist_zero_right]
    have hn:=congrArg (fun a:ℂ=>‖a‖) hz
    change ‖z^2‖=‖w‖ at hn
    rw [norm_pow] at hn
    nlinarith [norm_nonneg z]

/-- Full original application on the actual unilateral shift, not a generic
operator with an assumed disk spectrum. -/
theorem unilateralRightShift_square_sub_one_spectrum :
    spectrum ℂ ((S:L2Op)^2-1) = {w:ℂ|‖w+1‖≤1} := by
  have hp : spectrum ℂ ((S:L2Op)^2)=closedBall (0:ℂ) 1 := by
    rw [spectrum.map_pow,unilateralRightShift_spectrum,complex_square_closedUnitDisk]
  ext w
  have he : w+1∈spectrum ℂ ((S:L2Op)^2) ↔ w∈spectrum ℂ ((S:L2Op)^2-1) := by
    have h:=spectrum.add_mem_iff (a:=(S:L2Op)^2) (r:=w) (s:=(1:ℂ))
    simpa only [map_one,sub_eq_add_neg,add_comm (-1:L2Op) ((S:L2Op)^2)] using h
  simp only [←he,hp,mem_closedBall,dist_zero_right,mem_setOf_eq]

theorem polynomialSpectralMapping_exercise_15_2 (T:Op) :
    (∀ p:Polynomial ℂ,spectrum ℂ (Polynomial.aeval T p)=(fun z=>p.eval z) '' spectrum ℂ T) ∧
    (∀ l:List Op,l.Pairwise Commute→(IsUnit l.prod↔∀ a∈l,IsUnit a)) ∧
    spectrum ℂ ((S:L2Op)^2-1)={w:ℂ|‖w+1‖≤1} :=
  ⟨spectrum.map_polynomial_aeval T,fun l hl=>commutingList_isUnit_iff l hl,
    unilateralRightShift_square_sub_one_spectrum⟩
end MathLibrary.FunctionalAnalysis
