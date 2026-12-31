-- Exact reuse/bridges for the first four objects of Chapter 15.
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
local notation "Op" => X →L[ℂ] X

/-- Lemma 15.1 is exact Mathlib reuse; the anonymous check only instantiates
the existing series theorems at the actual operator Banach algebra. -/
example [CompleteSpace X] [Nontrivial X] (A:Op) (hA:‖A‖<1) :
    IsUnit (1-A) ∧ Ring.inverse (1-A)=(∑' n:ℕ,A^n) ∧
      ‖Ring.inverse (1-A)‖≤1/(1-‖A‖) := by
  refine ⟨isUnit_one_sub_of_norm_lt_one hA,(geom_series_eq_inverse A hA).symm,?_⟩
  rw [←geom_series_eq_inverse A hA]
  simpa [norm_one,one_div] using tsum_geometric_le_of_norm_lt_one A hA

/-- Algebraic difference identity not separately provided by the exact
standard analytic resolvent lemmas. -/
theorem resolvent_difference_identity (T:Op) (z w:ℂ)
    (hz:z∈resolventSet ℂ T) (hw:w∈resolventSet ℂ T) :
    resolvent T z-resolvent T w=
      (w-z) • (resolvent T z*resolvent T w) := by
  let Rz := resolvent T z
  let Rw := resolvent T w
  let A := algebraMap ℂ Op z-T
  let B := algebraMap ℂ Op w-T
  change Rz-Rw=(w-z)•(Rz*Rw)
  have hA : Rz*A=1 := by
    change resolvent T z*(algebraMap ℂ Op z-T)=1
    rw [spectrum.resolvent_eq hz]
    simpa only [hz.unit_spec] using Units.inv_mul hz.unit
  have hB : B*Rw=1 := by
    change (algebraMap ℂ Op w-T)*resolvent T w=1
    rw [spectrum.resolvent_eq hw]
    simpa only [hw.unit_spec] using Units.mul_inv hw.unit
  have hd : B-A=(w-z)•(1:Op) := by
    calc
      B-A = algebraMap ℂ Op w-algebraMap ℂ Op z := by dsimp [A,B]; abel
      _ = algebraMap ℂ Op (w-z) := (map_sub (algebraMap ℂ Op) w z).symm
      _ = _ := Algebra.algebraMap_eq_smul_one _
  calc
    Rz-Rw=Rz*(B*Rw)-(Rz*A)*Rw := by rw [hA,hB,mul_one,one_mul]
    _=Rz*(B-A)*Rw := by noncomm_ring
    _=(w-z)•(Rz*Rw) := by
      rw [hd,mul_smul_comm,smul_mul_assoc,mul_one]

/-- Proposition 15.2 uses the standard open-resolvent and derivative
theorems, with only the algebraic difference bridge above. -/
example [CompleteSpace X] (T:Op) :
    IsOpen (resolventSet ℂ T) ∧
    (∀ z∈resolventSet ℂ T,
      HasDerivAt (resolvent T) (-(resolvent T z)^2) z) ∧
    (∀ z w:ℂ,z∈resolventSet ℂ T→w∈resolventSet ℂ T→
      resolvent T z-resolvent T w=
        (w-z)•(resolvent T z*resolvent T w)) :=
  ⟨spectrum.isOpen_resolventSet T,fun _ hz=>spectrum.hasDerivAt_resolvent hz,
    fun z w hz hw=>resolvent_difference_identity T z w hz hw⟩

/-- Lemma 15.3: the exact supremum formulation from Mathlib's Hahn–Banach
norming functional and standard operator norm inequality. -/
theorem complex_dual_norm_sup (y:X) :
    ‖y‖=sSup {r:ℝ | ∃ ℓ:StrongDual ℂ X,‖ℓ‖≤1 ∧ r=‖ℓ y‖} := by
  have hg : IsGreatest {r:ℝ | ∃ ℓ:StrongDual ℂ X,‖ℓ‖≤1 ∧ r=‖ℓ y‖} ‖y‖ := by
    obtain ⟨ℓ,hℓ,hval⟩:=exists_dual_vector'' ℂ y
    refine ⟨⟨ℓ,hℓ,?_⟩,?_⟩
    · rw [hval]
      simp
    · rintro r ⟨f,hf,rfl⟩
      exact (f.le_opNorm y).trans (by nlinarith [norm_nonneg y,mul_le_mul_of_nonneg_right hf (norm_nonneg y)])
  exact hg.csSup_eq.symm

/-- Theorem 15.4 is exact standard library reuse, including nontriviality
of the operator algebra and exact closed ball norm convention. -/
example [CompleteSpace X] [Nontrivial X] (T:Op) :
    (spectrum ℂ T).Nonempty ∧ IsCompact (spectrum ℂ T) ∧
      spectrum ℂ T ⊆ Metric.closedBall (0:ℂ) ‖T‖ :=
  ⟨spectrum.nonempty T,spectrum.isCompact T,spectrum.subset_closedBall_norm T⟩

end MathLibrary.FunctionalAnalysis
