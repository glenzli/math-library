import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Data.ENNReal.Real

/-! # Currents for partial transport in Euclidean space -/

noncomputable section

open Set
open scoped Distributions ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Scalar smooth functions with compact support, with their LF topology. -/
abbrev EuclideanZeroTest (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : TopologicalSpace.Opens E), ℝ)

/-- Smooth compactly supported one-forms with the LF topology. -/
abbrev EuclideanOneTest (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : TopologicalSpace.Opens E), E →L[ℝ] ℝ)

/-- A real continuous linear functional on LF tests with coefficients in `F`. -/
abbrev EuclideanCurrent (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  𝓓((⊤ : TopologicalSpace.Opens E), F) →L[ℝ] ℝ

abbrev EuclideanZeroCurrent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanCurrent E ℝ

abbrev EuclideanOneCurrent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanCurrent E (E →L[ℝ] ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The boundary acts on the actual differential of a scalar test. -/
def euclideanCurrentBoundary (T : EuclideanOneCurrent E) : EuclideanZeroCurrent E :=
  T.comp (TestFunction.fderivCLM ℝ ⊤ ⊤)

theorem euclideanCurrentBoundary_apply (T : EuclideanOneCurrent E) (φ : EuclideanZeroTest E) :
    euclideanCurrentBoundary T φ = T (TestFunction.fderivCLM ℝ ⊤ ⊤ φ) :=
  rfl

theorem euclideanTest_fderiv_apply (φ : EuclideanZeroTest E) (x : E) :
    (TestFunction.fderivCLM ℝ ⊤ ⊤ φ : EuclideanOneTest E) x = fderiv ℝ (φ : E → ℝ) x := by
  exact congrFun (TestFunction.fderivCLM_apply_of_le φ le_top) x

/-- The mass takes the supremum of the action on tests of pointwise norm at most one. -/
def euclideanCurrentMass (T : EuclideanCurrent E F) : ℝ≥0∞ :=
  ⨆ φ : {φ : 𝓓((⊤ : TopologicalSpace.Opens E), F) // ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal |T φ.val|

theorem euclidean_current_test_le_mass (T : EuclideanCurrent E F)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), F)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal |T φ| ≤ euclideanCurrentMass T := by
  let ψ : {ψ : 𝓓((⊤ : TopologicalSpace.Opens E), F) // ∀ x, ‖ψ x‖ ≤ 1} := ⟨φ, hφ⟩
  exact le_iSup (fun ψ => ENNReal.ofReal |T ψ.val|) ψ

theorem euclidean_current_mass_le (T : EuclideanCurrent E F) {c : ℝ≥0∞}
    (h : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens E), F),
      (∀ x, ‖φ x‖ ≤ 1) → ENNReal.ofReal |T φ| ≤ c) :
    euclideanCurrentMass T ≤ c :=
  iSup_le fun φ => h φ.val φ.property

/-- A current carried by `K` annihilates all tests whose support is disjoint from `K`. -/
def EuclideanCurrentSupportedIn (T : EuclideanCurrent E F) (K : Set E) : Prop :=
  ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens E), F), Disjoint (tsupport (φ : E → F)) K → T φ = 0

/-- A compactly supported current of finite mass. -/
def IsCompactFiniteEuclideanCurrent (T : EuclideanCurrent E F) : Prop :=
  (∃ K : Set E, IsCompact K ∧ EuclideanCurrentSupportedIn T K) ∧ euclideanCurrentMass T ≠ ⊤

/-- A compactly supported one-current of finite mass whose boundary has finite mass. -/
def IsCompactNormalEuclideanOneCurrent (T : EuclideanOneCurrent E) : Prop :=
  IsCompactFiniteEuclideanCurrent T ∧ euclideanCurrentMass (euclideanCurrentBoundary T) ≠ ⊤

/-- An admissible flat decomposition of a zero-current. -/
structure EuclideanFlatDecomposition (T : EuclideanZeroCurrent E) where
  residual : EuclideanZeroCurrent E
  filling : EuclideanOneCurrent E
  residual_finite : IsCompactFiniteEuclideanCurrent residual
  filling_normal : IsCompactNormalEuclideanOneCurrent filling
  eq_decomposition : T = residual + euclideanCurrentBoundary filling

/-- The scaled flat norm takes the infimum over all admissible flat decompositions. -/
def euclideanScaledFlatNorm (scale : ℝ) (T : EuclideanZeroCurrent E) : ℝ≥0∞ :=
  ⨅ d : EuclideanFlatDecomposition T,
    euclideanCurrentMass d.residual + ENNReal.ofReal scale * euclideanCurrentMass d.filling

theorem euclidean_scaled_flat_norm_le_of_decomposition {scale : ℝ} {T : EuclideanZeroCurrent E}
    (d : EuclideanFlatDecomposition T) :
    euclideanScaledFlatNorm scale T ≤
      euclideanCurrentMass d.residual + ENNReal.ofReal scale * euclideanCurrentMass d.filling :=
  iInf_le _ d

end MathLibrary.GeometricMeasureTheory
