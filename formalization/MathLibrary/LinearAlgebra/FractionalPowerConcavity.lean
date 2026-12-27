import MathLibrary.LinearAlgebra.ResolventConcavity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Löwner concavity and isometric compression of fractional matrix powers

For exponents between zero and one, the matrix fractional power is a
normalized integral of the actual shifted resolvent. The norm-convergent
integral transfers the resolvent inequalities to continuous functional calculus.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n k : ℕ}

-- Restrict the Euclidean operator norm to real scalar multiplication for Bochner integration.
local instance complex_matrix_real_normedSpace (m n : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin n) ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin m) (Fin n) ℂ)

local instance complex_matrix_cstarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where

private theorem complex_matrix_nonneg_smul {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • X).PosSemidef := by
  have h : 0 ≤ algebraMap ℝ ℂ c := Complex.zero_le_real.mpr hc
  simpa only [algebraMap_smul] using hX.smul h

private theorem complex_matrix_smul_le {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hXY : X ≤ Y) {c : ℝ} (hc : 0 ≤ c) : c • X ≤ c • Y := by
  apply Matrix.le_iff.mpr
  rw [show c • Y - c • X = c • (Y - X) by module]
  exact complex_matrix_nonneg_smul (Matrix.le_iff.mp hXY) hc

private theorem weighted_matrix_resolvent_eq_cfc {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {p s : ℝ} (hp : p ∈ Ioo 0 1) (hs : 0 < s) :
    cfc (Real.rpowIntegrand₀₁ p s) A = s ^ (p - 1) • matrix_resolvent_ratio s A := by
  let f (x : ℝ) := s + x
  have hf : ContinuousOn f (spectrum ℝ A) := continuousOn_const.add continuousOn_id
  have hz (x : ℝ) (hx : x ∈ spectrum ℝ A) : f x ≠ 0 :=
    (add_pos_of_pos_of_nonneg hs (spectrum_nonneg_of_nonneg hA.nonneg hx)).ne'
  have hShift : cfc f A = s • 1 + A := by
    calc
      _ = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) s + cfc (id : ℝ → ℝ) A :=
        cfc_const_add s id A continuousOn_id hA.nonneg.isSelfAdjoint
      _ = _ := by rw [cfc_id ℝ A hA.nonneg.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hInv : cfc (fun x => (f x)⁻¹) A = (s • 1 + A)⁻¹ := by
    rw [cfc_inv f A hz hf hA.nonneg.isSelfAdjoint, hShift, Matrix.nonsing_inv_eq_ringInverse]
  have hi : ContinuousOn (fun x => (f x)⁻¹) (spectrum ℝ A) := hf.inv₀ hz
  calc
    _ = cfc (fun x => s ^ (p - 1) * (x * (f x)⁻¹)) A := by
      apply cfc_congr
      intro x hx
      rw [Real.rpowIntegrand₀₁_eq_pow_div hp hs.le (spectrum_nonneg_of_nonneg hA.nonneg hx)]
      simp only [f, div_eq_mul_inv, mul_assoc]
    _ = _ := by
      have hScale := cfc_const_mul (s ^ (p - 1)) (fun x => x * (f x)⁻¹) A
        (continuousOn_id.mul hi)
      have hProduct : cfc (fun x => x * (f x)⁻¹) A = A * (s • 1 + A)⁻¹ := by
        calc
          _ = cfc (id : ℝ → ℝ) A * cfc (fun x => (f x)⁻¹) A :=
            cfc_mul id _ A continuousOn_id hi
          _ = _ := by rw [cfc_id ℝ A hA.nonneg.isSelfAdjoint, hInv]
      rw [hScale, hProduct, matrix_resolvent_ratio]

private def compression_continuous_linear (V : Matrix (Fin n) (Fin k) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin k) (Fin k) ℂ :=
  ({ toFun := fun X => Vᴴ * X * V,
     map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul],
     map_smul' := fun r X =>
       (congrArg (· * V) (Matrix.mul_smul Vᴴ r X)).trans (Matrix.smul_mul r (Vᴴ * X) V) } :
       Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ).toContinuousLinearMap

private def complex_spectral_linear {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let D : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.diagonalLinearMap (Fin n) ℝ ℂ).comp
      (LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj i))
  (compression_continuous_linear Uᴴ).comp D.toContinuousLinearMap

private theorem complex_spectral_linear_eq_cfc {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    complex_spectral_linear hA (fun i => f (hA.eigenvalues i)) = cfc f A := by
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  change Uᴴᴴ * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ = cfc f A
  rw [Matrix.conjTranspose_conjTranspose, hA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

-- Diagonalize the positive matrix and integrate the scalar identity coordinatewise.
private theorem matrix_rpow_resolvent_integral {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    let c := (∫ s in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p s 1)⁻¹
    0 < c ∧ IntegrableOn (fun s : ℝ => s ^ (p - 1) • matrix_resolvent_ratio s A) (Ioi 0) ∧
      A ^ p = c • ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • matrix_resolvent_ratio s A := by
  intro c
  let a := hA.isHermitian.eigenvalues
  let g (s : ℝ) (i : Fin n) := Real.rpowIntegrand₀₁ p s (a i)
  let L := complex_spectral_linear hA.isHermitian
  let F (s : ℝ) := s ^ (p - 1) • matrix_resolvent_ratio s A
  have hF : EqOn F (L ∘ g) (Ioi 0) := fun s hs =>
    ((complex_spectral_linear_eq_cfc hA.isHermitian _).trans
      (weighted_matrix_resolvent_eq_cfc hA hp hs)).symm
  have hi (i : Fin n) : Integrable (fun s => g s i) ((volume : Measure ℝ).restrict (Ioi 0)) :=
    Real.integrableOn_rpowIntegrand₀₁_Ioi hp (hA.eigenvalues_nonneg i)
  have hg : IntegrableOn g (Ioi 0) := Integrable.of_eval hi
  have hLg : IntegrableOn (L ∘ g) (Ioi 0) := L.integrable_comp hg
  have hc : 0 < c := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hp)
  have hpw : A ^ p = L (fun i => a i ^ p) := by
    rw [CFC.rpow_eq_cfc_real hA.nonneg]
    exact (complex_spectral_linear_eq_cfc hA.isHermitian _).symm
  have hv : (fun i => a i ^ p) = c • ∫ s in Ioi (0 : ℝ), g s := by
    funext i
    rw [Pi.smul_apply, MeasureTheory.eval_integral hi i,
      Real.rpow_eq_const_mul_integral hp (hA.eigenvalues_nonneg i)]
    rfl
  change 0 < c ∧ IntegrableOn F (Ioi 0) ∧ A ^ p = c • ∫ s in Ioi (0 : ℝ), F s
  refine ⟨hc, (integrableOn_congr_fun hF measurableSet_Ioi).mpr hLg, ?_⟩
  rw [hpw, hv, map_smul, setIntegral_congr_fun measurableSet_Ioi hF]
  exact congrArg (c • ·) (L.integral_comp_comm hg).symm


/-- The continuous-functional-calculus power is Löwner-concave on complex positive semidefinite matrices.
Math Workspace anchor: h-d5a26d40884bcc74 -/
theorem matrix_rpow_concave {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {p t : ℝ}
    (hp : p ∈ Ioo 0 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • A ^ p + (1 - t) • B ^ p ≤ (t • A + (1 - t) • B) ^ p := by
  let M := t • A + (1 - t) • B
  have hA₀ : 0 ≤ t • A := by
    exact (complex_matrix_nonneg_smul hA ht₀).nonneg
  have hB₀ : 0 ≤ (1 - t) • B := by
    exact (complex_matrix_nonneg_smul hB (sub_nonneg.mpr ht₁)).nonneg
  have hM : M.PosSemidef := (add_nonneg hA₀ hB₀).posSemidef
  obtain ⟨hc, hIA, hAeq⟩ := matrix_rpow_resolvent_integral hA hp
  obtain ⟨_, hIB, hBeq⟩ := matrix_rpow_resolvent_integral hB hp
  obtain ⟨_, hIM, hMeq⟩ := matrix_rpow_resolvent_integral hM hp
  let c := (∫ s in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p s 1)⁻¹
  let F (X : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :=
    s ^ (p - 1) • matrix_resolvent_ratio s X
  have hPointwise : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      t • F A s + (1 - t) • F B s ≤ F M s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hv := matrix_resolvent_ratio_concave hA hB hs ht₀ ht₁
    have hScaled := complex_matrix_smul_le hv (Real.rpow_nonneg hs.le (p - 1))
    convert hScaled using 1
    dsimp only [F]
    module
  have hIntegral := integral_mono_ae ((hIA.smul t).add (hIB.smul (1 - t))) hIM hPointwise
  have hFinal := complex_matrix_smul_le hIntegral hc.le
  rw [show (t • A + (1 - t) • B) = M by rfl, hAeq, hBeq, hMeq]
  change t • (c • ∫ s in Ioi (0 : ℝ), F A s) + (1 - t) • (c • ∫ s in Ioi (0 : ℝ), F B s) ≤
    c • ∫ s in Ioi (0 : ℝ), F M s
  calc
    _ = c • ∫ s in Ioi (0 : ℝ), t • F A s + (1 - t) • F B s := by
      have hSplit : (∫ s in Ioi (0 : ℝ), t • F A s + (1 - t) • F B s) =
          (∫ s in Ioi (0 : ℝ), t • F A s) + ∫ s in Ioi (0 : ℝ), (1 - t) • F B s :=
        integral_add (hIA.smul t) (hIB.smul (1 - t))
      have hLeft : (∫ s in Ioi (0 : ℝ), t • F A s) = t • ∫ s in Ioi (0 : ℝ), F A s :=
        integral_smul t (F A)
      have hRight : (∫ s in Ioi (0 : ℝ), (1 - t) • F B s) = (1 - t) • ∫ s in Ioi (0 : ℝ), F B s :=
        integral_smul (1 - t) (F B)
      rw [hSplit, hLeft, hRight]
      module
    _ ≤ _ := hFinal

/-- Every rectangular isometry satisfies the Jensen compression inequality for fractional powers.
Math Workspace anchor: h-d5a26d40884bcc74 -/
theorem matrix_rpow_compression {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {p : ℝ} (hp : p ∈ Ioo 0 1) {V : Matrix (Fin n) (Fin k) ℂ}
    (hV : Vᴴ * V = 1) :
    Vᴴ * A ^ p * V ≤ (Vᴴ * A * V) ^ p := by
  let T := compression_continuous_linear V
  let B := Vᴴ * A * V
  have hB : B.PosSemidef := hA.conjTranspose_mul_mul_same V
  obtain ⟨hc, hIA, hAeq⟩ := matrix_rpow_resolvent_integral hA hp
  obtain ⟨_, hIB, hBeq⟩ := matrix_rpow_resolvent_integral hB hp
  let c := (∫ s in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p s 1)⁻¹
  let FA (s : ℝ) := s ^ (p - 1) • matrix_resolvent_ratio s A
  let FB (s : ℝ) := s ^ (p - 1) • matrix_resolvent_ratio s B
  have hPointwise : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), T (FA s) ≤ FB s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change T (s ^ (p - 1) • matrix_resolvent_ratio s A) ≤ FB s
    rw [map_smul]
    exact complex_matrix_smul_le (matrix_resolvent_ratio_compression hA hs hV)
      (Real.rpow_nonneg hs.le (p - 1))
  have hIntegral := integral_mono_ae (T.integrable_comp hIA) hIB hPointwise
  change T (A ^ p) ≤ B ^ p
  rw [hAeq, hBeq, map_smul, ← T.integral_comp_comm hIA]
  exact complex_matrix_smul_le hIntegral hc.le

end

end MathLibrary.LinearAlgebra
