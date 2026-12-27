import MathLibrary.LinearAlgebra.ResolventConcavity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The matrix logarithm on the positive definite cone

The normalized difference of two resolvents is Bochner integrable and
equals the actual continuous-functional-calculus logarithm. Pointwise
Löwner inequalities for the resolvent transfer to its integral.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

variable {n k : ℕ}

-- The operator norm with real scalars is used for Bochner integration.
local instance complex_matrix_real_normedSpace (m n : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin n) ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin m) (Fin n) ℂ)

local instance complex_matrix_cstarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where

private def scalar_log_kernel (s a : ℝ) : ℝ :=
  (1 + s)⁻¹ - (a + s)⁻¹

private theorem real_log_resolvent_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s => scalar_log_kernel s a) (Ioi 0) ∧
      Real.log a = ∫ s in Ioi (0 : ℝ), scalar_log_kernel s a := by
  let F (s : ℝ) := Real.log (1 + s) - Real.log (a + s)
  have hDerivative (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      HasDerivAt F (scalar_log_kernel s a) s := by
    have hOne : HasDerivAt (fun r : ℝ => 1 + r) 1 s := (hasDerivAt_id s).const_add 1
    have hA : HasDerivAt (fun r : ℝ => a + r) 1 s := (hasDerivAt_id s).const_add a
    have h1 := (hOne.log (add_pos_of_pos_of_nonneg zero_lt_one hs).ne').sub
      (hA.log (add_pos_of_pos_of_nonneg ha hs).ne')
    simpa only [F, scalar_log_kernel, one_div] using h1
  have hTail : Tendsto F atTop (𝓝 0) := by
    have hShift : Tendsto (fun s : ℝ => a + s) atTop atTop :=
      tendsto_atTop_add_const_left atTop a tendsto_id
    refine ((Real.tendsto_log_comp_add_sub_log (1 - a)).comp hShift).congr ?_
    intro s
    change Real.log (a + s + (1 - a)) - Real.log (a + s) = F s
    rw [show a + s + (1 - a) = 1 + s by ring]
  have hInt : IntegrableOn (fun s => scalar_log_kernel s a) (Ioi 0) := by
    rcases le_total a 1 with h | h
    · refine integrableOn_Ioi_deriv_of_nonpos' hDerivative (fun s hs => ?_) hTail
      exact sub_nonpos.mpr ((inv_le_inv₀ (add_pos_of_pos_of_nonneg zero_lt_one hs.le)
        (add_pos_of_pos_of_nonneg ha hs.le)).2 (add_le_add h (le_refl s)))
    · refine integrableOn_Ioi_deriv_of_nonneg' hDerivative (fun s hs => ?_) hTail
      exact sub_nonneg.mpr ((inv_le_inv₀ (add_pos_of_pos_of_nonneg ha hs.le)
        (add_pos_of_pos_of_nonneg zero_lt_one hs.le)).2 (add_le_add h (le_refl s)))
  refine ⟨hInt, ?_⟩
  simpa only [F, add_zero, Real.log_one, zero_sub, neg_neg] using
    (integral_Ioi_of_hasDerivAt_of_tendsto' hDerivative hInt hTail).symm

/-- The normalized difference of resolvents appearing in the logarithm integral.
Math Workspace anchor: h-4aac95b94b6461ef -/
def matrix_log_kernel (s : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 + s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + s • 1)⁻¹

private theorem pos_of_mem_matrix_spectrum {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 < x := by
  obtain ⟨i, rfl⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
  exact hA.eigenvalues_pos i

private theorem matrix_log_kernel_eq_cfc {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    cfc (scalar_log_kernel s) A = matrix_log_kernel s A := by
  let f (x : ℝ) := x + s
  have hf : ContinuousOn f (spectrum ℝ A) := continuousOn_id.add continuousOn_const
  have hz (x : ℝ) (hx : x ∈ spectrum ℝ A) : f x ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pos_of_mem_matrix_spectrum hA hx) hs).ne'
  have hShift : cfc f A = A + s • 1 := by
    calc
      _ = cfc (id : ℝ → ℝ) A + algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) s :=
        cfc_add_const s id A continuousOn_id hA.isHermitian.isSelfAdjoint
      _ = _ := by rw [cfc_id ℝ A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hInv : cfc (fun x => (f x)⁻¹) A = (A + s • 1)⁻¹ := by
    rw [cfc_inv f A hz hf hA.isHermitian.isSelfAdjoint, hShift, Matrix.nonsing_inv_eq_ringInverse]
  calc
    _ = cfc (fun _ : ℝ => (1 + s)⁻¹) A - cfc (fun x => (f x)⁻¹) A :=
      cfc_sub (fun _ => (1 + s)⁻¹) (fun x => (f x)⁻¹) A continuousOn_const (hf.inv₀ hz)
    _ = _ := by
      rw [cfc_const _ A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, hInv,
        matrix_log_kernel]

/-- The matrix logarithm is an absolutely integrable resolvent difference.
Math Workspace anchor: h-4aac95b94b6461ef -/
theorem matrix_log_resolvent_integral {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    IntegrableOn (fun s => matrix_log_kernel s A) (Ioi 0) ∧
      CFC.log A = ∫ s in Ioi (0 : ℝ), matrix_log_kernel s A := by
  let a := hA.isHermitian.eigenvalues
  let bound (s : ℝ) := ∑ i : Fin n, ‖scalar_log_kernel s (a i)‖
  have hBoundInt : IntegrableOn bound (Ioi 0) := by
    exact integrable_finset_sum _ (fun i _ => (real_log_resolvent_integral (hA.eigenvalues_pos i)).1.norm)
  have hCont : ContinuousOn (Function.uncurry scalar_log_kernel)
      (Ioi (0 : ℝ) ×ˢ spectrum ℝ A) := by
    refine ((continuous_const.add continuous_fst).continuousOn.inv₀ ?_).sub
      ((continuous_snd.add continuous_fst).continuousOn.inv₀ ?_)
    · intro x hx
      exact (add_pos_of_pos_of_nonneg zero_lt_one hx.1.le).ne'
    · intro x hx
      exact (add_pos_of_pos_of_nonneg (pos_of_mem_matrix_spectrum hA hx.2) hx.1.le).ne'
  have hBound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ x ∈ spectrum ℝ A, ‖scalar_log_kernel s x‖ ≤ bound s := by
    refine ae_of_all _ (fun s x hx => ?_)
    obtain ⟨i, rfl⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    exact Finset.single_le_sum (fun j _ => norm_nonneg (scalar_log_kernel s (a j)))
      (Finset.mem_univ i)
  have hEqual : EqOn (fun s => cfc (scalar_log_kernel s) A) (fun s => matrix_log_kernel s A)
      (Ioi (0 : ℝ)) := fun s hs => matrix_log_kernel_eq_cfc hA hs.le
  have hInt : IntegrableOn (fun s => cfc (scalar_log_kernel s) A) (Ioi 0) :=
    integrableOn_cfc measurableSet_Ioi _ bound A hCont hBound hBoundInt.2 hA.isHermitian.isSelfAdjoint
  refine ⟨(integrableOn_congr_fun hEqual measurableSet_Ioi).mp hInt, ?_⟩
  calc
    CFC.log A = cfc (fun x => ∫ s in Ioi (0 : ℝ), scalar_log_kernel s x) A := by
      unfold CFC.log
      exact cfc_congr (fun _ hx => (real_log_resolvent_integral (pos_of_mem_matrix_spectrum hA hx)).2)
    _ = ∫ s in Ioi (0 : ℝ), cfc (scalar_log_kernel s) A :=
      cfc_setIntegral measurableSet_Ioi _ bound A hCont hBound hBoundInt.2 hA.isHermitian.isSelfAdjoint
    _ = _ := setIntegral_congr_fun measurableSet_Ioi hEqual


private theorem psd_real_smul {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  have h : 0 ≤ algebraMap ℝ ℂ c := Complex.zero_le_real.mpr hc
  simpa only [algebraMap_smul] using hA.smul h

private theorem pd_real_smul {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) : (c • A).PosDef := by
  have h : 0 < algebraMap ℝ ℂ c := by
    simpa only [RCLike.ofReal_zero] using (RCLike.ofReal_lt_ofReal (K := ℂ)).mpr hc
  simpa only [algebraMap_smul] using hA.smul h

private theorem matrix_real_smul_le {A B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : c • A ≤ c • B := by
  apply Matrix.le_iff.mpr
  rw [show c • B - c • A = c • (B - A) by module]
  exact psd_real_smul (Matrix.le_iff.mp hAB) hc

-- Keep the whole kernel integrable while transferring the pointwise order through the affine formula.
private theorem matrix_log_kernel_eq_resolvent {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) :
    matrix_log_kernel s A =
      s⁻¹ • matrix_resolvent_ratio s A + ((1 + s)⁻¹ - s⁻¹) • 1 := by
  rw [matrix_log_kernel, matrix_resolvent_ratio_eq_one_sub hA hs, add_comm A (s • 1)]
  let R := (s • (1 : Matrix (Fin n) (Fin n) ℂ) + A)⁻¹
  have hCancel : s⁻¹ • (s • R) = R := by
    calc
      _ = (s⁻¹ * s) • R := smul_smul s⁻¹ s R
      _ = _ := by rw [inv_mul_cancel₀ hs.ne']; exact one_smul ℝ R
  change (1 + s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - R =
    s⁻¹ • (1 - s • R) + ((1 + s)⁻¹ - s⁻¹) • 1
  calc
    _ = s⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - s⁻¹ • (s • R) +
        ((1 + s)⁻¹ - s⁻¹) • 1 := by
      rw [hCancel]
      module
    _ = _ := by module

/-- The matrix logarithm is Löwner-concave on complex positive definite matrices.
Math Workspace anchor: h-b50564eaa0b213f0 -/
theorem matrix_log_concave {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • CFC.log A + (1 - t) • CFC.log B ≤ CFC.log (t • A + (1 - t) • B) := by
  let M := t • A + (1 - t) • B
  have hM : M.PosDef := by
    rcases eq_or_lt_of_le' ht₀ with h | h
    · exact Matrix.PosDef.posSemidef_add (psd_real_smul hA.posSemidef ht₀)
        (pd_real_smul hB (by linarith))
    · exact (pd_real_smul hA h).add_posSemidef (psd_real_smul hB.posSemidef (sub_nonneg.mpr ht₁))
  obtain ⟨hIA, hAeq⟩ := matrix_log_resolvent_integral hA
  obtain ⟨hIB, hBeq⟩ := matrix_log_resolvent_integral hB
  obtain ⟨hIM, hMeq⟩ := matrix_log_resolvent_integral hM
  have hPoints : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      t • matrix_log_kernel s A + (1 - t) • matrix_log_kernel s B ≤ matrix_log_kernel s M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h := matrix_resolvent_ratio_concave hA.posSemidef hB.posSemidef hs ht₀ ht₁
    have hShift := add_le_add (matrix_real_smul_le h (inv_nonneg.mpr hs.le))
      (le_refl (((1 + s)⁻¹ - s⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ)))
    rw [matrix_log_kernel_eq_resolvent hA.posSemidef hs, matrix_log_kernel_eq_resolvent hB.posSemidef hs,
      matrix_log_kernel_eq_resolvent hM.posSemidef hs]
    convert hShift using 1
    module
  have hOrder := integral_mono_ae ((hIA.smul t).add (hIB.smul (1 - t))) hIM hPoints
  have hSum : (∫ s in Ioi (0 : ℝ), t • matrix_log_kernel s A + (1 - t) • matrix_log_kernel s B) =
      t • (∫ s in Ioi (0 : ℝ), matrix_log_kernel s A) +
        (1 - t) • (∫ s in Ioi (0 : ℝ), matrix_log_kernel s B) := by
    calc
      _ = (∫ s in Ioi (0 : ℝ), t • matrix_log_kernel s A) +
          ∫ s in Ioi (0 : ℝ), (1 - t) • matrix_log_kernel s B :=
        integral_add (hIA.smul t) (hIB.smul (1 - t))
      _ = _ := congrArg₂ (· + ·) (integral_smul t (fun s => matrix_log_kernel s A))
        (integral_smul (1 - t) (fun s => matrix_log_kernel s B))
  change t • CFC.log A + (1 - t) • CFC.log B ≤ CFC.log M
  rw [hAeq, hBeq, hMeq, ← hSum]
  exact hOrder

private def log_compression_clm (V : Matrix (Fin n) (Fin k) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin k) (Fin k) ℂ :=
  ({ toFun := fun X => Vᴴ * X * V,
     map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul],
     map_smul' := fun r X =>
       (congrArg (· * V) (Matrix.mul_smul Vᴴ r X)).trans (Matrix.smul_mul r (Vᴴ * X) V) } :
       Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ).toContinuousLinearMap

/-- The matrix logarithm satisfies Jensen’s inequality under rectangular isometric compression.
Math Workspace anchor: h-b50564eaa0b213f0 -/
theorem matrix_log_compression {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    {V : Matrix (Fin n) (Fin k) ℂ} (hV : Vᴴ * V = 1) :
    Vᴴ * CFC.log A * V ≤ CFC.log (Vᴴ * A * V) := by
  let B := Vᴴ * A * V
  let T := log_compression_clm V
  have hVinj : Function.Injective V.mulVec := by
    intro x y hxy
    have h := congrArg (Vᴴ).mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] using h
  have hB : B.PosDef := hA.conjTranspose_mul_mul_same hVinj
  obtain ⟨hIA, hAeq⟩ := matrix_log_resolvent_integral hA
  obtain ⟨hIB, hBeq⟩ := matrix_log_resolvent_integral hB
  have hTOne : T 1 = 1 := by
    change Vᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * V = 1
    rw [Matrix.mul_one, hV]
  have hPoints : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      T (matrix_log_kernel s A) ≤ matrix_log_kernel s B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [matrix_log_kernel_eq_resolvent hA.posSemidef hs, matrix_log_kernel_eq_resolvent hB.posSemidef hs,
      map_add, map_smul, map_smul, hTOne]
    exact add_le_add (matrix_real_smul_le (matrix_resolvent_ratio_compression hA.posSemidef hs hV)
      (inv_nonneg.mpr hs.le)) le_rfl
  have hOrder := integral_mono_ae (T.integrable_comp hIA) hIB hPoints
  change T (CFC.log A) ≤ CFC.log B
  rw [hAeq, hBeq, ← T.integral_comp_comm hIA]
  exact hOrder

end

end MathLibrary.LinearAlgebra
