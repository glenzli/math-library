import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def covariance (μ : Measure Ω) (A : Ω → H) : H →L[ℂ] H :=
  ∫ t, rankOne ℂ (A t) (A t) ∂μ

def meanEnergy (μ : Measure Ω) (A : Ω → H) : ℝ :=
  ∫ t, ‖A t‖ ^ 2 ∂μ

omit [CompleteSpace H] in
theorem rankOne_covariance_integrable {A : Ω → H} (hA : MemLp A 2 μ) :
    Integrable (fun t => rankOne ℂ (A t) (A t)) μ := by
  have hc : Continuous (fun x : H => rankOne ℂ x x) := by
    simp_rw [rankOne_def]
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp (innerSL ℂ (E := H)).continuous).clm_apply continuous_id
  have hm := hc.comp_aestronglyMeasurable hA.1
  rw [← integrable_norm_iff hm]
  simpa only [norm_rankOne, ← pow_two] using (memLp_two_iff_integrable_sq_norm hA.1).1 hA

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem meanEnergy_integrable {A : Ω → H} (hA : MemLp A 2 μ) :
    Integrable (fun t => ‖A t‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hA.1).1 hA

omit [CompleteSpace H] in
theorem covariance_apply_integral {A : Ω → H} (hA : MemLp A 2 μ) (u : H) :
    covariance μ A u = ∫ t, inner ℂ (A t) u • A t ∂μ := by
  rw [covariance, ContinuousLinearMap.integral_apply (rankOne_covariance_integrable hA)]
  simp only [rankOne_apply]

omit [CompleteSpace H] in
theorem covariance_test_integrable {A : Ω → H} (hA : MemLp A 2 μ) (u v : H) :
    Integrable (fun t => inner ℂ v (A t) * inner ℂ (A t) u) μ := by
  let T : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H u)
  have hi := T.integrable_comp (rankOne_covariance_integrable hA)
  simpa only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, rankOne_apply, inner_smul_right, mul_comm] using hi

-- The textbook is linear in its first inner argument. Lean is linear in its second.
theorem covariance_weak_form {A : Ω → H} (hA : MemLp A 2 μ) (u v : H) :
    inner ℂ v (covariance μ A u) = ∫ t, inner ℂ v (A t) * inner ℂ (A t) u ∂μ := by
  let T : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H u)
  have H := T.integral_comp_comm (rankOne_covariance_integrable hA)
  simpa only [T, covariance, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, rankOne_apply, inner_smul_right, mul_comm] using H.symm

omit [CompleteSpace H] in
theorem covariance_norm_le (A : Ω → H) :
    ‖covariance μ A‖ ≤ meanEnergy μ A := by
  unfold covariance meanEnergy
  simpa only [norm_rankOne, ← pow_two] using
    (norm_integral_le_integral_norm (μ := μ) (fun t => rankOne ℂ (A t) (A t)))

theorem covariance_quadratic {A : Ω → H} (hA : MemLp A 2 μ) (u : H) :
    Integrable (fun t => ‖inner ℂ u (A t)‖ ^ 2) μ ∧
    inner ℂ u (covariance μ A u) = ((∫ t, ‖inner ℂ u (A t)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hi := covariance_test_integrable hA u u
  have hterm (t : Ω) :
      inner ℂ u (A t) * inner ℂ (A t) u = ((‖inner ℂ u (A t)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm (A t) u, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at hi
  have hf : Integrable (fun t => ‖inner ℂ u (A t)‖ ^ 2) μ := by
    have hre := (RCLike.reCLM (K := ℂ)).integrable_comp hi
    simpa only [RCLike.reCLM_apply, Complex.ofReal_re] using hre
  refine ⟨hf, ?_⟩
  rw [covariance_weak_form hA]
  simp_rw [hterm]
  exact integral_ofReal

theorem covariance_symmetric {A : Ω → H} (hA : MemLp A 2 μ) :
    (covariance μ A : H →ₗ[ℂ] H).IsSymmetric := by
  intro u v
  change inner ℂ (covariance μ A u) v = inner ℂ u (covariance μ A v)
  rw [← inner_conj_symm (covariance μ A u) v, covariance_weak_form hA,
    covariance_weak_form hA]
  have h := (RCLike.conjLIE (K := ℂ)).toLinearIsometry.integral_comp_comm
    (μ := μ) (fun t => inner ℂ v (A t) * inner ℂ (A t) u)
  change (∫ t, conj (inner ℂ v (A t) * inner ℂ (A t) u) ∂μ) =
    conj (∫ t, inner ℂ v (A t) * inner ℂ (A t) u ∂μ) at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_mul, inner_conj_symm (A t) v, inner_conj_symm u (A t), mul_comm]

theorem covariance_positive {A : Ω → H} (hA : MemLp A 2 μ) :
    (covariance μ A).IsPositive ∧ IsSelfAdjoint (covariance μ A) := by
  refine ⟨(ContinuousLinearMap.isPositive_iff _).mpr ⟨covariance_symmetric hA, fun u => ?_⟩,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (covariance_symmetric hA)⟩
  change 0 ≤ inner ℂ (covariance μ A u) u
  rw [show inner ℂ (covariance μ A u) u = inner ℂ u (covariance μ A u) from covariance_symmetric hA u u,
    (covariance_quadratic hA u).2]
  rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨integral_nonneg fun _ => sq_nonneg _, rfl⟩

omit [CompleteSpace H] [CompleteSpace G] in
theorem rankOne_isCompact (u : H) (v : G) :
    IsCompactOperator (rankOne ℂ u v) := by
  rw [rankOne_def']
  have hid : IsCompactOperator (id : ℂ → ℂ) := isCompactOperator_id
  exact (hid.comp_clm (innerSL ℂ v)).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ u)

theorem covariance_isCompact [IsProbabilityMeasure μ] {A : Ω → H} (hA : MemLp A 2 μ) :
    IsCompactOperator (covariance μ A) := by
  let K : Set (H →L[ℂ] H) := {T | IsCompactOperator T}
  have hc : IsClosed K := isClosed_setOf_isCompactOperator
  have hv : Convex ℝ K := by
    intro f hf g hg a b _ _ _
    change IsCompactOperator (⇑f) at hf
    change IsCompactOperator (⇑g) at hg
    change IsCompactOperator (fun x => a • f x + b • g x)
    exact (hf.smul a).add (hg.smul b)
  exact hv.integral_mem hc (Eventually.of_forall fun x => rankOne_isCompact (A x) (A x))
    (rankOne_covariance_integrable hA)

theorem covariance_operator_spectral [IsProbabilityMeasure μ] {A : Ω → H} (hA : MemLp A 2 μ) :
    (⨆ z : ℂ, Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) z)ᗮ = ⊥ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ
      (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) z) := by
  have hc := covariance_isCompact hA
  exact ⟨ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc (covariance_symmetric hA),
    fun z hz => ContinuousLinearMap.finite_dimensional_eigenspace hc z hz⟩

omit [CompleteSpace H] [CompleteSpace G] in
theorem transformed_field_memLp {A : Ω → H} (hA : MemLp A 2 μ) (U : H →L[ℂ] G) :
    MemLp (fun x => U (A x)) 2 μ :=
  hA.of_le_mul (U.continuous.comp_aestronglyMeasurable hA.1)
    (Eventually.of_forall fun x => U.le_opNorm (A x))

theorem covariance_transport {A : Ω → H} (hA : MemLp A 2 μ) (U : H →L[ℂ] G) :
    covariance μ (fun x => U (A x)) = U.comp ((covariance μ A).comp U.adjoint) := by
  ext1 u
  apply ext_inner_left ℂ
  intro v
  rw [covariance_weak_form (transformed_field_memLp hA U)]
  change (∫ t, inner ℂ v (U (A t)) * inner ℂ (U (A t)) u ∂μ) =
    inner ℂ v (U (covariance μ A (U.adjoint u)))
  rw [← U.adjoint_inner_left, covariance_weak_form hA]
  simp_rw [U.adjoint_inner_left, U.adjoint_inner_right]

omit [CompleteSpace H] [CompleteSpace G] in
theorem energy_transport_contraction {A : Ω → H} (hA : MemLp A 2 μ) (U : H →L[ℂ] G)
    (hU : ‖U‖ ≤ 1) : meanEnergy μ (fun x => U (A x)) ≤ meanEnergy μ A := by
  unfold meanEnergy
  apply integral_mono (meanEnergy_integrable (transformed_field_memLp hA U)) (meanEnergy_integrable hA)
  intro x
  have hle : ‖U (A x)‖ ≤ ‖A x‖ :=
    (U.le_opNorm (A x)).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hU) (norm_nonneg (A x))])
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

omit [CompleteSpace H] [CompleteSpace G] in
theorem energy_transport_isometry (A : Ω → H) (U : H →L[ℂ] G)
    (hU : ∀ x, ‖U x‖ = ‖x‖) : meanEnergy μ (fun x => U (A x)) = meanEnergy μ A := by
  unfold meanEnergy
  simp_rw [hU]

end MathLibrary.OpticalCoherence
