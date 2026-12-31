import MathLibrary.OpticalCoherence.GaussianFreeShearMoments
import Mathlib.Analysis.InnerProductSpace.Dual

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- With zero coherence decay, the actual Gaussian–Schell covariance has
one positive eigenvalue equal to total energy, of multiplicity one. -/
theorem gaussianZeroDecay_single_mode (s β I₀ : ℝ) (hs : 0 < s) (hI : 0 < I₀) :
    let E := sectionField (volume : Measure ℝ) (gaussianPhaseField s β I₀)
    let K := covariance (gaussianReal 0 0) E
    let T := gaussianCoherenceTrace s I₀
    K = rankOne ℂ (E 0) (E 0) ∧ ‖E 0‖ ^ 2 = T ∧
      (K : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ)).rank = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (K : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] _) (T : ℂ)) = 1 ∧
      ∀ (u : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ), u ≠ 0 → z ≠ 0 → K u = z • u → z = (T : ℂ) := by
  let H := Lp ℂ 2 (volume : Measure ℝ)
  let E := sectionField (volume : Measure ℝ) (gaussianPhaseField s β I₀)
  let f := E 0
  let K := covariance (gaussianReal 0 0) E
  let T := gaussianCoherenceTrace s I₀
  have hT : 0 < T := by dsimp [T, gaussianCoherenceTrace]; positivity
  have hK : K = rankOne ℂ f f := by
    rw [show K = covariance (gaussianReal 0 0) E from rfl, gaussianReal_zero_var]
    exact integral_dirac _ _
  have hfT : ‖f‖ ^ 2 = T := by
    simpa only [meanEnergy, gaussianReal_zero_var, integral_dirac] using gaussian_phase_trace s β I₀ 0 hs hI.le
  have hf : f ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hfT
    exact hT.ne' hfT.symm
  have hRank : (K : H →ₗ[ℂ] H).rank = 1 := by
    rw [hK]
    exact rank_rankOne hf hf
  have hEigen : K f = (T : ℂ) • f := by
    have hTComplex : (‖f‖ : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast hfT
    calc
      _ = inner ℂ f f • f := by rw [hK, rankOne_apply]
      _ = _ := congrArg (fun z : ℂ => z • f) ((inner_self_eq_norm_sq_to_K f).trans hTComplex)
  have hSpan (u : H) (z : ℂ) (hz : z ≠ 0) (he : K u = z • u) : u ∈ Submodule.span ℂ {f} := by
    refine Submodule.mem_span_singleton.mpr ⟨z⁻¹ * inner ℂ f u, ?_⟩
    rw [mul_smul, ← rankOne_apply, ← hK, he, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hTspan : Module.End.eigenspace (K : H →ₗ[ℂ] H) (T : ℂ) = Submodule.span ℂ {f} := by
    apply le_antisymm
    · intro u hu
      exact hSpan u _ (Complex.ofReal_ne_zero.mpr hT.ne') (Module.End.mem_eigenspace_iff.mp hu)
    · intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      apply Module.End.mem_eigenspace_iff.mpr
      change K (c • f) = (T : ℂ) • (c • f)
      rw [map_smul, hEigen, smul_comm c (T : ℂ)]
  have hDim : Module.finrank ℂ (Module.End.eigenspace (K : H →ₗ[ℂ] H) (T : ℂ)) = 1 := by
    rw [hTspan, finrank_span_singleton hf]
  refine ⟨hK, hfT, hRank, hDim, ?_⟩
  intro u z hu hz he
  have hi : u ∈ Module.End.eigenspace (K : H →ₗ[ℂ] H) (T : ℂ) := by
    rw [hTspan]
    exact hSpan u z hz he
  exact smul_left_injective ℂ hu (he.symm.trans (Module.End.mem_eigenspace_iff.mp hi))

/-- Math Workspace anchor: h-2a05c72fb848f14a.
Math Workspace anchor: h-cda6e7607fa839b8.
For the converging coherent input of exercise 11.2, the real position
variance decreases to one half, while the actual covariance is single-mode. -/
theorem gaussianCoherentFocus_exercise (T : ℝ) (hT : 0 < T) :
    let ν := gaussianFreeShearMeasure 1 (-(1 / 2)) 1 0
    let h := Lp ℂ 2 (volume : Measure ℝ)
    let r := gaussianInverseRate (1 / 2) 0 (1 / 2)
    let F := gaussianPhaseField (gaussianInverseScale (1 / 2)) (gaussianInverseChirp (1 / 2) 0)
      (gaussianInversePeak (1 / 2) T)
    let K := covariance (gaussianReal 0 r) (sectionField volume F)
    (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) = 1 / 2 ∧ (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν) = 0 ∧
      (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) < ∫ z : ℝ × ℝ, z.1 ^ 2 ∂gaussianPhasePairMeasure 1 (-(1 / 2)) 0 ∧
      gaussianCovarianceDelta (1 / 2) 0 (1 / 2) = 1 / 4 ∧ r = 0 ∧
      2 * Real.sqrt (gaussianCovarianceDelta (1 / 2) 0 (1 / 2)) = 1 ∧
      (K : h →ₗ[ℂ] h).rank = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (K : h →ₗ[ℂ] h) (T : ℂ)) = 1 ∧
      (∀ (u : h) (z : ℂ), u ≠ 0 → z ≠ 0 → K u = z • u → z = (T : ℂ)) := by
  dsimp only
  obtain ⟨_, _, _, _, hA, hB, _, _⟩ := gaussianFreeShear_exact_law 1 (-(1 / 2)) 1 0 (by norm_num)
  norm_num [gaussianPhaseAlpha] at hA hB
  have hBase := (gaussian_phase_pair_actual_moments 1 (-(1 / 2)) 0).2.2.1
  norm_num at hBase
  have hD : gaussianCovarianceDelta (1 / 2) 0 (1 / 2) = 1 / 4 := by norm_num [gaussianCovarianceDelta]
  have hr : gaussianInverseRate (1 / 2) 0 (1 / 2) = 0 :=
    (gaussian_inverse_rate_zero_iff (1 / 2) 0 (1 / 2) (by norm_num) (by rw [hD])).mpr hD
  have hs : 0 < gaussianInverseScale (1 / 2) := by unfold gaussianInverseScale; positivity
  have hI : 0 < gaussianInversePeak (1 / 2) T := by unfold gaussianInversePeak; positivity
  obtain ⟨_, _, hRank, hDim, hOnly⟩ := gaussianZeroDecay_single_mode
    (gaussianInverseScale (1 / 2)) (gaussianInverseChirp (1 / 2) 0) (gaussianInversePeak (1 / 2) T) hs hI
  have hTrace := gaussian_inverse_trace_exact (1 / 2) T (by norm_num)
  rw [hTrace] at hDim hOnly
  rw [hr]
  refine ⟨hA, hB, by rw [hA, hBase]; norm_num, hD, rfl, ?_, hRank, hDim, hOnly⟩
  rw [hD, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end MathLibrary.OpticalCoherence
