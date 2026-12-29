import MathLibrary.GeometricMeasureTheory.RadialVolumeCompensation.RadialVolumePolynomial
import MathLibrary.GeometricMeasureTheory.RadialVolumeCompensation.RadialVolumeImplicit
import MathLibrary.GeometricMeasureTheory.RadialVolumeCompensation.RadialVolumeJets

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

private theorem radial_volume_compensation_local_graph {m : ℕ} {f : 𝕊[m] → ℝ} (hf : Continuous f) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ c : ℝ → ℝ,
      c 0 = 0 ∧ MapsTo c (ball 0 δ) (ball 0 ε) ∧ ContDiffOn ℝ 2 c (ball 0 δ) ∧
      (∀ t ∈ ball 0 δ, ∀ z ∈ ball 0 ε,
        (∀ θ, 0 < radialPerturbationRadius f (t, z) θ) ∧
        ((volume : Measure 𝔼[m]).real (radial_graph_domain (radialPerturbationRadius f (t, z))) =
          (volume : Measure 𝔼[m]).real (ball 0 1) ↔ z = c t)) ∧
      (∀ᶠ t in 𝓝 0, radialVolumeConstraint f (t, c t) = 0) := by
  have hF : ContDiffAt ℝ 2 (radialVolumeConstraint f) (0, 0) :=
    ((contDiff_radialVolumeConstraint hf).of_le (by decide)).contDiffAt
  have hVerticalSlice : HasDerivAt (fun z : ℝ => radialVolumeConstraint f (0, z)) ((m + 1 : ℕ) : ℝ) 0 := by
    have hId : HasDerivAt (fun z : ℝ => 1 + z) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa [radial_volume_constraint_vertical] using (hId.fun_pow (m + 1)).sub_const 1
  have hVertical := real_fderiv_vertical_eq_of_hasDerivAt (hF.differentiableAt (by decide)) hVerticalSlice
  obtain ⟨δ₀, hδ₀, ε₀, hε₀, c, hc0, _, hc, hRoot, hUnique, _⟩ :=
    exists_real_implicit_graph_c2_at_zero hF (radial_volume_constraint_zero f) (by rw [hVertical]; positivity)
  have hcAt : ContDiffAt ℝ 2 c 0 := hc.contDiffAt (ball_mem_nhds _ hδ₀)
  obtain ⟨η, hη, hNear⟩ := Metric.mem_nhds_iff.mp (eventually_radial_volume_constraint_same_volume hf)
  let ε := min ε₀ η
  have hε : 0 < ε := lt_min hε₀ hη
  have hRange : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ ball 0 ε := by
    apply hcAt.continuousAt
    rw [hc0]
    exact ball_mem_nhds _ hε
  have hSmall : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ball 0 δ₀ ∧ t ∈ ball 0 η ∧ c t ∈ ball 0 ε :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ball 0 δ₀ from ball_mem_nhds _ hδ₀).and
      ((show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ball 0 η from ball_mem_nhds _ hη).and hRange)
  obtain ⟨δ, hδ, hAt⟩ := Metric.mem_nhds_iff.mp hSmall
  refine ⟨δ, hδ, ε, hε, c, hc0, fun t ht => (hAt ht).2.2, hc.mono (fun t ht => (hAt ht).1), ?_, ?_⟩
  · intro t ht z hz
    have hProduct : (t, z) ∈ ball ((0, 0) : ℝ × ℝ) η := by
      rw [← ball_prod_same]
      exact ⟨(hAt ht).2.1, ball_subset_ball (min_le_right ε₀ η) hz⟩
    obtain ⟨hPositive, hEq⟩ := hNear hProduct
    exact ⟨hPositive, hEq.symm.trans (hUnique t (hAt ht).1 z (ball_subset_ball (min_le_left ε₀ η) hz))⟩
  · filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
    exact hRoot t (hAt ht).1

/-- A continuous nonzero zero-mean direction has a unique small volume-preserving
constant correction. Its first derivative is zero and its second derivative is
the negative dimension factor times the actual sphere average of `f²`.

Math Workspace anchor: h-84e42b551c21453b
Math Workspace anchor: h-b19a5f8b993f20fd
-/
theorem radial_volume_compensation {m : ℕ} (hd : 2 ≤ m + 1) {f : 𝕊[m] → ℝ} (hf : Continuous f)
    (hNonzero : ∃ θ, f θ ≠ 0) (hMean : (∫ θ, f θ ∂radialSphereArea m) = 0) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ c : ℝ → ℝ,
      c 0 = 0 ∧ MapsTo c (ball 0 δ) (ball 0 ε) ∧ ContDiffOn ℝ 2 c (ball 0 δ) ∧
      (∀ t ∈ ball 0 δ, ∀ z ∈ ball 0 ε,
        (∀ θ, 0 < radialPerturbationRadius f (t, z) θ) ∧
        ((volume : Measure 𝔼[m]).real (radial_graph_domain (radialPerturbationRadius f (t, z))) =
          (volume : Measure 𝔼[m]).real (ball 0 1) ↔ z = c t)) ∧
      deriv c 0 = 0 ∧ deriv (deriv c) 0 = -(m : ℝ) * radialSphereMoment f 2 ∧ deriv (deriv c) 0 < 0 := by
  obtain ⟨δ, hδ, ε, hε, c, hc0, hMaps, hSmooth, hVolume, hRoot⟩ := radial_volume_compensation_local_graph hf
  have hPolynomial (p : ℝ × ℝ) : radialVolumeMomentPolynomial (m + 1) (radialSphereMoment f) p =
      radialVolumeConstraint f p := (radial_volume_constraint_eq_moment_sum hf p).symm
  have hPolynomialRoot := hRoot.mono (fun t ht => (hPolynomial (t, c t)).trans ht)
  have hAt := hSmooth.contDiffAt (ball_mem_nhds (0 : ℝ) hδ)
  obtain ⟨hFirst, hSecond⟩ := radialVolumeMomentPolynomial_implicit_jets hd (radialSphereMoment f)
    (radial_sphere_moment_zero f) (radial_sphere_moment_one_eq_zero_of_integral hMean) hAt hc0 hPolynomialRoot
  have hSecond' : deriv (deriv c) 0 = -(m : ℝ) * radialSphereMoment f 2 := by simpa using hSecond
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨δ, hδ, ε, hε, c, hc0, hMaps, hSmooth, hVolume, hFirst, hSecond', ?_⟩
  rw [hSecond']
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (radial_sphere_moment_two_pos hf hNonzero)

end MathLibrary.GeometricMeasureTheory
