import MathLibrary.ComplexAnalysis.Chapter4CauchyRemainder
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Annuli and the two-circle Cauchy formula -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal NNReal Topology

/-- An open annulus with finite inner radius and possibly infinite outer radius. -/
def centeredAnnulus (a : ℂ) (r : ℝ≥0) (R : ℝ≥0∞) : Set ℂ :=
  eball a R \ closedBall a r

/-- The two strict radial inequalities defining the annulus. -/
theorem mem_centeredAnnulus {a z : ℂ} {r : ℝ≥0} {R : ℝ≥0∞} :
    z ∈ centeredAnnulus a r R ↔ (r : ℝ) < ‖z - a‖ ∧ (‖z - a‖₊ : ℝ≥0∞) < R := by
  simp [centeredAnnulus, mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_eq_norm, and_comm]

theorem isOpen_centeredAnnulus (a : ℂ) (r : ℝ≥0) (R : ℝ≥0∞) :
    IsOpen (centeredAnnulus a r R) :=
  isOpen_eball.sdiff isClosed_closedBall

theorem center_not_mem_centeredAnnulus (a : ℂ) (r : ℝ≥0) (R : ℝ≥0∞) :
    a ∉ centeredAnnulus a r R := by
  simp [mem_centeredAnnulus]

theorem sphere_subset_centeredAnnulus {a : ℂ} {r ρ : ℝ≥0} {R : ℝ≥0∞}
    (h₁ : r < ρ) (h₂ : (ρ : ℝ≥0∞) < R) :
    sphere a ρ ⊆ centeredAnnulus a r R := by
  intro z hz
  have he : ‖z - a‖₊ = ρ := NNReal.eq (mem_sphere_iff_norm.mp hz)
  exact mem_centeredAnnulus.mpr ⟨by exact_mod_cast he ▸ h₁, he.symm ▸ h₂⟩

theorem closedSubannulus_subset {a : ℂ} {r s t : ℝ≥0} {R : ℝ≥0∞}
    (hs : r < s) (ht : (t : ℝ≥0∞) < R) :
    closedBall a t \ ball a s ⊆ centeredAnnulus a r R := by
  intro z hz
  have hl : (s : ℝ) ≤ ‖z - a‖ := by
    simpa only [mem_ball, dist_eq_norm, not_lt] using hz.2
  have hu : ‖z - a‖ ≤ (t : ℝ) := by
    simpa only [mem_closedBall, dist_eq_norm] using hz.1
  refine mem_centeredAnnulus.mpr ⟨lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hs) hl, ?_⟩
  exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hu)) ht

/-- The counterclockwise parameterization of the circle used by `circleIntegral`. -/
theorem laurentCircle_parameterization (a : ℂ) (ρ θ : ℝ) :
    circleMap a ρ θ = a + ρ * Complex.exp (θ * I) := rfl

/-- Traversing the same circle in the opposite direction changes the integral's sign. -/
theorem laurentCircle_integral_reverse (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) :
    (∫ θ : ℝ in (2 * π)..0, deriv (circleMap a ρ) θ • f (circleMap a ρ θ)) =
      -(∮ ζ in C(a, ρ), f ζ) :=
  intervalIntegral.integral_symm _ _

/-- Math Workspace anchor: h-c879419140434766
A holomorphic function has equal integrals on the two positive boundary circles of a
closed annulus contained in its open domain. -/
theorem circleIntegral_sub_eq_zero_of_closedAnnulus {g : ℂ → ℂ} {a : ℂ}
    {s t : ℝ} {U : Set ℂ} (hs : 0 < s) (hst : s ≤ t) (hU : IsOpen U)
    (hsub : closedBall a t \ ball a s ⊆ U) (hg : DifferentiableOn ℂ g U) :
    (∮ ζ in C(a, t), g ζ) - (∮ ζ in C(a, s), g ζ) = 0 := by
  apply sub_eq_zero.mpr
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hs hst
    Set.countable_empty (hg.continuousOn.mono hsub) ?_
  intro z hz
  exact hg.differentiableAt (hU.mem_nhds (hsub ⟨ball_subset_closedBall hz.1.1,
    fun h => hz.1.2 (ball_subset_closedBall h)⟩))

/-- Math Workspace anchor: h-64bbd9e3dfb6292e
The Cauchy kernel representation using the outer circle minus the inner circle. -/
theorem annulus_cauchy_representation {f : ℂ → ℂ} {a z : ℂ}
    {r α β : ℝ≥0} {R : ℝ≥0∞} (hf : DifferentiableOn ℂ f (centeredAnnulus a r R))
    (hz : z ∈ centeredAnnulus a r R) (hα : r < α) (hβ : (β : ℝ≥0∞) < R)
    (hαz : (α : ℝ) < ‖z - a‖) (hzβ : ‖z - a‖ < β) :
    f z = (2 * π * I : ℂ)⁻¹ •
      ((∮ ζ in C(a, (β : ℝ)), (ζ - z)⁻¹ • f ζ) -
        (∮ ζ in C(a, (α : ℝ)), (ζ - z)⁻¹ • f ζ)) := by
  have hα₀ : (0 : ℝ) < α := NNReal.coe_pos.mpr (lt_of_le_of_lt (zero_le r) hα)
  have hβ₀ : (0 : ℝ) < β := (norm_nonneg _).trans_lt hzβ
  have hlt : (α : ℝ) < β := hαz.trans hzβ
  have hU := isOpen_centeredAnnulus a r R
  have hsub := closedSubannulus_subset (a := a) hα hβ
  have hg := (Complex.differentiableOn_dslope (hU.mem_nhds hz)).mpr hf
  have hds := circleIntegral_sub_eq_zero_of_closedAnnulus hα₀ hlt.le hU hsub hg
  have hb : z ∈ ball a β := mem_ball_iff_norm.mpr hzβ
  have hin : z ∉ closedBall a α := by simpa [mem_closedBall, dist_eq_norm] using hαz
  have hex : ∀ ζ ∈ closedBall a α, ζ - z ≠ 0 :=
    fun ζ hζ => sub_ne_zero.mpr (ne_of_mem_of_not_mem hζ hin)
  have hi : (∮ ζ in C(a, (α : ℝ)), (ζ - z)⁻¹) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hα₀.le
      Set.countable_empty ?_ ?_
    · exact (continuous_id.sub continuous_const).continuousOn.inv₀ hex
    · exact fun ζ hζ => (differentiableAt_id.sub_const z).inv (hex ζ (ball_subset_closedBall hζ.1))
  have hdecompose (ρ : ℝ) (hρ : 0 ≤ ρ) (hne : z ∉ sphere a ρ)
      (hc : sphere a ρ ⊆ centeredAnnulus a r R) :
      (∮ ζ in C(a, ρ), dslope f z ζ) =
        (∮ ζ in C(a, ρ), (ζ - z)⁻¹ • f ζ) -
          (∮ ζ in C(a, ρ), (ζ - z)⁻¹) • f z := by
    have hk : ContinuousOn (fun ζ => (ζ - z)⁻¹) (sphere a ρ) :=
      (continuous_id.sub continuous_const).continuousOn.inv₀ fun ζ hζ =>
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hζ hne)
    rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub
      ((hk.smul (hf.continuousOn.mono hc)).circleIntegrable hρ)
      ((hk.smul continuousOn_const).circleIntegrable hρ)]
    exact circleIntegral.integral_congr hρ (fun ζ hζ => by
      change dslope f z ζ = (ζ - z)⁻¹ • f ζ - (ζ - z)⁻¹ • f z
      rw [dslope_of_ne f (ne_of_mem_of_not_mem hζ hne), slope, vsub_eq_sub, smul_sub])
  rw [hdecompose _ hβ₀.le (sphere_disjoint_ball.notMem_of_mem_right hb)
        (sphere_subset_centeredAnnulus (hα.trans (NNReal.coe_lt_coe.mp hlt)) hβ),
      hdecompose _ hα₀.le (fun h => hin (sphere_subset_closedBall h))
        (sphere_subset_centeredAnnulus hα ((ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hlt)).trans hβ)),
      hi, zero_smul, sub_zero, circleIntegral.integral_sub_inv_of_mem_ball hb] at hds
  have he : (∮ ζ in C(a, (β : ℝ)), (ζ - z)⁻¹ • f ζ) -
      (∮ ζ in C(a, (α : ℝ)), (ζ - z)⁻¹ • f ζ) = (2 * π * I : ℂ) • f z := by
    linear_combination hds
  rw [he, inv_smul_smul₀ Complex.two_pi_I_ne_zero]

end MathLibrary.ComplexAnalysis
