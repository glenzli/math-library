import MathLibrary.ComplexAnalysis.AnalyticContinuationTransform
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-d033d4759a1b2aa6 -/
noncomputable def geometricContinuation (z : ℂ) : ℂ := (1-z)⁻¹
/-- Math Workspace anchor: h-d033d4759a1b2aa6 -/
noncomputable def geometricPowerSum (z : ℂ) : ℂ := ∑' n : ℕ,z^n

/-- Math Workspace anchor: h-d033d4759a1b2aa6 -/
theorem geometric_series_exact_radius :
    (formalMultilinearSeries_geometric ℂ ℂ).radius=1 ∧
    ∀ z : ℂ, (Summable fun n : ℕ=>z^n) ↔ ‖z‖<1 := by
  exact ⟨formalMultilinearSeries_geometric_radius ℂ ℂ,fun _=>summable_geometric_iff_norm_lt_one⟩

/-- Math Workspace anchor: h-d033d4759a1b2aa6 -/
theorem geometric_power_sum_germ :
    (geometricPowerSum : Germ (𝓝 (0:ℂ)) ℂ)=
      (geometricContinuation : Germ (𝓝 (0:ℂ)) ℂ) := by
  apply Germ.coe_eq.mpr
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  exact (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).tsum_eq

/-- Math Workspace anchor: h-d033d4759a1b2aa6 -/
theorem geometric_continuation_holomorphic :
    DifferentiableOn ℂ geometricContinuation ({1}ᶜ : Set ℂ) := by
  unfold geometricContinuation
  exact ((differentiableOn_const (1:ℂ)).sub differentiableOn_id).inv
    (fun z hz=>sub_ne_zero.mpr (Ne.symm (show z≠1 from hz)))

/-- Math Workspace anchor: h-d033d4759a1b2aa6 -/
theorem geometric_continuation_all_paths {γ : I→ℂ}
    (hγ : Continuous γ) (hγ0 : γ 0=0)
    (havoid : MapsTo γ univ ({1}ᶜ : Set ℂ)) :
    IsAnalyticContinuationAlong ({1}ᶜ : Set ℂ) γ
      (geometricPowerSum : Germ (𝓝 (γ 0)) ℂ)
      (fun t=>(geometricContinuation : Germ (𝓝 (γ t)) ℂ)) ∧
      (∀ G, IsAnalyticContinuationAlong ({1}ᶜ : Set ℂ) γ
        (geometricPowerSum : Germ (𝓝 (γ 0)) ℂ) G →
        G=(fun t=>(geometricContinuation : Germ (𝓝 (γ t)) ℂ))) := by
  have hcont : IsAnalyticContinuationAlong ({1}ᶜ : Set ℂ) γ
      (geometricPowerSum : Germ (𝓝 (γ 0)) ℂ)
      (fun t=>(geometricContinuation : Germ (𝓝 (γ t)) ℂ)) := by
    refine ⟨hγ,havoid,?_,?_⟩
    · change (geometricContinuation : Germ (𝓝 (γ 0)) ℂ) = (geometricPowerSum : Germ (𝓝 (γ 0)) ℂ)
      rw [hγ0]
      exact geometric_power_sum_germ.symm
    · intro t
      have hU : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU (γ t) (havoid (mem_univ t))
      let J := γ ⁻¹' ball (γ t) r
      exact ⟨γ t,r,geometricContinuation,J,hr,hball,geometric_continuation_holomorphic.mono hball,
        isOpen_ball.preimage hγ,mem_ball_self hr,fun _ h=>h,fun _ _=>rfl⟩
  exact ⟨hcont,fun G hG=>analytic_continuation_fixed_path_unique hG hcont⟩


/-- Math Workspace anchor: h-d033d4759a1b2aa6 -/
theorem geometric_continuation_cannot_reach_pole {γ : I→ℂ} {U : Set ℂ}
    (hγ0 : γ 0=0) (hγ1 : γ 1=1)
    (G : ∀ t : I,Germ (𝓝 (γ t)) ℂ) :
    ¬ IsAnalyticContinuationAlong U γ (geometricPowerSum : Germ (𝓝 (γ 0)) ℂ) G := by
  intro hG
  let P : MvPolynomial (Fin 2) ℂ :=
    (1-MvPolynomial.X 0)*MvPolynomial.X 1-1
  have hP (f : ℂ→ℂ) (z : ℂ) :
      bivariatePolynomialComposition P f z=(1-z)*f z-1 := by
    simp [P,bivariatePolynomialComposition]
  have hgerm : (geometricPowerSum : Germ (𝓝 (γ 0)) ℂ)=
      (geometricContinuation : Germ (𝓝 (γ 0)) ℂ) := by
    rw [hγ0]
    exact geometric_power_sum_germ
  have hzero : bivariatePolynomialComposition P geometricContinuation =ᶠ[𝓝 (γ 0)] fun _=>0 := by
    rw [hγ0]
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    have hz1 : z≠1 := by
      intro h
      rw [h,mem_ball_zero_iff,norm_one] at hz
      exact (lt_irrefl 1) hz
    rw [hP,geometricContinuation,mul_inv_cancel₀ (sub_ne_zero.mpr hz1.symm),sub_self]
  obtain ⟨V,f,_,_,_,_,hrep⟩ := continuation_germs_holomorphic hG 1
  have hrel := polynomial_relation_along_continuation hG P hgerm hzero 1 f hrep
  have he := hrel.eq_of_nhds
  change bivariatePolynomialComposition P f (γ 1)=0 at he
  rw [hP,hγ1,sub_self,zero_mul,zero_sub] at he
  exact neg_ne_zero.mpr one_ne_zero he

end MathLibrary.ComplexAnalysis
