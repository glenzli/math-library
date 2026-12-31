import MathLibrary.ComplexAnalysis.AnalyticContinuationTransform
import MathLibrary.ComplexAnalysis.SimplyConnectedAndBiholomorphic

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-3fea02b65dda4c4f -/
def reciprocalLinePath (τ : I) (t : I) : ℂ := 1-((τ:ℝ):ℂ)*((t:ℝ):ℂ)

/-- Math Workspace anchor: h-3fea02b65dda4c4f -/
theorem reciprocal_line_continuous (τ : I) : Continuous (reciprocalLinePath τ) := by
  unfold reciprocalLinePath
  fun_prop

/-- Math Workspace anchor: h-3fea02b65dda4c4f -/
theorem reciprocal_initial_holomorphic_germ :
    IsHolomorphicGermAt univ 1 ((fun z : ℂ=>z⁻¹) : Germ (𝓝 (1:ℂ)) ℂ) := by
  refine ⟨{0}ᶜ,fun z=>z⁻¹,isClosed_singleton.isOpen_compl,by simp,subset_univ _,?_,rfl⟩
  exact differentiableOn_id.inv (fun z hz=>show z≠0 from hz)

/-- Math Workspace anchor: h-3fea02b65dda4c4f -/
theorem reciprocal_truncated_line_continuation (τ : I) (hτ : (τ:ℝ)<1) :
    IsAnalyticContinuationAlong univ (reciprocalLinePath τ)
      ((fun z : ℂ=>z⁻¹) : Germ (𝓝 (reciprocalLinePath τ 0)) ℂ)
      (fun t=>((fun z : ℂ=>z⁻¹) : Germ (𝓝 (reciprocalLinePath τ t)) ℂ)) := by
  have hc := reciprocal_line_continuous τ
  have hn (t : I) : reciprocalLinePath τ t ≠ 0 := by
    intro hz
    have hprod : (τ:ℝ)*(t:ℝ)<1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right τ.property.1 t.property.2) hτ
    have he := congrArg Complex.re hz
    simp [reciprocalLinePath,Complex.mul_re,Complex.sub_re] at he
    linarith
  have ho : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hd : DifferentiableOn ℂ (fun z : ℂ=>z⁻¹) ({0}ᶜ : Set ℂ) :=
    differentiableOn_id.inv (fun z hz=>show z≠0 from hz)
  refine ⟨hc,mapsTo_univ _ _,rfl,?_⟩
  intro t
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho (reciprocalLinePath τ t) (hn t)
  let J := reciprocalLinePath τ ⁻¹' ball (reciprocalLinePath τ t) r
  exact ⟨reciprocalLinePath τ t,r,fun z=>z⁻¹,J,hr,subset_univ _,hd.mono hball,
    isOpen_ball.preimage hc,mem_ball_self hr,fun _ h=>h,fun _ _=>rfl⟩

/-- Math Workspace anchor: h-3fea02b65dda4c4f -/
theorem reciprocal_full_line_obstruction
    (G : ∀ t : I,Germ (𝓝 (reciprocalLinePath 1 t)) ℂ) :
    ¬ IsAnalyticContinuationAlong univ (reciprocalLinePath 1)
      ((fun z : ℂ=>z⁻¹) : Germ (𝓝 (reciprocalLinePath 1 0)) ℂ) G := by
  intro hG
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0*MvPolynomial.X 1-1
  have hP (f : ℂ→ℂ) (z : ℂ) : bivariatePolynomialComposition P f z=z*f z-1 := by
    simp [P,bivariatePolynomialComposition]
  have h0 : reciprocalLinePath 1 0=1 := by simp [reciprocalLinePath]
  have h1 : reciprocalLinePath 1 1=0 := by simp [reciprocalLinePath]
  have hzero : bivariatePolynomialComposition P (fun z : ℂ=>z⁻¹) =ᶠ[𝓝 (reciprocalLinePath 1 0)] fun _=>0 := by
    rw [h0]
    filter_upwards [(isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set ℂ)).mem_nhds (by simp : (1:ℂ) ∈ ({0}ᶜ : Set ℂ))] with z hz
    rw [hP,mul_inv_cancel₀ (show z≠0 from hz),sub_self]
  obtain ⟨V,f,_,_,_,_,hrep⟩ := continuation_germs_holomorphic hG 1
  have hrel := polynomial_relation_along_continuation hG P rfl hzero 1 f hrep
  have he := hrel.eq_of_nhds
  change bivariatePolynomialComposition P f (reciprocalLinePath 1 1)=0 at he
  rw [hP,h1,zero_mul,zero_sub] at he
  exact neg_ne_zero.mpr one_ne_zero he

/-- Math Workspace anchor: h-3fea02b65dda4c4f -/
theorem reciprocal_simply_connected_example :
    IsSimplyConnected (univ : Set ℂ) ∧ IsOpen (univ : Set ℂ) ∧ IsConnected (univ : Set ℂ) :=
  ⟨convex_complex_domain_simply_connected convex_univ univ_nonempty,isOpen_univ,isConnected_univ⟩

end MathLibrary.ComplexAnalysis
