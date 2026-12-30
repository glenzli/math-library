import MathLibrary.ComplexAnalysis.RiemannMappingExtremizer
import Mathlib.Analysis.Complex.HasPrimitives

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology

/-- Math Workspace anchor: h-730aa2d587416a40 -/
theorem holomorphic_primitive_pullback_disk {U : Set ℂ} {f F G : ℂ→ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hFG : BiholomorphicBetween F G U (ball 0 1)) :
    IsExactOn f U := by
  let D := ball (0:ℂ) 1
  have hD : IsOpen D := isOpen_ball
  let g := fun w => f (G w)*deriv G w
  have hgd : DifferentiableOn ℂ g D :=
    (hf.comp hFG.2.2.2.2 hFG.2.1).mul (hFG.2.2.2.2.deriv hD)
  obtain ⟨Q,hQ⟩ := hgd.isExactOn_ball
  refine ⟨Q ∘ F,?_⟩
  intro z hz
  have hF' := (hFG.2.2.2.1.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hFz : F z∈D := hFG.1.mapsTo hz
  have hG' := (hFG.2.2.2.2.differentiableAt (hD.mem_nhds hFz)).hasDerivAt
  have hidentity : (fun x : ℂ => x) =ᶠ[𝓝 z] G ∘ F := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact (hFG.2.2.1.1 hx).symm
  have hone := ((hG'.comp z hF').congr_of_eventuallyEq hidentity).unique (hasDerivAt_id z)
  have hchain := (hQ (F z) hFz).comp z hF'
  have he : g (F z)*deriv F z=f z := by
    change f (G (F z))*deriv G (F z)*deriv F z=f z
    rw [hFG.2.2.1.1 hz,mul_assoc,hone,mul_one]
  simpa only [he] using hchain

/-- Math Workspace anchor: h-730aa2d587416a40 -/
theorem simply_connected_holomorphic_primitive {U : Set ℂ} {f : ℂ→ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (hf : DifferentiableOn ℂ f U) :
    ∃ P : ℂ→ℂ, DifferentiableOn ℂ P U ∧ ∀ z∈U, HasDerivAt P (f z) z := by
  have he : IsExactOn f U := by
    by_cases hproper : U=univ
    · subst U
      exact (differentiableOn_univ.mp hf).isExactOn_univ
    · obtain ⟨a,ha⟩ := hs.isPathConnected.isConnected.nonempty
      obtain ⟨F,G,_,hFG,_,_,_⟩ := riemann_mapping_exists hU hs ha hproper
      exact holomorphic_primitive_pullback_disk hU hf hFG
  obtain ⟨P,hP⟩ := he
  exact ⟨P,fun z hz=>(hP z hz).differentiableAt.differentiableWithinAt,hP⟩

end MathLibrary.ComplexAnalysis
