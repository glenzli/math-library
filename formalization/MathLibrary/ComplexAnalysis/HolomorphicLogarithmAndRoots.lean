import MathLibrary.ComplexAnalysis.SimplyConnectedAndBiholomorphic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

namespace MathLibrary.ComplexAnalysis
open Complex Set Filter
open scoped Topology

/-- Math Workspace anchor: h-fd2adb9706572cc2 -/
theorem simply_connected_holomorphic_logarithm {Ω : Set ℂ} {g : ℂ→ℂ}
    (ho : IsOpen Ω) (hs : IsSimplyConnected Ω)
    (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω, g z≠0) :
    ∃ L : ℂ→ℂ, DifferentiableOn ℂ L Ω ∧ ∀ z∈Ω, exp (L z)=g z := by
  classical
  letI : SimplyConnectedSpace Ω := hs.simplyConnectedSpace
  letI : LocPathConnectedSpace Ω := ho.locPathConnectedSpace
  obtain ⟨a,ha⟩ := hs.nonempty
  let G : C(Ω,ℂ) := ⟨fun z=>g z, hg.continuousOn.restrict⟩
  have he : exp (log (G ⟨a,ha⟩))=G ⟨a,ha⟩ := exp_log (hn a ha)
  obtain ⟨F,⟨_,hF⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts G he
    (fun z=>by simpa using hn z z.property)
  let L : ℂ→ℂ := fun z=>if hz : z∈Ω then F ⟨z,hz⟩ else 0
  have hL (z : Ω) : L z=F z := by simp [L]
  have hLc : ContinuousOn L Ω := by
    rw [continuousOn_iff_continuous_restrict]
    convert F.continuous using 1
    ext z
    exact hL z
  have hLe (z : ℂ) (hz : z∈Ω) : exp (L z)=g z := by
    rw [show L z=F ⟨z,hz⟩ from hL ⟨z,hz⟩]
    exact congrFun hF ⟨z,hz⟩
  refine ⟨L,?_,hLe⟩
  intro z hz
  have hLa := hLc.continuousAt (ho.mem_nhds hz)
  have hga := hg.analyticAt (ho.mem_nhds hz)
  have hea : AnalyticAt ℂ exp (L z) := differentiable_exp.analyticAt (L z)
  have hed : deriv exp (L z)≠0 := by rw [Complex.deriv_exp]; exact exp_ne_zero _
  let k := hea.hasStrictDerivAt.localInverse _ _ _ hed
  have hka : AnalyticAt ℂ k (g z) := by
    rw [←hLe z hz]
    exact hea.analyticAt_localInverse hed
  have hkinv : ∀ᶠ x in 𝓝 (L z), k (exp x)=x := hea.hasStrictDerivAt.eventually_left_inverse hed
  have hnear : ∀ᶠ x in 𝓝 z, k (exp (L x))=L x := hLa.eventually_mem hkinv
  have heq : k ∘ g =ᶠ[𝓝 z] L := by
    filter_upwards [hnear,ho.mem_nhds hz] with x hx hxΩ
    exact (congrArg k (hLe x hxΩ).symm).trans hx
  exact ((hka.comp hga).congr heq).differentiableAt.differentiableWithinAt

/-- Math Workspace anchor: h-fd2adb9706572cc2 -/
theorem simply_connected_holomorphic_roots {Ω : Set ℂ} {g : ℂ→ℂ}
    (ho : IsOpen Ω) (hs : IsSimplyConnected Ω)
    (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω, g z≠0)
    (m : ℕ) (hm : 2≤m) :
    ∃ h : ℂ→ℂ, DifferentiableOn ℂ h Ω ∧ ∀ z∈Ω, h z^m=g z := by
  obtain ⟨L,hLd,hLe⟩ := simply_connected_holomorphic_logarithm ho hs hg hn
  refine ⟨fun z=>exp (L z/(m:ℂ)),differentiable_exp.comp_differentiableOn (hLd.div_const _),?_⟩
  intro z hz
  rw [←Complex.exp_nat_mul]
  have hm' : (m:ℂ)≠0 := by exact_mod_cast (show m≠0 by omega)
  rw [mul_div_cancel₀ _ hm',hLe z hz]

end MathLibrary.ComplexAnalysis
