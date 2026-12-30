import MathLibrary.ComplexAnalysis.HolomorphicOpenMappingComponents
import MathLibrary.ComplexAnalysis.HolomorphicLocalInverse
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected

namespace MathLibrary.ComplexAnalysis
open Complex Set Filter Metric
open scoped Topology

/-- Math Workspace anchor: h-d04a2922a16b0049 -/
theorem simply_connected_complex_domain_iff_loops {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hc : IsConnected Ω) :
    IsSimplyConnected Ω ↔ ∀ (a : Ω) (γ : Path a a), Path.Homotopic γ (Path.refl a) := by
  have hp : PathConnectedSpace Ω :=
    isPathConnected_iff_pathConnectedSpace.mp (hΩ.isConnected_iff_isPathConnected.mp hc)
  change SimplyConnectedSpace Ω ↔ _
  rw [simply_connected_iff_loops_nullhomotopic]
  exact and_iff_right hp

/-- Math Workspace anchor: h-d04a2922a16b0049 -/
theorem convex_complex_domain_simply_connected {Ω : Set ℂ}
    (hc : Convex ℝ Ω) (hne : Ω.Nonempty) : IsSimplyConnected Ω := by
  letI := hc.contractibleSpace hne
  change SimplyConnectedSpace Ω
  infer_instance

/-- Math Workspace anchor: h-5f79d79de99f22fc -/
def BiholomorphicBetween (f g : ℂ→ℂ) (Ω V : Set ℂ) : Prop :=
  BijOn f Ω V ∧ MapsTo g V Ω ∧ InvOn g f Ω V ∧
    DifferentiableOn ℂ f Ω ∧ DifferentiableOn ℂ g V

/-- Math Workspace anchor: h-5f79d79de99f22fc -/
def ConformallyEquivalentDomains (Ω V : Set ℂ) : Prop :=
  ∃ f g : ℂ→ℂ, BiholomorphicBetween f g Ω V

/-- Math Workspace anchor: h-5f79d79de99f22fc -/
theorem injective_holomorphic_biholomorphic_image {Ω : Set ℂ} {f : ℂ→ℂ}
    (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (hinj : InjOn f Ω) :
    IsOpen (f '' Ω) ∧ BiholomorphicBetween f (Function.invFunOn f Ω) Ω (f '' Ω) := by
  have hne : ¬∃ c : ℂ, EqOn f (fun _=>c) Ω := by
    rintro ⟨c,hcst⟩
    obtain ⟨a,ha⟩ := hc.nonempty
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hΩ a ha
    obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x:=a) (r:=r/2) |>.mpr (by positivity)
    have hd := mem_sphere.mp hz
    have hzΩ := hball (mem_ball.mpr (by linarith))
    have heq : z=a := hinj hzΩ ha ((hcst hzΩ).trans (hcst ha).symm)
    rw [heq,dist_self] at hd
    linarith
  have hV := holomorphic_open_mapping_connected hΩ hc hf hne Ω subset_rfl hΩ
  let g := Function.invFunOn f Ω
  have hmap : MapsTo f Ω (f '' Ω) := fun a ha => mem_image_of_mem f ha
  have hgmap : MapsTo g (f '' Ω) Ω := by
    rintro w ⟨a,ha,rfl⟩
    exact Function.invFunOn_apply_mem ha
  have hleft : LeftInvOn g f Ω := hinj.leftInvOn_invFunOn
  have hright : RightInvOn g f (f '' Ω) := by
    rintro w ⟨a,ha,rfl⟩
    exact Function.invFunOn_apply_eq ha
  have hinv : InvOn g f Ω (f '' Ω) := ⟨hleft,hright⟩
  refine ⟨hV,hinv.bijOn hmap hgmap,hgmap,hinv,hf,?_⟩
  rintro w ⟨a,ha,rfl⟩
  have hder := (holomorphic_locally_injective_iff_deriv_ne_zero hΩ hc ha hf hne).mp
    ⟨Ω,hΩ,ha,subset_rfl,hinj⟩
  obtain ⟨U,V,k,_,hVo,_,haV,hsub,_,hkmap,hkinv,hkd,_⟩ :=
    holomorphic_local_inverse_of_deriv_ne_zero hΩ ha hf hder
  have heq : g =ᶠ[𝓝 (f a)] k := by
    filter_upwards [hVo.mem_nhds haV] with x hx
    have hkΩ : k x∈Ω := hsub (hkmap hx)
    have hxV : x∈f '' Ω := ⟨k x,hkΩ,hkinv.2 hx⟩
    exact hinj (hgmap hxV) hkΩ ((hright hxV).trans (hkinv.2 hx).symm)
  have hd := hkd.differentiableAt (hVo.mem_nhds haV)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

end MathLibrary.ComplexAnalysis
