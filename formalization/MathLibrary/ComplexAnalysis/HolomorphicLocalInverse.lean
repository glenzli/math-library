import MathLibrary.ComplexAnalysis.HolomorphicLocalMultiplicity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

namespace MathLibrary.ComplexAnalysis
open Complex Set Metric Filter
open scoped Topology

/-- Math Workspace anchor: h-69110afb34301cd0 -/
theorem holomorphic_local_inverse_of_deriv_ne_zero {Ω : Set ℂ} {f : ℂ→ℂ} {a : ℂ}
    (hΩ : IsOpen Ω) (ha : a∈Ω) (hf : DifferentiableOn ℂ f Ω)
    (hder : deriv f a≠0) :
    ∃ U V : Set ℂ, ∃ g : ℂ→ℂ,
      IsOpen U ∧ IsOpen V ∧ a∈U ∧ f a∈V ∧ U⊆Ω ∧
      BijOn f U V ∧ MapsTo g V U ∧ InvOn g f U V ∧
      DifferentiableOn ℂ g V ∧ ∀ w∈V, deriv g w = (deriv f (g w))⁻¹ := by
  have hfa := hf.analyticAt (hΩ.mem_nhds ha)
  let g := hfa.hasStrictDerivAt.localInverse _ _ _ hder
  have hg : AnalyticAt ℂ g (f a) := hfa.analyticAt_localInverse hder
  have hleft : ∀ᶠ z in 𝓝 a, g (f z)=z := hfa.hasStrictDerivAt.eventually_left_inverse hder
  have hright : ∀ᶠ w in 𝓝 (f a), f (g w)=w := hfa.hasStrictDerivAt.eventually_right_inverse hder
  have hga : g (f a)=a := (mem_of_mem_nhds hleft : a ∈ {z : ℂ | g (f z)=z})
  obtain ⟨U₀,hU₀,hU₀o,haU₀⟩ := _root_.eventually_nhds_iff.mp (hleft.and (hΩ.mem_nhds ha))
  have hU₀sub : U₀⊆Ω := fun z hz => (hU₀ z hz).2
  have hgU₀ : ∀ᶠ w in 𝓝 (f a), g w∈U₀ :=
    hg.continuousAt.eventually_mem (hU₀o.mem_nhds (hga.symm ▸ haU₀))
  obtain ⟨V,hV,hVo,hbV⟩ := _root_.eventually_nhds_iff.mp ((hright.and hg.eventually_analyticAt).and hgU₀)
  let U := U₀ ∩ f ⁻¹' V
  have hUo : IsOpen U := (hf.continuousOn.mono hU₀sub).isOpen_inter_preimage hU₀o hVo
  have hUsub : U⊆Ω := inter_subset_left.trans hU₀sub
  have hmap : MapsTo f U V := fun z hz => hz.2
  have hgmap : MapsTo g V U := by
    intro w hw
    exact ⟨(hV w hw).2,by change f (g w)∈V; rw [(hV w hw).1.1]; exact hw⟩
  have hinv : InvOn g f U V :=
    ⟨fun z hz => (hU₀ z hz.1).1, fun w hw => (hV w hw).1.1⟩
  have hgd : DifferentiableOn ℂ g V := fun w hw => (hV w hw).1.2.differentiableAt.differentiableWithinAt
  refine ⟨U,V,g,hUo,hVo,⟨haU₀,hbV⟩,hbV,hUsub,hinv.bijOn hmap hgmap,hgmap,hinv,hgd,?_⟩
  intro w hw
  have hdg := ((hV w hw).1.2.differentiableAt).hasDerivAt
  have hdf := (hf.differentiableAt (hΩ.mem_nhds (hUsub (hgmap hw)))).hasDerivAt
  have hcomp := hdf.comp w hdg
  have heq : (fun x=>x) =ᶠ[𝓝 w] f ∘ g := by
    filter_upwards [hVo.mem_nhds hw] with x hx
    exact (hinv.2 hx).symm
  have hone := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id w)
  have hn : deriv f (g w)≠0 := by intro h; rw [h,zero_mul] at hone; exact zero_ne_one hone
  calc
    deriv g w = (deriv f (g w))⁻¹ * (deriv f (g w) * deriv g w) := by field_simp
    _ = (deriv f (g w))⁻¹ := by rw [hone,mul_one]

/-- Math Workspace anchor: h-69110afb34301cd0 -/
theorem holomorphic_locally_injective_iff_deriv_ne_zero {Ω : Set ℂ} {f : ℂ→ℂ} {a : ℂ}
    (hΩ : IsOpen Ω) (hc : IsConnected Ω) (ha : a∈Ω)
    (hf : DifferentiableOn ℂ f Ω) (hne : ¬∃ c : ℂ, EqOn f (fun _=>c) Ω) :
    (∃ U : Set ℂ, IsOpen U ∧ a∈U ∧ U⊆Ω ∧ InjOn f U) ↔ deriv f a≠0 := by
  constructor
  · rintro ⟨U,hU,haU,_,hinj⟩ hz
    obtain ⟨m,hm,ho,δ,hδ,hsmall⟩ := holomorphic_local_multiplicity hΩ hc ha hf hne
    have hfa := hf.analyticAt (hΩ.mem_nhds ha)
    have hor := hfa.analyticOrderAt_deriv_add_one
    have horder := (hfa.deriv.analyticOrderAt_ne_zero).mpr hz
    have hle : (1:ℕ∞) ≤ analyticOrderAt (deriv f) a := ENat.one_le_iff_ne_zero.mpr horder
    rw [ho] at hor
    have htwo : (2:ℕ∞) ≤ (m:ℕ∞) := by
      rw [←hor]
      change (1:ℕ∞)+1 ≤ analyticOrderAt (deriv f) a+1
      exact add_le_add_left hle 1
    have hm2 : 2≤m := by exact_mod_cast htwo
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU a haU
    let r := min ε δ / 2
    have hr : 0<r := by dsimp [r]; positivity
    have hrδ : r<δ := by dsimp [r]; linarith [min_le_right ε δ]
    have hrε : r<ε := by dsimp [r]; linarith [min_le_left ε δ]
    obtain ⟨_,η,hη,hηcount⟩ := hsmall r hr hrδ
    obtain ⟨w,hw⟩ := NormedSpace.sphere_nonempty (x:=f a) (r:=η/2) |>.mpr (by positivity)
    have hdist := mem_sphere.mp hw
    have hwball : w∈ball (f a) η := mem_ball.mpr (by linarith)
    have hwne : w≠f a := by intro h; subst w; rw [dist_self] at hdist; linarith
    obtain ⟨hfin,_,_,hcount⟩ := hηcount w hwball
    have hcard := (hcount hwne).1
    have hgt : 1<(holomorphicLocalFiber f a r w).ncard := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := (Set.one_lt_ncard hfin).mp hgt
    have hxU : x∈U := hball (ball_subset_ball hrε.le hx.1)
    have hyU : y∈U := hball (ball_subset_ball hrε.le hy.1)
    exact hxy (hinj hxU hyU (hx.2.trans hy.2.symm))
  · intro h
    obtain ⟨U,V,g,hu,hv,haU,hbV,hsub,hbij,hgmap,hinv,hgd,hder⟩ :=
      holomorphic_local_inverse_of_deriv_ne_zero hΩ ha hf h
    exact ⟨U,hu,haU,hsub,hbij.injOn⟩

end MathLibrary.ComplexAnalysis
