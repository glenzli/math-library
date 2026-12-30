import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function InnerProductSpace Bornology
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-a95a9fcad364f998 -/
theorem harmonic_const_of_local_max {u : ℂ → ℝ} {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a ∈ U)
    (hu : HarmonicOnNhd u U) (hm : IsLocalMax u a) :
    EqOn u (fun _ => u a) U := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU a ha
  let B : Set ℂ := ball a r
  have haB : a ∈ B := mem_ball_self hr
  have hBn : B ∈ 𝓝 a := ball_mem_nhds a hr
  obtain ⟨F,hF,hre⟩ := (hu.mono hsub).exists_analyticOnNhd_ball_re_eq
  let G : ℂ → ℂ := fun z => Complex.exp (F z)
  have hd : DifferentiableOn ℂ G B := hF.differentiableOn.cexp
  have hnorm (z : ℂ) (hz : z ∈ B) : ‖G z‖=Real.exp (u z) := by
    change ‖Complex.exp (F z)‖=Real.exp (u z)
    have he : (F z).re=u z := hre hz
    rw [Complex.norm_exp,he]
  have hmax : IsLocalMax (norm ∘ G) a := by
    filter_upwards [hm,hBn] with z hz hzB
    change ‖G z‖ ≤ ‖G a‖
    rw [hnorm z hzB,hnorm a haB]
    exact Real.exp_le_exp.mpr hz
  have hl := Complex.eventually_eq_of_isLocalMax_norm (hd.eventually_differentiableAt hBn) hmax
  have he : u =ᶠ[𝓝 a] fun _ => u a := by
    filter_upwards [hl,hBn] with z hz hzB
    have hh := congrArg norm hz
    rw [hnorm z hzB,hnorm a haB] at hh
    exact Real.exp_injective hh
  have hua : AnalyticOnNhd ℝ u U := fun z hz => HarmonicAt.analyticAt (hu z hz)
  exact hua.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc.isPreconnected ha he

/-- Math Workspace anchor: h-a95a9fcad364f998 -/
theorem harmonic_const_of_local_min {u : ℂ → ℝ} {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a ∈ U)
    (hu : HarmonicOnNhd u U) (hm : IsLocalMin u a) :
    EqOn u (fun _ => u a) U := by
  have he := harmonic_const_of_local_max hU hc ha hu.neg hm.neg
  intro z hz
  have hz' := he hz
  change -u z = -u a at hz'
  exact neg_injective hz'

/-- Math Workspace anchor: h-a95a9fcad364f998 -/
theorem harmonic_boundary_max {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hb : IsBounded U)
    (hu : HarmonicOnNhd u U) (hcont : ContinuousOn u (closure U)) :
    ∃ a ∈ frontier U, IsMaxOn u (closure U) a := by
  have hcompact := hb.isCompact_closure
  have hne : U ≠ univ := ne_top_of_le_ne_top hcompact.ne_univ subset_closure
  have hfront : (frontier U).Nonempty := nonempty_frontier_iff.mpr ⟨hc.nonempty,hne⟩
  obtain ⟨z,hz,hmax⟩ := hcompact.exists_isMaxOn hc.nonempty.closure hcont
  by_cases hzU : z ∈ U
  · have hm : IsLocalMax u z :=
      hmax.isLocalMax (mem_of_superset (hU.mem_nhds hzU) subset_closure)
    have he := harmonic_const_of_local_max hU hc hzU hu hm
    have hecl : EqOn u (fun _ => u z) (closure U) :=
      he.of_subset_closure hcont continuousOn_const subset_closure Subset.rfl
    obtain ⟨a,ha⟩ := hfront
    refine ⟨a,ha,?_⟩
    intro w hw
    exact (hmax hw).trans_eq (hecl (frontier_subset_closure ha)).symm
  · exact ⟨z,by rw [hU.frontier_eq]; exact ⟨hz,hzU⟩,hmax⟩

/-- Math Workspace anchor: h-a95a9fcad364f998 -/
theorem harmonic_boundary_min {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hb : IsBounded U)
    (hu : HarmonicOnNhd u U) (hcont : ContinuousOn u (closure U)) :
    ∃ a ∈ frontier U, IsMinOn u (closure U) a := by
  obtain ⟨a,ha,hm⟩ := harmonic_boundary_max hU hc hb hu.neg hcont.neg
  refine ⟨a,ha,?_⟩
  intro x hx
  have h := hm hx
  change -u x ≤ -u a at h
  exact neg_le_neg_iff.mp h

/-- Math Workspace anchor: h-a95a9fcad364f998 -/
theorem harmonic_eqOn_closure_of_boundary {u v : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hb : IsBounded U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hcu : ContinuousOn u (closure U)) (hcv : ContinuousOn v (closure U))
    (he : EqOn u v (frontier U)) :
    EqOn u v (closure U) := by
  obtain ⟨a,ha,hmax⟩ := harmonic_boundary_max hU hc hb (hu.sub hv) (hcu.sub hcv)
  obtain ⟨b,hb',hmin⟩ := harmonic_boundary_min hU hc hb (hu.sub hv) (hcu.sub hcv)
  intro z hz
  have h1 := hmax hz
  have h2 := hmin hz
  change u z-v z ≤ u a-v a at h1
  change u b-v b ≤ u z-v z at h2
  rw [he ha,sub_self] at h1
  rw [he hb',sub_self] at h2
  linarith

end
end MathLibrary.ComplexAnalysis
