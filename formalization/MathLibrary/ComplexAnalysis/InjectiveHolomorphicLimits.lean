import MathLibrary.ComplexAnalysis.LocallyUniformHolomorphicLimits
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-ef773e0a08b212f9 -/
theorem holomorphic_zero_of_center_norm_lt_boundary {g : ℂ→ℂ} {a : ℂ} {r m : ℝ}
    (hr : 0<r) (hm : 0<m) (hg : DifferentiableOn ℂ g (closedBall a r))
    (hB : ∀ z∈sphere a r, m≤‖g z‖) (ha : ‖g a‖<m) :
    ∃ z∈ball a r, g z=0 := by
  by_contra h
  push Not at h
  have hn : ∀ z∈closedBall a r, g z≠0 := by
    intro z hz he
    by_cases hz' : z∈ball a r
    · exact h z hz' he
    · have hs : z∈sphere a r := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (not_lt.mp (fun hh => hz' (mem_ball.mpr hh))))
      have hh := hB z hs
      rw [he,norm_zero] at hh
      linarith
  have hi : DifferentiableOn ℂ (fun z => (g z)⁻¹) (closedBall a r) := hg.inv hn
  have hcl : DiffContOnCl ℂ (fun z => (g z)⁻¹) (ball a r) :=
    DifferentiableOn.diffContOnCl (by rwa [closure_ball a hr.ne'])
  have hb : ∀ z∈frontier (ball a r), ‖(g z)⁻¹‖≤m⁻¹ := by
    intro z hz
    rw [frontier_ball a hr.ne'] at hz
    rw [norm_inv]
    exact inv_anti₀ hm (hB z hz)
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl hb
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hh
  have hp := norm_pos_iff.mpr (hn a (mem_closedBall_self hr.le))
  exact (not_lt_of_ge hh) ((inv_lt_inv₀ hm hp).2 ha)

/-- Math Workspace anchor: h-ef773e0a08b212f9 -/
theorem nonconstant_holomorphic_small_circle {U : Set ℂ} {g : ℂ→ℂ} {b : ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hb : b∈U)
    (hg : DifferentiableOn ℂ g U) (hne : ¬EqOn g 0 U)
    {R : ℝ} (hR : 0<R) :
    ∃ r m : ℝ, 0<r ∧ r<R ∧ 0<m ∧ closedBall b r⊆U ∧
      ∀ z∈sphere b r, m≤‖g z‖ := by
  have han := hg.analyticOnNhd hU
  have hn : ∀ᶠ z in 𝓝[≠] b, g z≠0 := by
    by_contra hh
    exact hne (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hc.isPreconnected hb
      (by simpa only [Filter.Frequently,not_not] using hh))
  have hh : ∀ᶠ z in 𝓝 b, z∈({b}ᶜ : Set ℂ) → g z≠0 := eventually_nhdsWithin_iff.mp hn
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (hh.and (hU.mem_nhds hb))
  let r := min (s/2) (R/2)
  have hr : 0<r := lt_min (by linarith) (by linarith)
  have hrs : r<s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrR : r<R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub : closedBall b r⊆U := fun z hz => (hs' (closedBall_subset_ball hrs hz)).2
  have hsn : ∀ z∈sphere b r, g z≠0 := by
    intro z hz
    have hzb : z≠b := by
      intro he; subst z; rw [mem_sphere,dist_self] at hz; linarith
    exact (hs' (closedBall_subset_ball hrs (sphere_subset_closedBall hz))).1 (by simpa using hzb)
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere b r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (hg.continuousOn.norm.mono (sphere_subset_closedBall.trans hsub))
  exact ⟨r,‖g z‖,hr,hrR,norm_pos_iff.mpr (hsn z hz),hsub,fun w hw => hmin hw⟩

/-- Math Workspace anchor: h-ef773e0a08b212f9 -/
theorem locally_uniform_sub_at {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a∈U)
    {F : ℕ→ℂ→ℂ} {f : ℂ→ℂ} (ht : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoLocallyUniformlyOn (fun n z => F n z-F n a) (fun z => f z-f a) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at ht ⊢
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := (Metric.tendstoUniformlyOn_iff.mp (ht K hKU hK)) (ε/2) (by positivity)
  have h2 := (Metric.tendstoUniformlyOn_iff.mp (ht {a} (by simpa using ha) isCompact_singleton)) (ε/2) (by positivity)
  filter_upwards [h1,h2] with n hn hn'
  intro z hz
  have ha' := hn' a (mem_singleton a)
  have hz' := hn z hz
  rw [dist_eq_norm] at ha' hz' ⊢
  calc
    ‖f z-f a-(F n z-F n a)‖ = ‖(f z-F n z)-(f a-F n a)‖ := by congr 1; ring
    _ ≤ ‖f z-F n z‖+‖f a-F n a‖ := norm_sub_le _ _
    _ < ε := by linarith

/-- Math Workspace anchor: h-ef773e0a08b212f9 -/
theorem injective_holomorphic_locally_uniform_limit {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U)
    {F : ℕ→ℂ→ℂ} {f : ℂ→ℂ}
    (hHol : ∀ n, DifferentiableOn ℂ (F n) U) (hInj : ∀ n, InjOn (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U ∧ (InjOn f U ∨ ∃ c : ℂ, EqOn f (fun _ => c) U) := by
  have hf := (holomorphic_locally_uniform_limit_all_orders hU hHol ht).1
  refine ⟨hf,?_⟩
  by_cases hconst : ∃ c : ℂ, EqOn f (fun _ => c) U
  · exact Or.inr hconst
  left
  intro a ha b hb he
  by_contra hab
  let g : ℂ→ℂ := fun z => f z-f a
  have hg : DifferentiableOn ℂ g U := hf.sub_const _
  have hne : ¬EqOn g 0 U := by
    intro hzero
    apply hconst
    refine ⟨f a,fun z hz => sub_eq_zero.mp (hzero hz)⟩
  obtain ⟨r,m,hr,hrD,hm,hsub,hB⟩ := nonconstant_holomorphic_small_circle hU hc hb hg hne
    (dist_pos.mpr hab)
  have ht' := locally_uniform_sub_at hU ha ht
  have hUn := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht' (closedBall b r) hsub (isCompact_closedBall b r)
  have hclose := (Metric.tendstoUniformlyOn_iff.mp hUn) (m/2) (by positivity)
  obtain ⟨n,hn⟩ := hclose.exists
  let gn : ℂ→ℂ := fun z => F n z-F n a
  have hgn : DifferentiableOn ℂ gn (closedBall b r) := ((hHol n).sub_const _).mono hsub
  have hcent : ‖gn b‖<m/2 := by
    have hh := hn b (mem_closedBall_self hr.le)
    change dist (f b-f a) (gn b)<m/2 at hh
    rw [← he,sub_self,dist_zero_left] at hh
    exact hh
  have hbd : ∀ z∈sphere b r, m/2≤‖gn z‖ := by
    intro z hz
    have hh := hn z (sphere_subset_closedBall hz)
    change dist (g z) (gn z)<m/2 at hh
    rw [dist_eq_norm] at hh
    have htri : ‖g z‖≤‖g z-gn z‖+‖gn z‖ := by
      calc
        ‖g z‖=‖g z-gn z+gn z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hB z hz]
  obtain ⟨z,hz,hz0⟩ := holomorphic_zero_of_center_norm_lt_boundary hr (by positivity : 0<m/2) hgn hbd hcent
  have hzU := hsub (ball_subset_closedBall hz)
  have hza : z=a := hInj n hzU ha (sub_eq_zero.mp hz0)
  subst z
  exact (not_lt_of_ge hrD.le) (mem_ball.mp hz)

end
end MathLibrary.ComplexAnalysis
