import MathLibrary.ComplexAnalysis.InjectiveHolomorphicLimits
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Finite

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology
noncomputable section

/-- Math Workspace anchor: h-92876ecc4c045aef -/
theorem inverse_nearby_image_disk {U : Set ℂ} {f G : ℂ→ℂ} {a w w' : ℂ} {r m : ℝ}
    (hr : 0<r) (hm : 0<m) (hsub : closedBall a r⊆U) (hfa : f a=w)
    (hB : ∀ z∈sphere a r, m≤‖f z-w‖)
    (hG : DifferentiableOn ℂ G U) (hI : InjOn G U)
    (hclose : ∀ z∈closedBall a r, dist (f z) (G z)<m/4)
    (hw : w'∈ball w (m/4)) :
    w'∈G '' U ∧ invFunOn G U w'∈ball a r := by
  have hd : dist w' w<m/4 := mem_ball.mp hw
  have hc := hclose a (mem_closedBall_self hr.le)
  rw [hfa,dist_comm w (G a),dist_eq_norm] at hc
  have hcent : ‖G a-w'‖<m/2 := by
    have ht : ‖G a-w'‖≤‖G a-w‖+‖w-w'‖ := by
      calc
        ‖G a-w'‖=‖G a-w+(w-w')‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [dist_comm,dist_eq_norm] at hd
    linarith
  have hb : ∀ z∈sphere a r, m/2≤‖G z-w'‖ := by
    intro z hz
    have he := hclose z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at he hd
    have htri : ‖f z-w‖≤‖f z-G z‖+‖G z-w'‖+‖w'-w‖ := by
      calc
        ‖f z-w‖=‖f z-G z+(G z-w')+(w'-w)‖ := by congr 1; ring
        _ ≤ ‖f z-G z+(G z-w')‖+‖w'-w‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_left (norm_add_le _ _) _
    linarith [hB z hz]
  obtain ⟨z,hz,hzero⟩ := holomorphic_zero_of_center_norm_lt_boundary hr
    (by positivity : 0<m/2) ((hG.sub_const w').mono hsub) hb hcent
  have hzU := hsub (ball_subset_closedBall hz)
  have heq : G z=w' := sub_eq_zero.mp hzero
  have hpre : invFunOn G U w'=z := hI (invFunOn_mem ⟨z,hzU,heq⟩) hzU
    ((invFunOn_eq ⟨z,hzU,heq⟩).trans heq.symm)
  exact ⟨⟨z,hzU,heq⟩,by rwa [hpre]⟩

/-- Math Workspace anchor: h-92876ecc4c045aef -/
theorem inverse_holomorphic_locally_uniform_limit {U L : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U)
    {F : ℕ→ℂ→ℂ} {f : ℂ→ℂ}
    (hHol : ∀ n, DifferentiableOn ℂ (F n) U) (hInj : ∀ n, InjOn (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U)
    (hne : ¬∃ c : ℂ, EqOn f (fun _=>c) U)
    (hL : IsCompact L) (hLU : L⊆f '' U) :
    DifferentiableOn ℂ f U ∧ InjOn f U ∧
    (∀ᶠ n in atTop, L⊆F n '' U) ∧
    TendstoUniformlyOn (fun n => invFunOn (F n) U) (invFunOn f U) atTop L := by
  obtain ⟨hf,hi'⟩ := injective_holomorphic_locally_uniform_limit hU hc hHol hInj ht
  have hi := hi'.resolve_right hne
  have hg : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      ∀ w∈L, w∈F n '' U ∧ dist (invFunOn f U w) (invFunOn (F n) U w)<ε := by
    intro ε hε
    classical
    have hloc : ∀ w : L, ∃ δ>0, ∀ᶠ n in atTop, ∀ w'∈ball (w:ℂ) δ,
        w'∈F n '' U ∧ dist (invFunOn f U w') (invFunOn (F n) U w')<ε := by
      intro w
      obtain ⟨a,ha,hfa⟩ := hLU w.property
      have hd : DifferentiableOn ℂ (fun z=>f z-(w:ℂ)) U := hf.sub_const _
      have hn : ¬EqOn (fun z=>f z-(w:ℂ)) 0 U := by
        intro he
        exact hne ⟨w, fun z hz => sub_eq_zero.mp (he hz)⟩
      obtain ⟨r,m,hr,hrε,hm,hsub,hB⟩ :=
        nonconstant_holomorphic_small_circle hU hc ha hd hn (by positivity : 0<ε/2)
      refine ⟨m/4,by positivity,?_⟩
      have hUn := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht
        (closedBall a r) hsub (isCompact_closedBall a r)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUn) (m/4) (by positivity)] with n hn'
      intro w' hw'
      obtain ⟨_,hzf⟩ := inverse_nearby_image_disk hr hm hsub hfa hB hf hi
        (fun z _ => by rw [dist_self]; positivity) hw'
      obtain ⟨hwIn,hzn⟩ := inverse_nearby_image_disk hr hm hsub hfa hB (hHol n) (hInj n) hn' hw'
      refine ⟨hwIn,?_⟩
      have htri := dist_triangle (invFunOn f U w') a (invFunOn (F n) U w')
      have h1 := mem_ball.mp hzf
      have h2 := mem_ball.mp hzn
      rw [dist_comm (invFunOn (F n) U w') a] at h2
      linarith
    choose δ hδ hlocal using hloc
    obtain ⟨t,ht⟩ := hL.elim_finite_subcover (fun w:L => ball (w:ℂ) (δ w))
      (fun _=>isOpen_ball) (fun w hw => mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball_self (hδ ⟨w,hw⟩)⟩)
    have hh := (eventually_all_finset t).2 (fun w _ => hlocal w)
    filter_upwards [hh] with n hn
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hw)
    obtain ⟨hit,hw'⟩ := mem_iUnion.mp hi
    exact hn i hit w hw'
  refine ⟨hf,hi,?_,?_⟩
  · filter_upwards [hg 1 zero_lt_one] with n hn
    intro w hw
    exact (hn w hw).1
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hg ε hε] with n hn
    intro w hw
    exact (hn w hw).2

end
end MathLibrary.ComplexAnalysis
