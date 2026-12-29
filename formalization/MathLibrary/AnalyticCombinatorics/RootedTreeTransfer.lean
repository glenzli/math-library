import MathLibrary.AnalyticCombinatorics.DeltaContour
import MathLibrary.AnalyticCombinatorics.TwoPointSquareRoot
import Mathlib.Topology.MetricSpace.Thickening

namespace MathLibrary.AnalyticCombinatorics
open Set Metric Complex Filter Asymptotics
open scoped Topology
noncomputable section

/- Two overlapping open balls with centres on a circle meet its interior. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeChart_inner_overlap {R r s : ℝ} {p q : ℂ}
    (hR : 0<R) (hr : 0<r) (hs : 0<s) (hp : ‖p‖=R) (hq : ‖q‖=R)
    (h : (ball p r ∩ ball q s).Nonempty) :
    ((ball p r ∩ ball q s) ∩ ball 0 R).Nonempty := by
  rcases h with ⟨u,hu,hv⟩
  by_cases hpq : p=q
  · subst q
    have hc : p ∈ closure (ball (0:ℂ) R) := by
      rw [closure_ball _ hR.ne']
      simp [Metric.mem_closedBall,dist_zero_right,hp]
    have hb : ball p r ∩ ball p s ∈ 𝓝 p :=
      (isOpen_ball.inter isOpen_ball).mem_nhds ⟨mem_ball_self hr,mem_ball_self hs⟩
    exact mem_closure_iff_nhds.mp hc _ hb
  · have hd : dist p q < r+s := by
      calc
        dist p q ≤ dist p u + dist u q := dist_triangle _ _ _
        _ < r+s := add_lt_add (by simpa [dist_comm] using hu) hv
    let a : ℝ := s/(r+s)
    let b : ℝ := r/(r+s)
    have ha : 0<a := div_pos hs (by positivity)
    have hb : 0<b := div_pos hr (by positivity)
    have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
    let v : ℂ := a • p+b • q
    have hind : v ∈ ball (0:ℂ) R := by
      have hm := strictConvex_closedBall ℝ (0:ℂ) R
      have hpp : p ∈ closedBall (0:ℂ) R := by simp [Metric.mem_closedBall,dist_zero_right,hp]
      have hqq : q ∈ closedBall (0:ℂ) R := by simp [Metric.mem_closedBall,dist_zero_right,hq]
      have hi := hm hpp hqq hpq ha hb hab
      rwa [interior_closedBall'] at hi
    have hvp : v-p=b • (q-p) := by
      have ha' : a = 1-b := by linarith
      dsimp [v]
      rw [ha']
      push_cast
      ring
    have hvq : v-q=a • (p-q) := by
      have hb' : b = 1-a := by linarith
      dsimp [v]
      rw [hb']
      push_cast
      ring
    refine ⟨v,⟨?_,?_⟩,hind⟩
    · rw [Metric.mem_ball,dist_eq_norm,hvp]
      change ‖(b:ℂ)*(q-p)‖<r
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
        ←dist_eq_norm,dist_comm q p]
      calc
        b*dist p q < b*(r+s) := mul_lt_mul_of_pos_left hd hb
        _ = r := div_mul_cancel₀ _ (by positivity)
    · rw [Metric.mem_ball,dist_eq_norm,hvq]
      change ‖(a:ℂ)*(p-q)‖<s
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
        ←dist_eq_norm]
      calc
        a*dist p q < a*(r+s) := mul_lt_mul_of_pos_left hd ha
        _ = s := div_mul_cancel₀ _ (by positivity)

/- Slit in the original (unnormalized) complex plane. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
def treeSlit : Set ℂ := {z | criticalX z ∈ slitPlane}

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeSlit_open : IsOpen treeSlit := by
  change IsOpen (criticalX ⁻¹' slitPlane)
  apply isOpen_slitPlane.preimage
  unfold criticalX
  fun_prop

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeSlit_inside : ball (0:ℂ) treeRho ⊆ treeSlit := by
  intro z hz
  exact mem_slitPlane_iff.mpr (Or.inl (criticalX_re_pos (by simpa [Metric.mem_ball,dist_zero_right] using hz)))

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeSlit_boundary {z : ℂ} (hz : ‖z‖=treeRho) (hne : z≠(treeRho:ℂ)) :
    z ∈ treeSlit := by
  have hpos := treeRho_pos
  have hre : z.re<treeRho := by
    have hle := Complex.re_le_norm z
    rw [hz] at hle
    by_contra! h
    have hr : z.re=treeRho := le_antisymm hle h
    have hsq := Complex.sq_norm z
    rw [hz,Complex.normSq_apply,hr] at hsq
    have hi : z.im=0 := by nlinarith
    apply hne
    apply Complex.ext <;> simp [hr,hi]
  apply mem_slitPlane_iff.mpr
  left
  unfold criticalX
  simp [Complex.div_ofReal_re]
  exact (div_lt_one hpos).2 hre

/- Circle charts chosen away from the slit, retaining the exact old solution. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeChart_exists {z : ℂ} (hz : ‖z‖=treeRho) (hne : z≠(treeRho:ℂ)) :
    ∃ g : ℂ → ℂ, ∃ r : ℝ, 0<r ∧ ball z r ⊆ treeSlit ∧ AnalyticOnNhd ℂ g (ball z r) ∧
       EqOn g rootedTreeAnalytic (ball z r ∩ ball 0 treeRho) := by
  obtain ⟨g,r,hr,hg,he⟩ := rootedTree_boundary_extension hz hne
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (treeSlit_open.mem_nhds (treeSlit_boundary hz hne))
  refine ⟨g,min r s,lt_min hr hs,(ball_subset_ball (min_le_right _ _)).trans hs',
      hg.mono (ball_subset_ball (min_le_left _ _)),?_⟩
  intro w hw
  exact he ⟨ball_subset_ball (min_le_left _ _) hw.1,ball_subset_closedBall hw.2⟩

/- Identity of ordinary and slit charts on a connected overlap. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeChart_agree {r s : ℝ} {p q : ℂ} {f g : ℂ → ℂ}
    (hr : 0<r) (hs : 0<s) (hp : ‖p‖=treeRho) (hq : ‖q‖=treeRho)
    (hf : AnalyticOnNhd ℂ f (ball p r))
    (hg : AnalyticOnNhd ℂ g (ball q s))
    (hfe : EqOn f rootedTreeAnalytic (ball p r ∩ ball 0 treeRho))
    (hge : EqOn g rootedTreeAnalytic (ball q s ∩ ball 0 treeRho)) :
    EqOn f g (ball p r ∩ ball q s) := by
  intro z hz
  obtain ⟨u,hu,hui⟩ := treeChart_inner_overlap treeRho_pos hr hs hp hq ⟨z,hz⟩
  have hU : IsOpen ((ball p r ∩ ball q s) ∩ ball (0:ℂ) treeRho) :=
    (isOpen_ball.inter isOpen_ball).inter isOpen_ball
  have he : f =ᶠ[𝓝 u] g := by
    filter_upwards [hU.mem_nhds ⟨hu,hui⟩] with w hw
    exact (hfe ⟨hw.1.1,hw.2⟩).trans (hge ⟨hw.1.2,hw.2⟩).symm
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hf.mono inter_subset_left) (hg.mono inter_subset_right)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hu he hz

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeChart_critical_agree {r s : ℝ} {p : ℂ} {f : ℂ → ℂ}
    (hr : 0<r) (hs : 0<s) (hp : ‖p‖=treeRho)
    (hcut : ball p r ⊆ treeSlit)
    (hf : AnalyticOnNhd ℂ f (ball p r))
    (hg : AnalyticOnNhd ℂ criticalExtension (ball (treeRho:ℂ) s ∩ treeSlit))
    (hfe : EqOn f rootedTreeAnalytic (ball p r ∩ ball 0 treeRho))
    (hge : EqOn criticalExtension rootedTreeAnalytic (ball (treeRho:ℂ) s ∩ ball 0 treeRho)) :
    EqOn f criticalExtension (ball p r ∩ ball (treeRho:ℂ) s) := by
  intro z hz
  have hq : ‖(treeRho:ℂ)‖=treeRho := by simp [Real.norm_eq_abs,abs_of_pos treeRho_pos]
  obtain ⟨u,hu,hui⟩ := treeChart_inner_overlap treeRho_pos hr hs hp hq ⟨z,hz⟩
  have hU : IsOpen ((ball p r ∩ ball (treeRho:ℂ) s) ∩ ball (0:ℂ) treeRho) :=
    (isOpen_ball.inter isOpen_ball).inter isOpen_ball
  have he : f =ᶠ[𝓝 u] criticalExtension := by
    filter_upwards [hU.mem_nhds ⟨hu,hui⟩] with w hw
    exact (hfe ⟨hw.1.1,hw.2⟩).trans (hge ⟨hw.1.2,hw.2⟩).symm
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hf.mono inter_subset_left) (hg.mono (fun w hw => ⟨hw.2,hcut hw.1⟩))
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hu he hz

/- Radial projection of an exterior point to its actual point of the circle. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeChart_radial_projection {z : ℂ} (hz : treeRho ≤ ‖z‖) :
    ∃ p : ℂ, ‖p‖=treeRho ∧ dist z p=‖z‖-treeRho := by
  have hn : 0<‖z‖ := treeRho_pos.trans_le hz
  let a : ℝ := treeRho/‖z‖
  have ha : 0<a := div_pos treeRho_pos hn
  have ha1 : a≤1 := (div_le_one hn).2 hz
  let p := (a:ℂ)*z
  have hap : a*‖z‖=treeRho := div_mul_cancel₀ _ hn.ne'
  refine ⟨p,?_,?_⟩
  · simp [p,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,hap]
  · rw [dist_eq_norm,show z-p=(1-(a:ℂ))*z by dsimp [p]; ring,
      ←Complex.ofReal_one,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha1),sub_mul,one_mul,hap]

/- Glue the actual analytic germ to a slit-disc extension of uniform positive thickness.
    No choice of boundary chart changes the resulting function on overlaps. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTree_slit_extension :
    ∃ G : ℂ → ℂ, ∃ r d : ℝ, 0<r ∧ 0<d ∧
      AnalyticOnNhd ℂ G (ball 0 (treeRho+d) ∩ treeSlit) ∧
      EqOn G rootedTreeAnalytic (ball 0 treeRho) ∧
      EqOn G criticalExtension (ball (treeRho:ℂ) r ∩ treeSlit) := by
  classical
  obtain ⟨r,hr,hcrit,hcre⟩ := criticalExtension_continuation
  let S := {p : ℂ // ‖p‖=treeRho ∧ p≠(treeRho:ℂ)}
  choose g s hs hcut hga hge using (fun p : S => treeChart_exists p.2.1 p.2.2)
  let W := ball (treeRho:ℂ) r ∩ treeSlit
  let V := ⋃ p : S, ball (p:ℂ) (s p)
  have hW : IsOpen W := isOpen_ball.inter treeSlit_open
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_ball
  let G : ℂ → ℂ := fun z =>
    if z∈W then criticalExtension z
    else if hv : ∃ p : S, z∈ball (p:ℂ) (s p) then g (Classical.choose hv) z
    else rootedTreeAnalytic z
  have hGW : EqOn G criticalExtension W := by
    intro z hz
    simp [G,hz]
  have hGI : EqOn G rootedTreeAnalytic (ball 0 treeRho) := by
    intro z hz
    unfold G
    split
    · rename_i hw
      exact hcre ⟨hw.1,hz⟩
    · split
      · rename_i hv
        exact hge (Classical.choose hv) ⟨Classical.choose_spec hv,hz⟩
      · rfl
  have hGV (p : S) : EqOn G (g p) (ball (p:ℂ) (s p)) := by
    intro z hz
    unfold G
    split
    · rename_i hw
      exact (treeChart_critical_agree (hs p) hr p.2.1 (hcut p) (hga p)
        hcrit (hge p) hcre ⟨hz,hw.1⟩).symm
    · split
      · rename_i hv
        let q := Classical.choose hv
        exact treeChart_agree (hs q) (hs p) q.2.1 p.2.1 (hga q) (hga p)
          (hge q) (hge p) ⟨Classical.choose_spec hv,hz⟩
      · rename_i hv
        exact False.elim (hv ⟨p,hz⟩)
  have hAnalytic : AnalyticOnNhd ℂ G (ball 0 treeRho ∪ W ∪ V) := by
    intro z hz
    rcases hz with (hz|hz)|hz
    · exact (rootedTree_analytic hz).congr (hGI.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))
    · exact (hcrit z hz).congr (hGW.symm.eventuallyEq_of_mem (hW.mem_nhds hz))
    · obtain ⟨p,hp⟩ := mem_iUnion.mp hz
      exact (hga p z hp).congr ((hGV p).symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp))
  let K := sphere (0:ℂ) treeRho ∩ {z : ℂ | r/2≤dist z (treeRho:ℂ)}
  have hK : IsCompact K := by
    apply (isCompact_sphere _ _).inter_right
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hKV : K⊆V := by
    intro p hp
    have hpn : ‖p‖=treeRho := by simpa [Metric.mem_sphere,dist_zero_right] using hp.1
    have hne : p≠(treeRho:ℂ) := by
      intro he
      have hdist := hp.2
      change r/2≤dist p (treeRho:ℂ) at hdist
      rw [he,dist_self] at hdist
      linarith
    let q : S := ⟨p,hpn,hne⟩
    exact mem_iUnion.mpr ⟨q,mem_ball_self (hs q)⟩
  obtain ⟨e,he,hth⟩ := hK.exists_thickening_subset_open hV hKV
  let d := min e (r/2)
  have hd : 0<d := lt_min he (by positivity)
  refine ⟨G,r,d,hr,hd,hAnalytic.mono ?_,hGI,hGW⟩
  intro z hz
  by_cases hiz : z∈ball (0:ℂ) treeRho
  · exact Or.inl (Or.inl hiz)
  by_cases hwz : z∈W
  · exact Or.inl (Or.inr hwz)
  have hnorm : treeRho≤‖z‖ := by
    simpa [Metric.mem_ball,dist_zero_right,not_lt] using hiz
  obtain ⟨p,hp,hzp⟩ := treeChart_radial_projection hnorm
  have hrad : ‖z‖-treeRho<d := by
    have h := hz.1
    rw [Metric.mem_ball,dist_zero_right] at h
    linarith
  have hzr : r≤dist z (treeRho:ℂ) := by
    apply le_of_not_gt
    intro hc
    exact hwz ⟨hc,hz.2⟩
  have hpk : p∈K := by
    refine ⟨by simpa [Metric.mem_sphere,dist_zero_right] using hp,?_⟩
    change r/2≤dist p (treeRho:ℂ)
    have hh := dist_triangle z p (treeRho:ℂ)
    have hsmall : dist z p<r/2 := hzp ▸ (hrad.trans_le (min_le_right _ _))
    linarith
  exact Or.inr (hth (mem_thickening_iff.mpr ⟨p,hpk,
    (show dist z p<d by rwa [hzp]).trans_le (min_le_left _ _)⟩))

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeNormalized_criticalX (z : ℂ) :
    criticalX ((treeRho:ℂ)*z)=1-z := by
  unfold criticalX
  have hn : (treeRho:ℂ)≠0 := Complex.ofReal_ne_zero.mpr treeRho_pos.ne'
  field_simp

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeDelta_slit {eta theta : ℝ} (ht0 : 0<theta) (ht : theta<Real.pi/2)
    {z : ℂ} (hz : z∈deltaRegion eta theta) : 1-z∈slitPlane := by
  rw [deltaRegion_eq_slope eta theta ht0 ht] at hz
  have hk := Real.tan_pos_of_pos_of_lt_pi_div_two ht0 ht
  apply mem_slitPlane_iff.mpr
  by_cases hi : z.im=0
  · left
    have hz' := hz.2
    rw [hi,abs_zero] at hz'
    have hr : z.re-1<0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hk.le hn)) hz'
    simp
    linarith
  · right
    simpa using hi

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTree_delta_extension :
    ∃ F : ℂ → ℂ, ∃ eta rad : ℝ, 0<eta ∧ 0<rad ∧
      AnalyticOnNhd ℂ F (deltaRegion eta (Real.pi/4)) ∧
      EqOn F (fun z => rootedTreeAnalytic ((treeRho:ℂ)*z)) (ball 0 1) ∧
      EqOn F (fun z => criticalExtension ((treeRho:ℂ)*z))
        (deltaRegion eta (Real.pi/4) ∩ ball 1 rad) := by
  obtain ⟨G,r,d,hr,hd,hG,hGI,hGW⟩ := rootedTree_slit_extension
  let eta := d/treeRho
  let rad := r/treeRho
  have hs : 0<treeRho := treeRho_pos
  have hη : 0<eta := div_pos hd hs
  have hrad : 0<rad := div_pos hr hs
  let F := fun z : ℂ => G ((treeRho:ℂ)*z)
  have hx : ∀ z∈deltaRegion eta (Real.pi/4), (treeRho:ℂ)*z∈treeSlit := by
    intro z hz
    change criticalX ((treeRho:ℂ)*z)∈slitPlane
    rw [treeNormalized_criticalX]
    apply treeDelta_slit _ _ hz
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hR : ‖(treeRho:ℂ)‖=treeRho := by simp [Real.norm_eq_abs,abs_of_pos hs]
  have heta : treeRho*eta=d := by dsimp [eta]; field_simp
  have hrad' : treeRho*rad=r := by dsimp [rad]; field_simp
  refine ⟨F,eta,rad,hη,hrad,?_,?_,?_⟩
  · intro z hz
    have hn : (treeRho:ℂ)*z∈ball 0 (treeRho+d) := by
      rw [Metric.mem_ball,dist_zero_right,norm_mul,hR]
      calc
        treeRho*‖z‖ < treeRho*(1+eta) := mul_lt_mul_of_pos_left hz.1 hs
        _ = treeRho+d := by rw [mul_add,mul_one,heta]
    have ha : AnalyticAt ℂ (fun w : ℂ => (treeRho:ℂ)*w) z := by fun_prop
    exact (hG _ ⟨hn,hx z hz⟩).comp ha
  · intro z hz
    apply hGI
    rw [Metric.mem_ball,dist_zero_right,norm_mul,hR]
    have hn : ‖z‖<1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
    simpa using mul_lt_mul_of_pos_left hn hs
  · intro z hz
    apply hGW
    refine ⟨?_,hx z hz.1⟩
    rw [Metric.mem_ball,dist_eq_norm,show (treeRho:ℂ)*z-(treeRho:ℂ)=(treeRho:ℂ)*(z-1) by ring,
      norm_mul,hR,←hrad']
    exact mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball,dist_eq_norm] using hz.2) hs

/- The actual Taylor series of the normalized root-tree analytic germ. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTreeNormalized_series :
    HasFPowerSeriesOnBall (fun z => rootedTreeAnalytic ((treeRho:ℂ)*z))
        (FormalMultilinearSeries.ofScalars ℂ (fun n => (treeCoeff n:ℂ)*(treeRho:ℂ)^n)) 0 1 := by
  let P := FormalMultilinearSeries.ofScalars ℂ (fun n => (treeCoeff n:ℂ)*(treeRho:ℂ)^n)
  have hR : ‖(treeRho:ℂ)‖=treeRho := by simp [Real.norm_eq_abs,abs_of_pos treeRho_pos]
  have hRad : 1≤P.radius := by
    apply P.le_radius_of_summable
    simpa [P,FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (treeCoeff_nonneg _),norm_mul,norm_pow,hR] using treeCoeff_boundary_summable
  refine ⟨hRad,by norm_num,?_⟩
  intro z hz
  have hz' : ‖z‖<1 := by simpa [←ENNReal.ofReal_one,Metric.eball_ofReal] using hz
  have hn : ‖(treeRho:ℂ)*z‖≤treeRho := by
    rw [norm_mul,hR]
    simpa using mul_le_mul_of_nonneg_left hz'.le treeRho_pos.le
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,rootedTreeAnalytic]
  convert (rootedTree_summable hn).of_norm.hasSum using 1
  ext n
  rw [mul_pow,mul_assoc]

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeNormalized_coeff {F : ℂ → ℂ}
    (hF : EqOn F (fun z => rootedTreeAnalytic ((treeRho:ℂ)*z)) (ball 0 1)) (n : ℕ) :
    deltaCoeff F n = (treeCoeff n:ℂ)*(treeRho:ℂ)^n := by
  have h := rootedTreeNormalized_series.congr (fun z hz => (hF (by
    simpa [←ENNReal.ofReal_one,Metric.eball_ofReal] using hz)).symm)
  have he := h.hasFPowerSeriesAt.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  simp [FormalMultilinearSeries.coeff_ofScalars] at hc
  simpa [deltaCoeff,poleTaylor_coeff] using hc.symm

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeHalfTaylor_coeff (n : ℕ) :
    deltaCoeff (fun z : ℂ => criticalSqrt (1-z)) n = (realPowerCoeff (1/2) n:ℂ) := by
  have h := twoPoint_half_series.hasFPowerSeriesAt.eq_formalMultilinearSeries
    twoPoint_half_series.analyticAt.hasFPowerSeriesAt
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h
  simp [FormalMultilinearSeries.coeff_ofScalars] at hn
  simpa [deltaCoeff,poleTaylor_coeff] using hn.symm

/-- Math Workspace anchor: h-2b183a3156074478 -/
def treeLocalModel (z : ℂ) : ℂ :=
    1-(Real.sqrt 2:ℂ)*criticalSqrt (1-z)+(2/3:ℂ)*(1-z)

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeLocalModel_analytic {eta theta : ℝ} (ht0 : 0<theta) (ht : theta<Real.pi/2)
    {z : ℂ} (hz : z∈deltaRegion eta theta) : AnalyticAt ℂ treeLocalModel z := by
  have hA : AnalyticAt ℂ (fun z : ℂ => 1-z) z := by fun_prop
  have h := (criticalSqrt_analytic (treeDelta_slit ht0 ht hz)).comp hA
  unfold treeLocalModel
  exact (analyticAt_const.sub (analyticAt_const.mul h)).add (analyticAt_const.mul hA)

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeLocalModel_bound {eta rad : ℝ} {F : ℂ → ℂ} (hr : 0<rad)
    (hF : EqOn F (fun z => criticalExtension ((treeRho:ℂ)*z))
      (deltaRegion eta (Real.pi/4) ∩ ball 1 rad)) :
    ∃ A r : ℝ, 0≤A ∧ 0<r ∧ ∀ z∈deltaRegion eta (Real.pi/4), ‖z-1‖<r →
      ‖F z-treeLocalModel z‖ ≤ A*‖z-1‖^(3/2:ℝ) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp criticalExtension_expansion
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hC
  let r := min rad (b/treeRho)
  have hr' : 0<r := lt_min hr (div_pos hb treeRho_pos)
  refine ⟨max C 0,r,le_max_right _ _,hr',?_⟩
  intro z hz hdist
  have hzrad : z∈ball 1 rad := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hdist.trans_le (min_le_left _ _)
  have hdist' : (treeRho:ℂ)*z∈ball (treeRho:ℂ) b := by
    rw [Metric.mem_ball,dist_eq_norm,show (treeRho:ℂ)*z-(treeRho:ℂ)=(treeRho:ℂ)*(z-1) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos treeRho_pos]
    have hh := hdist.trans_le (min_le_right rad (b/treeRho))
    simpa [mul_comm] using (lt_div_iff₀ treeRho_pos).mp hh
  have hh := hb' hdist'
  change ‖criticalExtension ((treeRho:ℂ)*z) -
    (1-(Real.sqrt 2:ℂ)*criticalSqrt (criticalX ((treeRho:ℂ)*z))+
      (2/3:ℂ)*criticalX ((treeRho:ℂ)*z))‖ ≤
    C*‖‖criticalX ((treeRho:ℂ)*z)‖^(3/2:ℝ)‖ at hh
  rw [treeNormalized_criticalX] at hh
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hh
  rw [hF ⟨hz,hzrad⟩,treeLocalModel]
  rw [norm_sub_rev z 1]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeLocalModel_coeff (n : ℕ) (hn : 2≤n) :
    deltaCoeff treeLocalModel n = -(Real.sqrt 2:ℂ)*(realPowerCoeff (1/2) n:ℂ) := by
  have hA : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
  have hB : ContDiffAt ℂ ⊤ (fun z : ℂ => criticalSqrt (1-z)) 0 := twoPoint_half_series.analyticAt.contDiffAt
  have hC : ContDiffAt ℂ ⊤ (fun z : ℂ => (Real.sqrt 2:ℂ)*criticalSqrt (1-z)) 0 :=
    contDiffAt_const.mul hB
  have hD : ContDiffAt ℂ ⊤ (fun z : ℂ => (1:ℂ)-(Real.sqrt 2:ℂ)*criticalSqrt (1-z)) 0 :=
    contDiffAt_const.sub hC
  have hE : ContDiffAt ℂ ⊤ (fun z : ℂ => (2/3:ℂ)*(1-z)) 0 :=
    contDiffAt_const.mul hA.contDiffAt
  have hI : ContDiffAt ℂ ⊤ (fun z : ℂ => z) 0 := contDiffAt_id
  have he : poleTaylor treeLocalModel =
      PowerSeries.C 1 - PowerSeries.C (Real.sqrt 2:ℂ) *
        poleTaylor (fun z : ℂ => criticalSqrt (1-z)) +
      PowerSeries.C (2/3:ℂ)*(PowerSeries.C 1 - PowerSeries.X) := by
    unfold treeLocalModel
    rw [criticalTaylor_add hD hE,poleTaylor_sub contDiffAt_const hC,
      poleTaylor_mul contDiffAt_const hB,poleTaylor_mul contDiffAt_const hA.contDiffAt,
      poleTaylor_sub contDiffAt_const hI,treeTaylor_id]
    repeat rw [poleTaylor_const]
  unfold deltaCoeff
  rw [he,map_add,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,map_sub]
  rw [PowerSeries.coeff_X]
  have h0 : n≠0 := by omega
  have h1 : n≠1 := by omega
  have ht := treeHalfTaylor_coeff n
  unfold deltaCoeff at ht
  simp [h0,h1,ht]

/- Analytic coefficient residual of the actual root-tree solution, obtained by the
    independently established general Cauchy contour lemma. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTree_normalized_contour_error :
    (fun n : ℕ => treeCoeff n*treeRho^n+Real.sqrt 2*realPowerCoeff (1/2) n)
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-5/2:ℝ)) := by
  obtain ⟨F,eta,rad,hη,hrad,hFa,hFI,hFr⟩ := rootedTree_delta_extension
  have hθ : 0<Real.pi/4 := by positivity
  have hθ' : Real.pi/4<Real.pi/2 := by linarith [Real.pi_pos]
  let g := fun z : ℂ => F z-treeLocalModel z
  have hg : AnalyticOnNhd ℂ g (deltaRegion eta (Real.pi/4)) :=
    fun z hz => (hFa z hz).sub (treeLocalModel_analytic hθ hθ' hz)
  have hlocal := treeLocalModel_bound hrad hFr
  have htrans := delta_contour_transfer hη hθ hθ' hg hlocal
  have hF0 : AnalyticAt ℂ F 0 := by
    apply hFa
    rw [deltaRegion_eq_slope eta (Real.pi/4) hθ hθ']
    exact deltaSlope_unitBall hη (Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ') (mem_ball_self (by norm_num))
  have hM0 : AnalyticAt ℂ treeLocalModel 0 := by
    apply treeLocalModel_analytic hθ hθ'
    rw [deltaRegion_eq_slope eta (Real.pi/4) hθ hθ']
    exact deltaSlope_unitBall hη (Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ') (mem_ball_self (by norm_num))
  have he (n : ℕ) (hn : 2≤n) :
      deltaCoeff g n = ((treeCoeff n*treeRho^n+Real.sqrt 2*realPowerCoeff (1/2) n:ℝ):ℂ) := by
    unfold deltaCoeff g
    rw [poleTaylor_sub hF0.contDiffAt hM0.contDiffAt,map_sub,←deltaCoeff,←deltaCoeff,
      treeNormalized_coeff hFI,treeLocalModel_coeff n hn]
    push_cast
    ring
  obtain ⟨C,hC⟩ := isBigO_iff.mp htrans
  refine IsBigO.of_bound C ?_
  filter_upwards [hC,eventually_ge_atTop (2:ℕ)] with n hn hn2
  rw [he n hn2,Complex.norm_real,show -(3/2:ℝ)-1=(-5/2:ℝ) by norm_num] at hn
  exact hn

/- The source's exact central-binomial half-power coefficient formula. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeTransfer_half_binomial (n : ℕ) (hn : 1≤n) :
    realPowerCoeff (1/2) n =
      -((2*n).choose n:ℝ)/((2*(n:ℝ)-1)*4^n) := by
  simp only [←Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      norm_num [realPowerCoeff,Nat.centralBinom]
    have hn' : 1≤n := by omega
    have hp : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn'
    have hc : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) =
        2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [realPowerCoeff_succ,ih hn',Nat.cast_succ,pow_succ]
    have hpos : 0<2*(n:ℝ)-1 := by linarith
    have hpos' : 0<2*((n:ℝ)+1)-1 := by linarith
    have hn1 : (n:ℝ)+1≠0 := by positivity
    have hpw : (4:ℝ)^n≠0 := by positivity
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero hn1 (mul_ne_zero hpos.ne' hpw))
      (mul_ne_zero hpos'.ne' (mul_ne_zero hpw (by norm_num)))).mpr
    linear_combination (2*(n:ℝ)-1)*4^n*hc

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeTransfer_half_actual_binomial (n : ℕ) (hn : 1≤n) :
    deltaCoeff (fun z : ℂ => criticalSqrt (1-z)) n =
      (((-((2*n).choose n:ℝ)/((2*(n:ℝ)-1)*4^n)):ℝ):ℂ) := by
  rw [treeHalfTaylor_coeff,treeTransfer_half_binomial n hn]

/- Exact constant in the normalized root-tree coefficient asymptotic. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeTransfer_sqrt_constant :
    Real.sqrt 2*(-1/(2*Real.sqrt Real.pi)) = -1/Real.sqrt (2*Real.pi) := by
  rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  have h2 := Real.sqrt_pos.mpr (by norm_num : 0<(2:ℝ))
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem treeTransfer_half_error :
    (fun n : ℕ => Real.sqrt 2*realPowerCoeff (1/2) n+
      (1/Real.sqrt (2*Real.pi))*(n:ℝ)^(-3/2:ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-5/2:ℝ)) := by
  obtain ⟨e,he,heq⟩ := halfCoeff_asymptotic
  have h := ((isBigO_refl (fun n : ℕ => (n:ℝ)^(-3/2:ℝ)) atTop).mul he).const_mul_left
    (-1/Real.sqrt (2*Real.pi))
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change (-1/Real.sqrt (2*Real.pi))*((n:ℝ)^(-3/2:ℝ)*e n) =
      Real.sqrt 2*realPowerCoeff (1/2) n+(1/Real.sqrt (2*Real.pi))*(n:ℝ)^(-3/2:ℝ)
    rw [heq n hn,←mul_assoc (Real.sqrt 2),←mul_assoc (Real.sqrt 2),treeTransfer_sqrt_constant]
    ring
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change (n:ℝ)^(-3/2:ℝ)*(n:ℝ)⁻¹=(n:ℝ)^(-5/2:ℝ)
    rw [←Real.rpow_neg_one,←Real.rpow_add hn']
    norm_num

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTree_normalized_transfer :
    (fun n : ℕ => treeCoeff n*treeRho^n -
      (1/Real.sqrt (2*Real.pi))*(n:ℝ)^(-3/2:ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-5/2:ℝ)) := by
  refine (rootedTree_normalized_contour_error.sub treeTransfer_half_error).congr' ?_ (EventuallyEq.rfl)
  exact Eventually.of_forall fun n => by ring

/- The genuine coefficient estimate resulting from local complex expansion and
    analytic Cauchy contour transfer, with unnormalized radius restored. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTree_coeff_transfer :
    (fun n : ℕ => treeCoeff n - (treeRho⁻¹)^n /
      (Real.sqrt (2*Real.pi)*(n:ℝ)^(3/2:ℝ)))
      =O[atTop] (fun n : ℕ => (treeRho⁻¹)^n*(n:ℝ)^(-5/2:ℝ)) := by
  have h := (isBigO_refl (fun n : ℕ => (treeRho⁻¹)^n) atTop).mul rootedTree_normalized_transfer
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (treeRho⁻¹)^n*(treeCoeff n*treeRho^n -
      (1/Real.sqrt (2*Real.pi))*(n:ℝ)^(-3/2:ℝ)) =
      treeCoeff n - (treeRho⁻¹)^n/(Real.sqrt (2*Real.pi)*(n:ℝ)^(3/2:ℝ))
  rw [show (-3/2:ℝ)=-(3/2) by ring,Real.rpow_neg (Nat.cast_nonneg _),inv_pow]
  have hR : treeRho^n≠0 := pow_ne_zero _ treeRho_pos.ne'
  have hs : Real.sqrt (2*Real.pi)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn'' : (n:ℝ)^(3/2:ℝ)≠0 := (Real.rpow_pos_of_pos hn' _).ne'
  field_simp

/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTree_actual_coeff (n : ℕ) :
    deltaCoeff rootedTreeAnalytic n=(treeCoeff n:ℂ) := by
  rw [deltaCoeff,rootedTreeTaylor,←treeCoeff_eq_cayley]

/- Original source theorem 10.4, stated for the actual complex Taylor coefficients. -/
/-- Math Workspace anchor: h-2b183a3156074478 -/
theorem rootedTree_actual_transfer :
    (fun n : ℕ => deltaCoeff rootedTreeAnalytic n -
      (((treeRho⁻¹)^n/(Real.sqrt (2*Real.pi)*(n:ℝ)^(3/2:ℝ)):ℝ):ℂ))
      =O[atTop] (fun n : ℕ => (treeRho⁻¹)^n*(n:ℝ)^(-5/2:ℝ)) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp rootedTree_coeff_transfer
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with n hn
  rw [rootedTree_actual_coeff,←Complex.ofReal_sub,Complex.norm_real]
  exact hn

end
end MathLibrary.AnalyticCombinatorics
