import MathLibrary.ComplexAnalysis.InjectiveHolomorphicLimits
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function MeromorphicOn Real Classical
open scoped Topology BigOperators
noncomputable section

/-- Math Workspace anchor: h-b06b43e7b034f25f -/
def diskAnalyticZeroCount (f : ℂ→ℂ) (a : ℂ) (r : ℝ) : ℤ :=
  ∑ᶠ z, MeromorphicOn.divisor f (closedBall a r) z

private theorem divisor_of_analytic_ne_zero {U : Set ℂ} {f : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ} (hz : z∈U) (hne : f z≠0) :
    MeromorphicOn.divisor f U z=0 := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz,(hf z hz).meromorphicOrderAt_eq,
    (hf z hz).analyticOrderAt_eq_zero.mpr hne]
  simp

/-- Math Workspace anchor: h-b06b43e7b034f25f -/
theorem disk_divisor_actual_analytic_order {U : Set ℂ} {f : ℂ→ℂ} {a : ℂ} {r : ℝ}
    (hU : IsOpen U) (hc : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (hne : ¬EqOn f 0 U) (hsub : closedBall a r⊆U)
    (hbound : ∀ z∈sphere a r, f z≠0) :
    (∀ z, MeromorphicOn.divisor f (closedBall a r) z =
      if z∈ball a r ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0) ∧
    (∀ z∈ball a r, f z=0 → analyticOrderAt f z=(analyticOrderNatAt f z:ℕ∞)) := by
  classical
  have hA := (hf.analyticOnNhd hU).mono hsub
  have hfinite : ∀ z∈closedBall a r, analyticOrderAt f z≠⊤ := by
    intro z hz ht
    exact hne ((hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hc.isPreconnected (hsub hz) (analyticOrderAt_eq_top.mp ht))
  refine ⟨?_,fun z hz _ => (Nat.cast_analyticOrderNatAt (hfinite z (ball_subset_closedBall hz))).symm⟩
  intro z
  by_cases hzin : z∈ball a r ∧ f z=0
  · rw [if_pos hzin,MeromorphicOn.divisor_apply hA.meromorphicOn (ball_subset_closedBall hzin.1),
      (hA z (ball_subset_closedBall hzin.1)).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (hfinite z (ball_subset_closedBall hzin.1))]
    simp
  rw [if_neg hzin]
  by_cases hz : z∈closedBall a r
  · apply divisor_of_analytic_ne_zero hA hz
    intro he
    have hn : z∉ball a r := fun hb => hzin ⟨hb,he⟩
    have hs : z∈sphere a r := mem_sphere.mpr
      (le_antisymm (mem_closedBall.mp hz) (not_lt.mp fun hh=>hn (mem_ball.mpr hh)))
    exact hbound z hs he
  · simp [hz]

/-- Math Workspace anchor: h-b06b43e7b034f25f -/
theorem disk_zero_set_finite_of_boundary {U : Set ℂ} {f : ℂ→ℂ} {a : ℂ} {r : ℝ}
    (hU : IsOpen U) (hc : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (hne : ¬EqOn f 0 U) (hsub : closedBall a r⊆U)
    (hbound : ∀ z∈sphere a r, f z≠0) :
    {z∈ball a r | f z=0}.Finite ∧
      diskAnalyticZeroCount f a r=∑ᶠ z, if z∈ball a r ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0 := by
  classical
  have hA := (hf.analyticOnNhd hU).mono hsub
  have h := disk_divisor_actual_analytic_order hU hc hf hne hsub hbound
  refine ⟨?_,?_⟩
  · apply ((MeromorphicOn.divisor f (closedBall a r)).finiteSupport (isCompact_closedBall a r)).subset
    intro z hz
    change MeromorphicOn.divisor f (closedBall a r) z≠0
    change z∈ball a r ∧ f z=0 at hz
    rw [h.1 z,if_pos hz]
    have horder := h.2 z hz.1 hz.2
    have hp := (hA z (ball_subset_closedBall hz.1)).analyticOrderAt_ne_zero.mpr hz.2
    rw [horder] at hp
    exact_mod_cast hp
  · unfold diskAnalyticZeroCount
    exact finsum_congr h.1

/-- Math Workspace anchor: h-b06b43e7b034f25f -/
theorem jensen_same_zero_divisor_two_radii {f : ℂ→ℂ} {a : ℂ} {s r : ℝ}
    (hs : 0<s) (hsr : s<r) (hf : AnalyticOnNhd ℂ f (closedBall a r))
    (hcollar : ∀ z∈closedBall a r, s≤dist z a → f z≠0) :
    circleAverage (fun z=>Real.log ‖f z‖) a r-circleAverage (fun z=>Real.log ‖f z‖) a s =
      (diskAnalyticZeroCount f a r:ℝ)*(Real.log r-Real.log s) := by
  classical
  have hr := hs.trans hsr
  have hfS := hf.mono (closedBall_subset_closedBall hsr.le)
  let D := MeromorphicOn.divisor f (closedBall a r)
  have hD : (fun z=>MeromorphicOn.divisor f (closedBall a s) z) = fun z=>D z := by
    funext z
    by_cases hz : z∈closedBall a s
    · rw [MeromorphicOn.divisor_apply hfS.meromorphicOn hz]
      exact (MeromorphicOn.divisor_apply hf.meromorphicOn (closedBall_subset_closedBall hsr.le hz)).symm
    · rw [MeromorphicOn.divisor_def]
      simp only [hz,and_false,if_false]
      by_cases hzR : z∈closedBall a r
      · exact (divisor_of_analytic_ne_zero hf hzR (hcollar z hzR
          (le_of_not_ge fun h=>hz (mem_closedBall.mpr h)))).symm
      · simp [D,hzR]
  have hDfin := D.finiteSupport (isCompact_closedBall a r)
  have hJr := MeromorphicOn.circleAverage_log_norm (f:=f) (c:=a) hr.ne'
    (by simpa [abs_of_pos hr] using hf.meromorphicOn)
  have hJs := MeromorphicOn.circleAverage_log_norm (f:=f) (c:=a) hs.ne'
    (by simpa [abs_of_pos hs] using hfS.meromorphicOn)
  rw [abs_of_pos hr,← countingFunction_finsum_eq_finsum_add hr.ne' hDfin] at hJr
  have hDsfin := (MeromorphicOn.divisor f (closedBall a s)).finiteSupport (isCompact_closedBall a s)
  rw [abs_of_pos hs,← countingFunction_finsum_eq_finsum_add hs.ne' hDsfin] at hJs
  change circleAverage _ a r=(∑ᶠ u, (D u:ℝ)*(Real.log r-Real.log ‖a-u‖))+_ at hJr
  have hJs' : circleAverage (fun z=>Real.log ‖f z‖) a s =
      (∑ᶠ u, (D u:ℝ)*(Real.log s-Real.log ‖a-u‖))+Real.log ‖meromorphicTrailingCoeffAt f a‖ := by
    simpa only [congrFun hD] using hJs
  rw [hJr,hJs',diskAnalyticZeroCount]
  change _=((∑ᶠ u, D u:ℤ):ℝ)*_
  have hsup (t : ℝ) : (fun u=> (D u:ℝ)*(Real.log t-Real.log ‖a-u‖)).support ⊆ hDfin.toFinset := by
    intro u hu
    apply (Set.Finite.mem_toFinset hDfin).mpr
    intro hzero
    apply hu
    simp [hzero]
  rw [finsum_eq_sum_of_support_subset _ (hsup r),finsum_eq_sum_of_support_subset _ (hsup s),
    finsum_eq_sum_of_support_subset _ (fun u hu => (Set.Finite.mem_toFinset hDfin).mpr hu)]
  push_cast
  rw [Finset.sum_mul]
  have he : ∀ u∈hDfin.toFinset,
      (D u:ℝ)*(Real.log r-Real.log ‖a-u‖)-(D u:ℝ)*(Real.log s-Real.log ‖a-u‖)=
        (D u:ℝ)*(Real.log r-Real.log s) := fun u _ => by ring
  have hh := Finset.sum_congr rfl he
  rw [Finset.sum_sub_distrib] at hh
  linarith

private theorem exists_zero_free_collar {f : ℂ→ℂ} {a : ℂ} {r : ℝ}
    (hr : 0<r) (hf : ContinuousOn f (closedBall a r))
    (hbound : ∀ z∈sphere a r, f z≠0) :
    ∃ s, 0<s ∧ s<r ∧ ∀ z∈closedBall a r, s≤dist z a → f z≠0 := by
  let Z := {z∈closedBall a r | f z=0}
  have hZ : IsCompact Z :=
    (isCompact_closedBall a r).of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      (fun _ hz => hz.1)
  by_cases hne : Z.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hZ.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
    have hzr : dist z a<r := by
      refine lt_of_le_of_ne (mem_closedBall.mp hz.1) ?_
      exact fun he=>hbound z (mem_sphere.mpr he) hz.2
    let s := (r+dist z a)/2
    have hsr : s<r := by dsimp [s]; linarith
    have hs : 0<s := by dsimp [s]; linarith [dist_nonneg (x:=z) (y:=a)]
    refine ⟨s,hs,hsr,?_⟩
    intro w hw hws hw0
    have h := hmax (show w∈Z from ⟨hw,hw0⟩)
    change dist w a≤dist z a at h
    dsimp [s] at hws
    linarith
  · refine ⟨r/2,by positivity,by linarith,?_⟩
    exact fun z hz _ he=>hne ⟨z,hz,he⟩

private theorem log_norm_error_bound {m : ℝ} (hm : 0<m) {x y : ℂ}
    (hx : m≤‖x‖) (hy : m/2≤‖y‖) :
    |Real.log ‖x‖-Real.log ‖y‖|≤(2/m)*dist x y := by
  have hD : ∀ t∈Ici (m/2), DifferentiableAt ℝ Real.log t :=
    fun t ht => Real.differentiableAt_log (ne_of_gt (lt_of_lt_of_le (by positivity) ht))
  have hB : ∀ t∈Ici (m/2), ‖deriv Real.log t‖≤2/m := by
    intro t ht
    have hp : 0<t := lt_of_lt_of_le (by positivity) ht
    rw [Real.deriv_log,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),show 2/m=(m/2)⁻¹ by ring]
    exact inv_anti₀ (by positivity) ht
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hD hB (convex_Ici _)
    (show ‖y‖∈Ici (m/2) from hy) (show ‖x‖∈Ici (m/2) by
      change m/2≤‖x‖; linarith)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using abs_norm_sub_norm_le x y)
    (by positivity))

private theorem circle_log_diff_bound {f G : ℂ→ℂ} {a : ℂ} {r m ε : ℝ}
    (hr : 0<r) (hm : 0<m) (hf : ContinuousOn f (sphere a r)) (hG : ContinuousOn G (sphere a r))
    (hF : ∀ z∈sphere a r, m≤‖f z‖) (hB : ∀ z∈sphere a r, m/2≤‖G z‖)
    (hclose : ∀ z∈sphere a r, dist (f z) (G z)≤ε) :
    |circleAverage (fun z=>Real.log ‖f z‖) a r-circleAverage (fun z=>Real.log ‖G z‖) a r|≤(2/m)*ε := by
  have hlf := (hf.norm.log fun z hz=>ne_of_gt (hm.trans_le (hF z hz))).circleIntegrable hr.le
  have hlG := (hG.norm.log fun z hz=>ne_of_gt ((by positivity : 0<m/2).trans_le (hB z hz))).circleIntegrable hr.le
  rw [← circleAverage_fun_sub hlf hlG]
  refine (abs_circleAverage_le_circleAverage_abs).trans (circleAverage_mono_on_of_le_circle
    (hlf.sub hlG).abs ?_)
  intro z hz
  rw [abs_of_pos hr] at hz
  exact (log_norm_error_bound hm (hF z hz) (hB z hz)).trans (mul_le_mul_of_nonneg_left (hclose z hz) (by positivity))

/-- Math Workspace anchor: h-b06b43e7b034f25f -/
theorem hurwitz_disk_multiplicity_stability {U : Set ℂ}
    (hU : IsOpen U) (_hc : IsConnected U)
    {F : ℕ→ℂ→ℂ} {f : ℂ→ℂ} (hHol : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U)
    {a : ℂ} {r : ℝ} (hr : 0<r) (hsub : closedBall a r⊆U)
    (hbound : ∀ z∈sphere a r, f z≠0) :
    DifferentiableOn ℂ f U ∧
      ∀ᶠ n in atTop, (∀ z∈sphere a r, F n z≠0) ∧
        diskAnalyticZeroCount (F n) a r=diskAnalyticZeroCount f a r := by
  have hf := (holomorphic_locally_uniform_limit_all_orders hU hHol ht).1
  refine ⟨hf,?_⟩
  obtain ⟨s,hs,hsr,hcollar⟩ := exists_zero_free_collar hr (hf.continuousOn.mono hsub) hbound
  let K := closedBall a r ∩ {z : ℂ | s≤dist z a}
  have hK : IsCompact K := (isCompact_closedBall a r).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKr : sphere a r⊆K := fun z hz=>⟨sphere_subset_closedBall hz,by change s≤dist z a; rw [mem_sphere.mp hz]; exact hsr.le⟩
  have hKs : sphere a s⊆K := fun z hz=>⟨closedBall_subset_closedBall hsr.le (sphere_subset_closedBall hz),
    by change s≤dist z a; rw [mem_sphere.mp hz]⟩
  have hKU : K⊆U := fun z hz=>hsub hz.1
  have hKne : K.Nonempty := (NormedSpace.sphere_nonempty.mpr hr.le).mono hKr
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hKne ((hf.continuousOn.mono hKU).norm)
  let m := ‖f z‖
  have hm : 0<m := norm_pos_iff.mpr (hcollar z hz.1 hz.2)
  have hmK : ∀ w∈K, m≤‖f w‖ := fun _ hw=>hmin hw
  let d := Real.log r-Real.log s
  have hd : 0<d := sub_pos.mpr (Real.log_lt_log hs hsr)
  let ε := min (m/2) (m*d/16)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hUn := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht K hKU hK
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUn) ε hε] with n hn
  have hsmall : ∀ w∈K, dist (f w) (F n w)≤m*d/16 := fun w hw=>
    (hn w hw).le.trans (min_le_right _ _)
  have hnorm : ∀ w∈K, m/2≤‖F n w‖ := by
    intro w hw
    have he := (hn w hw).trans_le (min_le_left _ _)
    rw [dist_eq_norm] at he
    linarith [hmK w hw,norm_sub_norm_le (f w) (F n w)]
  have hcollarN : ∀ w∈closedBall a r, s≤dist w a → F n w≠0 :=
    fun w hw hw' => norm_pos_iff.mp ((by positivity : 0<m/2).trans_le (hnorm w ⟨hw,hw'⟩))
  refine ⟨fun w hw=>hcollarN w (hKr hw).1 (hKr hw).2,?_⟩
  have hJf := jensen_same_zero_divisor_two_radii hs hsr ((hf.analyticOnNhd hU).mono hsub) hcollar
  have hJn := jensen_same_zero_divisor_two_radii hs hsr (((hHol n).analyticOnNhd hU).mono hsub) hcollarN
  have hlog (t : ℝ) (ht : 0<t) (hKt : sphere a t⊆K) :
      |circleAverage (fun z=>Real.log ‖f z‖) a t-circleAverage (fun z=>Real.log ‖F n z‖) a t|≤d/8 := by
    have hh := circle_log_diff_bound ht hm (hf.continuousOn.mono (hKt.trans hKU))
      ((hHol n).continuousOn.mono (hKt.trans hKU)) (fun w hw=>hmK w (hKt hw))
      (fun w hw=>hnorm w (hKt hw)) (fun w hw=>hsmall w (hKt hw))
    convert hh using 1
    field_simp [hm.ne']
    ring
  have her := abs_le.mp (hlog r hr hKr)
  have hes := abs_le.mp (hlog s hs hKs)
  have hh : |((diskAnalyticZeroCount f a r:ℝ)-(diskAnalyticZeroCount (F n) a r:ℝ))*d|≤d/4 := by
    rw [sub_mul]
    change |(diskAnalyticZeroCount f a r:ℝ)*(Real.log r-Real.log s)-
      (diskAnalyticZeroCount (F n) a r:ℝ)*(Real.log r-Real.log s)|≤d/4
    rw [← hJf,← hJn]
    exact abs_le.mpr ⟨by linarith [her.1,hes.2],by linarith [her.2,hes.1]⟩
  rw [abs_mul,abs_of_pos hd] at hh
  have hh' : |(diskAnalyticZeroCount f a r:ℝ)-(diskAnalyticZeroCount (F n) a r:ℝ)|≤1/4 :=
    le_of_mul_le_mul_right (by linarith [hh]) hd
  by_contra hne
  have hpos : (1:ℝ)≤|(diskAnalyticZeroCount f a r:ℝ)-(diskAnalyticZeroCount (F n) a r:ℝ)| := by
    have hi : (1:ℤ)≤|diskAnalyticZeroCount f a r-diskAnalyticZeroCount (F n) a r| :=
      by
        rw [← zero_add (1:ℤ),Int.add_one_le_iff,abs_pos,sub_ne_zero]
        intro he; exact hne he.symm
    exact_mod_cast hi
  linarith


/-- Math Workspace anchor: h-b06b43e7b034f25f -/
theorem hurwitz_disk_actual_order_count {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U)
    {F : ℕ→ℂ→ℂ} {f : ℂ→ℂ} (hHol : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U)
    {a : ℂ} {r : ℝ} (hr : 0<r) (hsub : closedBall a r⊆U)
    (hbound : ∀ z∈sphere a r, f z≠0) :
    {z∈ball a r | f z=0}.Finite ∧ ∀ᶠ n in atTop,
      (∀ z∈sphere a r, F n z≠0) ∧
      {z∈ball a r | F n z=0}.Finite ∧
      (∑ᶠ z, if z∈ball a r ∧ F n z=0 then (analyticOrderNatAt (F n) z:ℤ) else 0) =
      (∑ᶠ z, if z∈ball a r ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0) := by
  obtain ⟨hf,hevent⟩ := hurwitz_disk_multiplicity_stability hU hc hHol ht hr hsub hbound
  obtain ⟨w,hw⟩ := (NormedSpace.sphere_nonempty.mpr hr.le : (sphere a r).Nonempty)
  have hwU := hsub (sphere_subset_closedBall hw)
  have hnef : ¬EqOn f 0 U := fun he=>hbound w hw (he hwU)
  obtain ⟨hfinf,hcountf⟩ := disk_zero_set_finite_of_boundary hU hc hf hnef hsub hbound
  refine ⟨hfinf,?_⟩
  filter_upwards [hevent] with n hn
  have hneN : ¬EqOn (F n) 0 U := fun he=>hn.1 w hw (he hwU)
  obtain ⟨hfinN,hcountN⟩ := disk_zero_set_finite_of_boundary hU hc (hHol n) hneN hsub hn.1
  exact ⟨hn.1,hfinN,hcountN.symm.trans (hn.2.trans hcountf)⟩

/-- Math Workspace anchor: h-b06b43e7b034f25f -/
theorem hurwitz_zero_free_or_identically_zero {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U)
    {F : ℕ→ℂ→ℂ} {f : ℂ→ℂ} (hHol : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U) (hzero : ∀ n z, z∈U → F n z≠0) :
    EqOn f 0 U ∨ ∀ z∈U, f z≠0 := by
  by_cases hne : EqOn f 0 U
  · exact Or.inl hne
  right
  intro a ha hfa
  have hf := (holomorphic_locally_uniform_limit_all_orders hU hHol ht).1
  obtain ⟨r,m,hr,_,hm,hsub,hB⟩ := nonconstant_holomorphic_small_circle hU hc ha hf hne one_pos
  have hUn := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht
    (closedBall a r) hsub (isCompact_closedBall a r)
  obtain ⟨n,hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp hUn) (m/2) (by positivity)).exists
  have hcent := hn a (mem_closedBall_self hr.le)
  rw [hfa,dist_zero_left] at hcent
  have hbd : ∀ z∈sphere a r, m/2≤‖F n z‖ := by
    intro z hz
    have h := hn z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (f z) (F n z),hB z hz]
  obtain ⟨z,hz,hz0⟩ := holomorphic_zero_of_center_norm_lt_boundary hr (by positivity : 0<m/2)
    ((hHol n).mono hsub) hbd hcent
  exact hzero n z (hsub (ball_subset_closedBall hz)) hz0
end
end MathLibrary.ComplexAnalysis
