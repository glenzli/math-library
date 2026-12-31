import MathLibrary.ComplexAnalysis.AnnulusLogDecomposition

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology

/-- Math Workspace anchor: h-b9132895b1b05651 -/
noncomputable def annulusStripExponential {r R : ℝ} (hr : 0<r) (hR : r<R) :
    annulusLogStrip r R→complexRoundAnnulus r R :=
  fun w=>⟨exp w,(annulus_exp_strip_iff hr hR w).mpr w.property⟩

private theorem annulus_ne_zero {r R : ℝ} (hr : 0<r) {z : ℂ}
    (hz : z∈complexRoundAnnulus r R) : z≠0 := by
  intro he
  subst z
  have hh := hz.1
  simp at hh
  linarith

private theorem strip_is_open (r R : ℝ) : IsOpen (annulusLogStrip r R) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
private theorem strip_is_connected {r R : ℝ} (hr : 0<r) (hR : r<R) :
    IsConnected (annulusLogStrip r R) := by
  have hv : Convex ℝ (annulusLogStrip r R) :=
    (convex_Ioo (Real.log r) (Real.log R)).linear_preimage Complex.reCLM.toLinearMap
  let s := (r+R)/2
  have hrs : r<s := by dsimp [s]; linarith
  have hsR : s<R := by dsimp [s]; linarith
  exact hv.isConnected ⟨(Real.log s:ℂ),⟨by simpa using Real.log_lt_log hr hrs,
    by simpa using Real.log_lt_log (hr.trans hrs) hsR⟩⟩

/-- Math Workspace anchor: h-b9132895b1b05651 -/
theorem annulus_strip_exp_covering {r R : ℝ} (hr : 0<r) (hR : r<R) :
    IsCoveringMap (annulusStripExponential hr hR) ∧
    Function.Surjective (annulusStripExponential hr hR) ∧
    exp ⁻¹' complexRoundAnnulus r R=annulusLogStrip r R ∧
    DifferentiableOn ℂ exp (annulusLogStrip r R) := by
  let A := complexRoundAnnulus r R
  let S := annulusLogStrip r R
  have hA : A⊆({0}ᶜ : Set ℂ) := fun _ hz=>annulus_ne_zero hr hz
  have he : exp ⁻¹' A=S := by ext w; exact annulus_exp_strip_iff hr hR w
  have hcov : IsCoveringMap (A.restrictPreimage exp) :=
    (Complex.isCoveringMapOn_exp.mono hA).isCoveringMap_restrictPreimage
  have hcov' : IsCoveringMap (annulusStripExponential hr hR) := by
    exact hcov.comp_homeomorph (Homeomorph.setCongr he.symm)
  refine ⟨hcov',?_,he,differentiable_exp.differentiableOn⟩
  intro z
  have hn := annulus_ne_zero hr z.property
  have hmem : log z∈S := (annulus_exp_strip_iff hr hR _).mp (by rw [exp_log hn]; exact z.property)
  exact ⟨⟨log z,hmem⟩,Subtype.ext (exp_log hn)⟩

private theorem strip_translate {r R : ℝ} {w : ℂ} (hw : w∈annulusLogStrip r R) :
    w+2*(Real.pi:ℂ)*Complex.I∈annulusLogStrip r R := by
  change Real.log r<(w+2*(Real.pi:ℂ)*Complex.I).re ∧
    (w+2*(Real.pi:ℂ)*Complex.I).re<Real.log R
  simpa [add_re,mul_re,mul_im] using hw

/-- Math Workspace anchor: h-b9132895b1b05651 -/
theorem annulus_lift_log_derivative {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g H : ℂ→ℂ} (hg : DifferentiableOn ℂ g (complexRoundAnnulus r R))
    (hn : ∀ z∈complexRoundAnnulus r R,g z≠0)
    (hHd : DifferentiableOn ℂ H (annulusLogStrip r R))
    (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w))
    {w : ℂ} (hw : w∈annulusLogStrip r R) :
    HasDerivAt H (deriv g (exp w)/g (exp w)*exp w) w := by
  have hwA := (annulus_exp_strip_iff hr hR w).mpr hw
  have hAo : IsOpen (complexRoundAnnulus r R) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hdH := (hHd.differentiableAt ((strip_is_open r R).mem_nhds hw)).hasDerivAt
  have hdg := ((hg.differentiableAt (hAo.mem_nhds hwA)).hasDerivAt).comp w (hasDerivAt_exp w)
  have heq : (g ∘ exp)=ᶠ[𝓝 w](fun t=>exp (H t)) := by
    filter_upwards [(strip_is_open r R).mem_nhds hw] with t ht
    exact (hHe t ht).symm
  have hder := ((hdH.cexp).congr_of_eventuallyEq heq).unique hdg
  have hder' : g (exp w)*deriv H w=deriv g (exp w)*exp w := by simpa [hHe w hw] using hder
  have htarget : deriv H w=deriv g (exp w)/g (exp w)*exp w := by
    field_simp [hn _ hwA]
    linear_combination hder'
  rwa [htarget] at hdH

/-- Math Workspace anchor: h-b9132895b1b05651 -/
theorem annulus_lift_increment_given_winding {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g H : ℂ→ℂ} (hHd : DifferentiableOn ℂ H (annulusLogStrip r R))
    (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w))
    {s : ℝ} (hrs : r<s) (hsR : s<R) {k : ℤ}
    (hk : holomorphicCurveWinding g (circleMap 0 s) 0 (2*Real.pi)=k) :
    ∀ w∈annulusLogStrip r R,H (w+2*(Real.pi:ℂ)*Complex.I)-H w=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  obtain ⟨j,hj⟩ := annulus_log_increment hr hR hHd hHe
  have hW := annulus_winding_from_increment hr hR hHd hHe hj hrs hsR
  have he : j=k := by exact_mod_cast (hW.symm.trans hk)
  subst j
  intro w hw
  have h := hj w hw
  change H (w+2*(Real.pi:ℂ)*Complex.I)=H w+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) at h
  rw [h]
  ring

/-- Math Workspace anchor: h-b9132895b1b05651 -/
theorem annulus_lift_increment_circle_integral {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g H : ℂ→ℂ} (hg : DifferentiableOn ℂ g (complexRoundAnnulus r R))
    (hn : ∀ z∈complexRoundAnnulus r R,g z≠0)
    (hHd : DifferentiableOn ℂ H (annulusLogStrip r R))
    (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w))
    {s : ℝ} (hrs : r<s) (hsR : s<R) {k : ℤ}
    (hk : holomorphicCurveWinding g (circleMap 0 s) 0 (2*Real.pi)=k)
    {w : ℂ} (hw : w∈annulusLogStrip r R) :
    H (w+2*(Real.pi:ℂ)*Complex.I)-H w=
      complexLineIntegral (fun z=>deriv g z/g z) (circleMap 0 (Real.exp w.re)) 0 (2*Real.pi) := by
  let ρ := Real.exp w.re
  have hρ : 0<ρ := Real.exp_pos _
  have hrρ : r<ρ := (Real.log_lt_iff_lt_exp hr).mp hw.1
  have hρR : ρ<R := (Real.lt_log_iff_exp_lt (hr.trans hR)).mp hw.2
  have hγ : IsPiecewiseC1CurveOn (circleMap 0 ρ) 0 (2*Real.pi) :=
    isPiecewiseC1CurveOn_of_contDiffOn Real.two_pi_pos (contDiff_circleMap 0 ρ).contDiffOn
  have hmap : MapsTo (circleMap 0 ρ) (Icc 0 (2*Real.pi)) (complexRoundAnnulus r R) := by
    intro t _
    change r<‖circleMap 0 ρ t‖ ∧ ‖circleMap 0 ρ t‖<R
    rw [norm_circleMap_zero,abs_of_pos hρ]
    exact ⟨hrρ,hρR⟩
  have hclosed : IsClosedComplexCurveOn (circleMap 0 ρ) 0 (2*Real.pi) := by
    simpa only [zero_add] using ((periodic_circleMap 0 ρ) 0).symm
  obtain ⟨j,hj⟩ := annulus_log_increment hr hR hHd hHe
  have hjk : j=k := by
    exact_mod_cast ((annulus_winding_from_increment hr hR hHd hHe hj hrs hsR).symm.trans hk)
  subst j
  have hW := annulus_winding_from_increment hr hR hHd hHe hj hrρ hρR
  have hAo : IsOpen (complexRoundAnnulus r R) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hI := (holomorphic_curve_winding_integral hAo hg hn hγ hmap hclosed).1
  rw [hW] at hI
  have he := (div_eq_iff Complex.two_pi_I_ne_zero).mp hI.symm
  push_cast at he
  exact (annulus_lift_increment_given_winding hr hR hHd hHe hrs hsR hk w hw).trans he.symm

/-- Math Workspace anchor: h-b9132895b1b05651 -/
noncomputable def annulusCoverRoot (H : ℂ→ℂ) (m : ℕ) (w : ℂ) : ℂ := exp (H w/(m:ℂ))

private theorem strip_root_power {r R : ℝ} {g H : ℂ→ℂ}
    (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w))
    {m : ℕ} (hm : 2≤m) {w : ℂ} (hw : w∈annulusLogStrip r R) :
    annulusCoverRoot H m w^m=g (exp w) := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast (show m≠0 by omega)
  rw [annulusCoverRoot,←exp_nat_mul,mul_div_cancel₀ _ hmC,hHe w hw]

/-- Math Workspace anchor: h-b9132895b1b05651 -/
theorem annulus_cover_root_descends_iff {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g H : ℂ→ℂ} (hg : DifferentiableOn ℂ g (complexRoundAnnulus r R))
    (hn : ∀ z∈complexRoundAnnulus r R,g z≠0)
    (hHd : DifferentiableOn ℂ H (annulusLogStrip r R))
    (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w))
    {s : ℝ} (hrs : r<s) (hsR : s<R) {k : ℤ}
    (hk : holomorphicCurveWinding g (circleMap 0 s) 0 (2*Real.pi)=k)
    {m : ℕ} (hm : 2≤m) :
    (∃ h : ℂ→ℂ,DifferentiableOn ℂ h (complexRoundAnnulus r R) ∧
      (∀ w∈annulusLogStrip r R,annulusCoverRoot H m w=h (exp w)) ∧
      ∀ z∈complexRoundAnnulus r R,h z^m=g z) ↔ (m:ℤ)∣k := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast (show m≠0 by omega)
  let S := annulusLogStrip r R
  let A := complexRoundAnnulus r R
  obtain ⟨w₀,hw₀⟩ := (strip_is_connected hr hR).nonempty
  have hmap : MapsTo exp S A := fun w hw=>(annulus_exp_strip_iff hr hR w).mpr hw
  have hJd : DifferentiableOn ℂ (annulusCoverRoot H m) S :=
    differentiable_exp.comp_differentiableOn (hHd.div_const _)
  have hinc := annulus_lift_increment_given_winding hr hR hHd hHe hrs hsR hk
  constructor
  · rintro ⟨h,_,hdesc,_⟩
    have hw' := strip_translate hw₀
    have hper : annulusCoverRoot H m (w₀+2*(Real.pi:ℂ)*Complex.I)=annulusCoverRoot H m w₀ := by
      rw [hdesc _ hw',hdesc _ hw₀,exp_add,exp_two_pi_mul_I,mul_one]
    have hd := hinc w₀ hw₀
    have he : H (w₀+2*(Real.pi:ℂ)*Complex.I)=H w₀+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
      linear_combination hd
    rw [annulusCoverRoot,annulusCoverRoot,he,add_div,exp_add] at hper
    have h1 : exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)/(m:ℂ))=1 :=
      mul_left_cancel₀ (exp_ne_zero _) (hper.trans (mul_one _).symm)
    obtain ⟨j,hj⟩ := exp_eq_one_iff.mp h1
    have hh := (div_eq_iff hmC).mp hj
    have hh' : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=((m:ℂ)*(j:ℂ))*(2*(Real.pi:ℂ)*Complex.I) := by
      linear_combination hh
    exact ⟨j,by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero hh'⟩
  · intro hdvd
    obtain ⟨j,hj,_,_,_,hcrit⟩ := annulus_log_and_root_criterion hr hR hg hn hrs hsR
    have hjk : j=k := by exact_mod_cast (hj.symm.trans hk)
    have hex := (hcrit m hm).mpr (hjk.symm ▸ hdvd)
    have hAo : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hAc : IsConnected A := by
      have he : exp '' S=A := by
        ext z
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact hmap hw
        · intro hz
          have h0 := annulus_ne_zero hr hz
          refine ⟨log z,?_,exp_log h0⟩
          apply (annulus_exp_strip_iff hr hR _).mp
          rwa [exp_log h0]
      rw [←he]
      exact (strip_is_connected hr hR).image exp continuous_exp.continuousOn
    let z₀ := exp w₀
    let b₀ := annulusCoverRoot H m w₀
    have hb : b₀^m=g z₀ := strip_root_power hHe hm hw₀
    have hW := (holomorphic_log_and_root_unprescribed_iff hAo hAc hg hn hm).2.mp hex
    obtain ⟨h,hHd',hh0,hhp,_⟩ := (holomorphic_root_winding_iff hAo hAc hg hn hm (hmap hw₀) hb).mp hW
    letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (strip_is_connected hr hR).isPreconnected
    have hhne (w : S) : h (exp w)≠0 := by
      intro he
      have hh := hhp (exp w) (hmap w.property)
      rw [he,zero_pow (by omega : m≠0)] at hh
      exact hn _ (hmap w.property) hh.symm
    let u : S→{z : ℂ // z≠0} := fun w=>⟨annulusCoverRoot H m w,exp_ne_zero _⟩
    let v : S→{z : ℂ // z≠0} := fun w=>⟨h (exp w),hhne w⟩
    have hu : Continuous u := hJd.continuousOn.restrict.subtype_mk _
    have hv : Continuous v :=
      ((hHd'.comp differentiable_exp.differentiableOn hmap).continuousOn.restrict).subtype_mk _
    let p : {z : ℂ // z≠0}→{z : ℂ // z≠0} := fun w=>⟨(w:ℂ)^m,pow_ne_zero m w.property⟩
    have hcomp : p∘u=p∘v := by
      funext w
      apply Subtype.ext
      exact (strip_root_power hHe hm w.property).trans (hhp (exp w) (hmap w.property)).symm
    have hEq := (isCoveringMap_npow m hmC).eq_of_comp_eq hu hv hcomp ⟨w₀,hw₀⟩ (Subtype.ext hh0.symm)
    exact ⟨h,hHd',fun w hw=>congrArg Subtype.val (congrFun hEq ⟨w,hw⟩),hhp⟩

/-- Math Workspace anchor: h-b9132895b1b05651 -/
theorem annulus_descended_values_are_roots {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g H h : ℂ→ℂ} (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w))
    {m : ℕ} (hm : 2≤m)
    (hdesc : ∀ w∈annulusLogStrip r R,annulusCoverRoot H m w=h (exp w)) :
    ∀ z∈complexRoundAnnulus r R,h z^m=g z := by
  intro z hz
  have h0 := annulus_ne_zero hr hz
  have hw : log z∈annulusLogStrip r R := (annulus_exp_strip_iff hr hR _).mp (by rwa [exp_log h0])
  have hp := strip_root_power hHe hm hw
  rw [hdesc _ hw, exp_log h0] at hp
  exact hp

end MathLibrary.ComplexAnalysis
