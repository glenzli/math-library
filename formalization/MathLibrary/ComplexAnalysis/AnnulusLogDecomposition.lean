import MathLibrary.ComplexAnalysis.WindingLogarithmRootCriterion
import MathLibrary.ComplexAnalysis.ExponentialPowerCoveringSheets
import MathLibrary.ComplexAnalysis.AnnulusNoBiholomorphism
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology

/-- Math Workspace anchor: h-b31c2649ea75dd23 -/
def annulusLogStrip (r R : ℝ) : Set ℂ := {w | Real.log r<w.re ∧ w.re<Real.log R}

private noncomputable abbrev period : ℂ := 2*(Real.pi:ℂ)*Complex.I

private theorem annulus_open (r R : ℝ) : IsOpen (complexRoundAnnulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
private theorem strip_open (r R : ℝ) : IsOpen (annulusLogStrip r R) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
private theorem strip_convex (r R : ℝ) : Convex ℝ (annulusLogStrip r R) :=
  (convex_Ioo (Real.log r) (Real.log R)).linear_preimage Complex.reCLM.toLinearMap
private theorem strip_log_radius {r R s : ℝ} (hr : 0<r) (hrs : r<s) (hsR : s<R) :
    ((Real.log s:ℝ):ℂ)∈annulusLogStrip r R := by
  change Real.log r<Real.log s ∧ Real.log s<Real.log R
  exact ⟨Real.log_lt_log hr hrs,Real.log_lt_log (hr.trans hrs) hsR⟩
private theorem strip_connected {r R : ℝ} (hr : 0<r) (hR : r<R) :
    IsConnected (annulusLogStrip r R) :=
  (strip_convex r R).isConnected ⟨_,strip_log_radius (s:=(r+R)/2) hr (by linarith) (by linarith)⟩

/-- Math Workspace anchor: h-b31c2649ea75dd23 -/
theorem annulus_exp_strip_iff {r R : ℝ} (hr : 0<r) (hR : r<R) (w : ℂ) :
    exp w∈complexRoundAnnulus r R ↔ w∈annulusLogStrip r R := by
  change (r<‖exp w‖ ∧ ‖exp w‖<R) ↔ (Real.log r<w.re ∧ w.re<Real.log R)
  rw [norm_exp,Real.log_lt_iff_lt_exp hr,Real.lt_log_iff_exp_lt (hr.trans hR)]

private theorem annulus_ne {r R : ℝ} (hr : 0<r) {z : ℂ} (hz : z∈complexRoundAnnulus r R) :
    z≠0 := by
  intro he
  subst z
  have hh := hz.1
  simp at hh
  linarith

private theorem log_mem_strip {r R : ℝ} (hr : 0<r) (hR : r<R) {z : ℂ}
    (hz : z∈complexRoundAnnulus r R) : log z∈annulusLogStrip r R :=
  (annulus_exp_strip_iff hr hR _).mp (by rwa [exp_log (annulus_ne hr hz)])

private theorem annulus_connected {r R : ℝ} (hr : 0<r) (hR : r<R) :
    IsConnected (complexRoundAnnulus r R) := by
  have he : exp '' annulusLogStrip r R=complexRoundAnnulus r R := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (annulus_exp_strip_iff hr hR w).mpr hw
    · intro hz
      exact ⟨log z,log_mem_strip hr hR hz,exp_log (annulus_ne hr hz)⟩
  rw [←he]
  exact (strip_connected hr hR).image exp continuous_exp.continuousOn

private theorem strip_shift {r R : ℝ} {w : ℂ} (hw : w∈annulusLogStrip r R) (n : ℤ) :
    w+(n:ℂ)*period∈annulusLogStrip r R := by
  change Real.log r<(w+(n:ℂ)*period).re ∧ (w+(n:ℂ)*period).re<Real.log R
  simpa [period,add_re,mul_re,mul_im] using hw

/-- Math Workspace anchor: h-b31c2649ea75dd23 -/
theorem annulus_lift_holomorphic_log {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g (complexRoundAnnulus r R))
    (hn : ∀ z∈complexRoundAnnulus r R,g z≠0) :
    ∃ H : ℂ→ℂ,DifferentiableOn ℂ H (annulusLogStrip r R) ∧
      ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w) := by
  have hs : IsSimplyConnected (annulusLogStrip r R) :=
    convex_complex_domain_simply_connected (strip_convex r R) (strip_connected hr hR).nonempty
  have hm : MapsTo exp (annulusLogStrip r R) (complexRoundAnnulus r R) :=
    fun w hw=>(annulus_exp_strip_iff hr hR w).mpr hw
  exact simply_connected_holomorphic_logarithm (strip_open r R) hs
    (hg.comp differentiable_exp.differentiableOn hm) (fun w hw=>hn _ (hm hw))

/-- Math Workspace anchor: h-b31c2649ea75dd23 -/
theorem annulus_log_increment {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g H : ℂ→ℂ} (hHd : DifferentiableOn ℂ H (annulusLogStrip r R))
    (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w)) :
    ∃ k : ℤ,∀ w∈annulusLogStrip r R,H (w+period)=H w+(k:ℂ)*period := by
  obtain ⟨w,hw⟩ := (strip_connected hr hR).nonempty
  have hw' : w+period∈annulusLogStrip r R := by simpa using strip_shift hw 1
  have he : exp (H (w+period))=exp (H w) := by
    rw [hHe _ hw',hHe _ hw,exp_add,exp_two_pi_mul_I,mul_one]
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp he
  let f : ℂ→ℂ := fun z=>H (z+period)
  let h : ℂ→ℂ := fun z=>H z+(k:ℂ)*period
  have hfc : ContinuousOn f (annulusLogStrip r R) :=
    hHd.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      (fun z hz=>by simpa using strip_shift hz 1)
  have hhc : ContinuousOn h (annulusLogStrip r R) := hHd.continuousOn.add continuousOn_const
  let p : ℂ→{z : ℂ // z≠0} := fun z=>⟨exp z,exp_ne_zero z⟩
  have hcomp : EqOn (p ∘ f) (p ∘ h) (annulusLogStrip r R) := by
    intro z hz
    apply Subtype.ext
    change exp (H (z+period))=exp (H z+(k:ℂ)*period)
    have hz' : z+period∈annulusLogStrip r R := by simpa using strip_shift hz 1
    rw [exp_add,exp_int_mul_two_pi_mul_I,mul_one,hHe _ hz',hHe _ hz,exp_add,exp_two_pi_mul_I,mul_one]
  exact ⟨k,Complex.isCoveringMap_exp.eqOn_of_comp_eqOn (strip_connected hr hR).isPreconnected
    hfc hhc hcomp hw hk⟩

private theorem circle_lift_eq {s : ℝ} (hs : 0<s) (t : ℝ) :
    exp (((Real.log s:ℝ):ℂ)+(t:ℂ)*Complex.I)=circleMap 0 s t := by
  rw [exp_add,←ofReal_exp,Real.exp_log hs,circleMap_zero]

private theorem radius_lift_in_strip {r R s : ℝ} (hr : 0<r) (hrs : r<s) (hsR : s<R) (t : ℝ) :
    ((Real.log s:ℝ):ℂ)+(t:ℂ)*Complex.I∈annulusLogStrip r R := by
  change Real.log r<(((Real.log s:ℝ):ℂ)+(t:ℂ)*Complex.I).re ∧
    (((Real.log s:ℝ):ℂ)+(t:ℂ)*Complex.I).re<Real.log R
  simp [add_re,mul_re,Real.log_lt_log hr hrs,Real.log_lt_log (hr.trans hrs) hsR]

/-- Math Workspace anchor: h-b31c2649ea75dd23 -/
theorem annulus_winding_from_increment {r R : ℝ} (hr : 0<r) (_hR : r<R)
    {g H : ℂ→ℂ} (hHd : DifferentiableOn ℂ H (annulusLogStrip r R))
    (hHe : ∀ w∈annulusLogStrip r R,exp (H w)=g (exp w)) {k : ℤ}
    (hinc : ∀ w∈annulusLogStrip r R,H (w+period)=H w+(k:ℂ)*period)
    {s : ℝ} (hrs : r<s) (hsR : s<R) :
    holomorphicCurveWinding g (circleMap 0 s) 0 (2*Real.pi)=k := by
  let α : ℝ→ℂ := fun t=>((Real.log s:ℝ):ℂ)+(t:ℂ)*Complex.I
  let θ : ℝ→ℝ := fun t=>(H (α t)).im
  have hα : Continuous α := by dsimp [α]; fun_prop
  have hαS : MapsTo α (Icc 0 (2*Real.pi)) (annulusLogStrip r R) :=
    fun t _=>radius_lift_in_strip hr hrs hsR t
  have hθ : IsContinuousArgumentOn (g ∘ circleMap 0 s) 0 (2*Real.pi) θ := by
    refine ⟨continuous_im.comp_continuousOn (hHd.continuousOn.comp hα.continuousOn hαS),?_,?_⟩
    · intro t ht
      rw [Function.comp_apply,←circle_lift_eq (hr.trans hrs) t,←hHe _ (hαS ht)]
      exact exp_ne_zero _
    · intro t ht
      change g (circleMap 0 s t)=‖g (circleMap 0 s t)‖*exp ((θ t:ℂ)*Complex.I)
      rw [←circle_lift_eq (hr.trans hrs) t,←hHe _ (hαS ht),norm_exp]
      change exp (H (α t))= ((Real.exp (H (α t)).re:ℝ):ℂ)*exp (((H (α t)).im:ℂ)*Complex.I)
      rw [ofReal_exp,←exp_add,Complex.re_add_im]
  have h0 : α 0=((Real.log s:ℝ):ℂ) := by simp [α]
  have h1 : α (2*Real.pi)=((Real.log s:ℝ):ℂ)+period := by
    simp [α,period,Complex.ofReal_mul]
  have he : H (α (2*Real.pi))=H (α 0)+(k:ℂ)*period := by
    rw [h0,h1,hinc _ (strip_log_radius hr hrs hsR)]
  have hdiff : θ (2*Real.pi)-θ 0=(k:ℝ)*(2*Real.pi) := by
    dsimp [θ]
    rw [he]
    simp [period,add_im,mul_re,mul_im]
  change curveArgumentChange (g ∘ circleMap 0 s) 0 (2*Real.pi)/(2*Real.pi)=k
  rw [curveArgumentChange_eq Real.two_pi_pos.le hθ,hdiff,
    mul_div_cancel_right₀ _ (by positivity : (2*Real.pi:ℝ)≠0)]

private theorem corrected_periodic {r R : ℝ} {H : ℂ→ℂ} {k : ℤ}
    (hinc : ∀ w∈annulusLogStrip r R,H (w+period)=H w+(k:ℂ)*period)
    {w : ℂ} (hw : w∈annulusLogStrip r R) (n : ℤ) :
    H (w+(n:ℂ)*period)-(k:ℂ)*(w+(n:ℂ)*period)=H w-(k:ℂ)*w := by
  have hstep (v : ℂ) (hv : v∈annulusLogStrip r R) :
      H (v+period)-(k:ℂ)*(v+period)=H v-(k:ℂ)*v := by rw [hinc v hv]; ring
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have he : w+((n+1:ℤ):ℂ)*period=(w+(n:ℂ)*period)+period := by push_cast; ring
    rw [he]
    simpa only [Int.cast_natCast] using (hstep _ (strip_shift hw (n:ℤ))).trans ih
  | pred n ih =>
    let v := w+((-(n:ℤ)-1:ℤ):ℂ)*period
    have hv : v∈annulusLogStrip r R := strip_shift hw (-(n:ℤ)-1)
    have he : v+period=w+((- (n:ℤ)):ℂ)*period := by dsimp [v]; push_cast; ring
    have h := hstep v hv
    rw [he] at h
    have ih' : H (w+((- (n:ℤ)):ℂ)*period)-(k:ℂ)*(w+((- (n:ℤ)):ℂ)*period)=H w-(k:ℂ)*w := by
      simpa only [Int.cast_neg,Int.cast_natCast] using ih
    exact h.symm.trans ih'


/-- Math Workspace anchor: h-b31c2649ea75dd23 -/
theorem annulus_logarithmic_decomposition {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g (complexRoundAnnulus r R))
    (hn : ∀ z∈complexRoundAnnulus r R,g z≠0) :
    ∃ k : ℤ, (∀ s : ℝ,r<s→s<R→holomorphicCurveWinding g (circleMap 0 s) 0 (2*Real.pi)=k) ∧
      ∃ L : ℂ→ℂ,DifferentiableOn ℂ L (complexRoundAnnulus r R) ∧
        ∀ z∈complexRoundAnnulus r R,g z=z^k*exp (L z) := by
  obtain ⟨H,hHd,hHe⟩ := annulus_lift_holomorphic_log hr hR hg hn
  obtain ⟨k,hinc⟩ := annulus_log_increment hr hR hHd hHe
  let L : ℂ→ℂ := fun z=>H (log z)-(k:ℂ)*log z
  refine ⟨k,fun s hs₁ hs₂=>annulus_winding_from_increment hr hR hHd hHe hinc hs₁ hs₂,L,?_,?_⟩
  · intro z hz
    obtain ⟨ρ,hρ,hBA⟩ := Metric.isOpen_iff.mp (annulus_open r R) z hz
    have hBP : ball z ρ⊆({0}ᶜ : Set ℂ) := fun w hw=>annulus_ne hr (hBA hw)
    obtain ⟨ℓ,hℓd,hℓe⟩ := punctured_disk_holomorphic_log hρ hBP
    have hℓS : MapsTo ℓ (ball z ρ) (annulusLogStrip r R) := by
      intro w hw
      apply (annulus_exp_strip_iff hr hR _).mp
      rw [hℓe w hw]
      exact hBA hw
    let F : ℂ→ℂ := fun w=>H (ℓ w)-(k:ℂ)*ℓ w
    have hFd : DifferentiableOn ℂ F (ball z ρ) :=
      (hHd.comp hℓd hℓS).sub (hℓd.const_mul _)
    have he : L =ᶠ[𝓝 z] F := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw
      have hp : exp (log w)=exp (ℓ w) := by rw [exp_log (annulus_ne hr (hBA hw)),hℓe w hw]
      obtain ⟨n,hn'⟩ := exp_eq_exp_iff_exists_int.mp hp
      change H (log w)-(k:ℂ)*log w=_
      rw [hn']
      exact corrected_periodic hinc (hℓS hw) n
    exact ((hFd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).congr_of_eventuallyEq he).differentiableWithinAt
  · intro z hz
    have hz0 := annulus_ne hr hz
    rw [show L z=H (log z)-(k:ℂ)*log z from rfl,exp_sub,exp_int_mul,exp_log hz0,
      hHe _ (log_mem_strip hr hR hz),exp_log hz0]
    field_simp [zpow_ne_zero k hz0]

/-- Math Workspace anchor: h-b31c2649ea75dd23 -/
theorem annulus_log_and_root_criterion {r R : ℝ} (hr : 0<r) (hR : r<R)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g (complexRoundAnnulus r R))
    (hn : ∀ z∈complexRoundAnnulus r R,g z≠0) {s : ℝ} (hrs : r<s) (hsR : s<R) :
    ∃ k : ℤ,holomorphicCurveWinding g (circleMap 0 s) 0 (2*Real.pi)=k ∧
      (∀ t : ℝ,r<t→t<R→holomorphicCurveWinding g (circleMap 0 t) 0 (2*Real.pi)=k) ∧
      (∃ L : ℂ→ℂ,DifferentiableOn ℂ L (complexRoundAnnulus r R) ∧
        ∀ z∈complexRoundAnnulus r R,g z=z^k*exp (L z)) ∧
      ((∃ L : ℂ→ℂ,DifferentiableOn ℂ L (complexRoundAnnulus r R) ∧
        ∀ z∈complexRoundAnnulus r R,exp (L z)=g z) ↔ k=0) ∧
      ∀ m : ℕ,2≤m→((∃ h : ℂ→ℂ,DifferentiableOn ℂ h (complexRoundAnnulus r R) ∧
        ∀ z∈complexRoundAnnulus r R,h z^m=g z) ↔ (m:ℤ)∣k) := by
  obtain ⟨k,hW,L,hLd,hL⟩ := annulus_logarithmic_decomposition hr hR hg hn
  have hγ : IsPiecewiseC1CurveOn (circleMap 0 s) 0 (2*Real.pi) :=
    isPiecewiseC1CurveOn_of_contDiffOn Real.two_pi_pos (contDiff_circleMap 0 s).contDiffOn
  have hmap : MapsTo (circleMap 0 s) (Icc 0 (2*Real.pi)) (complexRoundAnnulus r R) := by
    intro t _
    change r<‖circleMap 0 s t‖ ∧ ‖circleMap 0 s t‖<R
    rw [norm_circleMap_zero,abs_of_pos (hr.trans hrs)]
    exact ⟨hrs,hsR⟩
  have hclosed : IsClosedComplexCurveOn (circleMap 0 s) 0 (2*Real.pi) := by
    simpa only [zero_add] using ((periodic_circleMap 0 s) 0).symm
  have hH (m : ℕ) (hm : 2≤m) := holomorphic_log_and_root_unprescribed_iff
    (annulus_open r R) (annulus_connected hr hR) hg hn hm
  refine ⟨k,hW s hrs hsR,hW,⟨L,hLd,hL⟩,?_,?_⟩
  · constructor
    · intro he
      have hzero := (hH 2 (by norm_num)).1.mp he _ _ _ hγ hmap hclosed
      rw [hW s hrs hsR] at hzero
      exact_mod_cast hzero
    · intro hk
      refine ⟨L,hLd,fun z hz=>?_⟩
      simpa only [hk,zpow_zero,one_mul] using (hL z hz).symm
  · intro m hm
    constructor
    · intro he
      obtain ⟨j,hj⟩ := (hH m hm).2.mp he _ _ _ hγ hmap hclosed
      rw [hW s hrs hsR] at hj
      exact ⟨j,by exact_mod_cast hj⟩
    · rintro ⟨j,hk⟩
      let h : ℂ→ℂ := fun z=>z^j*exp (L z/(m:ℂ))
      have hmC : (m:ℂ)≠0 := by exact_mod_cast (show m≠0 by omega)
      have hzd : DifferentiableOn ℂ (fun z:ℂ=>z^j) (complexRoundAnnulus r R) :=
        fun z hz=>(hasDerivAt_zpow j z (Or.inl (annulus_ne hr hz))).differentiableAt.differentiableWithinAt
      refine ⟨h,hzd.mul (differentiable_exp.comp_differentiableOn (hLd.div_const _)),?_⟩
      intro z hz
      change (z^j*exp (L z/(m:ℂ)))^m=g z
      rw [mul_pow,←exp_nat_mul,mul_div_cancel₀ _ hmC,←zpow_natCast,←zpow_mul,mul_comm j (m:ℤ),←hk,←hL z hz]

end MathLibrary.ComplexAnalysis
