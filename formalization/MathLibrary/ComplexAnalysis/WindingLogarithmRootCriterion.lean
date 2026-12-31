import MathLibrary.ComplexAnalysis.HolomorphicImageWindingIntegral
import MathLibrary.ComplexAnalysis.LineIntegralReparametrization
import MathLibrary.ComplexAnalysis.ConvexLinePrimitives
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators Classical Convex

private structure SmoothRoute (Ω : Set ℂ) (a z : ℂ) where
  time : ℝ
  curve : ℝ→ℂ
  smooth : IsPiecewiseC1CurveOn curve 0 time
  inside : MapsTo curve (Icc 0 time) Ω
  start : curve 0=a
  finish : curve time=z

private noncomputable def SmoothRoute.integral {Ω : Set ℂ} {a z : ℂ}
    (P : SmoothRoute Ω a z) (f : ℂ→ℂ) : ℂ := complexLineIntegral f P.curve 0 P.time

private theorem route_trace {Ω : Set ℂ} {a z : ℂ} (P : SmoothRoute Ω a z) :
    complexCurveTrace P.curve 0 P.time⊆Ω := mapsTo_iff_image_subset.mp P.inside

private noncomputable def segmentRoute {Ω : Set ℂ} {a z : ℂ}
    (hseg : [a -[ℝ] z]⊆Ω) : SmoothRoute Ω a z :=
  ⟨1,complexSegment a z,isPiecewiseC1CurveOn_of_contDiffOn zero_lt_one (contDiff_complexSegment a z).contDiffOn,
    (complexSegment_mapsTo a z).mono_right hseg,complexSegment_zero a z,complexSegment_one a z⟩

private noncomputable def constantRoute {Ω : Set ℂ} {a : ℂ} (ha : a∈Ω) :
    SmoothRoute Ω a a :=
  ⟨1,fun _=>a,isPiecewiseC1CurveOn_of_contDiffOn zero_lt_one contDiffOn_const,
    fun _ _=>ha,rfl,rfl⟩

private theorem constantRoute_integral {Ω : Set ℂ} {a : ℂ} (ha : a∈Ω) (f : ℂ→ℂ) :
    (constantRoute ha).integral f=0 := by
  simp [SmoothRoute.integral,constantRoute,complexLineIntegral]

private theorem route_join {Ω : Set ℂ} {a y z : ℂ} {f : ℂ→ℂ} (hf : ContinuousOn f Ω)
    (P : SmoothRoute Ω a y) (Q : SmoothRoute Ω y z) :
    ∃ R : SmoothRoute Ω a z, R.integral f=P.integral f+Q.integral f := by
  let φ : ℝ→ℝ := fun t=>t-P.time
  have htP : 0<P.time := P.smooth.1
  have htQ : 0<Q.time := Q.smooth.1
  have hmono : StrictMonoOn φ (Icc P.time (P.time+Q.time)) :=
    fun _ _ _ _ he=>sub_lt_sub_right he _
  have hmap : MapsTo φ (Icc P.time (P.time+Q.time)) (Icc 0 Q.time) := by
    intro t ht
    exact ⟨by dsimp [φ]; linarith [ht.1],by dsimp [φ]; linarith [ht.2]⟩
  have hbij : BijOn φ (Icc P.time (P.time+Q.time)) (Icc 0 Q.time) := by
    refine ⟨hmap,hmono.injOn,?_⟩
    intro t ht
    exact ⟨P.time+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,by dsimp [φ]; ring⟩
  have hp : ContDiff ℝ 1 φ := by dsimp [φ]; fun_prop
  have hpC : ContDiff ℝ 1 (fun t=>(φ t:ℂ)) := Complex.ofRealCLM.contDiff.comp hp
  have hshift := complexLineIntegral_reparam Q.smooth
    (isPiecewiseC1CurveOn_of_contDiffOn (by linarith : P.time<P.time+Q.time) hpC.contDiffOn)
    hbij (Or.inl hmono) (hf.mono (route_trace Q))
  let δ := Q.curve ∘ φ
  have hδΩ : MapsTo δ (Icc P.time (P.time+Q.time)) Ω := Q.inside.comp hmap
  have hδstart : δ P.time=y := by simp [δ,φ,Q.start]
  have hδfinish : δ (P.time+Q.time)=z := by simp [δ,φ,Q.finish]
  have hjoin := complexCurveJoin_add P.smooth hshift.1 (P.finish.trans hδstart.symm)
    (hf.mono (route_trace P)) (hf.mono (mapsTo_iff_image_subset.mp hδΩ))
  let R : SmoothRoute Ω a z :=
    ⟨P.time+Q.time,complexCurveJoin P.curve δ P.time,hjoin.1,by
      intro t ht
      by_cases he : t≤P.time
      · rw [complexCurveJoin,piecewise_eq_of_mem (s := Iic P.time) _ _ he]
        exact P.inside ⟨ht.1,he⟩
      · rw [complexCurveJoin,piecewise_eq_of_notMem (s := Iic P.time) _ _ he]
        exact hδΩ ⟨le_of_not_ge he,ht.2⟩,by
      rw [complexCurveJoin,piecewise_eq_of_mem (s := Iic P.time) _ _ htP.le]
      exact P.start,by
      rw [complexCurveJoin,piecewise_eq_of_notMem (s := Iic P.time) _ _ (by change ¬P.time+Q.time≤P.time; linarith)]
      exact hδfinish⟩
  exact ⟨R,hjoin.2.2.trans (congrArg (fun u=>P.integral f+u) (hshift.2.2.1 hmono))⟩

private theorem route_reverse {Ω : Set ℂ} {a z : ℂ} {f : ℂ→ℂ} (hf : ContinuousOn f Ω)
    (P : SmoothRoute Ω a z) :
    ∃ R : SmoothRoute Ω z a,R.integral f= -P.integral f := by
  let φ : ℝ→ℝ := fun t=>P.time-t
  have htP := P.smooth.1
  have hanti : StrictAntiOn φ (Icc 0 P.time) := fun _ _ _ _ he=>sub_lt_sub_left he _
  have hmap : MapsTo φ (Icc 0 P.time) (Icc 0 P.time) := by
    intro t ht
    exact ⟨by dsimp [φ]; linarith [ht.2],by dsimp [φ]; linarith [ht.1]⟩
  have hbij : BijOn φ (Icc 0 P.time) (Icc 0 P.time) := by
    refine ⟨hmap,hanti.injOn,?_⟩
    intro t ht
    exact ⟨φ t,hmap ht,by dsimp [φ]; ring⟩
  have hφ : ContDiff ℝ 1 φ := by dsimp [φ]; fun_prop
  have hre := complexLineIntegral_reparam P.smooth
    (isPiecewiseC1CurveOn_of_contDiffOn htP (Complex.ofRealCLM.contDiff.comp hφ).contDiffOn)
    hbij (Or.inr hanti) (hf.mono (route_trace P))
  let R : SmoothRoute Ω z a := ⟨P.time,P.curve ∘ φ,hre.1,P.inside.comp hmap,
    by simp [φ,P.finish],by simp [φ,P.start]⟩
  exact ⟨R,hre.2.2.2 hanti⟩

private theorem routes_exist {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {a : ℂ} (ha : a∈Ω) : ∀ z∈Ω,Nonempty (SmoothRoute Ω a z) := by
  let R : Set ℂ := {z | z∈Ω ∧ Nonempty (SmoothRoute Ω a z)}
  have hRa : a∈R := ⟨ha,⟨constantRoute ha⟩⟩
  have hRΩ : R⊆Ω := fun _ hz=>hz.1
  have hRo : IsOpen R := Metric.isOpen_iff.mpr (by
    intro z hz
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hΩ z hz.1
    refine ⟨r,hr,?_⟩
    intro w hw
    obtain ⟨P⟩ := hz.2
    have hs : [z -[ℝ] w]⊆Ω := ((convex_ball z r).segment_subset (mem_ball_self hr) hw).trans hB
    obtain ⟨Q,_⟩ := route_join (f:=fun _=>0) continuousOn_const P (segmentRoute hs)
    exact ⟨hB hw,⟨Q⟩⟩)
  have hCo : IsOpen (Ω\R) := Metric.isOpen_iff.mpr (by
    intro z hz
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hΩ z hz.1
    refine ⟨r,hr,?_⟩
    intro w hw
    refine ⟨hB hw,?_⟩
    intro he
    obtain ⟨P⟩ := he.2
    have hs : [w -[ℝ] z]⊆Ω := ((convex_ball z r).segment_subset hw (mem_ball_self hr)).trans hB
    obtain ⟨Q,_⟩ := route_join (f:=fun _=>0) continuousOn_const P (segmentRoute hs)
    exact hz.2 ⟨hz.1,⟨Q⟩⟩)
  have hsub : Ω⊆R∪(Ω\R) := by
    intro z hz
    by_cases he : z∈R
    · exact Or.inl he
    · exact Or.inr ⟨hz,he⟩
  have hd : Disjoint R (Ω\R) := disjoint_left.mpr fun z hz hz' =>hz'.2 hz
  have hall : Ω⊆R := hc.isPreconnected.subset_left_of_subset_union hRo hCo hd hsub ⟨a,ha,hRa⟩
  exact fun z hz=>(hall hz).2

private def PeriodCondition (Ω : Set ℂ) (f : ℂ→ℂ) (m : ℕ) : Prop :=
  ∀ (γ : ℝ→ℂ) (a b : ℝ),IsPiecewiseC1CurveOn γ a b→MapsTo γ (Icc a b) Ω→
    IsClosedComplexCurveOn γ a b→∃ n : ℤ,
      complexLineIntegral f γ a b=(m:ℂ)*(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)

private theorem route_difference {Ω : Set ℂ} {a z : ℂ} {f : ℂ→ℂ}
    (hf : ContinuousOn f Ω) {m : ℕ} (hperiod : PeriodCondition Ω f m)
    (P Q : SmoothRoute Ω a z) : ∃ n : ℤ,
      P.integral f-Q.integral f=(m:ℂ)*(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  obtain ⟨R,hR⟩ := route_reverse hf Q
  obtain ⟨S,hS⟩ := route_join hf P R
  obtain ⟨n,hn⟩ := hperiod S.curve 0 S.time S.smooth S.inside (S.start.trans S.finish.symm)
  exact ⟨n,by rw [←hn,show complexLineIntegral f S.curve 0 S.time=S.integral f from rfl,hS,hR,sub_eq_add_neg]⟩

private noncomputable def routeIntegral {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {a : ℂ} (ha : a∈Ω) (f : ℂ→ℂ) (z : ℂ) : ℂ :=
  if hz : z∈Ω then (Classical.choice (routes_exist hΩ hc ha z hz)).integral f else 0

private theorem routeIntegral_compare {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {a : ℂ} (ha : a∈Ω) {f : ℂ→ℂ} (hf : ContinuousOn f Ω) {m : ℕ}
    (hperiod : PeriodCondition Ω f m) {z : ℂ} (hz : z∈Ω) (P : SmoothRoute Ω a z) :
    ∃ n : ℤ, routeIntegral hΩ hc ha f z-P.integral f=(m:ℂ)*(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  rw [routeIntegral,dif_pos hz]
  exact route_difference hf hperiod _ P

private theorem routeIntegral_local {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {a : ℂ} (ha : a∈Ω) {f : ℂ→ℂ} (hf : ContinuousOn f Ω) {m : ℕ}
    (hperiod : PeriodCondition Ω f m) {x y : ℂ} (hx : x∈Ω) (hy : y∈Ω)
    (hs : [x -[ℝ] y]⊆Ω) :
    ∃ n : ℤ, routeIntegral hΩ hc ha f y-(routeIntegral hΩ hc ha f x+complexSegmentIntegral f x y)=
      (m:ℂ)*(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  let P := Classical.choice (routes_exist hΩ hc ha x hx)
  have hp : P.integral f=routeIntegral hΩ hc ha f x := by simp only [routeIntegral,dif_pos hx,P]
  obtain ⟨Q,hQ⟩ := route_join hf P (segmentRoute hs)
  obtain ⟨n,hn⟩ := routeIntegral_compare hΩ hc ha hf hperiod hy Q
  rw [hQ,hp] at hn
  exact ⟨n,hn⟩

/-- Math Workspace anchor: h-8b0b65140af3cfc2 -/
def HasWindingMultiples (Ω : Set ℂ) (g : ℂ→ℂ) (m : ℕ) : Prop :=
  ∀ (γ : ℝ→ℂ) (a b : ℝ),IsPiecewiseC1CurveOn γ a b→MapsTo γ (Icc a b) Ω→
    IsClosedComplexCurveOn γ a b→∃ n : ℤ,
      holomorphicCurveWinding g γ a b=(m:ℝ)*(n:ℝ)

private theorem period_from_winding {Ω : Set ℂ} (hΩ : IsOpen Ω) {g : ℂ→ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0) {m : ℕ} (h : HasWindingMultiples Ω g m) :
    PeriodCondition Ω (fun z=>deriv g z/g z) m := by
  intro γ a b hγ hγΩ hclosed
  obtain ⟨n,hn'⟩ := h γ a b hγ hγΩ hclosed
  have he := (holomorphic_curve_winding_integral hΩ hg hn hγ hγΩ hclosed).1
  rw [hn'] at he
  push_cast at he
  exact ⟨n, (div_eq_iff Complex.two_pi_I_ne_zero).mp he.symm⟩

private theorem logderiv_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {g : ℂ→ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0) :
    DifferentiableOn ℂ (fun z=>deriv g z/g z) Ω := (hg.deriv hΩ).div hg hn

private theorem log_primitives_from_periods {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f Ω) (hp : PeriodCondition Ω f 0)
    {a : ℂ} (ha : a∈Ω) (l₀ : ℂ) :
    ∃ L : ℂ→ℂ,L a=l₀ ∧ ∀ z∈Ω,HasDerivAt L (f z) z := by
  let A := routeIntegral hΩ hc ha f
  let L : ℂ→ℂ := fun z=>l₀+A z
  obtain ⟨n,hn⟩ := routeIntegral_compare hΩ hc ha hf.continuousOn hp ha (constantRoute ha)
  have hAa : A a=0 := by simpa [A,constantRoute_integral] using hn
  refine ⟨L,by simp [L,hAa],?_⟩
  intro x hx
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hΩ x hx
  let B := ball x r
  have hxB : x∈B := mem_ball_self hr
  have hlocal : ∀ᶠ y in 𝓝 x,L y = l₀+A x+complexSegmentIntegral f x y := by
    filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
    have hs := ((convex_ball x r).segment_subset hxB hy).trans hB
    obtain ⟨j,hj⟩ := routeIntegral_local hΩ hc ha hf.continuousOn hp hx (hB hy) hs
    have he : A y=A x+complexSegmentIntegral f x y := sub_eq_zero.mp (by simpa [A] using hj)
    simp [L,he,add_assoc]
  have hd := (complexSegmentIntegral_hasDerivAt_on_convex isOpen_ball (convex_ball x r)
    (hf.mono hB) hxB).1 x hxB
  exact (hd.const_add (l₀+A x)).congr_of_eventuallyEq hlocal

private theorem root_candidate_from_periods {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f Ω) {m : ℕ} (hm : 0<m) (hp : PeriodCondition Ω f m)
    {a : ℂ} (ha : a∈Ω) (l₀ : ℂ) :
    ∃ h : ℂ→ℂ,h a=exp (l₀/(m:ℂ)) ∧ (∀ z∈Ω,h z≠0) ∧
      ∀ z∈Ω,HasDerivAt h (h z*f z/(m:ℂ)) z := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  let A := routeIntegral hΩ hc ha f
  let h : ℂ→ℂ := fun z=>exp ((l₀+A z)/(m:ℂ))
  have hshift {u v : ℂ} {n : ℤ}
      (he : u-v=(m:ℂ)*(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) :
      exp ((l₀+u)/(m:ℂ))=exp ((l₀+v)/(m:ℂ)) := by
    have he' : (l₀+u)/(m:ℂ)=(l₀+v)/(m:ℂ)+(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
      field_simp [hmC]
      linear_combination he
    rw [he',exp_add,exp_int_mul_two_pi_mul_I,mul_one]
  obtain ⟨n,hn⟩ := routeIntegral_compare hΩ hc ha hf.continuousOn hp ha (constantRoute ha)
  have hAa : A a-0=(m:ℂ)*(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by simpa [A,constantRoute_integral] using hn
  refine ⟨h,by simpa [h] using hshift hAa,fun _ _=>exp_ne_zero _,?_⟩
  intro x hx
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hΩ x hx
  let B := ball x r
  have hxB : x∈B := mem_ball_self hr
  have hlocal : ∀ᶠ y in 𝓝 x,h y=h x*exp (complexSegmentIntegral f x y/(m:ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
    have hs := ((convex_ball x r).segment_subset hxB hy).trans hB
    obtain ⟨j,hj⟩ := routeIntegral_local hΩ hc ha hf.continuousOn hp hx (hB hy) hs
    have he := hshift (u:=A y) (v:=A x+complexSegmentIntegral f x y) hj
    rw [show (l₀+(A x+complexSegmentIntegral f x y))/(m:ℂ)=
      (l₀+A x)/(m:ℂ)+complexSegmentIntegral f x y/(m:ℂ) by ring,exp_add] at he
    exact he
  obtain ⟨hd,hzero⟩ := complexSegmentIntegral_hasDerivAt_on_convex isOpen_ball (convex_ball x r)
    (hf.mono hB) hxB
  have hh := (((hd x hxB).div_const (m:ℂ)).cexp).const_mul (h x)
  rw [hzero,zero_div,exp_zero,one_mul] at hh
  convert hh.congr_of_eventuallyEq hlocal using 1
  ring

/-- Math Workspace anchor: h-8b0b65140af3cfc2 -/
theorem winding_zero_logarithm_exists {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0)
    (hp : HasWindingMultiples Ω g 0) {a : ℂ} (ha : a∈Ω) (l₀ : ℂ) (hl0 : exp l₀=g a) :
    ∃ L : ℂ→ℂ,DifferentiableOn ℂ L Ω ∧ L a=l₀ ∧ ∀ z∈Ω,exp (L z)=g z := by
  obtain ⟨L,hLa,hLd⟩ := log_primitives_from_periods hΩ hc (logderiv_holomorphic hΩ hg hn)
    (period_from_winding hΩ hg hn hp) ha l₀
  have hLd' : DifferentiableOn ℂ L Ω := fun z hz=>(hLd z hz).differentiableAt.differentiableWithinAt
  let F : ℂ→ℂ := fun z=>exp (L z)/g z
  have hF : DifferentiableOn ℂ F Ω := (differentiable_exp.comp_differentiableOn hLd').div hg hn
  have hF' : EqOn (deriv F) 0 Ω := by
    intro z hz
    have hd := ((hLd z hz).cexp).div ((hg.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt) (hn z hz)
    change deriv ((fun w=>exp (L w))/g) z=0
    rw [hd.deriv]
    field_simp [hn z hz]
    ring
  have hFa : F a=1 := by simp [F,hLa,hl0,hn a ha]
  refine ⟨L,hLd',hLa,?_⟩
  intro z hz
  have he := (hΩ.is_const_of_deriv_eq_zero hc.isPreconnected hF hF' hz ha).trans hFa
  have he' := (div_eq_iff (hn z hz)).mp (show exp (L z)/g z=1 from he)
  simpa only [one_mul] using he'

/-- Math Workspace anchor: h-8b0b65140af3cfc2 -/
theorem winding_multiple_root_exists {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0)
    {m : ℕ} (hm : 2≤m) (hp : HasWindingMultiples Ω g m)
    {a : ℂ} (ha : a∈Ω) (b₀ : ℂ) (hb : b₀^m=g a) :
    ∃ h : ℂ→ℂ,DifferentiableOn ℂ h Ω ∧ h a=b₀ ∧ ∀ z∈Ω,h z^m=g z := by
  have hm0 : m≠0 := by omega
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm0
  have hb0 : b₀≠0 := by
    intro he
    rw [he,zero_pow hm0] at hb
    exact hn a ha hb.symm
  let l₀ := (m:ℂ)*log b₀
  obtain ⟨h,hha,hh0,hhd⟩ := root_candidate_from_periods hΩ hc (logderiv_holomorphic hΩ hg hn)
    (show 0<m by omega) (period_from_winding hΩ hg hn hp) ha l₀
  have hha' : h a=b₀ := by rw [hha,show l₀/(m:ℂ)=log b₀ by dsimp [l₀]; field_simp,exp_log hb0]
  have hhd' : DifferentiableOn ℂ h Ω := fun z hz=>(hhd z hz).differentiableAt.differentiableWithinAt
  let F : ℂ→ℂ := fun z=>h z^m/g z
  have hF : DifferentiableOn ℂ F Ω := (hhd'.fun_pow m).div hg hn
  have hF' : EqOn (deriv F) 0 Ω := by
    intro z hz
    have hd := ((hhd z hz).fun_pow m).div ((hg.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt) (hn z hz)
    change deriv ((fun w=>h w^m)/g) z=0
    rw [hd.deriv]
    have he : h z^(m-1)*h z=h z^m := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤m)]
    have he' : (m:ℂ)*h z^(m-1)*(h z*(deriv g z/g z)/(m:ℂ))=h z^m*(deriv g z/g z) := by
      rw [←he]
      field_simp [hmC]
    rw [he']
    field_simp [hn z hz]
    ring
  have hFa : F a=1 := by simp [F,hha',hb,hn a ha]
  refine ⟨h,hhd',hha',?_⟩
  intro z hz
  have he := (hΩ.is_const_of_deriv_eq_zero hc.isPreconnected hF hF' hz ha).trans hFa
  have he' := (div_eq_iff (hn z hz)).mp (show h z^m/g z=1 from he)
  simpa only [one_mul] using he'

private theorem line_integral_eqOn {Ω : Set ℂ} {f h : ℂ→ℂ} {γ : ℝ→ℂ} {a b : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) (hγΩ : MapsTo γ (Icc a b) Ω) (he : EqOn f h Ω) :
    complexLineIntegral f γ a b=complexLineIntegral h γ a b := by
  unfold complexLineIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hγ.1.le] at ht
  change f (γ t)*deriv γ t=h (γ t)*deriv γ t
  rw [he (hγΩ ht)]

private theorem log_winding_necessary {Ω : Set ℂ} (hΩ : IsOpen Ω) {g L : ℂ→ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0)
    (hL : DifferentiableOn ℂ L Ω) (he : ∀ z∈Ω,exp (L z)=g z) :
    HasWindingMultiples Ω g 0 := by
  have hder : EqOn (fun z=>deriv g z/g z) (deriv L) Ω := by
    intro z hz
    have heq : (fun z=>exp (L z))=ᶠ[𝓝 z]g := (show ∀ᶠ w in 𝓝 z,w∈Ω from hΩ.mem_nhds hz).mono (fun w hw=>he w hw)
    have hd := ((hL.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt.cexp).congr_of_eventuallyEq heq.symm
    change deriv g z/g z=deriv L z
    rw [hd.deriv,he z hz]
    field_simp [hn z hz]
  intro γ a b hγ hγΩ hclosed
  have h0 := complexLineIntegral_eq_zero_of_closed_primitive hγ hclosed hγΩ
    (hL.deriv hΩ).continuousOn (fun z hz=>(hL.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt)
  have h := (holomorphic_curve_winding_integral hΩ hg hn hγ hγΩ hclosed).1
  rw [line_integral_eqOn hγ hγΩ hder,h0,zero_div] at h
  have hr : holomorphicCurveWinding g γ a b=0 := by exact_mod_cast h
  exact ⟨0,by simpa using hr⟩

private theorem root_winding_necessary {Ω : Set ℂ} (hΩ : IsOpen Ω) {g h : ℂ→ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0)
    {m : ℕ} (hm : 2≤m) (hh : DifferentiableOn ℂ h Ω) (he : ∀ z∈Ω,h z^m=g z) :
    HasWindingMultiples Ω g m := by
  have hm0 : m≠0 := by omega
  have hh0 : ∀ z∈Ω,h z≠0 := by
    intro z hz hzero
    exact hn z hz ((he z hz).symm.trans (by rw [hzero,zero_pow hm0]))
  have hder : EqOn (fun z=>deriv g z/g z) (fun z=>(m:ℂ)*(deriv h z/h z)) Ω := by
    intro z hz
    have heq : (fun z=>h z^m)=ᶠ[𝓝 z]g := (show ∀ᶠ w in 𝓝 z,w∈Ω from hΩ.mem_nhds hz).mono (fun w hw=>he w hw)
    have hd := (((hh.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt).fun_pow m).congr_of_eventuallyEq heq.symm
    change deriv g z/g z=(m:ℂ)*(deriv h z/h z)
    rw [hd.deriv,←he z hz]
    have hp : h z^(m-1)*h z=h z^m := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤m)]
    rw [←hp]
    field_simp [hh0 z hz,pow_ne_zero (m-1) (hh0 z hz)]
  intro γ a b hγ hγΩ hclosed
  have hmul : complexLineIntegral (fun z=>(m:ℂ)*(deriv h z/h z)) γ a b =
      (m:ℂ)*complexLineIntegral (fun z=>deriv h z/h z) γ a b := by
    unfold complexLineIntegral
    simp only [mul_assoc]
    exact intervalIntegral.integral_const_mul (m:ℂ) (fun t=>deriv h (γ t)/h (γ t)*deriv γ t)
  have hgW := (holomorphic_curve_winding_integral hΩ hg hn hγ hγΩ hclosed).1
  obtain ⟨hhW,n,hnW⟩ := holomorphic_curve_winding_integral hΩ hh hh0 hγ hγΩ hclosed
  rw [line_integral_eqOn hγ hγΩ hder,hmul,mul_div_assoc,←hhW,hnW] at hgW
  exact ⟨n,by exact_mod_cast hgW⟩

private theorem logarithm_unique {Ω : Set ℂ} (hc : IsConnected Ω) {g L M : ℂ→ℂ}
    (_hn : ∀ z∈Ω,g z≠0) (hL : DifferentiableOn ℂ L Ω) (hM : DifferentiableOn ℂ M Ω)
    (heL : ∀ z∈Ω,exp (L z)=g z) (heM : ∀ z∈Ω,exp (M z)=g z)
    {a : ℂ} (ha : a∈Ω) (he : L a=M a) : EqOn L M Ω := by
  let p : ℂ→{z : ℂ // z≠0} := fun z=>⟨exp z,exp_ne_zero z⟩
  exact Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hc.isPreconnected hL.continuousOn hM.continuousOn
    (show EqOn (p ∘ L) (p ∘ M) Ω from fun z hz=>Subtype.ext ((heL z hz).trans (heM z hz).symm)) ha he

private theorem root_unique {Ω : Set ℂ} (hc : IsConnected Ω) {g h q : ℂ→ℂ}
    (hn : ∀ z∈Ω,g z≠0) {m : ℕ} (hm : 2≤m)
    (hH : DifferentiableOn ℂ h Ω) (hQ : DifferentiableOn ℂ q Ω)
    (heH : ∀ z∈Ω,h z^m=g z) (heQ : ∀ z∈Ω,q z^m=g z)
    {a : ℂ} (ha : a∈Ω) (he : h a=q a) : EqOn h q Ω := by
  letI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have hm0 : m≠0 := by omega
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm0
  have hh0 (z : Ω) : h z≠0 := by
    intro hz
    exact hn z z.property ((heH z z.property).symm.trans (by rw [hz,zero_pow hm0]))
  have hq0 (z : Ω) : q z≠0 := by
    intro hz
    exact hn z z.property ((heQ z z.property).symm.trans (by rw [hz,zero_pow hm0]))
  let u : Ω→{z : ℂ // z≠0} := fun z=>⟨h z,hh0 z⟩
  let v : Ω→{z : ℂ // z≠0} := fun z=>⟨q z,hq0 z⟩
  have hu : Continuous u := hH.continuousOn.restrict.subtype_mk _
  have hv : Continuous v := hQ.continuousOn.restrict.subtype_mk _
  let p : {z : ℂ // z≠0}→{z : ℂ // z≠0} := fun z=>⟨(z:ℂ)^m,pow_ne_zero m z.property⟩
  have hcomp : p ∘ u=p ∘ v := funext fun z=>Subtype.ext ((heH z z.property).trans (heQ z z.property).symm)
  have huv := (isCoveringMap_npow m hmC).eq_of_comp_eq hu hv hcomp ⟨a,ha⟩ (Subtype.ext he)
  exact fun z hz=>congrArg Subtype.val (congrFun huv ⟨z,hz⟩)

/-- Math Workspace anchor: h-8b0b65140af3cfc2 -/
theorem holomorphic_logarithm_winding_iff {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0)
    {a : ℂ} (ha : a∈Ω) {l₀ : ℂ} (hl0 : exp l₀=g a) :
    (∀ γ : ℝ→ℂ,∀ u v : ℝ,IsPiecewiseC1CurveOn γ u v→MapsTo γ (Icc u v) Ω→
      IsClosedComplexCurveOn γ u v→holomorphicCurveWinding g γ u v=0) ↔
    (∃ L : ℂ→ℂ,DifferentiableOn ℂ L Ω ∧ L a=l₀ ∧ (∀ z∈Ω,exp (L z)=g z) ∧
      ∀ M : ℂ→ℂ,DifferentiableOn ℂ M Ω→M a=l₀→(∀ z∈Ω,exp (M z)=g z)→EqOn M L Ω) := by
  constructor
  · intro hp
    have hp' : HasWindingMultiples Ω g 0 := fun γ u v hγ hm hc=>⟨0,by simpa using hp γ u v hγ hm hc⟩
    obtain ⟨L,hL,hLa,hLe⟩ := winding_zero_logarithm_exists hΩ hc hg hn hp' ha l₀ hl0
    exact ⟨L,hL,hLa,hLe,fun M hM hMa hMe=>logarithm_unique hc hn hM hL hMe hLe ha (hMa.trans hLa.symm)⟩
  · rintro ⟨L,hL,_,hLe,_⟩ γ u v hγ hm hc'
    obtain ⟨n,hW⟩ := log_winding_necessary hΩ hg hn hL hLe γ u v hγ hm hc'
    simpa using hW

/-- Math Workspace anchor: h-8b0b65140af3cfc2 -/
theorem holomorphic_root_winding_iff {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0)
    {m : ℕ} (hm : 2≤m) {a : ℂ} (ha : a∈Ω) {b₀ : ℂ} (hb : b₀^m=g a) :
    HasWindingMultiples Ω g m ↔
    (∃ h : ℂ→ℂ,DifferentiableOn ℂ h Ω ∧ h a=b₀ ∧ (∀ z∈Ω,h z^m=g z) ∧
      ∀ q : ℂ→ℂ,DifferentiableOn ℂ q Ω→q a=b₀→(∀ z∈Ω,q z^m=g z)→EqOn q h Ω) := by
  constructor
  · intro hp
    obtain ⟨h,hh,hha,hhe⟩ := winding_multiple_root_exists hΩ hc hg hn hm hp ha b₀ hb
    exact ⟨h,hh,hha,hhe,fun q hq hqa hqe=>root_unique hc hn hm hq hh hqe hhe ha (hqa.trans hha.symm)⟩
  · rintro ⟨h,hh,_,hhe,_⟩
    exact root_winding_necessary hΩ hg hn hm hh hhe

/-- Math Workspace anchor: h-8b0b65140af3cfc2 -/
theorem holomorphic_log_and_root_unprescribed_iff {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0) {m : ℕ} (hm : 2≤m) :
    ((∃ L : ℂ→ℂ,DifferentiableOn ℂ L Ω ∧ ∀ z∈Ω,exp (L z)=g z) ↔
      ∀ γ : ℝ→ℂ,∀ u v : ℝ,IsPiecewiseC1CurveOn γ u v→MapsTo γ (Icc u v) Ω→
        IsClosedComplexCurveOn γ u v→holomorphicCurveWinding g γ u v=0) ∧
    ((∃ h : ℂ→ℂ,DifferentiableOn ℂ h Ω ∧ ∀ z∈Ω,h z^m=g z) ↔ HasWindingMultiples Ω g m) := by
  obtain ⟨a,ha⟩ := hc.nonempty
  constructor
  · constructor
    · rintro ⟨L,hL,hLe⟩ γ u v hγ hγΩ hclosed
      obtain ⟨n,hn'⟩ := log_winding_necessary hΩ hg hn hL hLe γ u v hγ hγΩ hclosed
      simpa using hn'
    · intro hp
      obtain ⟨L,hL,_,hLe,_⟩ := (holomorphic_logarithm_winding_iff hΩ hc hg hn ha
        (exp_log (hn a ha))).mp hp
      exact ⟨L,hL,hLe⟩
  · constructor
    · rintro ⟨h,hh,hhe⟩
      exact root_winding_necessary hΩ hg hn hm hh hhe
    · intro hp
      obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (g a) (n:=m) (by omega)
      obtain ⟨h,hh,_,hhe,_⟩ := (holomorphic_root_winding_iff hΩ hc hg hn hm ha hb).mp hp
      exact ⟨h,hh,hhe⟩

end MathLibrary.ComplexAnalysis
