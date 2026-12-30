import MathLibrary.ComplexAnalysis.HolomorphicLogarithmAndRoots
import MathLibrary.ComplexAnalysis.SimplyConnectedAndBiholomorphic
import MathLibrary.ComplexAnalysis.MontelNormalFamilies
import MathLibrary.ComplexAnalysis.InjectiveHolomorphicLimits
import MathLibrary.ComplexAnalysis.MaximumModulusAndSchwarz
import Mathlib.Topology.Order.IsLUB
import MathLibrary.ComplexAnalysis.DiskMobiusSchwarzPick
import MathLibrary.ComplexAnalysis.NormalizedDiskExtremal

namespace MathLibrary.ComplexAnalysis
open Complex Set Filter Metric Function
open scoped Topology ComplexConjugate

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
def RiemannDiskCandidate (U : Set ℂ) (a : ℂ) (f : ℂ→ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ InjOn f U ∧ MapsTo f U (ball 0 1) ∧ f a=0

private theorem injective_open_connected_nonconst {U : Set ℂ} {f : ℂ→ℂ}
    (hU : IsOpen U) (hconn : IsConnected U) (hinj : InjOn f U) :
    ¬∃ c : ℂ, EqOn f (fun _=>c) U := by
  rintro ⟨c,hcst⟩
  obtain ⟨a,ha⟩ := hconn.nonempty
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x:=a) (r:=r/2) |>.mpr (by positivity)
  have hd := mem_sphere.mp hz
  have hzU := hball (mem_ball.mpr (by linarith))
  have heq : z=a := hinj hzU ha ((hcst hzU).trans (hcst ha).symm)
  rw [heq,dist_self] at hd
  linarith

private theorem candidate_deriv_ne_zero {U : Set ℂ} {a : ℂ} {f : ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a∈U)
    (hf : RiemannDiskCandidate U a f) : deriv f a≠0 :=
  (holomorphic_locally_injective_iff_deriv_ne_zero hU hc ha hf.1
    (injective_open_connected_nonconst hU hc hf.2.1)).mp ⟨U,hU,ha,subset_rfl,hf.2.1⟩

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem normalize_riemann_candidate_phase {U : Set ℂ} {a : ℂ} {f : ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a∈U)
    (hf : RiemannDiskCandidate U a f) :
    ∃ g : ℂ→ℂ, RiemannDiskCandidate U a g ∧
      0<‖deriv f a‖ ∧ deriv g a=(‖deriv f a‖:ℂ) := by
  let d := deriv f a
  have hd : d≠0 := candidate_deriv_ne_zero hU hc ha hf
  have hdn : 0<‖d‖ := norm_pos_iff.mpr hd
  let l := conj d/(‖d‖:ℂ)
  have hl : ‖l‖=1 := by simp [l,Complex.norm_real,hdn.ne']
  have hlne : l≠0 := by intro h; rw [h,norm_zero] at hl; norm_num at hl
  let g := fun z=>l*f z
  have hgd : DifferentiableOn ℂ g U := hf.1.const_mul _
  have hgi : InjOn g U := by
    intro x hx y hy he
    exact hf.2.1 hx hy (mul_left_cancel₀ hlne he)
  have hgm : MapsTo g U (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    change ‖l*f z‖<1
    rw [norm_mul,hl,one_mul]
    exact mem_ball_zero_iff.mp (hf.2.2.1 hz)
  have hg0 : g a=0 := by simp [g,hf.2.2.2]
  have hder := ((hf.1.differentiableAt (hU.mem_nhds ha)).hasDerivAt.const_mul l).deriv
  change deriv g a=l*d at hder
  have hcD : (‖d‖:ℂ)≠0 := ofReal_ne_zero.mpr hdn.ne'
  have hld : l*d=(‖d‖:ℂ) := by
    calc
      l*d= (conj d*d)/(‖d‖:ℂ) := by dsimp [l]; ring
      _ = (‖d‖:ℂ) := by rw [Complex.conj_mul']; field_simp
  exact ⟨g,⟨hgd,hgi,hgm,hg0⟩,hdn,hder.trans hld⟩

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem riemann_disk_candidate_exists {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (ha : a∈U)
    (hproper : U≠univ) :
    ∃ f : ℂ→ℂ, RiemannDiskCandidate U a f := by
  have hc : IsConnected U := hs.isPathConnected.isConnected
  obtain ⟨p,hp⟩ := (Set.ne_univ_iff_exists_notMem U).mp hproper
  have hsubd : DifferentiableOn ℂ (fun z : ℂ=>z-p) U := differentiableOn_id.sub_const _
  have hsubne : ∀ z∈U, z-p≠0 := by
    intro z hz he
    exact hp (sub_eq_zero.mp he ▸ hz)
  obtain ⟨s,hsd,hsq⟩ := simply_connected_holomorphic_roots hU hs hsubd hsubne 2 (by norm_num)
  have hsne (z : ℂ) (hz : z∈U) : s z≠0 := by
    intro h
    have hsq' := hsq z hz
    rw [h,zero_pow (by norm_num : (2:ℕ)≠0)] at hsq'
    exact hsubne z hz hsq'.symm
  have hsi : InjOn s U := by
    intro x hx y hy he
    have h := hsq x hx
    rw [he,hsq y hy] at h
    exact by linear_combination -h
  have hnotneg (x y : ℂ) (hx : x∈U) (hy : y∈U) : s x≠-s y := by
    intro he
    have hsqx := hsq x hx
    rw [he,neg_sq,hsq y hy] at hsqx
    have hxy : x=y := by linear_combination -hsqx
    have hxzero : s y=0 := by rw [hxy] at he; linear_combination he/2
    exact hsne y hy hxzero
  have him := (injective_holomorphic_biholomorphic_image hU hc hsd hsi).1
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp him (s a) (mem_image_of_mem s ha)
  have hsep (z : ℂ) (hz : z∈U) : η≤‖s z+s a‖ := by
    by_contra! h
    have hneg : -s z∈ball (s a) η := by
      rw [mem_ball,dist_eq_norm,show -s z-s a=-(s z+s a) by ring,norm_neg]
      exact h
    obtain ⟨y,hy,he⟩ := hball hneg
    exact hnotneg y z hy hz he
  have hne (z : ℂ) (hz : z∈U) : s z+s a≠0 := by
    intro he
    have h := hsep z hz
    rw [he,norm_zero] at h
    linarith
  let g := fun z=> (s z+s a)⁻¹
  have hgd : DifferentiableOn ℂ g U := (hsd.add_const _).inv hne
  have hgi : InjOn g U := by
    intro x hx y hy he
    change (s x+s a)⁻¹=(s y+s a)⁻¹ at he
    have he' := congrArg Inv.inv he
    simp only [inv_inv] at he'
    exact hsi hx hy (add_right_cancel he')
  have hgb (z : ℂ) (hz : z∈U) : ‖g z‖≤η⁻¹ := by
    rw [show g z=(s z+s a)⁻¹ by rfl,norm_inv]
    exact (inv_le_inv₀ (hη.trans_le (hsep z hz)) hη).mpr (hsep z hz)
  let f := fun z=>((η/3:ℝ):ℂ)*(g z-g a)
  have hfd : DifferentiableOn ℂ f U := (hgd.sub_const _).const_mul _
  have hfi : InjOn f U := by
    intro x hx y hy he
    have hηC : ((η/3:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (by positivity)
    have he' : g x-g a=g y-g a := mul_left_cancel₀ hηC he
    exact hgi hx hy (by linear_combination he')
  have hfm : MapsTo f U (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    change ‖((η/3:ℝ):ℂ)*(g z-g a)‖<1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤η/3 by positivity)]
    calc
      (η/3)*‖g z-g a‖≤(η/3)*(η⁻¹+η⁻¹) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hgb z hz) (hgb a ha))) (by positivity)
      _ = 2/3 := by field_simp; ring
      _ < 1 := by norm_num
  exact ⟨f,⟨hfd,hfi,hfm,by simp [f]⟩⟩

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem riemann_disk_candidate_extremizer {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (ha : a∈U)
    (hproper : U≠univ) :
    ∃ (F : ℂ→ℂ) (M : ℝ), RiemannDiskCandidate U a F ∧ 0<M ∧
      deriv F a=(M:ℂ) ∧ ∀ f, RiemannDiskCandidate U a f → ‖deriv f a‖≤M := by
  have hc : IsConnected U := hs.isPathConnected.isConnected
  let S : Set (ℂ→ℂ) := {f | RiemannDiskCandidate U a f}
  let T : Set ℝ := (fun f=>‖deriv f a‖) '' S
  obtain ⟨f₀,hf₀⟩ := riemann_disk_candidate_exists hU hs ha hproper
  have hT : T.Nonempty := ⟨_,mem_image_of_mem _ hf₀⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hbound : BddAbove T := by
    refine ⟨1/r,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    have hf' : RiemannDiskCandidate U a f := hf
    have hmap : MapsTo f (ball a r) (closedBall (f a) 1) := by
      rw [hf'.2.2.2]
      exact (hf'.2.2.1.mono_left hball).mono_right ball_subset_closedBall
    exact Complex.norm_deriv_le_div_of_mapsTo_ball (hf'.1.mono hball) hmap hr
  let M := sSup T
  have hM : 0<M := (norm_pos_iff.mpr (candidate_deriv_ne_zero hU hc ha hf₀)).trans_le
    (le_csSup hbound (mem_image_of_mem _ hf₀))
  obtain ⟨u,_,hul,hu⟩ := exists_seq_tendsto_sSup hT hbound
  choose f hfs hfval using hu
  have hfhol : ∀ g∈S, DifferentiableOn ℂ g U := fun g hg=>hg.1
  have hfB : IsLocallyUniformlyBoundedFamily S U := by
    intro K _ hKU _
    refine ⟨1,?_⟩
    intro g hg z hz
    exact (mem_ball_zero_iff.mp (hg.2.2.1 (hKU hz))).le
  obtain ⟨F,φ,hφ,hFL,hFd⟩ := finite_montel_holomorphic_subsequence hU hfhol hfB f hfs
  have hF0 : F a=0 := tendsto_nhds_unique (hFL.tendsto_at ha)
    (by simpa only [Function.comp_apply,show ∀ n,f n a=0 from fun n=>(hfs n).2.2.2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)))
  have hFLder := hFL.deriv (Eventually.of_forall fun n=>(hfs (φ n)).1) hU
  have hnormlim := continuous_norm.continuousAt.tendsto.comp (hFLder.tendsto_at ha)
  have hnormlim' : Tendsto (u ∘ φ) atTop (𝓝 ‖deriv F a‖) := by
    change Tendsto (fun n=>‖deriv (f (φ n)) a‖) atTop (𝓝 ‖deriv F a‖) at hnormlim
    simpa only [hfval] using hnormlim
  have hder : ‖deriv F a‖=M := tendsto_nhds_unique hnormlim' (hul.comp hφ.tendsto_atTop)
  have hFne : ¬∃ c : ℂ, EqOn F (fun _=>c) U := by
    rintro ⟨c,he⟩
    have hlocal : F =ᶠ[𝓝 a] fun _=>c := by
      filter_upwards [hU.mem_nhds ha] with z hz
      exact he hz
    rw [hlocal.deriv_eq,deriv_const,norm_zero] at hder
    linarith
  have hFbound (z : ℂ) (hz : z∈U) : ‖F z‖≤1 :=
    le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp (hFL.tendsto_at hz))
      (fun n=>(mem_ball_zero_iff.mp ((hfs (φ n)).2.2.1 hz)).le)
  have hFmap : MapsTo F U (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    by_contra! h
    have he : ‖F z‖=1 := le_antisymm (hFbound z hz) h
    have hmax : IsLocalMax (norm ∘ F) z := by
      filter_upwards [hU.mem_nhds hz] with w hw
      change ‖F w‖≤‖F z‖
      rw [he]
      exact hFbound w hw
    exact hFne ⟨F z,holomorphic_const_of_local_maximum hU hc hz hFd hmax⟩
  have hFi : InjOn F U := ((injective_holomorphic_locally_uniform_limit hU hc
    (fun n=>(hfs (φ n)).1) (fun n=>(hfs (φ n)).2.1) hFL).2).resolve_right hFne
  obtain ⟨g,hg,_,hgd⟩ := normalize_riemann_candidate_phase hU hc ha ⟨hFd,hFi,hFmap,hF0⟩
  exact ⟨g,M,hg,hM,by simpa only [hder] using hgd,
    fun k hk=>le_csSup hbound (mem_image_of_mem _ hk)⟩

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem riemann_candidate_omitted_value_improves {U : Set ℂ} {a : ℂ} {F : ℂ→ℂ} {M : ℝ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (ha : a∈U)
    (hF : RiemannDiskCandidate U a F) (hM : 0<M) (hFd : deriv F a=(M:ℂ))
    {c : ℂ} (hc : c∈ball 0 1) (hcnot : c∉F '' U) :
    ∃ G : ℂ→ℂ, RiemannDiskCandidate U a G ∧ M<‖deriv G a‖ := by
  have hcn : c≠0 := by
    intro h
    apply hcnot
    exact ⟨a,ha,hF.2.2.2.trans h.symm⟩
  have hc1 : ‖c‖<1 := mem_ball_zero_iff.mp hc
  let u := diskMobius c ∘ F
  have hud : DifferentiableOn ℂ u U := (diskMobius_differentiable hc).comp hF.1 hF.2.2.1
  have hum : MapsTo u U (ball 0 1) := (diskMobius_maps hc).comp hF.2.2.1
  have hmi {b : ℂ} (hb : b∈ball 0 1) : InjOn (diskMobius b) (ball 0 1) := by
    intro x hx y hy he
    have h := congrArg (diskMobius (-b)) he
    rwa [diskMobius_inverse hb hx,diskMobius_inverse hb hy] at h
  have hui : InjOn u U := (hmi hc).comp hF.2.1 hF.2.2.1
  have hun (z : ℂ) (hz : z∈U) : u z≠0 := by
    intro h
    have he : F z=c := hmi hc (hF.2.2.1 hz) hc (h.trans (diskMobius_center c).symm)
    exact hcnot ⟨z,hz,he⟩
  obtain ⟨v,hvd,hvsq⟩ := simply_connected_holomorphic_roots hU hs hud hun 2 (by norm_num)
  have hvi : InjOn v U := by
    intro x hx y hy he
    apply hui hx hy
    rw [←hvsq x hx,←hvsq y hy,he]
  have hvm : MapsTo v U (ball 0 1) := by
    intro z hz
    have he := congrArg norm (hvsq z hz)
    rw [norm_pow] at he
    have hn := mem_ball_zero_iff.mp (hum hz)
    rw [←he] at hn
    apply mem_ball_zero_iff.mpr
    by_contra! hh
    nlinarith
  let d := v a
  let b := ‖d‖
  have hd : d∈ball 0 1 := hvm ha
  have hb1 : b<1 := mem_ball_zero_iff.mp hd
  have hda : d^2=-c := by
    rw [show d^2=u a from hvsq a ha]
    simp [u,hF.2.2.2,diskMobius_zero]
  have hbsq : b^2=‖c‖ := by
    have hh := congrArg norm hda
    simpa only [norm_pow,norm_neg] using hh
  have hb0 : 0<b := by
    apply norm_pos_iff.mpr
    intro h
    rw [h,zero_pow (by norm_num : (2:ℕ)≠0)] at hda
    exact hcn (by linear_combination hda)
  have hbp : 0<1-b^2 := by nlinarith
  have hcp : 0<1-‖c‖^2 := by nlinarith [norm_nonneg c]
  have hnegc : -c∈ball (0:ℂ) 1 := by
    simpa only [mem_ball_zero_iff,norm_neg] using hc
  have hφ0 : HasDerivAt (diskMobius c) ((1-‖c‖^2:ℝ):ℂ) 0 := by
    simpa only [neg_neg,norm_neg] using diskMobius_inverse_deriv_zero hnegc
  have hF' := (hF.1.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hφF : HasDerivAt (diskMobius c) ((1-‖c‖^2:ℝ):ℂ) (F a) := by
    simpa only [hF.2.2.2] using hφ0
  have hud0 := (hφF.comp a hF').deriv
  have hud' : deriv u a=((1-‖c‖^2:ℝ):ℂ)*(M:ℂ) := by
    change deriv u a=((1-‖c‖^2:ℝ):ℂ)*deriv F a at hud0
    rw [hud0,hFd]
  have hv' := (hvd.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hsq' := (hv'.fun_pow 2).deriv
  have hevent : (fun z=>v z^2) =ᶠ[𝓝 a] u := by
    filter_upwards [hU.mem_nhds ha] with z hz
    exact hvsq z hz
  have hpowe : (2:ℂ)*d*deriv v a=deriv u a := by
    rw [←hevent.deriv_eq,hsq']
    simp [d]
  have hvNorm : 2*b*‖deriv v a‖=(1-‖c‖^2)*M := by
    have hh := congrArg norm (hpowe.trans hud')
    simpa only [norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcp,abs_of_pos hM] using hh
  let G := diskMobius d ∘ v
  have hGd : DifferentiableOn ℂ G U := (diskMobius_differentiable hd).comp hvd hvm
  have hGi : InjOn G U := (hmi hd).comp hvi hvm
  have hGm : MapsTo G U (ball 0 1) := (diskMobius_maps hd).comp hvm
  have hG0 : G a=0 := diskMobius_center d
  have hGder : deriv G a=(((1-b^2:ℝ):ℂ)⁻¹)*deriv v a :=
    ((diskMobius_deriv_center hd).comp a hv').deriv
  have hGnorm : ‖deriv G a‖=‖deriv v a‖/(1-b^2) := by
    rw [hGder,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hbp]
    ring
  refine ⟨G,⟨hGd,hGi,hGm,hG0⟩,?_⟩
  by_contra! hGle
  have hvle : ‖deriv v a‖≤M*(1-b^2) := by
    rw [hGnorm] at hGle
    exact (div_le_iff₀ hbp).mp hGle
  have hprod := mul_le_mul_of_nonneg_left hvle (show 0≤2*b by positivity)
  rw [hvNorm,←hbsq] at hprod
  have hfac : (1-b^2)*((1+b^2)*M)≤(1-b^2)*((2*b)*M) := by
    nlinarith only [hprod]
  have hfac' := le_of_mul_le_mul_left hfac hbp
  have hbnd : 1+b^2≤2*b := le_of_mul_le_mul_right hfac' hM
  nlinarith [sq_pos_of_ne_zero (show 1-b≠0 by linarith)]

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem riemann_mapping_exists {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (ha : a∈U) (hproper : U≠univ) :
    ∃ (F G : ℂ→ℂ) (M : ℝ), BiholomorphicBetween F G U (ball 0 1) ∧
      F a=0 ∧ 0<M ∧ deriv F a=(M:ℂ) := by
  obtain ⟨F,M,hF,hM,hFd,hmax⟩ := riemann_disk_candidate_extremizer hU hs ha hproper
  have hsub : F '' U⊆ball 0 1 := hF.2.2.1.image_subset
  have hsurj : ball (0:ℂ) 1⊆F '' U := by
    intro c hc
    by_contra hnot
    obtain ⟨G,hG,hlt⟩ := riemann_candidate_omitted_value_improves hU hs ha hF hM hFd hc hnot
    exact (not_lt_of_ge (hmax G hG)) hlt
  have him : F '' U=ball 0 1 := subset_antisymm hsub hsurj
  have hbij := (injective_holomorphic_biholomorphic_image hU hs.isPathConnected.isConnected hF.1 hF.2.1).2
  rw [him] at hbij
  exact ⟨F,Function.invFunOn F U,M,hbij,hF.2.2.2,hM,hFd⟩

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem riemann_normalized_mapping_unique {U : Set ℂ} {a : ℂ} {F G H K : ℂ→ℂ} {s t : ℝ}
    (hU : IsOpen U) (ha : a∈U)
    (hFG : BiholomorphicBetween F G U (ball 0 1))
    (hHK : BiholomorphicBetween H K U (ball 0 1))
    (hF0 : F a=0) (hH0 : H a=0) (hs : 0<s) (ht : 0<t)
    (hFd : deriv F a=(s:ℂ)) (hHd : deriv H a=(t:ℂ)) :
    EqOn H F U ∧ EqOn K G (ball 0 1) := by
  have h₁ := normalized_biholomorphic_disk_extremal hU ha hFG hF0 hs hFd
    hHK.2.2.2.1 hHK.1.mapsTo hH0
  have h₂ := normalized_biholomorphic_disk_extremal hU ha hHK hH0 ht hHd
    hFG.2.2.2.1 hFG.1.mapsTo hF0
  have hts : t≤s := by simpa [hHd,Complex.norm_real,abs_of_pos ht] using h₁.1
  have hst : s≤t := by simpa [hFd,Complex.norm_real,abs_of_pos hs] using h₂.1
  have hst' : t=s := le_antisymm hts hst
  have hEq : ‖deriv H a‖=s := by rw [hHd,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hst']
  obtain ⟨l,_,hrot⟩ := h₁.2.mp hEq
  have hevent : H =ᶠ[𝓝 a] fun z=>l*F z := by
    filter_upwards [hU.mem_nhds ha] with z hz
    exact hrot hz
  have hF' := (hFG.2.2.2.1.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have he : deriv H a=l*deriv F a := hevent.deriv_eq.trans (hF'.const_mul l).deriv
  rw [hHd,hFd,hst'] at he
  have hSC : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hl : l=1 := mul_right_cancel₀ hSC (by simpa only [one_mul] using he.symm)
  have hEqOn : EqOn H F U := by simpa [hl] using hrot
  refine ⟨hEqOn,?_⟩
  intro w hw
  have hKw : K w∈U := hHK.2.1 hw
  have hew : F (K w)=w := (hEqOn hKw).symm.trans (hHK.2.2.1.2 hw)
  calc
    K w=G (F (K w)) := (hFG.2.2.1.1 hKw).symm
    _=G w := congrArg G hew

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem riemann_mapping_normalized {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (ha : a∈U) (hproper : U≠univ) :
    ∃ (F G : ℂ→ℂ) (M : ℝ), BiholomorphicBetween F G U (ball 0 1) ∧
      F a=0 ∧ 0<M ∧ deriv F a=(M:ℂ) ∧
      ∀ (H K : ℂ→ℂ) (t : ℝ), BiholomorphicBetween H K U (ball 0 1) →
        H a=0 → 0<t → deriv H a=(t:ℂ) →
        EqOn H F U ∧ EqOn K G (ball 0 1) := by
  obtain ⟨F,G,M,hFG,hF0,hM,hFd⟩ := riemann_mapping_exists hU hs ha hproper
  exact ⟨F,G,M,hFG,hF0,hM,hFd,fun H K t hx h0 ht hder=>
    riemann_normalized_mapping_unique hU ha hFG hx hF0 h0 hM ht hFd hder⟩

/-- Math Workspace anchor: h-afea850c6c4cbef9 -/
theorem no_biholomorphic_entire_plane_disk :
    ¬ ConformallyEquivalentDomains (univ : Set ℂ) (ball 0 1) := by
  rintro ⟨F,G,hFG⟩
  have hFd : Differentiable ℂ F := differentiableOn_univ.mp hFG.2.2.2.1
  have hb : Bornology.IsBounded (range F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1,?_⟩
    rintro z ⟨x,rfl⟩
    exact (mem_ball_zero_iff.mp (hFG.1.mapsTo (mem_univ x))).le
  obtain ⟨c,hc⟩ := hFd.exists_const_forall_eq_of_bounded hb
  have he : (0:ℂ)=1 := hFG.1.injOn (mem_univ _) (mem_univ _) ((hc 0).trans (hc 1).symm)
  norm_num at he

end MathLibrary.ComplexAnalysis
