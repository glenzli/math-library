import MathLibrary.ComplexAnalysis.ConformalRadiusMonotonicity
import MathLibrary.ComplexAnalysis.MontelNormalFamilies
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

namespace MathLibrary.ComplexAnalysis
open Set Complex Metric Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-00da0c4817407ccb -/
theorem increasing_domains_capture_compact {U : ℕ→Set ℂ} (hU : ∀ n, IsOpen (U n))
    (hm : Monotone U) {K : Set ℂ} (hc : IsCompact K) (hsub : K⊆⋃ n,U n) :
    ∃ N : ℕ, ∀ n≥N, K⊆U n := by
  obtain ⟨N,hN⟩ := hc.elim_directed_cover U hU hsub
    (fun i j=>⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩)
  exact ⟨N,fun n hn=>hN.trans (hm hn)⟩

/-- Math Workspace anchor: h-00da0c4817407ccb -/
theorem increasing_simply_connected_domains_union {U : ℕ→Set ℂ} {a : ℂ}
    (hU : ∀ n, IsOpen (U n)) (hm : Monotone U)
    (hs : ∀ n, IsSimplyConnected (U n)) (ha : a∈U 0) :
    IsOpen (⋃ n,U n) ∧ IsSimplyConnected (⋃ n,U n) := by
  let V := ⋃ n,U n
  have hV : IsOpen V := isOpen_iUnion hU
  have haU (n : ℕ) := hm (Nat.zero_le n) ha
  have hc : IsConnected V := IsConnected.iUnion_of_chain
    (fun n=>(hs n).isPathConnected.isConnected)
    (fun n=>⟨a,haU n,haU (n+1)⟩)
  refine ⟨hV,(simply_connected_complex_domain_iff_loops hV hc).mpr ?_⟩
  intro x γ
  let K : Set ℂ := range (fun t : I => (γ t : ℂ))
  have hK : IsCompact K := isCompact_range (continuous_subtype_val.comp γ.continuous)
  have hKV : K⊆V := by rintro z ⟨t,rfl⟩; exact (γ t).property
  obtain ⟨N,hN⟩ := increasing_domains_capture_compact hU hm hK hKV
  have hγ (t : I) : (γ t : ℂ)∈U N := hN N le_rfl ⟨t,rfl⟩
  have hxN : (x:ℂ)∈U N := by simpa using hγ 0
  let xN : U N := ⟨x,hxN⟩
  let γN : Path xN xN :=
    { toFun := fun t=>⟨γ t,hγ t⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := by apply Subtype.ext; simp [xN]
      target' := by apply Subtype.ext; simp [xN] }
  let inc : C(U N,V) := ⟨fun y=>⟨y,mem_iUnion.mpr ⟨N,y.property⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  letI : SimplyConnectedSpace (U N) := (hs N).simplyConnectedSpace
  have hcon := (SimplyConnectedSpace.paths_homotopic γN (Path.refl xN)).map inc
  have hleft : γN.map inc.continuous=γ := by
    apply Path.ext
    funext t
    apply Subtype.ext
    rfl
  have hright : (Path.refl xN).map inc.continuous=Path.refl x := by
    apply Path.ext
    funext t
    apply Subtype.ext
    rfl
  rwa [hleft,hright] at hcon

/-- Math Workspace anchor: h-00da0c4817407ccb -/
theorem increasing_domain_radius_tendsto {U : ℕ→Set ℂ} {F G : ℕ→ℂ→ℂ}
    {P Q : ℂ→ℂ} {a : ℂ} {t : ℝ} {s : ℕ→ℝ}
    (hU : ∀ n, IsOpen (U n)) (hm : Monotone U) (ha : a∈U 0)
    (hFn : ∀ n, BiholomorphicBetween (F n) (G n) (U n) (ball 0 1))
    (hPQ : BiholomorphicBetween P Q (⋃ n,U n) (ball 0 1))
    (hFn0 : ∀ n,F n a=0) (hP0 : P a=0) (hs : ∀ n,0<s n) (ht : 0<t)
    (hFnd : ∀ n,deriv (F n) a=(s n:ℂ)) (hPd : deriv P a=(t:ℂ)) :
    Monotone (fun n=>normalizedConformalRadius (F n) a) ∧
      Tendsto (fun n=>normalizedConformalRadius (F n) a) atTop
        (𝓝 (normalizedConformalRadius P a)) := by
  let V := ⋃ n,U n
  have hV : IsOpen V := isOpen_iUnion hU
  have haU (n : ℕ) := hm (Nat.zero_le n) ha
  have haV : a∈V := mem_iUnion.mpr ⟨0,ha⟩
  have hρ n := (normalized_conformal_radius_inverse_derivative (hU n) (haU n) (hFn n)
    (hFn0 n) (hs n) (hFnd n)).1
  obtain ⟨hρP,hρpos,hQder⟩ := normalized_conformal_radius_inverse_derivative hV haV hPQ hP0 ht hPd
  have hmon : Monotone (fun n=>normalizedConformalRadius (F n) a) := by
    intro n m hnm
    exact (conformal_radius_monotone_strict (hU n) (hU m) (haU n) (hm hnm)
      (hFn n) (hFn m) (hFn0 n) (hFn0 m) (hs n) (hs m) (hFnd n) (hFnd m)).1
  have hupper (n : ℕ) : normalizedConformalRadius (F n) a≤normalizedConformalRadius P a :=
    (conformal_radius_monotone_strict (hU n) hV (haU n) (subset_iUnion U n)
      (hFn n) hPQ (hFn0 n) hP0 (hs n) ht (hFnd n) hPd).1
  have hlower (r : ℝ) (hr : 0<r) (hr1 : r<1) :
      ∀ᶠ n in atTop, r*normalizedConformalRadius P a≤normalizedConformalRadius (F n) a := by
    have hcB : closedBall (0:ℂ) r⊆ball 0 1 := closedBall_subset_ball hr1
    let C := Q '' closedBall (0:ℂ) r
    have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
      (hPQ.2.2.2.2.continuousOn.mono hcB)
    have hCV : C⊆V := (hPQ.2.1.mono_left hcB).image_subset
    obtain ⟨N,hN⟩ := increasing_domains_capture_compact hU hm hC hCV
    filter_upwards [eventually_ge_atTop N] with n hn
    let A : ℂ→ℂ := fun w=>(r:ℂ)*w
    have hAmap : MapsTo A (ball 0 1) (closedBall 0 r) := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      change ‖(r:ℂ)*w‖≤r
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le hr.le
    have hAd : Differentiable ℂ A := by dsimp [A]; fun_prop
    have hQmap : MapsTo (Q ∘ A) (ball 0 1) (U n) :=
      fun w hw => hN n hn (mem_image_of_mem Q (hAmap hw))
    have hQd : DifferentiableOn ℂ (Q ∘ A) (ball 0 1) :=
      hPQ.2.2.2.2.comp hAd.differentiableOn (hAmap.mono_right hcB)
    let B := F n ∘ Q ∘ A
    have hBd : DifferentiableOn ℂ B (ball 0 1) :=
      (hFn n).2.2.2.1.comp hQd hQmap
    have hBmap : MapsTo B (ball 0 1) (ball 0 1) := (hFn n).1.mapsTo.comp hQmap
    have hQa : Q 0=a := by rw [←hP0]; exact hPQ.2.2.1.1 haV
    have hB0 : B 0=0 := by change F n (Q ((r:ℂ)*0))=0; rw [mul_zero,hQa,hFn0]
    have hA0 : HasDerivAt A (r:ℂ) 0 := by simpa [A] using (hasDerivAt_id (0:ℂ)).const_mul (r:ℂ)
    have hQ0 := (hPQ.2.2.2.2.differentiableAt (ball_mem_nhds _ zero_lt_one)).hasDerivAt
    have hQ0' : HasDerivAt Q (deriv Q 0) (A 0) := by simpa [A] using hQ0
    have hF0 := ((hFn n).2.2.2.1.differentiableAt ((hU n).mem_nhds (haU n))).hasDerivAt
    have hF0' : HasDerivAt (F n) (deriv (F n) a) ((Q ∘ A) 0) := by simpa [A,hQa] using hF0
    have hBder := (hF0'.comp 0 (hQ0'.comp 0 hA0)).deriv
    have hbd := (schwarz_unit_bounds hBd hBmap hB0).2
    change ‖deriv B 0‖≤1 at hbd
    change deriv B 0=deriv (F n) a*(deriv Q 0*(r:ℂ)) at hBder
    rw [hBder,hFnd,hQder,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hs n),
      abs_of_pos hρpos,abs_of_pos hr] at hbd
    rw [hρP] at hbd
    rw [hρ, hρP]
    have hx : s n*r/t≤1 := by
      simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hbd
    have hb : s n*r≤t := by simpa using (div_le_iff₀ ht).mp hx
    rw [←one_div,←one_div]
    calc
      r*(1/t)=r/t := by ring
      _≤1/s n := (div_le_div_iff₀ ht (hs n)).mpr (by simpa [mul_comm] using hb)
  refine ⟨hmon,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    have hlt : b/normalizedConformalRadius P a<1 := (div_lt_one hρpos).mpr hb
    obtain ⟨r,hr,hr1⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num) hlt)
    have hr0 : 0<r := (le_max_left _ _).trans_lt hr
    have hbr : b<r*normalizedConformalRadius P a := (div_lt_iff₀ hρpos).mp ((le_max_right _ _).trans_lt hr)
    filter_upwards [hlower r hr0 hr1] with n hn
    exact hbr.trans_le hn
  · intro b hb
    exact Eventually.of_forall fun n => (hupper n).trans_lt hb

/-- Math Workspace anchor: h-00da0c4817407ccb -/
theorem disk_selfmaps_normalized_deriv_tendsto_id {H : ℕ→ℂ→ℂ}
    (hD : ∀ n,DifferentiableOn ℂ (H n) (ball 0 1))
    (hmap : ∀ n,MapsTo (H n) (ball 0 1) (ball 0 1))
    (hzero : ∀ n,H n 0=0)
    (hdlim : Tendsto (fun n=>deriv (H n) 0) atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn H id atTop (ball 0 1) := by
  have hfamily : ∀ g∈Set.range H, DifferentiableOn ℂ g (ball 0 1) := by
    rintro _ ⟨n,rfl⟩
    exact hD n
  have hB : IsLocallyUniformlyBoundedFamily (Set.range H) (ball 0 1) := by
    intro K _ hKU _
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩ z hz
    exact (mem_ball_zero_iff.mp (hmap n (hKU hz))).le
  rw [locallyUniformlyOn_iff_compact_sup_error isOpen_ball]
  intro K hne hKU hK
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨g,φ,hφ,hg,hgd⟩ :=
    finite_montel_holomorphic_subsequence isOpen_ball hfamily hB (H ∘ ns)
      (fun n=>⟨ns n,rfl⟩)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hg0 : g 0=0 := tendsto_nhds_unique (hg.tendsto_at h0)
    (by simpa only [Function.comp_apply,hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)))
  have hgmap : MapsTo g (ball 0 1) (ball 0 1) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    have hle : ‖g z‖≤‖z‖ := le_of_tendsto'
      (continuous_norm.continuousAt.tendsto.comp (hg.tendsto_at hz))
      (fun n=>(schwarz_unit_bounds (hD (ns (φ n))) (hmap (ns (φ n)))
        (hzero (ns (φ n)))).1 z hz)
    exact hle.trans_lt (mem_ball_zero_iff.mp hz)
  have hgder := hg.deriv (Eventually.of_forall fun n=>hD (ns (φ n))) isOpen_ball
  have hg1 : deriv g 0=1 := tendsto_nhds_unique (hgder.tendsto_at h0)
    (hdlim.comp (hns.comp hφ.tendsto_atTop))
  obtain ⟨l,_,hrot⟩ := schwarz_unit_rigidity hgd hgmap hg0 (Or.inr (by simp [hg1]))
  have he : g =ᶠ[𝓝 (0:ℂ)] fun z=>l*z := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact hrot hz
  have hl : HasDerivAt (fun z : ℂ=>l*z) l 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul l
  have hl1 : l=1 := by rw [←hl.deriv,←he.deriv_eq,hg1]
  have hgid : EqOn g id (ball 0 1) := by simpa [hl1] using hrot
  refine ⟨φ,?_⟩
  exact (locallyUniformlyOn_iff_compact_sup_error isOpen_ball _ _).mp
    (hg.congr_right (fun z hz=>hgid hz)) K hne hKU hK

/-- Math Workspace anchor: h-00da0c4817407ccb -/
theorem increasing_domain_normalizations_locally_uniform {U : ℕ→Set ℂ} {F G : ℕ→ℂ→ℂ}
    {P Q : ℂ→ℂ} {a : ℂ} {t : ℝ} {s : ℕ→ℝ}
    (hU : ∀ n,IsOpen (U n)) (hm : Monotone U) (ha : a∈U 0)
    (hFn : ∀ n,BiholomorphicBetween (F n) (G n) (U n) (ball 0 1))
    (hPQ : BiholomorphicBetween P Q (⋃ n,U n) (ball 0 1))
    (hFn0 : ∀ n,F n a=0) (hP0 : P a=0) (hs : ∀ n,0<s n) (ht : 0<t)
    (hFnd : ∀ n,deriv (F n) a=(s n:ℂ)) (hPd : deriv P a=(t:ℂ)) :
    TendstoLocallyUniformlyOn F P atTop (⋃ n,U n) := by
  let V := ⋃ n,U n
  have hV : IsOpen V := isOpen_iUnion hU
  have haV : a∈V := mem_iUnion.mpr ⟨0,ha⟩
  have haU (n : ℕ) : a∈U n := hm (Nat.zero_le n) ha
  have hρ := (increasing_domain_radius_tendsto hU hm ha hFn hPQ hFn0 hP0 hs ht hFnd hPd).2
  have hρP := (normalized_conformal_radius_inverse_derivative hV haV hPQ hP0 ht hPd).1
  let H := fun n=>P∘G n
  have hG0 n : G n 0=a := by rw [←hFn0 n]; exact (hFn n).2.2.1.1 (haU n)
  have hmapG n : MapsTo (G n) (ball 0 1) V :=
    (hFn n).2.1.mono_right (subset_iUnion U n)
  have hHmap n : MapsTo (H n) (ball 0 1) (ball 0 1) :=
    hPQ.1.mapsTo.comp (hmapG n)
  have hHd n : DifferentiableOn ℂ (H n) (ball 0 1) :=
    hPQ.2.2.2.1.comp (hFn n).2.2.2.2 (hmapG n)
  have hH0 n : H n 0=0 := by simp [H,hG0,hP0]
  have hHder (n : ℕ) : deriv (H n) 0=(t:ℂ)*(normalizedConformalRadius (F n) a:ℂ) := by
    have hGd := ((hFn n).2.2.2.2.differentiableAt (ball_mem_nhds _ zero_lt_one)).hasDerivAt
    have hP' := (hPQ.2.2.2.1.differentiableAt (hV.mem_nhds haV)).hasDerivAt
    have hP0' : HasDerivAt P (deriv P a) (G n 0) := by rw [hG0]; exact hP'
    have he := (hP0'.comp 0 hGd).deriv
    have hgder := (normalized_conformal_radius_inverse_derivative (hU n) (haU n) (hFn n)
      (hFn0 n) (hs n) (hFnd n)).2.2
    change deriv (H n) 0=deriv P a*deriv (G n) 0 at he
    rw [he,hPd,hgder]
  have hDt : Tendsto (fun n=>deriv (H n) 0) atTop (𝓝 1) := by
    have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp hρ
    have hmul' : Tendsto (fun n=>(t:ℂ)*(normalizedConformalRadius (F n) a:ℂ))
        atTop (𝓝 ((t:ℂ)*(normalizedConformalRadius P a:ℂ))) :=
      tendsto_const_nhds.mul hcast
    rw [hρP,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')] at hmul'
    simpa only [←hHder] using hmul'
  have hHlim := disk_selfmaps_normalized_deriv_tendsto_id hHd hHmap hH0 hDt
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV]
  intro K hKV hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hne : K.Nonempty
  · obtain ⟨z₀,hz₀,hmax⟩ := hK.exists_isMaxOn hne
      ((continuous_norm.comp_continuousOn hPQ.2.2.2.1.continuousOn).mono hKV)
    have hr₀ : ‖P z₀‖<1 := mem_ball_zero_iff.mp (hPQ.1.mapsTo (hKV hz₀))
    obtain ⟨R,hrR,hR1⟩ := exists_between hr₀
    have hR : 0<R := (norm_nonneg _).trans_lt hrR
    let r := ‖P z₀‖/R
    have hr1 : r<1 := (div_lt_one hR).mpr hrR
    have hRb : closedBall (0:ℂ) R⊆ball 0 1 := closedBall_subset_ball hR1
    let C := Q '' closedBall (0:ℂ) R
    have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
      (hPQ.2.2.2.2.continuousOn.mono hRb)
    have hCV : C⊆V := (hPQ.2.1.mono_left hRb).image_subset
    obtain ⟨N,hN⟩ := increasing_domains_capture_compact hU hm hC hCV
    have hHr := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hHlim
      (closedBall 0 r) (closedBall_subset_ball hr1) (isCompact_closedBall _ _)
    filter_upwards [eventually_ge_atTop N,(Metric.tendstoUniformlyOn_iff.mp hHr) ε hε] with n hn herror
    let A : ℂ→ℂ := fun w=>(R:ℂ)*w
    have hAmap : MapsTo A (ball 0 1) (closedBall 0 R) := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      change ‖(R:ℂ)*w‖≤R
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
      simpa using mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le hR.le
    have hAd : Differentiable ℂ A := by dsimp [A]; fun_prop
    have hQmap : MapsTo (Q ∘ A) (ball 0 1) (U n) :=
      fun w hw => hN n hn (mem_image_of_mem Q (hAmap hw))
    have hQd : DifferentiableOn ℂ (Q ∘ A) (ball 0 1) :=
      hPQ.2.2.2.2.comp hAd.differentiableOn (hAmap.mono_right hRb)
    let B := F n ∘ Q ∘ A
    have hBd : DifferentiableOn ℂ B (ball 0 1) := (hFn n).2.2.2.1.comp hQd hQmap
    have hBmap : MapsTo B (ball 0 1) (ball 0 1) := (hFn n).1.mapsTo.comp hQmap
    have hQa : Q 0=a := by rw [←hP0]; exact hPQ.2.2.1.1 haV
    have hB0 : B 0=0 := by change F n (Q ((R:ℂ)*0))=0; rw [mul_zero,hQa,hFn0]
    intro z hz
    have hPz : ‖P z‖≤‖P z₀‖ := hmax hz
    let w := P z/(R:ℂ)
    have hwNorm : ‖w‖=‖P z‖/R := by simp [w,Complex.norm_real,abs_of_pos hR]
    have hw : w∈ball 0 1 := by
      rw [mem_ball_zero_iff,hwNorm]
      exact (div_lt_one hR).mpr (hPz.trans_lt hrR)
    have hAw : A w=P z := by
      have hRC : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
      dsimp [A,w]
      field_simp
    have hQAz : Q (A w)=z := by rw [hAw]; exact hPQ.2.2.1.1 (hKV hz)
    have hzU : z∈U n := by simpa [Function.comp_apply,hQAz] using hQmap hw
    have hBz : B w=F n z := by simp [B,Function.comp_apply,hQAz]
    have hFz : F n z∈closedBall 0 r := by
      rw [mem_closedBall_zero_iff,←hBz]
      exact ((schwarz_unit_bounds hBd hBmap hB0).1 w hw).trans
        (by rw [hwNorm]; exact div_le_div_of_nonneg_right hPz hR.le)
    have hval : H n (F n z)=P z := by
      change P (G n (F n z))=P z
      rw [(hFn n).2.2.1.1 hzU]
    have herr := herror (F n z) hFz
    change dist (F n z) (H n (F n z))<ε at herr
    rwa [hval,dist_comm] at herr
  · exact Eventually.of_forall fun _ z hz=>(hne ⟨z,hz⟩).elim

end MathLibrary.ComplexAnalysis
