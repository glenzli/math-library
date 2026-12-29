import MathLibrary.Dynamics.PoincareReturn

open Set Function Filter Metric
open scoped Topology
namespace MathLibrary.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The transverse intersection at time zero is locally the only one,
for nearby initial states already in the section. This uses the same real
implicit-function theorem, translated to a positive center at time one. -/
theorem poincare_no_small_return {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (hpU : p ∈ U) (N : Set E) (hN : IsOpen N) (hpN : p ∈ N)
    (hNU : N ⊆ U) (h : E → ℝ) (hh : ContDiffOn ℝ 1 h N)
    (hzero : h p = 0) (htrans : fderiv ℝ h p (X p) ≠ 0) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧
      ∃ δ > 0, ∀ x ∈ W, h x = 0 → ∀ t : ℝ, -δ < t → t < δ →
        t ≠ 0 → (x,t) ∈ Φ.domain ∧ h (Φ.curve (x,t)) ≠ 0 := by
  let G : E × ℝ → E × ℝ := fun q => (q.1,q.2-1)
  let F : E × ℝ → ℝ := fun q => h (Φ.curve (G q))
  have hGp : G (p,1) = (p,0) := by simp [G]
  have hpD := Φ.initial_mem p hpU
  have hΦC := Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hpD)
  have hhC := hh.contDiffAt (hN.mem_nhds hpN)
  have hGC : ContDiff ℝ 1 G := by dsimp [G]; fun_prop
  have hΦG : ContDiffAt ℝ 1 (Φ.curve ∘ G) (p,1) :=
    (hGp.symm ▸ hΦC).comp _ hGC.contDiffAt
  have hF : ContDiffAt ℝ 1 F (p,1) := by
    have hd : ContDiffAt ℝ 1 h ((Φ.curve ∘ G) (p,1)) := by
      rw [Function.comp_apply,hGp,Φ.initial p hpU]; exact hhC
    exact hd.comp _ hΦG
  have hFzero : F (p,1) = 0 := by simp [F,hGp,Φ.initial p hpU,hzero]
  -- Actual time derivative of the shifted composition.
  have hDΦ : HasDerivAt (fun t : ℝ => Φ.curve (p,t)) (X p) 0 := by
    simpa [Φ.initial p hpU] using Φ.velocity p 0 hpD
  have hshift : HasDerivAt (fun t : ℝ => Φ.curve (p,t-1)) (X p) 1 := by
    have h' : HasDerivAt (fun t : ℝ => Φ.curve (p,t)) (X p) (1-1) := by simpa using hDΦ
    have ha : HasDerivAt (fun t : ℝ => t-1) 1 1 := (hasDerivAt_id (1:ℝ)).sub_const 1
    simpa using h'.scomp (h := fun t => t-1) 1 ha
  have hhD : HasFDerivAt h (fderiv ℝ h p) (Φ.curve (p,(1:ℝ)-1)) := by
    rw [sub_self,Φ.initial p hpU]
    exact (hhC.differentiableAt (by norm_num)).hasFDerivAt
  have hFtime : HasDerivAt (fun t : ℝ => F (p,t)) (fderiv ℝ h p (X p)) 1 :=
    hhD.comp_hasDerivAt 1 hshift
  have hFD := hF.differentiableAt (by norm_num)
  have hin : HasDerivAt (fun t : ℝ => (p,t)) ((0:E),1) 1 :=
    (hasDerivAt_const (1:ℝ) p).prodMk (hasDerivAt_id (1:ℝ))
  have he := (hFD.hasFDerivAt.comp_hasDerivAt 1 hin).unique hFtime
  have hpart : fderiv ℝ F (p,1) (0,1) ≠ 0 := he ▸ htrans
  let S := G ⁻¹' Φ.domain
  have hS : S ∈ 𝓝 (p,1) := hGC.continuous.continuousAt
    (by rw [hGp]; exact Φ.open_domain.mem_nhds hpD)
  obtain ⟨W,δ,τ,hWo,hWp,hWN,hδ,_,hsub,_,_,hH⟩ :=
    scalar_implicit_positive_window F p 1 (by norm_num) hF hFzero hpart S hS N (hN.mem_nhds hpN)
  refine ⟨W,hWo,hWp,hWN,δ,hδ,?_⟩
  intro x hx hx0 t ht1 ht2 htn
  have h1 : (1:ℝ) ∈ Ioo (1-δ) (1+δ) := ⟨by linarith,by linarith⟩
  have he1 : F (x,1) = 0 := by simp [F,G,Φ.initial x (hNU (hWN hx)),hx0]
  have hτ := ((hH x hx).2 1 h1).mp he1
  have ht' : t+1 ∈ Ioo (1-δ) (1+δ) := ⟨by linarith,by linarith⟩
  have hd := hsub (show (x,t+1) ∈ W ×ˢ Ioo (1-δ) (1+δ) from ⟨hx,ht'⟩)
  have hd' : (x,t) ∈ Φ.domain := by
    change (x,t+1-1) ∈ Φ.domain at hd
    simpa using hd
  refine ⟨hd',?_⟩
  intro heq
  have hz : F (x,t+1) = 0 := by simpa [F,G] using heq
  have hz' := ((hH x hx).2 (t+1) ht').mp hz
  exact htn (by linarith)

omit [CompleteSpace E] in
/-- A compact intermediate time interval avoids a small ball about p
uniformly for nearby states, using the genuine local flow domain and the
topological tube lemma. No global flow is postulated. -/
theorem poincare_midtime_avoidance {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (K : Set ℝ) (hK : IsCompact K)
    (hd : ∀ t ∈ K, (p,t) ∈ Φ.domain) (havoid : ∀ t ∈ K, Φ.curve (p,t) ≠ p) :
    ∃ d > 0, ∃ W : Set E, IsOpen W ∧ p ∈ W ∧
      ∀ x ∈ W, ∀ t ∈ K, (x,t) ∈ Φ.domain ∧ Φ.curve (x,t) ∉ closedBall p d := by
  let f : ℝ → E := fun t => Φ.curve (p,t)
  have harg : Continuous (fun t : ℝ => (p,t)) := continuous_const.prodMk continuous_id
  have hfc : ContinuousOn f K := Φ.smooth.continuousOn.comp harg.continuousOn
    (fun t ht => hd t ht)
  let M := f '' K
  have hM : IsCompact M := hK.image_of_continuousOn hfc
  have hpM : p ∉ M := by
    rintro ⟨t,ht,he⟩
    exact havoid t ht he
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hM.isClosed.isOpen_compl.mem_nhds hpM)
  let d := r/2
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hdball : closedBall p d ⊆ Mᶜ := (closedBall_subset_ball (by dsimp [d]; linarith)).trans hball
  let V := Φ.domain ∩ Φ.curve ⁻¹' (closedBall p d)ᶜ
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (Φ.open_domain.mem_nhds hz.1)
      ((Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hz.1)).continuousAt
        (isClosed_closedBall.isOpen_compl.mem_nhds hz.2))
  have hsub : ({p} : Set E) ×ˢ K ⊆ V := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have he : x = p := mem_singleton_iff.mp hx
    subst x
    exact ⟨hd t ht,fun h => (hdball h) ⟨t,ht,rfl⟩⟩
  obtain ⟨W,J,hWo,_,hpW,hKJ,hWJ⟩ := generalized_tube_lemma isCompact_singleton hK hVo hsub
  exact ⟨d,hdpos,W,hWo,hpW (mem_singleton p),fun x hx t ht => hWJ ⟨hx,hKJ ht⟩⟩

/-- Math Workspace anchor: h-b53a65dab79b1b89
Source exercise 4.5. For a genuine least positive periodic time, shrinking
both section and initial state neighborhood gives the first positive return
of the original branch. The three regions (short, middle, end) are all checked. -/
theorem poincare_first_return_exercise {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (hpU : p ∈ U) (hN : IsOpen N)
    (hNU : N ⊆ U) (hh : ContDiffOn ℝ 1 h N) (hzero : h p = 0)
    (htrans : fderiv ℝ h p (X p) ≠ 0)
    (hpT : (p,T) ∈ Φ.domain) (hp : Φ.curve (p,T) = p)
    (hmin : ∀ t : ℝ, 0 < t → t < T → (p,t) ∈ Φ.domain → Φ.curve (p,t) ≠ p) :
    ∃ N' W : Set E, IsOpen N' ∧ p ∈ N' ∧ N' ⊆ N ∧
      IsOpen W ∧ p ∈ W ∧ W ⊆ B.states ∩ N' ∧
      ∀ x ∈ W ∩ (N' ∩ h ⁻¹' {0}),
        0 < B.time x ∧ (x,B.time x) ∈ Φ.domain ∧
        B.returnMap x ∈ N' ∩ h ⁻¹' {0} ∧
        (∀ t ∈ Icc 0 (B.time x), (x,t) ∈ Φ.domain) ∧
        (∀ t : ℝ, 0 < t → t < B.time x → (x,t) ∈ Φ.domain →
          Φ.curve (x,t) ∉ N' ∩ h ⁻¹' {0}) := by
  have hpN := B.states_subset B.center_mem
  obtain ⟨W₀,hW₀,hpW₀,hW₀N,δ₀,hδ₀,H₀⟩ :=
    poincare_no_small_return Φ p hpU N hN hpN hNU h hh hzero htrans
  have hT : 0 < T := B.δ_pos.trans B.δ_lt
  let ε := min (min B.δ δ₀) (T/3)/2
  have hε : 0 < ε := by
    dsimp [ε]
    exact half_pos (lt_min (lt_min B.δ_pos hδ₀) (by linarith))
  have hεδ : ε < B.δ := by
    dsimp [ε]; linarith [min_le_left (min B.δ δ₀) (T/3),min_le_left B.δ δ₀,B.δ_pos]
  have hεδ₀ : ε < δ₀ := by
    dsimp [ε]; linarith [min_le_left (min B.δ δ₀) (T/3),min_le_right B.δ δ₀,hδ₀]
  have hεT : ε < T/3 := by
    dsimp [ε]; linarith [min_le_right (min B.δ δ₀) (T/3)]
  let K := Icc ε (T-ε)
  have hK : IsCompact K := isCompact_Icc
  have hD (t : ℝ) (ht : t ∈ K) : (p,t) ∈ Φ.domain :=
    (Φ.time_ordConnected p hpU).out (Φ.initial_mem p hpU) hpT
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hA (t : ℝ) (ht : t ∈ K) : Φ.curve (p,t) ≠ p :=
    hmin t (hε.trans_le ht.1) (by linarith [ht.2]) (hD t ht)
  obtain ⟨d,hd,W₁,hW₁,hpW₁,H₁⟩ := poincare_midtime_avoidance Φ p K hK hD hA
  let N' := N ∩ ball p d
  have hN'o : IsOpen N' := hN.inter isOpen_ball
  have hpN' : p ∈ N' := ⟨hpN,mem_ball_self hd⟩
  have hPN : B.returnMap p = p := B.returnMap_center hp
  have hPC := (B.returnMap_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).continuousAt
  have hTC := (B.time_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).continuousAt
  have hPnear : B.returnMap ⁻¹' N' ∈ 𝓝 p :=
    hPC (by rw [hPN]; exact hN'o.mem_nhds hpN')
  have hTnear : B.time ⁻¹' Ioo (T-ε) (T+ε) ∈ 𝓝 p :=
    hTC (by rw [B.time_center]; exact Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨W,hWsub,hWo,hWp⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem (B.open_states.mem_nhds B.center_mem) (hN'o.mem_nhds hpN'))
      (inter_mem (inter_mem (hW₀.mem_nhds hpW₀) (hW₁.mem_nhds hpW₁))
        (inter_mem hPnear hTnear)))
  refine ⟨N',W,hN'o,hpN',inter_subset_left,hWo,hWp,fun x hx => (hWsub hx).1,?_⟩
  intro x hx
  have Hx := hWsub hx.1
  have hxB := Hx.1.1
  have hxU : x ∈ U := hNU Hx.1.2.1
  have hx0 : h x = 0 := hx.2.2
  have htI : B.time x ∈ Ioo (T-ε) (T+ε) := Hx.2.2.2
  have hdτ := (B.valid x hxB _ (B.time_mem x hxB)).1
  have hpos : 0 < B.time x := by linarith [htI.1]
  refine ⟨hpos,hdτ,⟨Hx.2.2.1,(B.returnMap_mem_section x hxB).2⟩,?_ ,?_⟩
  · intro t ht
    exact (Φ.time_ordConnected x hxU).out (Φ.initial_mem x hxU) hdτ ht
  · intro t ht0 htτ hdt hhit
    by_cases hshort : t ≤ ε
    · have hsmall := H₀ x Hx.2.1.1 hx0 t (by linarith) (hshort.trans_lt hεδ₀) ht0.ne'
      exact hsmall.2 hhit.2
    · by_cases hmid : t ≤ T-ε
      · have hav := (H₁ x Hx.2.1.2 t ⟨le_of_not_ge hshort,hmid⟩).2
        exact hav (ball_subset_closedBall hhit.1.2)
      · have htime : t ∈ Ioo (T-B.δ) (T+B.δ) := ⟨by linarith,by linarith [htI.2]⟩
        exact htτ.ne ((B.unique x hxB t htime).mp hhit.2)

/-- The reversed genuine local flow, with reflected actual time domain and
negated velocity. No extension of a local trajectory is invented. -/
def C1LocalFlow.reverse {U : Set E} {X : E → E} (Φ : C1LocalFlow U X) :
    C1LocalFlow U (fun x => -X x) where
  domain := (fun q : E × ℝ => (q.1,-q.2)) ⁻¹' Φ.domain
  curve := fun q => Φ.curve (q.1,-q.2)
  open_domain := Φ.open_domain.preimage (by fun_prop)
  smooth := Φ.smooth.comp (by fun_prop) (fun _ h => h)
  range_mem := fun _ h => Φ.range_mem h
  initial_mem := fun x hx => by simpa using Φ.initial_mem x hx
  initial := fun x hx => by simpa using Φ.initial x hx
  time_ordConnected := by
    intro x hx
    constructor
    intro s hs t ht r hr
    exact (Φ.time_ordConnected x hx).out ht hs ⟨by linarith [hr.2],by linarith [hr.1]⟩
  velocity := by
    intro x t ht
    have h := Φ.velocity x (-t) ht
    have ha : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id t).neg
    simpa using h.scomp (h := fun t => -t) t ha
  translate_domain := by
    intro x s hs t
    change (Φ.curve (x,-s),-t) ∈ Φ.domain ↔ (x,-(s+t)) ∈ Φ.domain
    simpa [neg_add,add_comm] using Φ.translate_domain x (-s) hs (-t)
  translate_value := by
    intro x s t hs ht
    change Φ.curve (Φ.curve (x,-s),-t) = Φ.curve (x,-(s+t))
    simpa [neg_add,add_comm] using Φ.translate_value x (-s) (-t) hs ht

omit [CompleteSpace E] in
/-- At any genuine periodic return time S the opposite time is available and
also returns to p, directly by the supplied local-domain translation law. -/
theorem poincare_period_opposite {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (S : ℝ) (hpU : p ∈ U) (hpS : (p,S) ∈ Φ.domain)
    (hp : Φ.curve (p,S)=p) :
    (p,-S) ∈ Φ.domain ∧ Φ.curve (p,-S)=p := by
  have h0 : (p,S+(-S)) ∈ Φ.domain := by simpa using Φ.initial_mem p hpU
  have hd := (Φ.translate_domain p S hpS (-S)).mpr h0
  have he := Φ.translate_value p S (-S) hpS hd
  simpa [hp,Φ.initial p hpU] using And.intro hd he

omit [CompleteSpace E] in
/-- Fixed-time maps at opposite genuine periodic returns locally compose
to the identity. Their time domains are explicitly checked. -/
theorem poincare_fixed_time_inverse_near {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (S : ℝ) (hU : IsOpen U) (hpU : p ∈ U)
    (hpS : (p,S) ∈ Φ.domain) (hp : Φ.curve (p,S)=p) :
    (fun x => Φ.curve (Φ.curve (x,S),-S)) =ᶠ[𝓝 p] id := by
  have hneg := (poincare_period_opposite Φ p S hpU hpS hp).1
  let G : E → E := fun x => Φ.curve (x,S)
  have hGp : G p = p := hp
  have ha : Continuous (fun x : E => (x,S)) := continuous_id.prodMk continuous_const
  have hg : ContinuousAt G p := by
    have hc : ContinuousAt Φ.curve ((fun x : E => (x,S)) p) :=
      (Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hpS)).continuousAt
    change ContinuousAt (Φ.curve ∘ (fun x : E => (x,S))) p
    exact hc.comp (f := fun x : E => (x,S)) (x := p) ha.continuousAt
  have h1 : (fun x : E => (x,S)) ⁻¹' Φ.domain ∈ 𝓝 p :=
    ha.continuousAt (Φ.open_domain.mem_nhds hpS)
  have h2 : (fun x : E => (G x,-S)) ⁻¹' Φ.domain ∈ 𝓝 p :=
    (hg.prodMk continuousAt_const) (by change Φ.domain ∈ 𝓝 (G p,-S); rw [hGp]; exact Φ.open_domain.mem_nhds hneg)
  filter_upwards [hU.mem_nhds hpU,h1,h2] with x hxU hxD hxD'
  have he := Φ.translate_value x S (-S) hxD hxD'
  simpa [G,Φ.initial x hxU] using he

omit [CompleteSpace E] in
/-- A genuine fixed-period map has an invertible derivative at the periodic
point, and it fixes the actual velocity vector. -/
theorem poincare_period_derivative {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (T : ℝ) (hU : IsOpen U) (hpU : p ∈ U)
    (hpT : (p,T) ∈ Φ.domain) (hp : Φ.curve (p,T)=p) :
    let A := fderiv ℝ (fun x => Φ.curve (x,T)) p
    A.IsInvertible ∧ A (X p) = X p := by
  dsimp only
  let A := fderiv ℝ (fun x => Φ.curve (x,T)) p
  let M := fderiv ℝ (fun x => Φ.curve (x,-T)) p
  have ⟨hnD,hn⟩ := poincare_period_opposite Φ p T hpU hpT hp
  have hTarg : ContDiff ℝ 1 (fun x : E => (x,T)) := by fun_prop
  have hnarg : ContDiff ℝ 1 (fun x : E => (x,-T)) := by fun_prop
  have hTD : HasFDerivAt (fun x => Φ.curve (x,T)) A p :=
    (((Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hpT)).comp p hTarg.contDiffAt).differentiableAt
      (by norm_num)).hasFDerivAt
  have hnD' : HasFDerivAt (fun x => Φ.curve (x,-T)) M p :=
    (((Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hnD)).comp p hnarg.contDiffAt).differentiableAt
      (by norm_num)).hasFDerivAt
  have hMA : M ∘L A = ContinuousLinearMap.id ℝ E := by
    have hM : HasFDerivAt (fun x => Φ.curve (x,-T)) M (Φ.curve (p,T)) := by rw [hp]; exact hnD'
    have hh := hM.comp p hTD
    exact (hh.congr_of_eventuallyEq (poincare_fixed_time_inverse_near Φ p T hU hpU hpT hp).symm).unique
      (hasFDerivAt_id p)
  have hAM : A ∘L M = ContinuousLinearMap.id ℝ E := by
    have hA : HasFDerivAt (fun x => Φ.curve (x,T)) A (Φ.curve (p,-T)) := by rw [hn]; exact hTD
    have hh := hA.comp p hnD'
    have he := poincare_fixed_time_inverse_near Φ p (-T) hU hpU hnD hn
    simp only [neg_neg] at he
    exact (hh.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id p)
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse hAM hMA,?_⟩
  let q : ℝ → E := fun s => Φ.curve (p,s)
  have hq0 : q 0 = p := Φ.initial p hpU
  have hqD : HasDerivAt q (X p) 0 := by simpa [q,Φ.initial p hpU] using Φ.velocity p 0 (Φ.initial_mem p hpU)
  have hqC := hqD.continuousAt
  have h1 : (fun s : ℝ => (p,s)) ⁻¹' Φ.domain ∈ 𝓝 0 :=
    (continuous_const.prodMk continuous_id).continuousAt (Φ.open_domain.mem_nhds (Φ.initial_mem p hpU))
  have h2 : (fun s : ℝ => (q s,T)) ⁻¹' Φ.domain ∈ 𝓝 0 :=
    (hqC.prodMk continuousAt_const) (by change Φ.domain ∈ 𝓝 (q 0,T); rw [hq0]; exact Φ.open_domain.mem_nhds hpT)
  have he : (fun s => Φ.curve (q s,T)) =ᶠ[𝓝 (0:ℝ)] q := by
    filter_upwards [h1,h2] with s hs hs'
    have ha := Φ.translate_value p s T hs hs'
    have hb := Φ.translate_value p T s hpT (by rw [hp]; exact hs)
    rw [hp,add_comm T s] at hb
    exact ha.trans hb.symm
  have hA : HasFDerivAt (fun x => Φ.curve (x,T)) A (q 0) := by rw [hq0]; exact hTD
  exact ((hA.comp_hasDerivAt 0 hqD).congr_of_eventuallyEq he.symm).unique hqD

/-- Forward and reversed return branches cancel near the section point.
The middle state belongs to the other branch's domain, the time sum lies
near zero, and the genuine local-flow composition hits the section.
Uniqueness of the zero-time transverse hit forces the signed sum to be zero. -/
theorem poincare_reverse_branches_cancel {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (R : PoincareBranch Φ.reverse p T N h)
    (hpU : p ∈ U) (hN : IsOpen N) (hNU : N ⊆ U)
    (hh : ContDiffOn ℝ 1 h N) (hzero : h p = 0)
    (htrans : fderiv ℝ h p (X p) ≠ 0)
    (hpT : (p,T) ∈ Φ.domain) (hp : Φ.curve (p,T)=p) :
    (∀ᶠ x in 𝓝 p, x ∈ B.states ∧ B.returnMap x ∈ R.states ∧
      (h x = 0 → R.returnMap (B.returnMap x)=x)) ∧
    (∀ᶠ x in 𝓝 p, x ∈ R.states ∧ R.returnMap x ∈ B.states ∧
      (h x = 0 → B.returnMap (R.returnMap x)=x)) := by
  have hpN := B.states_subset B.center_mem
  have hRp : R.returnMap p = p := R.returnMap_center
    ((poincare_period_opposite Φ p T hpU hpT hp).2)
  have hBp := B.returnMap_center hp
  have hBC := (B.returnMap_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).continuousAt
  have hRC := (R.returnMap_smooth.contDiffAt (R.open_states.mem_nhds R.center_mem)).continuousAt
  have hbC := (B.time_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).continuousAt
  have hrC := (R.time_smooth.contDiffAt (R.open_states.mem_nhds R.center_mem)).continuousAt
  obtain ⟨W,hWo,hWp,hWN,δ,hδ,H⟩ :=
    poincare_no_small_return Φ p hpU N hN hpN hNU h hh hzero htrans
  let σ₁ : E → ℝ := fun x => B.time x-R.time (B.returnMap x)
  let σ₂ : E → ℝ := fun x => -R.time x+B.time (R.returnMap x)
  have hσ₁C : ContinuousAt σ₁ p := hbC.sub
    ((by rw [hBp]; exact hrC : ContinuousAt R.time (B.returnMap p)).comp hBC)
  have hσ₂C : ContinuousAt σ₂ p := hrC.neg.add
    ((by rw [hRp]; exact hbC : ContinuousAt B.time (R.returnMap p)).comp hRC)
  have hσ₁p : σ₁ p = 0 := by simp [σ₁,hBp,B.time_center,R.time_center]
  have hσ₂p : σ₂ p = 0 := by simp [σ₂,hRp,B.time_center,R.time_center]
  have hσ₁ : σ₁ ⁻¹' Ioo (-δ) δ ∈ 𝓝 p :=
    hσ₁C (by rw [hσ₁p]; exact Ioo_mem_nhds (by linarith) hδ)
  have hσ₂ : σ₂ ⁻¹' Ioo (-δ) δ ∈ 𝓝 p :=
    hσ₂C (by rw [hσ₂p]; exact Ioo_mem_nhds (by linarith) hδ)
  have hBnear : B.returnMap ⁻¹' R.states ∈ 𝓝 p :=
    hBC (by rw [hBp]; exact R.open_states.mem_nhds R.center_mem)
  have hRnear : R.returnMap ⁻¹' B.states ∈ 𝓝 p :=
    hRC (by rw [hRp]; exact B.open_states.mem_nhds B.center_mem)
  constructor
  · filter_upwards [B.open_states.mem_nhds B.center_mem,hBnear,hσ₁,hWo.mem_nhds hWp]
      with x hxB hxR hσ hxW
    refine ⟨hxB,hxR,?_⟩
    intro hx0
    have h1 := (B.valid x hxB _ (B.time_mem x hxB)).1
    have h2 := (R.valid (B.returnMap x) hxR _ (R.time_mem _ hxR)).1
    change (B.returnMap x,-R.time (B.returnMap x)) ∈ Φ.domain at h2
    have he := Φ.translate_value x (B.time x) (-R.time (B.returnMap x)) h1 h2
    have he' : R.returnMap (B.returnMap x) = Φ.curve (x,σ₁ x) := he
    have hz : h (Φ.curve (x,σ₁ x)) = 0 := by
      rw [← he']; exact (R.returnMap_mem_section _ hxR).2
    have hσ0 : σ₁ x = 0 := by
      by_contra hne
      exact (H x hxW hx0 (σ₁ x) hσ.1 hσ.2 hne).2 hz
    rw [he',hσ0,Φ.initial x (hNU (hWN hxW))]
  · filter_upwards [R.open_states.mem_nhds R.center_mem,hRnear,hσ₂,hWo.mem_nhds hWp]
      with x hxR hxB hσ hxW
    refine ⟨hxR,hxB,?_⟩
    intro hx0
    have h1 := (R.valid x hxR _ (R.time_mem x hxR)).1
    change (x,-R.time x) ∈ Φ.domain at h1
    have h2 := (B.valid (R.returnMap x) hxB _ (B.time_mem _ hxB)).1
    have he := Φ.translate_value x (-R.time x) (B.time (R.returnMap x)) h1 h2
    have he' : B.returnMap (R.returnMap x) = Φ.curve (x,σ₂ x) := he
    have hz : h (Φ.curve (x,σ₂ x)) = 0 := by
      rw [← he']; exact (B.returnMap_mem_section _ hxB).2
    have hσ0 : σ₂ x = 0 := by
      by_contra hne
      exact (H x hxW hx0 (σ₂ x) hσ.1 hσ.2 hne).2 hz
    rw [he',hσ0,Φ.initial x (hNU (hWN hxW))]

/-- Actual relatively open neighborhoods supporting mutually inverse C¹
section-return maps, the inverse being the actual reversed-flow branch. -/
theorem poincare_local_section_inverse {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h)
    (hpU : p ∈ U) (hN : IsOpen N) (hNU : N ⊆ U)
    (hh : ContDiffOn ℝ 1 h N) (hzero : h p = 0)
    (htrans : fderiv ℝ h p (X p) ≠ 0)
    (hpT : (p,T) ∈ Φ.domain) (hp : Φ.curve (p,T)=p) :
    ∃ R : PoincareBranch Φ.reverse p T N h,
      ∃ V V' : Set E, IsOpen V ∧ IsOpen V' ∧ p ∈ V ∧ p ∈ V' ∧
      V ⊆ B.states ∧ V' ⊆ R.states ∧
      let S := N ∩ h ⁻¹' {0}
      MapsTo B.returnMap (V ∩ S) (V' ∩ S) ∧
      MapsTo R.returnMap (V' ∩ S) (V ∩ S) ∧
      LeftInvOn R.returnMap B.returnMap (V ∩ S) ∧
      RightInvOn R.returnMap B.returnMap (V' ∩ S) ∧
      ContDiffOn ℝ 1 B.returnMap (V ∩ S) ∧ ContDiffOn ℝ 1 R.returnMap (V' ∩ S) := by
  have hpN := B.states_subset B.center_mem
  have hpR := poincare_period_opposite Φ p T hpU hpT hp
  have htr : fderiv ℝ h p (-X p) ≠ 0 := by rw [map_neg,neg_ne_zero]; exact htrans
  obtain ⟨R,_,_,_⟩ := poincare_return_branch Φ.reverse p T (B.δ_pos.trans B.δ_lt)
    hpR.1 hpR.2 N hN hpN h hh hzero htr
  have hnear := poincare_reverse_branches_cancel B R hpU hN hNU hh hzero htrans hpT hp
  obtain ⟨W,hW,hWo,hWp⟩ := _root_.mem_nhds_iff.mp hnear.1
  obtain ⟨W',hW',hW'o,hW'p⟩ := _root_.mem_nhds_iff.mp hnear.2
  let V := W ∩ B.returnMap ⁻¹' W'
  let V' := W' ∩ R.returnMap ⁻¹' W
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hc := (B.returnMap_smooth.contDiffAt
      (B.open_states.mem_nhds (hW hx.1).1)).continuousAt
    exact inter_mem (hWo.mem_nhds hx.1) (hc (hW'o.mem_nhds hx.2))
  have hV'o : IsOpen V' := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hc := (R.returnMap_smooth.contDiffAt
      (R.open_states.mem_nhds (hW' hx.1).1)).continuousAt
    exact inter_mem (hW'o.mem_nhds hx.1) (hc (hWo.mem_nhds hx.2))
  have hVp : p ∈ V := ⟨hWp,by change B.returnMap p ∈ W'; rw [B.returnMap_center hp]; exact hW'p⟩
  have hV'p : p ∈ V' := ⟨hW'p,by change R.returnMap p ∈ W; rw [R.returnMap_center hpR.2]; exact hWp⟩
  have hVB : V ⊆ B.states := fun x hx => (hW hx.1).1
  have hVR : V' ⊆ R.states := fun x hx => (hW' hx.1).1
  refine ⟨R,V,V',hVo,hV'o,hVp,hV'p,hVB,hVR,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_,B.returnMap_smooth.mono (inter_subset_left.trans hVB),
    R.returnMap_smooth.mono (inter_subset_left.trans hVR)⟩
  · intro x hx
    have he := (hW hx.1.1).2.2 hx.2.2
    exact ⟨⟨hx.1.2,by change R.returnMap (B.returnMap x) ∈ W; rw [he]; exact hx.1.1⟩,
      B.returnMap_mem_section x (hVB hx.1)⟩
  · intro x hx
    have he := (hW' hx.1.1).2.2 hx.2.2
    exact ⟨⟨hx.1.2,by change B.returnMap (R.returnMap x) ∈ W'; rw [he]; exact hx.1.1⟩,
      R.returnMap_mem_section x (hVR hx.1)⟩
  · intro x hx
    exact (hW hx.1.1).2.2 hx.2.2
  · intro x hx
    exact (hW' hx.1.1).2.2 hx.2.2

omit [CompleteSpace E] in
/-- Differentiating a genuine section-curve realization proves the derivative
identity on its tangent velocity whenever two actual maps locally cancel
on the section. -/
theorem section_inverse_deriv_on_tangent (P R : E → E) {N : Set E} {h : E → ℝ} {p v : E}
    (hP : DifferentiableAt ℝ P p) (hR : DifferentiableAt ℝ R p)
    (hPp : P p = p) (hv : SectionTangent N h p v)
    (hinv : ∀ᶠ x in 𝓝 p, x ∈ N ∩ h ⁻¹' {0} → R (P x)=x) :
    fderiv ℝ R p (fderiv ℝ P p v) = v := by
  obtain ⟨q,hq0,hqd,hqS⟩ := hv
  have hpD : HasFDerivAt P (fderiv ℝ P p) (q 0) := by rw [hq0]; exact hP.hasFDerivAt
  have hd := hpD.comp_hasDerivAt 0 hqd
  have hrd : HasFDerivAt R (fderiv ℝ R p) ((P ∘ q) 0) := by
    rw [Function.comp_apply,hq0,hPp]
    exact hR.hasFDerivAt
  have hdd := hrd.comp_hasDerivAt 0 hd
  have hqnear : ∀ᶠ t in 𝓝 (0:ℝ), q t ∈ {x | x ∈ N ∩ h ⁻¹' {0} → R (P x)=x} :=
    hqd.continuousAt.tendsto.eventually (by rw [hq0]; exact hinv)
  have he : R ∘ (P ∘ q) =ᶠ[𝓝 (0:ℝ)] q := by
    filter_upwards [hqnear,hqS] with t ht hs
    exact ht hs
  exact (hdd.congr_of_eventuallyEq he.symm).unique hqd

omit [CompleteSpace E] in
/-- The textbook's injectivity argument on the true tangent kernel follows
directly from the time correction formula, invertibility of A and Au=u. -/
theorem poincare_tangent_derivative_injective {U : Set E} {X : E → E}
    {Φ : C1LocalFlow U X} {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (hU : IsOpen U) (hpU : p ∈ U)
    (hN : IsOpen N) (hh : ContDiffOn ℝ 1 h N)
    (hpT : (p,T) ∈ Φ.domain) (hp : Φ.curve (p,T)=p)
    (htrans : fderiv ℝ h p (X p) ≠ 0) :
    ∀ v : E, fderiv ℝ h p v = 0 → fderiv ℝ B.returnMap p v = 0 → v = 0 := by
  intro v hv hzero
  let A := fderiv ℝ (fun x => Φ.curve (x,T)) p
  let ℓ := fderiv ℝ h p
  let u := X p
  have hper := poincare_period_derivative Φ p T hU hpU hpT hp
  obtain ⟨e,he⟩ := hper.1
  have hAu : A u = u := hper.2
  let c := ℓ (A v)/(ℓ u)
  have hformula := (poincare_return_derivatives B hN hh hp htrans).2.1 v
  change fderiv ℝ B.returnMap p v = A v - c • u at hformula
  rw [hzero] at hformula
  have hEq : A v = c • u := sub_eq_zero.mp hformula.symm
  have hAv : A v = A (c • u) := by
    rw [map_smul,hAu]
    exact hEq
  have hve : v = c • u := by
    apply e.injective
    change (e : E →L[ℝ] E) v = (e : E →L[ℝ] E) (c • u)
    rw [he]
    exact hAv
  have hz : ℓ v = 0 := hv
  rw [hve,map_smul,smul_eq_mul] at hz
  have hc : c = 0 := (mul_eq_zero.mp hz).resolve_right htrans
  rw [hve,hc,zero_smul]

/-- Math Workspace anchor: h-649ecb4b5a47d082
Source exercise 4.4, including the actual tangent linear equivalence
and mutually inverse C¹ section maps on relatively open neighborhoods. -/
theorem poincare_local_inverse_exercise {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (hU : IsOpen U) (hpU : p ∈ U)
    (hN : IsOpen N) (hNU : N ⊆ U) (hh : ContDiffOn ℝ 1 h N)
    (hzero : h p = 0) (htrans : fderiv ℝ h p (X p) ≠ 0)
    (hpT : (p,T) ∈ Φ.domain) (hp : Φ.curve (p,T)=p) :
    let A := fderiv ℝ (fun x => Φ.curve (x,T)) p
    let K := (fderiv ℝ h p).ker
    A.IsInvertible ∧ A (X p) = X p ∧
    (∃ L : K ≃L[ℝ] K, ∀ v : K, (L v : E) = fderiv ℝ B.returnMap p v) ∧
    (∃ V V' : Set E, ∃ PInv : E → E, IsOpen V ∧ IsOpen V' ∧ p ∈ V ∧ p ∈ V' ∧
      V ⊆ B.states ∧
      let S := N ∩ h ⁻¹' {0}
      BijOn B.returnMap (V ∩ S) (V' ∩ S) ∧ MapsTo PInv (V' ∩ S) (V ∩ S) ∧
      LeftInvOn PInv B.returnMap (V ∩ S) ∧ RightInvOn PInv B.returnMap (V' ∩ S) ∧
      ContDiffOn ℝ 1 B.returnMap (V ∩ S) ∧ ContDiffOn ℝ 1 PInv (V' ∩ S)) := by
  dsimp only
  let ℓ := fderiv ℝ h p
  let K := ℓ.ker
  let DP := fderiv ℝ B.returnMap p
  have hpN := B.states_subset B.center_mem
  obtain ⟨R,V,V',hVo,hV'o,hVp,hV'p,hVB,hVR,hmaps,hmapR,hleft,hright,hCP,hCR⟩ :=
    poincare_local_section_inverse B hpU hN hNU hh hzero htrans hpT hp
  have hRper := (poincare_period_opposite Φ p T hpU hpT hp).2
  have hRp : R.returnMap p = p := R.returnMap_center hRper
  have hBp := B.returnMap_center hp
  let DR := fderiv ℝ R.returnMap p
  have hdP : DifferentiableAt ℝ B.returnMap p :=
    (B.returnMap_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).differentiableAt (by norm_num)
  have hdR : DifferentiableAt ℝ R.returnMap p :=
    (R.returnMap_smooth.contDiffAt (R.open_states.mem_nhds R.center_mem)).differentiableAt (by norm_num)
  have htr : fderiv ℝ h p (-X p) ≠ 0 := by rw [map_neg,neg_ne_zero]; exact htrans
  have hPK (v : E) : DP v ∈ K := (poincare_return_derivatives B hN hh hp htrans).2.2 v
  have hRK (v : E) : DR v ∈ K := (poincare_return_derivatives R hN hh hRper htr).2.2 v
  let L : K →L[ℝ] K := (DP ∘L K.subtypeL).codRestrict K (fun v => hPK v)
  let M : K →L[ℝ] K := (DR ∘L K.subtypeL).codRestrict K (fun v => hRK v)
  have hLM : L ∘L M = ContinuousLinearMap.id ℝ K := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change DP (DR (v : E)) = (v : E)
    apply section_inverse_deriv_on_tangent _ _ hdR hdP hRp
      ((section_tangent_iff_kernel hN hpN hh hzero (X p) htrans v).mpr v.property)
    filter_upwards [hV'o.mem_nhds hV'p] with x hx
    intro hs
    exact hright ⟨hx,hs⟩
  have hML : M ∘L L = ContinuousLinearMap.id ℝ K := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change DR (DP (v : E)) = (v : E)
    apply section_inverse_deriv_on_tangent _ _ hdP hdR hBp
      ((section_tangent_iff_kernel hN hpN hh hzero (X p) htrans v).mpr v.property)
    filter_upwards [hVo.mem_nhds hVp] with x hx
    intro hs
    exact hleft ⟨hx,hs⟩
  have hA := poincare_period_derivative Φ p T hU hpU hpT hp
  refine ⟨hA.1,hA.2,⟨ContinuousLinearEquiv.equivOfInverse' L M hLM hML,fun _ => rfl⟩,?_⟩
  refine ⟨V,V',R.returnMap,hVo,hV'o,hVp,hV'p,hVB,
    ⟨hmaps,?_,?_⟩,hmapR,hleft,hright,hCP,hCR⟩
  · exact hleft.injOn
  · intro x hx
    exact ⟨R.returnMap x,hmapR hx,hright hx⟩

end MathLibrary.Dynamics
