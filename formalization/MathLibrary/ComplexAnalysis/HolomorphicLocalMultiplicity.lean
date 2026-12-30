import MathLibrary.ComplexAnalysis.DiskCubicMapFibers

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function Classical
open scoped Topology ENat BigOperators
noncomputable section

/-- Math Workspace anchor: h-6a915af3559910df -/
def holomorphicLocalFiber (f : ℂ→ℂ) (a : ℂ) (r : ℝ) (w : ℂ) : Set ℂ :=
  {z∈ball a r | f z=w}

/-- Math Workspace anchor: h-6a915af3559910df -/
def localFiberOrderSum (f : ℂ→ℂ) (a : ℂ) (r : ℝ) (w : ℂ) : ℤ :=
  ∑ᶠ z, if z∈holomorphicLocalFiber f a r w then (analyticOrderNatAt (fun z=>f z-w) z:ℤ) else 0

/-- Math Workspace anchor: h-6a915af3559910df -/
theorem nonzero_holomorphic_eventually_punctured {U : Set ℂ} {g : ℂ→ℂ} {a : ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a∈U)
    (hg : DifferentiableOn ℂ g U) (hne : ¬EqOn g 0 U) :
    ∀ᶠ z in 𝓝[≠] a, g z≠0 := by
  by_contra hh
  exact hne ((hg.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hc.isPreconnected ha
    (by simpa only [Filter.Frequently,not_not] using hh))

/-- Math Workspace anchor: h-6a915af3559910df -/
theorem local_holomorphic_zeros_and_critical_isolated {U : Set ℂ} {f : ℂ→ℂ} {a : ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a∈U)
    (hf : DifferentiableOn ℂ f U) (hne : ¬∃ c : ℂ, EqOn f (fun _=>c) U) :
    ∃ m : ℕ, 0<m ∧ analyticOrderAt (fun z=>f z-f a) a=(m:ℕ∞) ∧
      ∃ δ>0, ∀ r : ℝ, 0<r → r<δ → closedBall a r⊆U ∧
        (∀ z∈closedBall a r, z≠a → f z≠f a ∧ deriv f z≠0) := by
  let g : ℂ→ℂ := fun z=>f z-f a
  have hgd : DifferentiableOn ℂ g U := hf.sub_const _
  have hgn : ¬EqOn g 0 U := fun he=>hne ⟨f a,fun z hz=>sub_eq_zero.mp (he hz)⟩
  have hdd : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hdn : ¬EqOn (deriv f) 0 U := by
    intro hzero
    exact hne ⟨f a,fun z hz=>hU.is_const_of_deriv_eq_zero hc.isPreconnected hf hzero hz ha⟩
  have hga := hgd.analyticAt (hU.mem_nhds ha)
  have horder : analyticOrderAt g a≠⊤ := by
    intro ht
    exact hgn ((hgd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hc.isPreconnected ha (analyticOrderAt_eq_top.mp ht))
  let m := analyticOrderNatAt g a
  have hmOrder : analyticOrderAt g a=(m:ℕ∞) := (Nat.cast_analyticOrderNatAt horder).symm
  have hm : 0<m := by
    have hh : analyticOrderAt g a≠0 := hga.analyticOrderAt_ne_zero.mpr (sub_self _)
    rw [hmOrder] at hh
    exact Nat.pos_of_ne_zero (by exact_mod_cast hh)
  have hG := nonzero_holomorphic_eventually_punctured hU hc ha hgd hgn
  have hD := nonzero_holomorphic_eventually_punctured hU hc ha hdd hdn
  have hh := eventually_nhdsWithin_iff.mp (hG.and hD)
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp (hh.and (hU.mem_nhds ha))
  refine ⟨m,hm,hmOrder,δ,hδ,?_⟩
  intro r hr hrδ
  refine ⟨fun z hz=>(hgood (closedBall_subset_ball hrδ hz)).2,?_⟩
  intro z hz hza
  have he := (hgood (closedBall_subset_ball hrδ hz)).1 (by simpa using hza)
  exact ⟨sub_ne_zero.mp he.1,he.2⟩

/-- Math Workspace anchor: h-6a915af3559910df -/
theorem local_fiber_order_sum_single {U : Set ℂ} {f : ℂ→ℂ} {a : ℂ} {r : ℝ} {m : ℕ}
    (_hU : IsOpen U) (_hf : DifferentiableOn ℂ f U) (hr : 0<r) (_hsub : closedBall a r⊆U)
    (hroot : ∀ z∈closedBall a r, z≠a → f z≠f a)
    (ho : analyticOrderAt (fun z=>f z-f a) a=(m:ℕ∞)) :
    (∑ᶠ z, if z∈ball a r ∧ (f z-f a)=0 then (analyticOrderNatAt (fun z=>f z-f a) z:ℤ) else 0)=(m:ℤ) := by
  classical
  have hfin : analyticOrderAt (fun z=>f z-f a) a≠⊤ := by rw [ho]; simp
  have hm := Nat.cast_analyticOrderNatAt hfin
  rw [ho] at hm
  have hm' : analyticOrderNatAt (fun z=>f z-f a) a=m := by exact_mod_cast hm
  have hsupport : (fun z : ℂ=>if z∈ball a r ∧ (f z-f a)=0 then (analyticOrderNatAt (fun z=>f z-f a) z:ℤ) else 0).support⊆({a}:Finset ℂ) := by
    intro z hz
    by_contra hne
    have hneq : z≠a := by simpa using hne
    apply hz
    change (if z∈ball a r ∧ (f z-f a)=0 then (analyticOrderNatAt (fun z=>f z-f a) z:ℤ) else 0)=0
    rw [if_neg]
    rintro ⟨hzb,hze⟩
    exact hroot z (ball_subset_closedBall hzb) hneq (sub_eq_zero.mp hze)
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  simp [hr,hm']

/-- Math Workspace anchor: h-6a915af3559910df -/
theorem local_fiber_order_sum_eq_ncard_of_simple {f : ℂ→ℂ} {a w : ℂ} {r : ℝ}
    (hfin : (holomorphicLocalFiber f a r w).Finite)
    (hsimple : ∀ z∈holomorphicLocalFiber f a r w, analyticOrderAt (fun z=>f z-w) z=1) :
    localFiberOrderSum f a r w=((holomorphicLocalFiber f a r w).ncard:ℤ) := by
  classical
  let S := hfin.toFinset
  have hsup : (fun z=>if z∈holomorphicLocalFiber f a r w then (analyticOrderNatAt (fun z=>f z-w) z:ℤ) else 0).support⊆S := by
    intro z hz
    apply (Set.Finite.mem_toFinset hfin).mpr
    by_contra hn
    apply hz
    change (if z∈holomorphicLocalFiber f a r w then (analyticOrderNatAt (fun z=>f z-w) z:ℤ) else 0)=0
    simp [hn]
  unfold localFiberOrderSum
  rw [finsum_eq_sum_of_support_subset _ hsup,Set.ncard_eq_toFinset_card _ hfin]
  have he (z : ℂ) (hz : z∈S) :
      (if z∈holomorphicLocalFiber f a r w then (analyticOrderNatAt (fun z=>f z-w) z:ℤ) else 0)=1 := by
    have hz' := (Set.Finite.mem_toFinset hfin).mp hz
    rw [if_pos hz']
    have ho := hsimple z hz'
    have hn : analyticOrderAt (fun z=>f z-w) z≠⊤ := by rw [ho]; simp
    have hh := Nat.cast_analyticOrderNatAt hn
    rw [ho] at hh
    exact_mod_cast hh
  rw [Finset.sum_congr (rfl : S=S) he]
  simp [S]

/-- Math Workspace anchor: h-6a915af3559910df -/
theorem holomorphic_local_multiplicity {U : Set ℂ} {f : ℂ→ℂ} {a : ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a∈U)
    (hf : DifferentiableOn ℂ f U) (hne : ¬∃ c : ℂ, EqOn f (fun _=>c) U) :
    ∃ m : ℕ, 0<m ∧ analyticOrderAt (fun z=>f z-f a) a=(m:ℕ∞) ∧
      ∃ δ>0, ∀ r : ℝ, 0<r → r<δ → closedBall a r⊆U ∧
        ∃ η>0, ∀ w∈ball (f a) η,
          (holomorphicLocalFiber f a r w).Finite ∧
          (∀ z∈sphere a r, f z≠w) ∧ localFiberOrderSum f a r w=(m:ℤ) ∧
          (w≠f a → (holomorphicLocalFiber f a r w).ncard=m ∧
            ∀ z∈holomorphicLocalFiber f a r w, analyticOrderAt (fun z=>f z-w) z=1) := by
  obtain ⟨m,hm,ho,δ,hδ,hsmall⟩ := local_holomorphic_zeros_and_critical_isolated hU hc ha hf hne
  refine ⟨m,hm,ho,δ,hδ,?_⟩
  intro r hr hrδ
  obtain ⟨hsub,hroots⟩ := hsmall r hr hrδ
  refine ⟨hsub,?_⟩
  let g : ℂ→ℂ := fun z=>f z-f a
  have hgd : DifferentiableOn ℂ g U := hf.sub_const _
  have hbd : ∀ z∈sphere a r, g z≠0 := by
    intro z hz
    have hza : z≠a := by
      intro h; subst z; rw [mem_sphere,dist_self] at hz; linarith
    exact sub_ne_zero.mpr (hroots z (sphere_subset_closedBall hz) hza).1
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    ((hgd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).norm)
  let η := ‖g z‖
  have hη : 0<η := norm_pos_iff.mpr (hbd z hz)
  refine ⟨η,hη,?_⟩
  intro w hw
  let p : ℂ→ℂ := fun _=>f a-w
  have hp : DifferentiableOn ℂ p U := differentiableOn_const _
  have hcomparison : ∀ z∈sphere a r, ‖p z‖<‖g z‖ := by
    intro z hz
    have hww : ‖f a-w‖<η := by simpa [dist_eq_norm,norm_sub_rev] using mem_ball.mp hw
    exact hww.trans_le (hmin hz)
  obtain ⟨hb,_,hfin,hcount⟩ := rouche_disk_actual_zero_count hU hgd hp hr hsub hcomparison
  have he : g+p=fun z=>f z-w := by funext z; simp [g,p,Pi.add_apply]
  rw [he] at hb hfin hcount
  have hbase := local_fiber_order_sum_single hU hf hr hsub (fun z hz hza=>(hroots z hz hza).1) ho
  have hcnt : localFiberOrderSum f a r w=(m:ℤ) := by
    unfold localFiberOrderSum
    refine (finsum_congr (g:=fun z=>if z∈ball a r ∧ f z-w=0 then (analyticOrderNatAt (fun z=>f z-w) z:ℤ) else 0) ?_).trans ?_
    · intro z
      change (if z∈holomorphicLocalFiber f a r w then (analyticOrderNatAt (fun z=>f z-w) z:ℤ) else 0)=
        (if z∈ball a r ∧ f z-w=0 then (analyticOrderNatAt (fun z=>f z-w) z:ℤ) else 0)
      have heq : z∈holomorphicLocalFiber f a r w ↔ z∈ball a r ∧ f z-w=0 := by simp [holomorphicLocalFiber,sub_eq_zero]
      by_cases h : z∈holomorphicLocalFiber f a r w
      · rw [if_pos h,if_pos (heq.mp h)]
      · rw [if_neg h,if_neg (mt heq.mpr h)]
    · exact hcount.trans hbase
  have hfin' : (holomorphicLocalFiber f a r w).Finite := by simpa [holomorphicLocalFiber,sub_eq_zero] using hfin
  refine ⟨hfin',fun z hz hzw => (hb z hz).2 (sub_eq_zero.mpr hzw),hcnt,?_⟩
  intro hwne
  have hs : ∀ z∈holomorphicLocalFiber f a r w, analyticOrderAt (fun z=>f z-w) z=1 := by
    intro z hz
    have hzU := hsub (ball_subset_closedBall hz.1)
    have hza : z≠a := by intro he; subst z; exact hwne hz.2.symm
    have hder : deriv f z≠0 := (hroots z (ball_subset_closedBall hz.1) hza).2
    have hd : deriv (fun z=>f z-w) z=deriv f z :=
      ((hf.differentiableAt (hU.mem_nhds hzU)).hasDerivAt.sub_const w).deriv
    exact ((hf.sub_const w).analyticAt (hU.mem_nhds hzU)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (sub_eq_zero.mpr hz.2) (by rwa [hd])
  have hcard := (local_fiber_order_sum_eq_ncard_of_simple hfin' hs).symm.trans hcnt
  exact ⟨by exact_mod_cast hcard,hs⟩

end
end MathLibrary.ComplexAnalysis
