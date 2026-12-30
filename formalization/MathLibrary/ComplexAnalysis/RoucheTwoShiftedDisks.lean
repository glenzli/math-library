import MathLibrary.ComplexAnalysis.RoucheThreeDisks

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Function MeromorphicOn Classical
open scoped Topology BigOperators ComplexConjugate ENat
noncomputable section

/-- Math Workspace anchor: h-a52478e65877b928 -/
def shiftedDiskComparison (z : ℂ) : ℂ := z^2*(z-1)

/-- Math Workspace anchor: h-a52478e65877b928 -/
def shiftedDiskPolynomial (z : ℂ) : ℂ := shiftedDiskComparison z+1/10

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shiftedDiskComparison_zeros (z : ℂ) :
    shiftedDiskComparison z=0 ↔ z=0 ∨ z=1 := by
  simp [shiftedDiskComparison,mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),sub_eq_zero]

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shiftedDiskComparison_orders :
    analyticOrderAt shiftedDiskComparison 0=2 ∧ analyticOrderAt shiftedDiskComparison 1=1 := by
  have ha : ∀ z, AnalyticAt ℂ shiftedDiskComparison z := by
    intro z; unfold shiftedDiskComparison; fun_prop
  constructor
  · apply (ha 0).analyticOrderAt_eq_natCast.mpr
    refine ⟨fun z=>z-1,by fun_prop,by norm_num,?_⟩
    filter_upwards [] with z
    simp [shiftedDiskComparison,smul_eq_mul]
  · apply (ha 1).analyticOrderAt_eq_natCast.mpr
    refine ⟨fun z=>z^2,by fun_prop,by norm_num,?_⟩
    filter_upwards [] with z
    simp [shiftedDiskComparison,smul_eq_mul,mul_comm]

private theorem shiftedDiskComparison_entire : Differentiable ℂ shiftedDiskComparison := by
  unfold shiftedDiskComparison; fun_prop

private theorem shiftedDiskPolynomial_entire : Differentiable ℂ shiftedDiskPolynomial := by
  unfold shiftedDiskPolynomial shiftedDiskComparison; fun_prop

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shifted_disk_strict_comparison :
    (∀ z∈sphere (0:ℂ) (1/2), (1/8:ℝ)≤‖shiftedDiskComparison z‖) ∧
    (∀ z∈sphere (1:ℂ) (1/2), (1/8:ℝ)≤‖shiftedDiskComparison z‖) := by
  constructor
  · intro z hz
    have hn : ‖z‖=1/2 := by simpa [dist_zero_right] using mem_sphere.mp hz
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one,norm_sub_rev,hn] at h
    rw [shiftedDiskComparison,norm_mul,norm_pow,hn]
    nlinarith
  · intro z hz
    have hn : ‖z-1‖=1/2 := by simpa [dist_eq_norm] using mem_sphere.mp hz
    have h := norm_sub_norm_le (1:ℂ) (1-z)
    rw [norm_one,norm_sub_rev (1:ℂ) z] at h
    have he : (1:ℂ)-(1-z)=z := by ring
    rw [he,hn] at h
    rw [shiftedDiskComparison,norm_mul,norm_pow,hn]
    nlinarith [norm_nonneg z]

private theorem disk_count_single_actual {f : ℂ→ℂ} (hf : Differentiable ℂ f)
    {a z : ℂ} {r : ℝ} {m : ℕ} (_hr : 0<r) (hz : z∈ball a r)
    (hzero : ∀ w∈closedBall a r, f w=0 → w=z)
    (ho : analyticOrderAt f z=(m:ℕ∞)) :
    diskAnalyticZeroCount f a r=(m:ℤ) := by
  classical
  have ha : AnalyticOnNhd ℂ f (closedBall a r) := fun w _=>hf.analyticAt w
  let D := MeromorphicOn.divisor f (closedBall a r)
  have hcenter : D z=(m:ℤ) := by
    change MeromorphicOn.divisor f (closedBall a r) z=_
    rw [MeromorphicOn.divisor_apply ha.meromorphicOn (ball_subset_closedBall hz),
      (ha z (ball_subset_closedBall hz)).meromorphicOrderAt_eq,ho]
    simp
  have hother : ∀ w, w≠z → D w=0 := by
    intro w hw
    by_cases hw' : w∈closedBall a r
    · have hn : f w≠0 := fun he=>hw (hzero w hw' he)
      change MeromorphicOn.divisor f (closedBall a r) w=0
      rw [MeromorphicOn.divisor_apply ha.meromorphicOn hw',(ha w hw').meromorphicOrderAt_eq,
        (ha w hw').analyticOrderAt_eq_zero.mpr hn]
      simp
    · simp [D,hw']
  unfold diskAnalyticZeroCount
  change ∑ᶠ w, D w=_
  rw [finsum_eq_sum_of_support_subset D (s:={z})]
  · simpa using hcenter
  · intro w hw
    by_contra hn
    exact hw (hother w (by simpa using hn))

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shifted_disk_comparison_counts :
    diskAnalyticZeroCount shiftedDiskComparison 0 (1/2)=2 ∧
    diskAnalyticZeroCount shiftedDiskComparison 1 (1/2)=1 := by
  constructor
  · apply disk_count_single_actual shiftedDiskComparison_entire (z:=0) (m:=2) (by norm_num)
      (mem_ball_self (by norm_num)) _ shiftedDiskComparison_orders.1
    intro w hw hw0
    rcases (shiftedDiskComparison_zeros w).mp hw0 with he|he
    · exact he
    · subst w; norm_num [mem_closedBall,dist_zero_right] at hw
  · apply disk_count_single_actual shiftedDiskComparison_entire (z:=1) (m:=1) (by norm_num)
      (mem_ball_self (by norm_num)) _ shiftedDiskComparison_orders.2
    intro w hw hw0
    rcases (shiftedDiskComparison_zeros w).mp hw0 with he|he
    · subst w; norm_num [mem_closedBall,dist_eq_norm] at hw
    · exact he

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shifted_disk_polynomial_counts :
    (∀ z∈sphere (0:ℂ) (1/2), shiftedDiskPolynomial z≠0) ∧
    (∀ z∈sphere (1:ℂ) (1/2), shiftedDiskPolynomial z≠0) ∧
    diskAnalyticZeroCount shiftedDiskPolynomial 0 (1/2)=2 ∧
    diskAnalyticZeroCount shiftedDiskPolynomial 1 (1/2)=1 := by
  let G : ℂ→ℂ := fun _=>1/10
  have hg : Differentiable ℂ G := by unfold G; fun_prop
  have hstrict (a : ℂ) (hB : ∀ z∈sphere a (1/2), (1/8:ℝ)≤‖shiftedDiskComparison z‖) :
      ∀ z∈sphere a (1/2), ‖G z‖<‖shiftedDiskComparison z‖ := by
    intro z hz
    change ‖(1/10:ℂ)‖< _
    norm_num [norm_div,Complex.norm_ofNat]
    linarith [hB z hz]
  have hc : roucheLinearHomotopy shiftedDiskComparison G 1=shiftedDiskPolynomial := by
    funext z; simp [roucheLinearHomotopy,G,shiftedDiskPolynomial]
  have h1 := rouche_homotopy_boundary_nonzero (t:=1) (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (hstrict 0 shifted_disk_strict_comparison.1)
  have h2 := rouche_homotopy_boundary_nonzero (t:=1) (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (hstrict 1 shifted_disk_strict_comparison.2)
  have he1 := rouche_disk_homotopy_count (a:=0) isOpen_univ shiftedDiskComparison_entire.differentiableOn
    hg.differentiableOn (by norm_num : 0<(1/2:ℝ)) (subset_univ _) (hstrict 0 shifted_disk_strict_comparison.1) 1 ⟨zero_le_one,le_rfl⟩
  have he2 := rouche_disk_homotopy_count (a:=1) isOpen_univ shiftedDiskComparison_entire.differentiableOn
    hg.differentiableOn (by norm_num : 0<(1/2:ℝ)) (subset_univ _) (hstrict 1 shifted_disk_strict_comparison.2) 1 ⟨zero_le_one,le_rfl⟩
  rw [hc] at h1 h2 he1 he2
  exact ⟨h1,h2,he1.trans shifted_disk_comparison_counts.1,he2.trans shifted_disk_comparison_counts.2⟩

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem disk_order_count_one_unique_simple {f : ℂ→ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} {r : ℝ} (hr : 0<r) (hb : ∀ z∈sphere a r, f z≠0)
    (hcount : diskAnalyticZeroCount f a r=1) :
    ∃ z∈ball a r, f z=0 ∧ analyticOrderAt f z=1 ∧
      ∀ w∈ball a r, f w=0 → w=z := by
  classical
  obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty.mpr hr.le : (sphere a r).Nonempty)
  have hne : ¬EqOn f 0 univ := fun he=>hb y hy (he trivial)
  have hactual := disk_divisor_actual_analytic_order isOpen_univ isConnected_univ hf.differentiableOn
    hne (subset_univ (closedBall a r)) hb
  let D := MeromorphicOn.divisor f (closedBall a r)
  have hD : ∀ z, D z=if z∈ball a r ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0 := hactual.1
  have hDnon : ∀ z, 0≤D z := by intro z; rw [hD]; split <;> positivity
  have hDs := D.finiteSupport (isCompact_closedBall a r)
  let S := hDs.toFinset
  have hsum : ∑ z∈S, D z=1 := by
    change ∑ᶠ z, D z=1 at hcount
    rw [finsum_eq_sum_of_support_subset D (s:=S) (fun z hz=>(Set.Finite.mem_toFinset hDs).mpr hz)] at hcount
    exact hcount
  have hS : S.Nonempty := by
    by_contra hn
    have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he,Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨z,hz⟩ := hS
  have hpos (w : ℂ) (hw : w∈S) : 1≤D w := by
    have hne : D w≠0 := (Set.Finite.mem_toFinset hDs).mp hw
    have hnon := hDnon w
    omega
  have hz0 : z∈ball a r ∧ f z=0 := by
    have hp := hpos z hz
    by_contra hn
    rw [hD z,if_neg hn] at hp
    omega
  have huniq : ∀ w∈S, w=z := by
    intro w hw
    by_contra hne
    have hle : D w+D z≤∑ v∈S,D v := by
      have hsub : ({w,z}:Finset ℂ)⊆S := by
        intro v hv
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl <;> assumption
      have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _=>hDnon v)
      simpa [hne] using hh
    rw [hsum] at hle
    have hwpos := hpos w hw
    have hzpos := hpos z hz
    omega
  have hzOrder : D z=1 := by
    have hs : S={z} := by ext w; simp only [Finset.mem_singleton]; exact ⟨huniq w,fun h=>h.symm ▸ hz⟩
    simpa [hs] using hsum
  have hOrder : analyticOrderAt f z=1 := by
    rw [hD z,if_pos hz0] at hzOrder
    have hn : analyticOrderNatAt f z=1 := by exact_mod_cast hzOrder
    simpa [hn] using hactual.2 z hz0.1 hz0.2
  refine ⟨z,hz0.1,hz0.2,hOrder,?_⟩
  intro w hw hw0
  apply huniq
  apply (Set.Finite.mem_toFinset hDs).mpr
  change D w≠0
  rw [hD w,if_pos ⟨hw,hw0⟩]
  have hh := (hf.analyticAt w).analyticOrderAt_ne_zero.mpr hw0
  rw [hactual.2 w hw hw0] at hh
  exact_mod_cast hh

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shifted_disk_real_conjugation (z : ℂ) :
    shiftedDiskPolynomial (conj z)=conj (shiftedDiskPolynomial z) := by
  simp [shiftedDiskPolynomial,shiftedDiskComparison, map_ofNat]

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shifted_disk_polynomial_real_simple :
    ∃ z∈ball (1:ℂ) (1/2), shiftedDiskPolynomial z=0 ∧ z.im=0 ∧
      analyticOrderAt shiftedDiskPolynomial z=1 ∧
      ∀ w∈ball (1:ℂ) (1/2), shiftedDiskPolynomial w=0 → w=z := by
  obtain ⟨z,hz,hz0,ho,huniq⟩ := disk_order_count_one_unique_simple shiftedDiskPolynomial_entire
    (by norm_num) shifted_disk_polynomial_counts.2.1 shifted_disk_polynomial_counts.2.2.2
  have hz' : conj z∈ball (1:ℂ) (1/2) := by
    rw [mem_ball,dist_eq_norm] at hz ⊢
    have he : conj z-1=conj (z-1) := by simp
    rw [he,norm_conj]
    exact hz
  have hz'0 : shiftedDiskPolynomial (conj z)=0 := by rw [shifted_disk_real_conjugation,hz0,map_zero]
  have he := huniq (conj z) hz' hz'0
  have hh := congrArg Complex.im he
  rw [conj_im] at hh
  exact ⟨z,hz,hz0,by linarith,ho,huniq⟩

/-- Math Workspace anchor: h-a52478e65877b928 -/
theorem shifted_disk_actual_counts :
    (∑ᶠ z, if z∈ball (0:ℂ) (1/2) ∧ shiftedDiskPolynomial z=0 then (analyticOrderNatAt shiftedDiskPolynomial z:ℤ) else 0)=2 ∧
    (∑ᶠ z, if z∈ball (1:ℂ) (1/2) ∧ shiftedDiskPolynomial z=0 then (analyticOrderNatAt shiftedDiskPolynomial z:ℤ) else 0)=1 := by
  obtain ⟨h1,h2,hc1,hc2⟩ := shifted_disk_polynomial_counts
  have hne : ¬EqOn shiftedDiskPolynomial 0 univ := by
    intro he
    have hh := he (show (0:ℂ)∈univ from trivial)
    norm_num [shiftedDiskPolynomial,shiftedDiskComparison] at hh
  have hD1 := (disk_zero_set_finite_of_boundary isOpen_univ isConnected_univ
    shiftedDiskPolynomial_entire.differentiableOn hne (subset_univ _) h1).2
  have hD2 := (disk_zero_set_finite_of_boundary isOpen_univ isConnected_univ
    shiftedDiskPolynomial_entire.differentiableOn hne (subset_univ _) h2).2
  exact ⟨hD1.symm.trans hc1,hD2.symm.trans hc2⟩

end
end MathLibrary.ComplexAnalysis
