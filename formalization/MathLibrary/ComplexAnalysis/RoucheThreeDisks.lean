import MathLibrary.ComplexAnalysis.RoucheDisk

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Function MeromorphicOn Classical
open scoped Topology BigOperators
noncomputable section

/-- Math Workspace anchor: h-b957fad4b520c146 -/
def roucheThreeDiskPolynomial (z : ℂ) : ℂ := z^5+5*z^2+1

/-- Math Workspace anchor: h-b957fad4b520c146 -/
def centeredMonomial (c : ℂ) (k : ℕ) (z : ℂ) : ℂ := c*z^k

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem centeredMonomial_disk_count {c : ℂ} (hc : c≠0) (k : ℕ) {r : ℝ} (hr : 0<r) :
    diskAnalyticZeroCount (centeredMonomial c k) 0 r=(k:ℤ) := by
  classical
  have hHol : AnalyticOnNhd ℂ (centeredMonomial c k) (closedBall 0 r) := by
    intro z hz
    unfold centeredMonomial
    fun_prop
  let D := MeromorphicOn.divisor (centeredMonomial c k) (closedBall 0 r)
  have hcenter : D 0=(k:ℤ) := by
    have ha := hHol 0 (mem_closedBall_self hr.le)
    have ho : analyticOrderAt (centeredMonomial c k) 0=(k:ℕ∞) := by
      apply ha.analyticOrderAt_eq_natCast.mpr
      refine ⟨fun _=>c,analyticAt_const,hc,?_⟩
      filter_upwards [] with z
      simp [centeredMonomial,smul_eq_mul,mul_comm]
    rw [show D 0=MeromorphicOn.divisor (centeredMonomial c k) (closedBall 0 r) 0 from rfl,
      MeromorphicOn.divisor_apply hHol.meromorphicOn (mem_closedBall_self hr.le),
      ha.meromorphicOrderAt_eq,ho]
    simp
  have hother : ∀ z : ℂ, z≠0 → D z=0 := by
    intro z hz
    by_cases hz' : z∈closedBall (0:ℂ) r
    · have hne : centeredMonomial c k z≠0 := mul_ne_zero hc (pow_ne_zero _ hz)
      have ha := hHol z hz'
      change MeromorphicOn.divisor (centeredMonomial c k) (closedBall 0 r) z=0
      rw [MeromorphicOn.divisor_apply hHol.meromorphicOn hz',ha.meromorphicOrderAt_eq,
        ha.analyticOrderAt_eq_zero.mpr hne]
      simp
    · simp [D,hz']
  unfold diskAnalyticZeroCount
  change ∑ᶠ z, D z=_
  rw [finsum_eq_sum_of_support_subset D (s:={0})]
  · simpa using hcenter
  · intro z hz
    by_contra hn
    exact hz (hother z (by simpa using hn))

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem entire_disk_comparison {P Q : ℂ→ℂ} (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    {r : ℝ} (hr : 0<r) (hstrict : ∀ z∈sphere (0:ℂ) r, ‖P z-Q z‖<‖Q z‖) :
    (∀ z∈sphere (0:ℂ) r, P z≠0) ∧
      diskAnalyticZeroCount P 0 r=diskAnalyticZeroCount Q 0 r := by
  have ht : roucheLinearHomotopy Q (P-Q) 1=P := by
    funext z
    simp [roucheLinearHomotopy,Pi.sub_apply]
  have hs : ∀ z∈sphere (0:ℂ) r, ‖(P-Q) z‖<‖Q z‖ := hstrict
  have hnon := rouche_homotopy_boundary_nonzero (t:=1) (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hs
  rw [ht] at hnon
  have hcount := rouche_disk_homotopy_count isOpen_univ hQ.differentiableOn
    (hP.sub hQ).differentiableOn hr (subset_univ _) hs 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨hnon,by simpa [ht] using hcount⟩

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem three_disk_polynomial_entire : Differentiable ℂ roucheThreeDiskPolynomial := by
  unfold roucheThreeDiskPolynomial
  fun_prop

private theorem monomial_entire (c : ℂ) (k : ℕ) : Differentiable ℂ (centeredMonomial c k) := by
  unfold centeredMonomial
  fun_prop

private theorem sphere_zero_norm {r : ℝ} {z : ℂ} (hz : z∈sphere (0:ℂ) r) : ‖z‖=r := by
  simpa [dist_zero_right] using mem_sphere.mp hz

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem three_disk_polynomial_strict_comparisons :
    (∀ z∈sphere (0:ℂ) (1/3), ‖roucheThreeDiskPolynomial z-centeredMonomial 1 0 z‖<‖centeredMonomial 1 0 z‖) ∧
    (∀ z∈sphere (0:ℂ) 1, ‖roucheThreeDiskPolynomial z-centeredMonomial 5 2 z‖<‖centeredMonomial 5 2 z‖) ∧
    (∀ z∈sphere (0:ℂ) 2, ‖roucheThreeDiskPolynomial z-centeredMonomial 1 5 z‖<‖centeredMonomial 1 5 z‖) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hn := sphere_zero_norm hz
    have he : roucheThreeDiskPolynomial z-centeredMonomial 1 0 z=z^5+5*z^2 := by
      simp [roucheThreeDiskPolynomial,centeredMonomial]
    rw [he]
    calc
      ‖z^5+5*z^2‖≤‖z^5‖+‖5*z^2‖ := norm_add_le _ _
      _ < ‖centeredMonomial 1 0 z‖ := by
        rw [norm_pow,norm_mul,norm_pow,hn]
        norm_num [centeredMonomial,Complex.norm_ofNat]
  · intro z hz
    have hn := sphere_zero_norm hz
    have he : roucheThreeDiskPolynomial z-centeredMonomial 5 2 z=z^5+1 := by
      unfold roucheThreeDiskPolynomial centeredMonomial; ring
    rw [he]
    calc
      ‖z^5+1‖≤‖z^5‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ < ‖centeredMonomial 5 2 z‖ := by
        norm_num [centeredMonomial,norm_pow,norm_mul,hn,Complex.norm_ofNat]
  · intro z hz
    have hn := sphere_zero_norm hz
    have he : roucheThreeDiskPolynomial z-centeredMonomial 1 5 z=5*z^2+1 := by
      unfold roucheThreeDiskPolynomial centeredMonomial; ring
    rw [he]
    calc
      ‖5*z^2+1‖≤‖5*z^2‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ < ‖centeredMonomial 1 5 z‖ := by
        norm_num [centeredMonomial,norm_mul,norm_pow,hn,Complex.norm_ofNat]

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem three_disk_polynomial_counts :
    (∀ z∈sphere (0:ℂ) (1/3), roucheThreeDiskPolynomial z≠0) ∧
    (∀ z∈sphere (0:ℂ) 1, roucheThreeDiskPolynomial z≠0) ∧
    (∀ z∈sphere (0:ℂ) 2, roucheThreeDiskPolynomial z≠0) ∧
    diskAnalyticZeroCount roucheThreeDiskPolynomial 0 (1/3)=0 ∧
    diskAnalyticZeroCount roucheThreeDiskPolynomial 0 1=2 ∧
    diskAnalyticZeroCount roucheThreeDiskPolynomial 0 2=5 := by
  have h := three_disk_polynomial_strict_comparisons
  have h1 := entire_disk_comparison three_disk_polynomial_entire (monomial_entire 1 0) (by norm_num) h.1
  have h2 := entire_disk_comparison three_disk_polynomial_entire (monomial_entire 5 2) (by norm_num) h.2.1
  have h3 := entire_disk_comparison three_disk_polynomial_entire (monomial_entire 1 5) (by norm_num) h.2.2
  exact ⟨h1.1,h2.1,h3.1,h1.2.trans (centeredMonomial_disk_count (by norm_num) 0 (by norm_num)),
    h2.2.trans (centeredMonomial_disk_count (by norm_num) 2 (by norm_num)),
    h3.2.trans (centeredMonomial_disk_count (by norm_num) 5 (by norm_num))⟩

/-- Math Workspace anchor: h-b957fad4b520c146 -/
def actualDiskOrderSum (f : ℂ→ℂ) (r : ℝ) : ℤ :=
  ∑ᶠ z, if ‖z‖<r ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0

/-- Math Workspace anchor: h-b957fad4b520c146 -/
def actualAnnulusOrderSum (f : ℂ→ℂ) (r R : ℝ) : ℤ :=
  ∑ᶠ z, if r<‖z‖ ∧ ‖z‖<R ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem actual_disk_count_eq_order_sum {f : ℂ→ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hr : 0<r) (hbound : ∀ z∈sphere (0:ℂ) r, f z≠0) :
    {z : ℂ | ‖z‖<r ∧ f z=0}.Finite ∧
    diskAnalyticZeroCount f 0 r=actualDiskOrderSum f r := by
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty.mpr hr.le : (sphere (0:ℂ) r).Nonempty)
  have hne : ¬EqOn f 0 univ := fun he=>hbound z hz (he trivial)
  have hh := disk_zero_set_finite_of_boundary isOpen_univ isConnected_univ hf.differentiableOn hne
    (subset_univ _) hbound
  simpa [actualDiskOrderSum,mem_ball_zero_iff] using hh

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem actual_annulus_count_difference {f : ℂ→ℂ} (hf : Differentiable ℂ f) {r R : ℝ}
    (hr : 0<r) (hrR : r<R)
    (hb : ∀ z∈sphere (0:ℂ) r, f z≠0)
    (hB : ∀ z∈sphere (0:ℂ) R, f z≠0) :
    {z : ℂ | r<‖z‖ ∧ ‖z‖<R ∧ f z=0}.Finite ∧
    actualAnnulusOrderSum f r R=actualDiskOrderSum f R-actualDiskOrderSum f r := by
  classical
  have hfinite := (actual_disk_count_eq_order_sum hf (hr.trans hrR) hB).1
  have ha : {z : ℂ | r<‖z‖ ∧ ‖z‖<R ∧ f z=0}.Finite := hfinite.subset (fun _ hz=>hz.2)
  refine ⟨ha,?_⟩
  let S := hfinite.toFinset
  have hsub (t : ℝ) (ht : t≤R) :
      (fun z : ℂ=>if ‖z‖<t ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0).support⊆S := by
    intro z hz
    apply (Set.Finite.mem_toFinset hfinite).mpr
    by_contra hn
    apply hz
    simp only [mem_setOf_eq] at hn
    change (if ‖z‖<t ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0)=0
    rw [if_neg (fun he=>hn ⟨he.1.trans_le ht,he.2⟩)]
  have hasub :
      (fun z : ℂ=>if r<‖z‖ ∧ ‖z‖<R ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0).support⊆S := by
    intro z hz
    apply (Set.Finite.mem_toFinset hfinite).mpr
    by_contra hn
    apply hz
    change (if r<‖z‖ ∧ ‖z‖<R ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0)=0
    rw [if_neg (fun he=>hn he.2)]
  unfold actualAnnulusOrderSum actualDiskOrderSum
  rw [finsum_eq_sum_of_support_subset _ hasub,finsum_eq_sum_of_support_subset _ (hsub R le_rfl),
    finsum_eq_sum_of_support_subset _ (hsub r hrR.le),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hzero : f z=0
  · by_cases hsmall : ‖z‖<r
    · simp [hzero,hsmall,hsmall.trans hrR,not_lt_of_ge hsmall.le]
    · have hlarge : r<‖z‖ := by
        refine lt_of_le_of_ne (le_of_not_gt hsmall) ?_
        intro he
        exact hb z (mem_sphere.mpr (by simpa [dist_zero_right] using he.symm)) hzero
      simp [hzero,hsmall,hlarge]
  · simp [hzero]

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem three_disk_polynomial_actual_order_counts :
    actualDiskOrderSum roucheThreeDiskPolynomial (1/3)=0 ∧
    actualDiskOrderSum roucheThreeDiskPolynomial 1=2 ∧
    actualDiskOrderSum roucheThreeDiskPolynomial 2=5 ∧
    actualAnnulusOrderSum roucheThreeDiskPolynomial (1/3) 1=2 ∧
    actualAnnulusOrderSum roucheThreeDiskPolynomial 1 2=3 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := three_disk_polynomial_counts
  have hh1 := (actual_disk_count_eq_order_sum three_disk_polynomial_entire (by norm_num) h1).2
  have hh2 := (actual_disk_count_eq_order_sum three_disk_polynomial_entire (by norm_num) h2).2
  have hh3 := (actual_disk_count_eq_order_sum three_disk_polynomial_entire (by norm_num) h3).2
  have e1 := hh1.symm.trans h4
  have e2 := hh2.symm.trans h5
  have e3 := hh3.symm.trans h6
  refine ⟨e1,e2,e3,?_,?_⟩
  · rw [(actual_annulus_count_difference three_disk_polynomial_entire (by norm_num) (by norm_num) h1 h2).2,e1,e2]
    norm_num
  · rw [(actual_annulus_count_difference three_disk_polynomial_entire (by norm_num) (by norm_num) h2 h3).2,e2,e3]
    norm_num

/-- Math Workspace anchor: h-b957fad4b520c146 -/
theorem three_disk_highest_degree_not_dominant_at_one :
    ‖(1:ℂ)^5‖=1 ∧ ‖5*(1:ℂ)^2+1‖=6 := by
  norm_num [Complex.norm_ofNat]

end
end MathLibrary.ComplexAnalysis
