import MathLibrary.ComplexAnalysis.RoucheDisk

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Function Classical
open scoped Topology
noncomputable section

/-- Math Workspace anchor: h-69c5fbfc10a37279 -/
theorem strict_norm_comparison_collar {f g : ℂ→ℂ} {a : ℂ} {R : ℝ}
    (hR : 0<R) (hf : ContinuousOn f (closedBall a R)) (hg : ContinuousOn g (closedBall a R))
    (hbound : ∀ z∈sphere a R, ‖g z‖<‖f z‖) :
    ∃ r, 0<r ∧ r<R ∧ ∀ z∈closedBall a R, r≤dist z a → ‖g z‖<‖f z‖ := by
  classical
  let Z := {z∈closedBall a R | ‖f z‖≤‖g z‖}
  have hZclosed : IsClosed Z := by
    have hh := (hf.norm.sub hg.norm).preimage_isClosed_of_isClosed isClosed_closedBall
      (isClosed_Iic (a:=0))
    convert hh using 1
    ext z
    simp [Z]
  have hZ : IsCompact Z := (isCompact_closedBall a R).of_isClosed_subset hZclosed (fun _ hz=>hz.1)
  by_cases hne : Z.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hZ.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
    have hzr : dist z a<R := by
      refine lt_of_le_of_ne (mem_closedBall.mp hz.1) ?_
      intro he
      exact (not_lt_of_ge hz.2) (hbound z (mem_sphere.mpr he))
    let r := (R+dist z a)/2
    have hr : 0<r := by dsimp [r]; linarith [dist_nonneg (x:=z) (y:=a)]
    have hrR : r<R := by dsimp [r]; linarith
    refine ⟨r,hr,hrR,?_⟩
    intro w hw hwr
    by_contra hh
    have hz' := hmax (show w∈Z from ⟨hw,not_lt.mp hh⟩)
    change dist w a≤dist z a at hz'
    dsimp [r] at hwr
    linarith
  · refine ⟨R/2,by positivity,by linarith,?_⟩
    intro z hz _
    by_contra hn
    exact hne ⟨z,hz,not_lt.mp hn⟩

/-- Math Workspace anchor: h-69c5fbfc10a37279 -/
theorem no_zero_of_strict_norm_comparison {f g : ℂ→ℂ} {z : ℂ}
    (h : ‖g z‖<‖f z‖) : f z≠0 ∧ (f+g) z≠0 := by
  constructor
  · intro hz
    rw [hz,norm_zero] at h
    exact (not_lt_of_ge (norm_nonneg _)) h
  · intro hz
    have h' : f z= -g z := eq_neg_of_add_eq_zero_left hz
    rw [h',norm_neg] at h
    exact (lt_irrefl _) h

/-- Math Workspace anchor: h-69c5fbfc10a37279 -/
theorem zero_sets_same_inside_collar {f : ℂ→ℂ} {a : ℂ} {r R : ℝ} (hrR : r<R)
    (hcollar : ∀ z∈closedBall a R, r≤dist z a → f z≠0) :
    {z∈ball a R | f z=0}={z∈ball a r | f z=0} := by
  ext z
  constructor
  · rintro ⟨hz,hzero⟩
    refine ⟨mem_ball.mpr ?_,hzero⟩
    by_contra hh
    exact hcollar z (ball_subset_closedBall hz) (not_lt.mp hh) hzero
  · rintro ⟨hz,hzero⟩
    exact ⟨ball_subset_ball hrR.le hz,hzero⟩

/-- Math Workspace anchor: h-69c5fbfc10a37279 -/
theorem zero_order_sum_same_inside_collar {f : ℂ→ℂ} {a : ℂ} {r R : ℝ} (hrR : r<R)
    (hcollar : ∀ z∈closedBall a R, r≤dist z a → f z≠0) :
    (∑ᶠ z, if z∈ball a R ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0)=
    (∑ᶠ z, if z∈ball a r ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0) := by
  have he := zero_sets_same_inside_collar hrR hcollar
  apply finsum_congr
  intro z
  have hiff : (z∈ball a R ∧ f z=0) ↔ (z∈ball a r ∧ f z=0) :=
    Set.ext_iff.mp he z
  by_cases hh : z∈ball a R ∧ f z=0
  · rw [if_pos hh,if_pos (hiff.mp hh)]
  · rw [if_neg hh,if_neg (mt hiff.mpr hh)]

/-- Math Workspace anchor: h-69c5fbfc10a37279 -/
theorem rouche_disk_continuous_boundary
    {f g : ℂ→ℂ} {a : ℂ} {R : ℝ} (hR : 0<R)
    (hf : ContinuousOn f (closedBall a R)) (hg : ContinuousOn g (closedBall a R))
    (hfd : DifferentiableOn ℂ f (ball a R)) (hgd : DifferentiableOn ℂ g (ball a R))
    (hbound : ∀ z∈sphere a R, ‖g z‖<‖f z‖) :
    {z∈ball a R | f z=0}.Finite ∧ {z∈ball a R | (f+g) z=0}.Finite ∧
      (∑ᶠ z, if z∈ball a R ∧ (f+g) z=0 then (analyticOrderNatAt (f+g) z:ℤ) else 0)=
      (∑ᶠ z, if z∈ball a R ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0) := by
  obtain ⟨r,hr,hrR,hcollar⟩ := strict_norm_comparison_collar hR hf hg hbound
  have hfc : ∀ z∈closedBall a R, r≤dist z a → f z≠0 := fun z hz hzr=>
    (no_zero_of_strict_norm_comparison (hcollar z hz hzr)).1
  have hfgc : ∀ z∈closedBall a R, r≤dist z a → (f+g) z≠0 := fun z hz hzr=>
    (no_zero_of_strict_norm_comparison (hcollar z hz hzr)).2
  have hstrict : ∀ z∈sphere a r, ‖g z‖<‖f z‖ := fun z hz=>
    hcollar z (closedBall_subset_closedBall hrR.le (sphere_subset_closedBall hz))
      (mem_sphere.mp hz).ge
  obtain ⟨_,hfinf,hfinfg,hcount⟩ :=
    rouche_disk_actual_zero_count isOpen_ball hfd hgd hr (closedBall_subset_ball hrR) hstrict
  rw [zero_sets_same_inside_collar hrR hfc,zero_sets_same_inside_collar hrR hfgc]
  rw [zero_order_sum_same_inside_collar hrR hfc,zero_order_sum_same_inside_collar hrR hfgc]
  exact ⟨hfinf,hfinfg,hcount⟩

end
end MathLibrary.ComplexAnalysis
