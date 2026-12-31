import MathLibrary.ComplexAnalysis.AnalyticContinuationHomotopy
import MathLibrary.ComplexAnalysis.SlitPlaneRadius

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-7ad649917f93111b -/
noncomputable def windingHalfValue (k : ℤ) (t : I) : ℂ :=
  exp ((k:ℂ)*((Real.pi:ℂ)*Complex.I)*((t:ℝ):ℂ))

/-- Math Workspace anchor: h-7ad649917f93111b -/
noncomputable def windingRootLoop (k : ℤ) (t : I) : ℂ :=
  exp (2*(k:ℂ)*((Real.pi:ℂ)*Complex.I)*((t:ℝ):ℂ))

/-- Math Workspace anchor: h-7ad649917f93111b -/
noncomputable def windingRootRepresentative (k : ℤ) (t : I) (z : ℂ) : ℂ :=
  windingHalfValue k t * slitPositiveSquareRoot (z/windingRootLoop k t)

private theorem half_cont (k : ℤ) : Continuous (windingHalfValue k) := by
  unfold windingHalfValue
  fun_prop

private theorem loop_cont (k : ℤ) : Continuous (windingRootLoop k) := by
  unfold windingRootLoop
  fun_prop

private theorem root_loop_ne (k : ℤ) (t : I) : windingRootLoop k t≠0 := exp_ne_zero _

private theorem root_loop_norm (k : ℤ) (t : I) : ‖windingRootLoop k t‖=1 := by
  unfold windingRootLoop
  rw [norm_exp]
  simp [mul_re,mul_im]

private theorem root_half_sq (k : ℤ) (t : I) : windingHalfValue k t ^2=windingRootLoop k t := by
  unfold windingHalfValue windingRootLoop
  rw [←exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem root_one : slitPositiveSquareRoot 1=1 := by simp [slitPositiveSquareRoot]

private theorem root_hd : DifferentiableOn ℂ slitPositiveSquareRoot slitPlane :=
  slit_square_biholomorphic.2.2.2.2

private theorem winding_ratio_slit (k : ℤ) (t : I) {z : ℂ}
    (hz : z∈ball (windingRootLoop k t) (1/2)) : z/windingRootLoop k t∈slitPlane := by
  apply ball_one_subset_slitPlane
  rw [mem_ball_iff_norm,show z/windingRootLoop k t-1=(z-windingRootLoop k t)/windingRootLoop k t by field_simp [root_loop_ne k t],norm_div,root_loop_norm,div_one]
  have hh := mem_ball_iff_norm.mp hz
  linarith

private theorem winding_disk_punctured (k : ℤ) (t : I) :
    ball (windingRootLoop k t) (1/2)⊆({0}ᶜ : Set ℂ) := by
  intro z hz he
  subst z
  have hh := mem_ball_iff_norm.mp hz
  rw [zero_sub,norm_neg,root_loop_norm] at hh
  norm_num at hh

private theorem winding_rep_holomorphic (k : ℤ) (t : I) :
    DifferentiableOn ℂ (windingRootRepresentative k t) (ball (windingRootLoop k t) (1/2)) := by
  intro z hz
  have hc := (root_hd.differentiableAt (isOpen_slitPlane.mem_nhds (winding_ratio_slit k t hz))).comp z (differentiableAt_id.div_const (windingRootLoop k t))
  exact (hc.const_mul (windingHalfValue k t)).differentiableWithinAt

private theorem winding_rep_sq (k : ℤ) (t : I) {z : ℂ}
    (hz : z∈ball (windingRootLoop k t) (1/2)) : windingRootRepresentative k t z ^2=z := by
  unfold windingRootRepresentative
  rw [mul_pow,root_half_sq,(slit_square_root_positive (winding_ratio_slit k t hz)).2]
  field_simp [root_loop_ne k t]

private theorem winding_rep_center (k : ℤ) (t : I) :
    windingRootRepresentative k t (windingRootLoop k t)=windingHalfValue k t := by
  rw [windingRootRepresentative,div_self (root_loop_ne k t),root_one,mul_one]

private theorem equals_of_square_eq_of_sum_ne {a b : ℂ} (h : a^2=b^2) (hne : a+b≠0) : a=b := by
  have hp : (a-b)*(a+b)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hne)

private theorem square_root_local_unique {z : ℂ} {f g : ℂ→ℂ}
    (hfc : ContinuousAt f z) (hgc : ContinuousAt g z)
    (hf : ∀ᶠ w in 𝓝 z,f w ^2=w) (hg : ∀ᶠ w in 𝓝 z,g w ^2=w)
    (he : f z=g z) (hne : f z≠0) :
    (f : Germ (𝓝 z) ℂ)=(g : Germ (𝓝 z) ℂ) := by
  have hsum : f z+g z≠0 := by
    rw [←he,←two_mul]
    exact mul_ne_zero (by norm_num) hne
  apply Germ.coe_eq.mpr
  filter_upwards [hf,hg,(hfc.add hgc).eventually_ne hsum] with w hwf hwg hwn
  exact equals_of_square_eq_of_sum_ne (hwf.trans hwg.symm) hwn

/-- Math Workspace anchor: h-7ad649917f93111b -/
theorem winding_root_initial_germ {f : ℂ→ℂ}
    (hf : ContinuousAt f 1) (hs : ∀ᶠ z in 𝓝 (1:ℂ), f z ^2=z) (h1 : f 1=1) :
    (f : Germ (𝓝 (1:ℂ)) ℂ)=(slitPositiveSquareRoot : Germ (𝓝 (1:ℂ)) ℂ) := by
  have hm : (1:ℂ)∈slitPlane := by simp
  apply square_root_local_unique hf
    (root_hd.differentiableAt (isOpen_slitPlane.mem_nhds hm)).continuousAt hs
  · filter_upwards [isOpen_slitPlane.mem_nhds hm] with z hz
    exact (slit_square_root_positive hz).2
  · rw [h1,root_one]
  · rw [h1]; exact one_ne_zero

/-- Math Workspace anchor: h-7ad649917f93111b -/
theorem winding_root_loop_endpoints (k : ℤ) : windingRootLoop k 0=1 ∧ windingRootLoop k 1=1 := by
  constructor
  · simp [windingRootLoop]
  · unfold windingRootLoop
    rw [show ((↑((1:I):ℝ)):ℂ)=1 by norm_num,mul_one]
    rw [show (2:ℂ)*(k:ℂ)*((Real.pi:ℂ)*Complex.I)=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring]
    exact exp_int_mul_two_pi_mul_I k

/-- Math Workspace anchor: h-7ad649917f93111b -/
theorem winding_root_actual_continuation (k : ℤ) :
    IsAnalyticContinuationAlong ({0}ᶜ : Set ℂ) (windingRootLoop k)
      (slitPositiveSquareRoot : Germ (𝓝 (windingRootLoop k 0)) ℂ)
      (fun t=>(windingRootRepresentative k t : Germ (𝓝 (windingRootLoop k t)) ℂ)) := by
  refine ⟨loop_cont k,fun t _=>root_loop_ne k t,?_,?_⟩
  · change (windingRootRepresentative k 0 : Germ (𝓝 (windingRootLoop k 0)) ℂ)=_
    congr 1
    funext z
    simp [windingRootRepresentative,windingHalfValue,windingRootLoop]
  · intro t
    let B := ball (windingRootLoop k t) (1/2)
    let v := windingRootRepresentative k t
    have htB : windingRootLoop k t∈B := mem_ball_self (by norm_num)
    have hv : DifferentiableOn ℂ v B := winding_rep_holomorphic k t
    have hvc := (hv.differentiableAt (isOpen_ball.mem_nhds htB)).continuousAt
    have hnearB : ∀ᶠ s in 𝓝 t,windingRootLoop k s∈B :=
      (loop_cont k).continuousAt.eventually_mem (isOpen_ball.mem_nhds htB)
    have hsum : v (windingRootLoop k t)+windingHalfValue k t≠0 := by
      rw [show v (windingRootLoop k t)=windingHalfValue k t from winding_rep_center k t,←two_mul]
      exact mul_ne_zero (by norm_num) (exp_ne_zero _)
    have hct : ContinuousAt (fun s:I=>v (windingRootLoop k s)+windingHalfValue k s) t :=
      (hvc.comp (loop_cont k).continuousAt).add (half_cont k).continuousAt
    have hnear := hnearB.and (hct.eventually_ne hsum)
    obtain ⟨J,hJ,hJo,htJ⟩ := _root_.mem_nhds_iff.mp (show {s:I|windingRootLoop k s∈B ∧ v (windingRootLoop k s)+windingHalfValue k s≠0}∈𝓝 t from hnear)
    refine ⟨windingRootLoop k t,1/2,v,J,by norm_num,winding_disk_punctured k t,hv,hJo,htJ,fun s hs=>(hJ hs).1,?_⟩
    intro s hs
    have hsB := (hJ hs).1
    have hsame : v (windingRootLoop k s)=windingHalfValue k s :=
      equals_of_square_eq_of_sum_ne ((winding_rep_sq k t hsB).trans (root_half_sq k s).symm) (hJ hs).2
    have hss : windingRootLoop k s∈ball (windingRootLoop k s) (1/2) := mem_ball_self (by norm_num)
    refine square_root_local_unique
      (((winding_rep_holomorphic k s).differentiableAt (isOpen_ball.mem_nhds hss)).continuousAt)
      ((hv.differentiableAt (isOpen_ball.mem_nhds hsB)).continuousAt) ?_ ?_ ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds hss] with z hz
      exact winding_rep_sq k s hz
    · filter_upwards [isOpen_ball.mem_nhds hsB] with z hz
      exact winding_rep_sq k t hz
    · exact (winding_rep_center k s).trans hsame.symm
    · rw [winding_rep_center]; exact exp_ne_zero _

/-- Math Workspace anchor: h-7ad649917f93111b -/
theorem winding_root_terminal_germ (k : ℤ) :
    transportComplexGerm (winding_root_loop_endpoints k).2
      (windingRootRepresentative k 1 : Germ (𝓝 (windingRootLoop k 1)) ℂ)=
      ((fun z=>((-1:ℂ)^k)*slitPositiveSquareRoot z) : Germ (𝓝 (1:ℂ)) ℂ) := by
  rw [transportComplexGerm_coe]
  congr 1
  funext z
  have he : windingHalfValue k 1=(-1:ℂ)^k := by
    unfold windingHalfValue
    rw [show ((↑((1:I):ℝ)):ℂ)=1 by norm_num,mul_one,exp_int_mul,exp_pi_mul_I]
  simp [windingRootRepresentative,he,(winding_root_loop_endpoints k).2]

/-- Math Workspace anchor: h-7ad649917f93111b -/
theorem winding_root_terminal_parity (k : ℤ) :
    windingHalfValue k 1 = if Even k then 1 else -1 := by
  unfold windingHalfValue
  rw [show ((↑((1:I):ℝ)):ℂ)=1 by norm_num,mul_one,exp_int_mul,exp_pi_mul_I,neg_one_zpow_eq_ite]

/-- Math Workspace anchor: h-7ad649917f93111b -/
theorem winding_root_global_slit_extension :
    DifferentiableOn ℂ slitPositiveSquareRoot slitPlane ∧ slitPositiveSquareRoot 1=1 ∧
      ∀ z∈slitPlane, slitPositiveSquareRoot z ^ 2=z ∧ 0<(slitPositiveSquareRoot z).re := by
  refine ⟨root_hd,root_one,fun z hz=>?_⟩
  have h := slit_square_root_positive hz
  exact ⟨h.2,h.1⟩

end MathLibrary.ComplexAnalysis
