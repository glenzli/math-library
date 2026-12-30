import MathLibrary.ComplexAnalysis.HurwitzMultiplicityStability
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Sequences

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function Classical
open scoped Topology
noncomputable section

/-- Math Workspace anchor: h-d175aeab73a87854 -/
def roucheLinearHomotopy (f g : ℂ→ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  f z+(t:ℂ)*g z

/-- Math Workspace anchor: h-d175aeab73a87854 -/
theorem rouche_homotopy_boundary_nonzero {f g : ℂ→ℂ} {a : ℂ} {r t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hstrict : ∀ z∈sphere a r, ‖g z‖<‖f z‖) :
    ∀ z∈sphere a r, roucheLinearHomotopy f g t z≠0 := by
  intro z hz he
  have heq : f z= -((t:ℂ)*g z) := eq_neg_of_add_eq_zero_left he
  have hh := congrArg norm heq
  rw [norm_neg,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] at hh
  have hle : t*‖g z‖≤‖g z‖ := by
    calc
      t*‖g z‖≤1*‖g z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = _ := one_mul _
  linarith [hstrict z hz]

/-- Math Workspace anchor: h-d175aeab73a87854 -/
theorem rouche_homotopy_holomorphic {U : Set ℂ} {f g : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (t : ℝ) :
    DifferentiableOn ℂ (roucheLinearHomotopy f g t) U :=
  hf.add (hg.const_mul _)

/-- Math Workspace anchor: h-d175aeab73a87854 -/
theorem rouche_homotopy_locally_uniform {U : Set ℂ} {f g : ℂ→ℂ}
    (hU : IsOpen U) (hg : ContinuousOn g U) {T : ℕ→ℝ} {t : ℝ}
    (ht : Tendsto T atTop (𝓝 t)) :
    TendstoLocallyUniformlyOn (fun n=>roucheLinearHomotopy f g (T n)) (roucheLinearHomotopy f g t) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hg.mono hKU)
  let M := max B 0
  have hM : 0≤M := le_max_right _ _
  have hbound : ∀ z∈K, ‖g z‖≤M := fun z hz=>(hB z hz).trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0<ε/(M+1) := div_pos hε (by linarith)
  filter_upwards [(Metric.tendsto_nhds.mp ht) (ε/(M+1)) hδ] with n hn
  intro z hz
  have heq : dist (roucheLinearHomotopy f g t z) (roucheLinearHomotopy f g (T n) z)=
      dist t (T n)*‖g z‖ := by
    rw [dist_eq_norm,Real.dist_eq,roucheLinearHomotopy,roucheLinearHomotopy,
      show f z+(t:ℂ)*g z-(f z+(T n:ℂ)*g z)=((t:ℂ)-(T n:ℂ))*g z by ring,
      norm_mul,← ofReal_sub,norm_real,Real.norm_eq_abs]
  rw [heq]
  rw [dist_comm] at hn
  calc
    dist t (T n)*‖g z‖≤dist t (T n)*M := mul_le_mul_of_nonneg_left (hbound z hz) dist_nonneg
    _ ≤ dist t (T n)*(M+1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ < ε := (lt_div_iff₀ (by linarith : 0<M+1)).mp hn

/-- Math Workspace anchor: h-d175aeab73a87854 -/
theorem rouche_disk_homotopy_count {U : Set ℂ} {f g : ℂ→ℂ} {a : ℂ} {r : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hr : 0<r) (hsub : closedBall a r⊆U)
    (hstrict : ∀ z∈sphere a r, ‖g z‖<‖f z‖) :
    ∀ t∈Icc (0:ℝ) 1, diskAnalyticZeroCount (roucheLinearHomotopy f g t) a r=diskAnalyticZeroCount f a r := by
  obtain ⟨δ,hδ,hδU⟩ := (isCompact_closedBall a r).exists_cthickening_subset_open hU hsub
  rw [cthickening_closedBall hδ.le hr.le] at hδU
  let V := ball a (δ+r)
  have hV : IsOpen V := isOpen_ball
  have hVC : IsConnected V := (convex_ball a (δ+r)).isConnected ⟨a,mem_ball_self (by positivity)⟩
  have hVU : V⊆U := ball_subset_closedBall.trans hδU
  have hBV : closedBall a r⊆V := closedBall_subset_ball (by linarith)
  let I := Icc (0:ℝ) 1
  let cnt : I→ℤ := fun t=>diskAnalyticZeroCount (roucheLinearHomotopy f g t) a r
  have hcnt : Continuous cnt := SeqContinuous.continuous (by
    intro T t ht
    have hTR : Tendsto (fun n=>((T n:I):ℝ)) atTop (𝓝 (t:ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ht
    have hloc := rouche_homotopy_locally_uniform (f:=f) hV (hg.continuousOn.mono hVU) hTR
    have h := (hurwitz_disk_multiplicity_stability hV hVC
      (fun n=>rouche_homotopy_holomorphic (hf.mono hVU) (hg.mono hVU) (T n:I)) hloc hr hBV
      (rouche_homotopy_boundary_nonzero t.property hstrict)).2
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [h] with n hn
    exact hn.2)
  letI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  let t0 : I := ⟨0,by constructor <;> norm_num⟩
  intro t ht
  have he := PreconnectedSpace.constant inferInstance hcnt (x:=⟨t,ht⟩) (y:=t0)
  change diskAnalyticZeroCount (roucheLinearHomotopy f g t) a r=
    diskAnalyticZeroCount (roucheLinearHomotopy f g 0) a r at he
  have hzero : roucheLinearHomotopy f g 0=f := by funext z; simp [roucheLinearHomotopy]
  simpa [hzero] using he

/-- Math Workspace anchor: h-d175aeab73a87854 -/
theorem rouche_disk_actual_zero_count {U : Set ℂ} {f g : ℂ→ℂ} {a : ℂ} {r : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hr : 0<r) (hsub : closedBall a r⊆U)
    (hstrict : ∀ z∈sphere a r, ‖g z‖<‖f z‖) :
    (∀ z∈sphere a r, f z≠0 ∧ (f+g) z≠0) ∧
      {z∈ball a r | f z=0}.Finite ∧ {z∈ball a r | (f+g) z=0}.Finite ∧
      (∑ᶠ z, if z∈ball a r ∧ (f+g) z=0 then (analyticOrderNatAt (f+g) z:ℤ) else 0)=
      (∑ᶠ z, if z∈ball a r ∧ f z=0 then (analyticOrderNatAt f z:ℤ) else 0) := by
  obtain ⟨δ,hδ,hδU⟩ := (isCompact_closedBall a r).exists_cthickening_subset_open hU hsub
  rw [cthickening_closedBall hδ.le hr.le] at hδU
  let V := ball a (δ+r)
  have hV : IsOpen V := isOpen_ball
  have hVC : IsConnected V := (convex_ball a (δ+r)).isConnected ⟨a,mem_ball_self (by positivity)⟩
  have hVU : V⊆U := ball_subset_closedBall.trans hδU
  have hBV : closedBall a r⊆V := closedBall_subset_ball (by linarith)
  have hbf : ∀ z∈sphere a r, f z≠0 := by
    intro z hz he
    have h := hstrict z hz
    rw [he,norm_zero] at h
    exact (not_lt_of_ge (norm_nonneg _)) h
  have h1 : roucheLinearHomotopy f g 1=f+g := by funext z; simp [roucheLinearHomotopy,Pi.add_apply]
  have hbg : ∀ z∈sphere a r, (f+g) z≠0 := by
    rw [← h1]
    exact rouche_homotopy_boundary_nonzero (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hstrict
  obtain ⟨w,hw⟩ := (NormedSpace.sphere_nonempty.mpr hr.le : (sphere a r).Nonempty)
  have hwV := hBV (sphere_subset_closedBall hw)
  obtain ⟨hfinf,hcf⟩ := disk_zero_set_finite_of_boundary hV hVC (hf.mono hVU)
    (fun he=>hbf w hw (he hwV)) hBV hbf
  obtain ⟨hfing,hcg⟩ := disk_zero_set_finite_of_boundary hV hVC ((hf.add hg).mono hVU)
    (fun he=>hbg w hw (he hwV)) hBV hbg
  have he := rouche_disk_homotopy_count hU hf hg hr hsub hstrict 1 ⟨zero_le_one,le_rfl⟩
  rw [h1] at he
  exact ⟨fun z hz=>⟨hbf z hz,hbg z hz⟩,hfinf,hfing,hcg.symm.trans (he.trans hcf)⟩

end
end MathLibrary.ComplexAnalysis
