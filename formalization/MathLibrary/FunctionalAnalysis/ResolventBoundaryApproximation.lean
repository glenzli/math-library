-- Exercise 15.3: distance to actual spectrum and boundary unit residuals.
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace MathLibrary.FunctionalAnalysis
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
local notation "Op" => X →L[ℂ] X

omit [CompleteSpace X] [Nontrivial X] in
theorem boundaryResolvent_inverse_left (T:Op) (μ:ℂ) (hμ:μ∈resolventSet ℂ T) :
    (algebraMap ℂ Op μ-T)*resolvent T μ=1 := by
  rw [spectrum.resolvent_eq hμ]
  simpa only [hμ.unit_spec] using Units.mul_inv hμ.unit

omit [CompleteSpace X] in
theorem boundaryResolvent_norm_pos (T:Op) (μ:ℂ) (hμ:μ∈resolventSet ℂ T) :
    0<‖resolvent T μ‖ :=
  norm_pos_iff.mpr ((spectrum.isUnit_resolvent.mp hμ).ne_zero)

omit [Nontrivial X] in
/-- The full inverse norm controls the actual distance to each spectral point. -/
theorem boundaryResolvent_spectral_dist (T:Op) (μ ν:ℂ)
    (hμ:μ∈resolventSet ℂ T) (hν:ν∈spectrum ℂ T) :
    1 ≤ dist μ ν*‖resolvent T μ‖ := by
  by_contra! h
  let A:Op := algebraMap ℂ Op μ-T
  let R:Op := resolvent T μ
  have hA : IsUnit A := spectrum.mem_resolventSet_iff.mp hμ
  have hAR : A*R=1 := boundaryResolvent_inverse_left T μ hμ
  have hn : ‖(μ-ν) • R‖<1 := by
    rw [norm_smul,←dist_eq_norm]
    exact h
  have hB : IsUnit (1-(μ-ν) • R) := isUnit_one_sub_of_norm_lt_one hn
  have he : A*(1-(μ-ν) • R)=algebraMap ℂ Op ν-T := by
    rw [mul_sub,mul_one,mul_smul_comm,hAR,←Algebra.algebraMap_eq_smul_one]
    dsimp [A]
    rw [map_sub]
    abel
  rw [spectrum.mem_iff] at hν
  exact hν (he ▸ hA.mul hB)

theorem boundaryResolvent_norm_lower (T:Op) (μ:ℂ) (hμ:μ∈resolventSet ℂ T) :
    1/Metric.infDist μ (spectrum ℂ T)≤‖resolvent T μ‖ := by
  have hn := spectrum.nonempty T
  have hR := boundaryResolvent_norm_pos T μ hμ
  have hd : 1/‖resolvent T μ‖ ≤ Metric.infDist μ (spectrum ℂ T) := by
    apply (Metric.le_infDist hn).mpr
    intro ν hν
    exact (div_le_iff₀ hR).mpr (by simpa [mul_comm] using boundaryResolvent_spectral_dist T μ ν hμ hν)
  have hp : 0<Metric.infDist μ (spectrum ℂ T) :=
    (by positivity : 0<1/‖resolvent T μ‖).trans_le hd
  apply (div_le_iff₀ hp).mpr
  have h := (div_le_iff₀ hR).mp hd
  simpa [mul_comm] using h

omit [CompleteSpace X] [Nontrivial X] in
/-- Exact standard operator-norm near-attainment on the actual unit sphere. -/
theorem boundaryResolvent_half_norm (R:Op) (hR:0<‖R‖) :
    ∃ y:X,‖y‖=1 ∧ ‖R‖/2<‖R y‖ := by
  have hp : (‖R‖₊/2:ℝ≥0)<‖R‖₊ := by
    exact (div_lt_iff₀ (by norm_num)).2 (by exact_mod_cast (show ‖R‖<‖R‖*2 by linarith))
  obtain ⟨y,hy,hval⟩ := R.exists_nnnorm_eq_one_lt_apply_of_lt_opNNNorm hp
  exact ⟨y,by simpa using congrArg NNReal.toReal hy,by exact_mod_cast hval⟩

/-- For a spectral z and any resolvent μ, a unit vector with a quantified true
residual bounded by three times the distance is obtained using the real inverse. -/
theorem boundaryResolvent_unit_residual (T:Op) (z μ:ℂ)
    (hz:z∈spectrum ℂ T) (hμ:μ∈resolventSet ℂ T) :
    ∃ x:X,‖x‖=1 ∧ ‖(algebraMap ℂ Op z-T) x‖≤3*dist μ z := by
  let R:Op := resolvent T μ
  have hR : 0<‖R‖:=boundaryResolvent_norm_pos T μ hμ
  obtain ⟨y,hy,hval⟩:=boundaryResolvent_half_norm R hR
  have hv : 0<‖R y‖ := (by positivity : 0<‖R‖/2).trans hval
  let x:X := ((‖R y‖⁻¹:ℝ):ℂ) • R y
  have hx : ‖x‖=1 := by
    change ‖((‖R y‖⁻¹:ℝ):ℂ) • R y‖=1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  have hAy : (algebraMap ℂ Op μ-T) (R y)=y := by
    change ((algebraMap ℂ Op μ-T)*R) y=y
    rw [boundaryResolvent_inverse_left T μ hμ,ContinuousLinearMap.one_apply]
  have hAx : (algebraMap ℂ Op μ-T) x=((‖R y‖⁻¹:ℝ):ℂ) • y := by
    change (algebraMap ℂ Op μ-T) (((‖R y‖⁻¹:ℝ):ℂ) • R y)=((‖R y‖⁻¹:ℝ):ℂ) • y
    rw [map_smul,hAy]
  have hAxnorm : ‖(algebraMap ℂ Op μ-T) x‖=1/‖R y‖ := by
    rw [hAx,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),hy,mul_one,one_div]
  have hdist := boundaryResolvent_spectral_dist T μ z hμ hz
  change 1≤dist μ z*‖R‖ at hdist
  have hsmall : 1/‖R y‖≤2*dist μ z := by
    apply (div_le_iff₀ hv).mpr
    have hd : 0≤dist μ z := dist_nonneg
    have hmul := mul_le_mul_of_nonneg_left hval.le (by positivity : 0≤2*dist μ z)
    nlinarith [hmul,hdist]
  have he : (algebraMap ℂ Op z-T) x=(z-μ)•x+(algebraMap ℂ Op μ-T) x := by
    have hmap : algebraMap ℂ Op z-T=(z-μ)•(1:Op)+(algebraMap ℂ Op μ-T) := by
      rw [←Algebra.algebraMap_eq_smul_one,map_sub]
      abel
    rw [hmap]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  refine ⟨x,hx,?_⟩
  rw [he]
  calc
    ‖(z-μ)•x+(algebraMap ℂ Op μ-T) x‖ ≤ ‖(z-μ)•x‖+‖(algebraMap ℂ Op μ-T) x‖ := norm_add_le _ _
    _ = dist μ z+1/‖R y‖ := by rw [norm_smul,hx,mul_one,←dist_eq_norm,dist_comm z μ,hAxnorm]
    _ ≤ 3*dist μ z := by linarith

theorem boundaryResolvent_approximate (T:Op) (z:ℂ) (hz:z∈frontier (spectrum ℂ T)) :
    ∃ x:ℕ→X,(∀ n,‖x n‖=1) ∧
      Tendsto (fun n=>(algebraMap ℂ Op z-T) (x n)) atTop (𝓝 0) := by
  rw [frontier_eq_closure_inter_closure,(spectrum.isClosed T).closure_eq] at hz
  obtain ⟨μ,hμ,hlim⟩:=mem_closure_iff_seq_limit.mp hz.2
  have hm (n:ℕ) : μ n∈resolventSet ℂ T := by
    have h:=hμ n
    change ¬¬ μ n∈resolventSet ℂ T at h
    exact Classical.not_not.mp h
  choose x hnorm herr using fun n=>boundaryResolvent_unit_residual T z (μ n) hz.1 (hm n)
  refine ⟨x,hnorm,?_⟩
  apply squeeze_zero_norm herr
  have hdist : Tendsto (fun n=>dist (μ n) z) atTop (𝓝 0) := by
    simpa only [dist_self] using hlim.dist (tendsto_const_nhds (x:=z))
  simpa only [mul_zero] using (tendsto_const_nhds (x:=(3:ℝ))).mul hdist

theorem boundaryResolvent_exercise_15_3 (T:Op) :
    (∀ μ∈resolventSet ℂ T,1/Metric.infDist μ (spectrum ℂ T)≤‖resolvent T μ‖) ∧
    (∀ z∈frontier (spectrum ℂ T),
      ∃ x:ℕ→X,(∀ n,‖x n‖=1) ∧ Tendsto (fun n=>(algebraMap ℂ Op z-T) (x n)) atTop (𝓝 0)) :=
  ⟨boundaryResolvent_norm_lower T,boundaryResolvent_approximate T⟩
end MathLibrary.FunctionalAnalysis
