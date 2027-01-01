import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 : Type*} [RCLike 𝕜]
local notation "L₁" => lp (fun _ : ℕ=>𝕜) 1
local notation "L∞" => lp (fun _ : ℕ=>𝕜) ∞

theorem weakstar_l1_norm (x : L₁) : ‖x‖=∑' k : ℕ,‖x k‖ := by
  simpa only [ENNReal.toReal_one,Real.rpow_one,div_one] using
    (lp.norm_eq_tsum_rpow (p:=1) (by simp) x)

theorem weakstar_l1_summable (x : L₁) : Summable (fun k : ℕ=>‖x k‖) := by
  simpa only [ENNReal.toReal_one,Real.rpow_one] using
    (lp.memℓp x).summable (by simp : 0<(1:ℝ≥0∞).toReal)

theorem weakstar_pair_summable (g : L∞) (x : L₁) : Summable (fun k : ℕ=>‖g k*x k‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ ((weakstar_l1_summable x).mul_left ‖g‖)
  intro k; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero g k) (norm_nonneg _)

/-- Genuine continuous linear functional from a bounded sequence and its absolutely convergent sum. -/
def weakstar_linf_functional (g : L∞) : L₁ →L[𝕜] 𝕜 :=
  ({ toFun := fun x=>∑' k : ℕ,g k*x k
     map_add' := by
       intro x y
       change (∑' k : ℕ,g k*(x k+y k))=(∑' k : ℕ,g k*x k)+∑' k : ℕ,g k*y k
       simp only [mul_add]
       exact (weakstar_pair_summable g x).of_norm.tsum_add (weakstar_pair_summable g y).of_norm
     map_smul' := by
       intro c x
       change (∑' k : ℕ,g k*(c*x k))=c*∑' k : ℕ,g k*x k
       simp_rw [←mul_assoc,mul_comm (g _) c,mul_assoc,tsum_mul_left] } : L₁ →ₗ[𝕜] 𝕜).mkContinuous ‖g‖
    (fun x=>by
      change ‖∑' k : ℕ,g k*x k‖≤‖g‖*‖x‖
      rw [weakstar_l1_norm x,←tsum_mul_left]
      exact (norm_tsum_le_tsum_norm (weakstar_pair_summable g x)).trans
        ((weakstar_pair_summable g x).tsum_le_tsum
          (fun k=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero g k) (norm_nonneg _))
          ((weakstar_l1_summable x).mul_left ‖g‖)))

theorem weakstar_linf_functional_apply (g : L∞) (x : L₁) :
    weakstar_linf_functional g x=∑' k : ℕ,g k*x k := rfl

theorem weakstar_linf_functional_single (g : L∞) (k : ℕ) :
    weakstar_linf_functional g (lp.single 1 k 1)=g k := by
  rw [weakstar_linf_functional_apply,tsum_eq_single k]
  · rw [lp.single_apply_self,mul_one]
  · intro j hj; rw [lp.single_apply_ne _ _ _ hj,mul_zero]

theorem weakstar_linf_functional_norm (g : L∞) : ‖weakstar_linf_functional g‖=‖g‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [weakstar_linf_functional_apply,weakstar_l1_norm x,←tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (weakstar_pair_summable g x)).trans
      ((weakstar_pair_summable g x).tsum_le_tsum
        (fun k=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero g k) (norm_nonneg _))
        ((weakstar_l1_summable x).mul_left ‖g‖))
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro k
    have hb := (weakstar_linf_functional g).le_opNorm (lp.single 1 k (1:𝕜))
    rw [weakstar_linf_functional_single,lp.norm_single (by norm_num),norm_one,mul_one] at hb
    exact hb

def weakstar_linf_coeff (f : L₁ →L[𝕜] 𝕜) : L∞ :=
  ⟨fun k=>f (lp.single 1 k 1),memℓp_infty ⟨‖f‖,fun y ⟨k,hk⟩=>by
    rw [←hk]
    have h := f.le_opNorm (lp.single 1 k (1:𝕜))
    simpa [lp.norm_single (by norm_num : 0<(1:ℝ≥0∞))] using h⟩⟩

theorem weakstar_linf_coeff_apply (f : L₁ →L[𝕜] 𝕜) (k : ℕ) :
    weakstar_linf_coeff f k=f (lp.single 1 k 1) := rfl

theorem weakstar_linf_dual_identification (f : L₁ →L[𝕜] 𝕜) :
    weakstar_linf_functional (weakstar_linf_coeff f)=f := by
  apply ContinuousLinearMap.ext
  intro x
  rw [weakstar_linf_functional_apply]
  have h := f.hasSum (lp.hasSum_single (by norm_num : (1:ℝ≥0∞)≠⊤) x)
  have he (k : ℕ) : f (lp.single 1 k (x k))=weakstar_linf_coeff f k*x k := by
    have h' : lp.single (E:=fun _ : ℕ=>𝕜) 1 k (x k)=x k • lp.single (E:=fun _ : ℕ=>𝕜) 1 k (1:𝕜) := by rw [←lp.single_smul,smul_eq_mul,mul_one]
    rw [h',map_smul,smul_eq_mul,weakstar_linf_coeff_apply,mul_comm]
  simp_rw [he] at h
  exact h.tsum_eq

theorem weakstar_linf_dual_injective : Function.Injective (weakstar_linf_functional (𝕜:=𝕜)) := by
  intro g h hh
  apply lp.ext; funext k
  rw [←weakstar_linf_functional_single g k,←weakstar_linf_functional_single h k,hh]

/-- Dominated convergence of genuine weak-star evaluation on the actual ℓ¹ predual. -/
theorem weakstar_linf_coordinate_convergence (g : ℕ→L∞) (h : L∞) (M : ℝ)
    (hM : ∀ n,‖g n‖≤M) (hc : ∀ k,Tendsto (fun n=>g n k) atTop (𝓝 (h k))) :
    ‖h‖≤M ∧ Tendsto (fun n=>StrongDual.toWeakDual (weakstar_linf_functional (g n))) atTop
      (𝓝 (StrongDual.toWeakDual (weakstar_linf_functional h))) := by
  have hbound (k : ℕ) : ‖h k‖≤M :=
    le_of_tendsto (hc k).norm (Eventually.of_forall fun n=>(lp.norm_apply_le_norm ENNReal.top_ne_zero (g n) k).trans (hM n))
  refine ⟨lp.norm_le_of_forall_le' M hbound,?_⟩
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  intro x
  change Tendsto (fun n=>weakstar_linf_functional (g n) x) atTop (𝓝 (weakstar_linf_functional h x))
  simp only [weakstar_linf_functional_apply]
  apply tendsto_tsum_of_dominated_convergence ((weakstar_l1_summable x).mul_left M)
  · intro k; exact (hc k).mul tendsto_const_nhds
  · exact Eventually.of_forall fun n k=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((lp.norm_apply_le_norm ENNReal.top_ne_zero (g n) k).trans (hM n)) (norm_nonneg _)

def weakstar_linf_blowup (n : ℕ) : L∞ := lp.single ∞ n ((2:𝕜)^n)

def weakstar_linf_geometric : L₁ := by
  refine ⟨fun n=>(1/2:𝕜)^n,memℓp_gen ?_⟩
  have hs := summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)
  simpa only [ENNReal.toReal_one,Real.rpow_one,norm_pow,norm_div,norm_one,RCLike.norm_ofNat] using hs

theorem weakstar_linf_blowup_coord (k : ℕ) : Tendsto (fun n=>weakstar_linf_blowup (𝕜:=𝕜) n k) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  symm
  exact lp.single_apply_ne _ _ _ hn.ne

theorem weakstar_linf_blowup_reading (n : ℕ) :
    weakstar_linf_functional (weakstar_linf_blowup (𝕜:=𝕜) n) weakstar_linf_geometric=1 := by
  rw [weakstar_linf_functional_apply,tsum_eq_single n]
  · rw [weakstar_linf_blowup,lp.single_apply_self]
    change (2:𝕜)^n*(1/2:𝕜)^n=1
    rw [←mul_pow]
    norm_num
  · intro j hj
    rw [weakstar_linf_blowup,lp.single_apply_ne _ _ _ hj,zero_mul]

theorem weakstar_linf_blowup_norm (n : ℕ) : ‖weakstar_linf_blowup (𝕜:=𝕜) n‖=(2:ℝ)^n := by
  rw [weakstar_linf_blowup,lp.norm_single (by simp),norm_pow,RCLike.norm_ofNat]

theorem weakstar_linf_blowup_not_weakstar : ¬ Tendsto
    (fun n=>StrongDual.toWeakDual (weakstar_linf_functional (weakstar_linf_blowup (𝕜:=𝕜) n))) atTop
      (𝓝 (0:WeakDual 𝕜 L₁)) := by
  intro h
  have hd := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp h) (weakstar_linf_geometric (𝕜:=𝕜))
  change Tendsto (fun n=>weakstar_linf_functional (weakstar_linf_blowup (𝕜:=𝕜) n) weakstar_linf_geometric) atTop (𝓝 (0:𝕜)) at hd
  simp only [weakstar_linf_blowup_reading] at hd
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hd)
end MathLibrary.FunctionalAnalysis
