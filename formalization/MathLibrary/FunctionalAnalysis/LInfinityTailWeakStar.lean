import MathLibrary.FunctionalAnalysis.LInfinityWeakStarCoordinates
import Mathlib.Analysis.Normed.Module.HahnBanach

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "L₁" => lp (fun _ : ℕ => 𝕜) 1
local notation "L∞" => lp (fun _ : ℕ => 𝕜) ∞

/-- Actual tail indicator in the bounded sequence space. -/
def weakstar_tail_indicator (n : ℕ) : L∞ :=
  ⟨fun k => if n ≤ k then 1 else 0, memℓp_infty
    ⟨1, by
      rintro y ⟨k, rfl⟩
      change ‖(if n ≤ k then (1 : 𝕜) else 0)‖ ≤ 1
      split <;> simp⟩⟩

theorem weakstar_tail_indicator_apply (n k : ℕ) :
    weakstar_tail_indicator (𝕜:=𝕜) n k = if n ≤ k then 1 else 0 := rfl

theorem weakstar_tail_indicator_norm (n : ℕ) :
    ‖weakstar_tail_indicator (𝕜:=𝕜) n‖ = 1 := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le zero_le_one
    intro k
    rw [weakstar_tail_indicator_apply]
    split <;> simp
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (weakstar_tail_indicator (𝕜:=𝕜) n) n
    simpa [weakstar_tail_indicator_apply] using h

theorem weakstar_tail_coordinate_zero (k : ℕ) :
    Tendsto (fun n => weakstar_tail_indicator (𝕜:=𝕜) n k) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [weakstar_tail_indicator_apply, Nat.not_le_of_gt hn]

theorem weakstar_tail_sequence_one (n : ℕ) :
    Tendsto (fun k => weakstar_tail_indicator (𝕜:=𝕜) n k) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  simp [weakstar_tail_indicator_apply, hk]

/-- Genuine convergent bounded sequence subspace c of ℓ∞. -/
abbrev weakstar_convergent_subspace : Submodule 𝕜 L∞ where
  carrier := {a | ∃ z : 𝕜, Tendsto (fun k => a k) atTop (𝓝 z)}
  zero_mem' := ⟨0, by change Tendsto (fun _ : ℕ => (0 : 𝕜)) atTop (𝓝 0); exact tendsto_const_nhds⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by change Tendsto (fun k => a k + b k) atTop (𝓝 (x+y)); exact hx.add hy⟩
  smul_mem' := by
    rintro c a ⟨x,hx⟩
    exact ⟨c*x, by change Tendsto (fun k => c * a k) atTop (𝓝 (c*x)); exact tendsto_const_nhds.mul hx⟩

local instance weakstar_convergent_subspace_seminormed :
    SeminormedAddCommGroup (weakstar_convergent_subspace (𝕜:=𝕜)) :=
  Submodule.seminormedAddCommGroup (weakstar_convergent_subspace (𝕜:=𝕜))

local instance weakstar_convergent_subspace_normed :
    NormedAddCommGroup (weakstar_convergent_subspace (𝕜:=𝕜)) :=
  Submodule.normedAddCommGroup (weakstar_convergent_subspace (𝕜:=𝕜))

local instance weakstar_convergent_subspace_normedSpace :
    NormedSpace 𝕜 (weakstar_convergent_subspace (𝕜:=𝕜)) :=
  SubmoduleClass.toNormedSpace (weakstar_convergent_subspace (𝕜:=𝕜))

theorem weakstar_convergent_limit_exists (a : weakstar_convergent_subspace (𝕜:=𝕜)) :
    ∃ z : 𝕜, Tendsto (fun k => (a : L∞) k) atTop (𝓝 z) := a.property

def weakstar_convergent_limit (a : weakstar_convergent_subspace (𝕜:=𝕜)) : 𝕜 :=
  Classical.choose (weakstar_convergent_limit_exists a)

theorem weakstar_convergent_limit_tendsto (a : weakstar_convergent_subspace (𝕜:=𝕜)) :
    Tendsto (fun k => (a : L∞) k) atTop (𝓝 (weakstar_convergent_limit a)) :=
  Classical.choose_spec (weakstar_convergent_limit_exists a)

theorem weakstar_convergent_limit_bound (a : weakstar_convergent_subspace (𝕜:=𝕜)) :
    ‖weakstar_convergent_limit a‖ ≤ ‖a‖ := by
  exact le_of_tendsto (weakstar_convergent_limit_tendsto a).norm
    (Eventually.of_forall fun k => lp.norm_apply_le_norm ENNReal.top_ne_zero (a : L∞) k)

def weakstar_convergent_limit_clm : weakstar_convergent_subspace (𝕜:=𝕜) →L[𝕜] 𝕜 :=
  ({toFun := weakstar_convergent_limit
    map_add' := fun a b => by
      apply tendsto_nhds_unique (weakstar_convergent_limit_tendsto (a+b))
      change Tendsto (fun k => (a : L∞) k + (b : L∞) k) atTop
        (𝓝 (weakstar_convergent_limit a + weakstar_convergent_limit b))
      exact (weakstar_convergent_limit_tendsto a).add (weakstar_convergent_limit_tendsto b)
    map_smul' := fun c a => by
      apply tendsto_nhds_unique (weakstar_convergent_limit_tendsto (c • a))
      change Tendsto (fun k => c * (a : L∞) k) atTop
        (𝓝 (c * weakstar_convergent_limit a))
      exact tendsto_const_nhds.mul (weakstar_convergent_limit_tendsto a)} :
      weakstar_convergent_subspace (𝕜:=𝕜) →ₗ[𝕜] 𝕜).mkContinuous 1
    (fun a => by rw [one_mul]; exact weakstar_convergent_limit_bound a)

def weakstar_tail_convergent (n : ℕ) : weakstar_convergent_subspace (𝕜:=𝕜) :=
  ⟨weakstar_tail_indicator n, ⟨1, weakstar_tail_sequence_one n⟩⟩

theorem weakstar_tail_limit_reading (n : ℕ) :
    weakstar_convergent_limit_clm (weakstar_tail_convergent (𝕜:=𝕜) n) = 1 := by
  change weakstar_convergent_limit (weakstar_tail_convergent (𝕜:=𝕜) n) = 1
  exact tendsto_nhds_unique (weakstar_convergent_limit_tendsto _) (weakstar_tail_sequence_one n)

/-- A bounded map on any genuine normed subspace has norm one when a unit vector attains one. -/
theorem weakstar_norm_one_of_limit_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : E →L[𝕜] 𝕜) (hb : ∀ a, ‖f a‖ ≤ ‖a‖) (a : E)
    (ha : ‖a‖ = 1) (hf : f a = 1) : ‖f‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound f zero_le_one (fun x => by simpa only [one_mul] using hb x)
  · have h := f.le_opNorm a
    rw [hf, norm_one, ha, mul_one] at h
    exact h

/-- Math Workspace anchor: h-36a0807731b34213 The norm-one Hahn–Banach extension of the limit functional. -/
theorem weakstar_tail_extension :
    ∃ L : L∞ →L[𝕜] 𝕜, ‖L‖ = 1 ∧
      (∀ a : weakstar_convergent_subspace (𝕜:=𝕜), L (a : L∞) = weakstar_convergent_limit_clm a) ∧
      ∀ n, L (weakstar_tail_indicator n) = 1 := by
  obtain ⟨L, hL, hnorm⟩ := exists_extension_norm_eq
    (weakstar_convergent_subspace (𝕜:=𝕜)) (weakstar_convergent_limit_clm (𝕜:=𝕜))
  have hc := @weakstar_norm_one_of_limit_bound 𝕜 _
    (weakstar_convergent_subspace (𝕜:=𝕜))
    (weakstar_convergent_subspace_normed (𝕜:=𝕜))
    (weakstar_convergent_subspace_normedSpace (𝕜:=𝕜))
    (weakstar_convergent_limit_clm (𝕜:=𝕜))
    (fun a => weakstar_convergent_limit_bound a) (weakstar_tail_convergent (𝕜:=𝕜) 0)
    (by change ‖weakstar_tail_indicator (𝕜:=𝕜) 0‖ = 1; exact weakstar_tail_indicator_norm 0)
    (weakstar_tail_limit_reading (𝕜:=𝕜) 0)
  refine ⟨L, hnorm.trans hc, hL, ?_⟩
  intro n
  exact (hL (weakstar_tail_convergent n)).trans (weakstar_tail_limit_reading n)

/-- Math Workspace anchor: h-e6c44196fb7d9a5e Actual weak-star convergence of tail indicators in the dual of ℓ¹. -/
theorem weakstar_tail_tends_zero :
    Tendsto (fun n => StrongDual.toWeakDual (weakstar_linf_functional (weakstar_tail_indicator (𝕜:=𝕜) n)))
      atTop (𝓝 (0 : WeakDual 𝕜 L₁)) := by
  have h := (weakstar_linf_coordinate_convergence (weakstar_tail_indicator (𝕜:=𝕜)) (0 : L∞) 1
    (fun n => (weakstar_tail_indicator_norm n).le) (fun k => weakstar_tail_coordinate_zero k)).2
  have hzero : weakstar_linf_functional (0 : L∞) = 0 := by
    ext x
    rw [weakstar_linf_functional_apply]
    change (∑' k : ℕ, (0 : 𝕜) * x k) = 0
    simp
  simpa [hzero] using h

/-- Math Workspace anchor: h-36a0807731b34213 The genuine ℓ¹ pairing equals the tail series. -/
theorem weakstar_tail_pairing (n : ℕ) (x : L₁) :
    weakstar_linf_functional (weakstar_tail_indicator (𝕜:=𝕜) n) x =
      ∑' k : ℕ, if n ≤ k then x k else 0 := by
  rw [weakstar_linf_functional_apply]
  apply tsum_congr
  intro k
  rw [weakstar_tail_indicator_apply]
  split <;> simp

theorem weakstar_tail_series_zero (x : L₁) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, if n ≤ k then x k else 0) atTop (𝓝 (0 : 𝕜)) := by
  have h := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp
    (weakstar_tail_tends_zero (𝕜:=𝕜))) x
  change Tendsto (fun n => weakstar_linf_functional (weakstar_tail_indicator (𝕜:=𝕜) n) x)
    atTop (𝓝 (0:𝕜)) at h
  simpa only [weakstar_tail_pairing] using h

/-- Math Workspace anchor: h-e6c44196fb7d9a5e Actual failure of convergence in the weak topology of ℓ∞, witnessed by the norm-one extension. -/
theorem weakstar_tail_not_weak_zero :
    ¬ Tendsto (fun n => toWeakSpace 𝕜 L∞ (weakstar_tail_indicator (𝕜:=𝕜) n)) atTop
      (𝓝 (0 : WeakSpace 𝕜 L∞)) := by
  intro h
  obtain ⟨L, _, _, hL⟩ := weakstar_tail_extension (𝕜:=𝕜)
  have hc : Continuous (fun x : WeakSpace 𝕜 L∞ => (topDualPairing 𝕜 L∞).flip x L) :=
    WeakBilin.eval_continuous _ L
  have ht := (hc.tendsto 0).comp h
  change Tendsto (fun n => L (weakstar_tail_indicator (𝕜:=𝕜) n)) atTop (𝓝 (L 0)) at ht
  simp only [hL, map_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end MathLibrary.FunctionalAnalysis
