import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ZeroAtInfty BigOperators BoundedContinuousFunction ENNReal
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "C0" => C₀(ℕ, 𝕜)
local notation "L₁" => lp (fun _ : ℕ => 𝕜) 1

/-- Actual initial segment of ones, through coordinate N inclusive, in c0. -/
def finiteReadoutPrefix (N : ℕ) : C0 where
  toFun k := if k ≤ N then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop N] with k hk
    simp [Nat.not_le_of_gt hk]

theorem finiteReadoutPrefix_apply (N k : ℕ) :
    finiteReadoutPrefix (𝕜:=𝕜) N k = if k ≤ N then 1 else 0 := rfl

theorem finiteReadoutPrefix_norm (N : ℕ) : ‖finiteReadoutPrefix (𝕜:=𝕜) N‖ = 1 := by
  apply le_antisymm
  · change ‖(finiteReadoutPrefix (𝕜:=𝕜) N).toBCF‖ ≤ 1
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro k
    change ‖finiteReadoutPrefix (𝕜:=𝕜) N k‖ ≤ 1
    rw [finiteReadoutPrefix_apply]
    split <;> simp
  · have h := (finiteReadoutPrefix (𝕜:=𝕜) N).toBCF.norm_coe_le_norm 0
    change ‖finiteReadoutPrefix (𝕜:=𝕜) N 0‖ ≤ ‖finiteReadoutPrefix (𝕜:=𝕜) N‖ at h
    simpa [finiteReadoutPrefix_apply] using h

theorem finiteReadout_l1_summable (f : L₁) : Summable (fun k : ℕ => ‖f k‖) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp f).summable (by simp : 0 < (1:ℝ≥0∞).toReal)

theorem finiteReadout_l1_norm (f : L₁) : ‖f‖ = ∑' k : ℕ, ‖f k‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    (lp.norm_eq_tsum_rpow (p:=1) (by simp) f)

theorem finiteReadout_pair_summable (f : L₁) (x : C0) :
    Summable (fun k : ℕ => ‖f k * x k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((finiteReadout_l1_summable f).mul_right ‖x‖)
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm k) (norm_nonneg _)

/-- Every ℓ¹ test gives the actual bounded linear functional on c0. -/
def finiteReadoutPair (f : L₁) : C0 →L[𝕜] 𝕜 :=
  ({toFun := fun x => ∑' k : ℕ, f k * x k
    map_add' := by
      intro x y
      change (∑' k : ℕ, f k * (x k+y k)) =
        (∑' k : ℕ, f k*x k) + ∑' k : ℕ, f k*y k
      simp only [mul_add]
      exact (finiteReadout_pair_summable f x).of_norm.tsum_add
        (finiteReadout_pair_summable f y).of_norm
    map_smul' := by
      intro c x
      change (∑' k : ℕ, f k*(c*x k)) = c*∑' k : ℕ, f k*x k
      simp_rw [← mul_assoc, mul_comm (f _) c, mul_assoc, tsum_mul_left]} :
      C0 →ₗ[𝕜] 𝕜).mkContinuous ‖f‖ (fun x => by
    rw [finiteReadout_l1_norm f]
    calc
      ‖∑' k : ℕ, f k*x k‖ ≤ ∑' k : ℕ, ‖f k*x k‖ :=
        norm_tsum_le_tsum_norm (finiteReadout_pair_summable f x)
      _ ≤ ∑' k : ℕ, ‖f k‖ * ‖x‖ :=
        (finiteReadout_pair_summable f x).tsum_le_tsum (fun k => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm k) (norm_nonneg _))
          ((finiteReadout_l1_summable f).mul_right ‖x‖)
      _ = (∑' k : ℕ, ‖f k‖) * ‖x‖ := tsum_mul_right)

theorem finiteReadoutPair_apply (f : L₁) (x : C0) :
    finiteReadoutPair f x = ∑' k : ℕ, f k*x k := rfl

/-- Actual target pairing with the constant one sequence, as a bounded linear functional on ℓ¹. -/
def finiteReadoutOnes : L₁ →L[𝕜] 𝕜 :=
  ({toFun := fun f => ∑' k : ℕ, f k
    map_add' := by
      intro f g
      change (∑' k : ℕ, (f k + g k)) = (∑' k : ℕ, f k) + (∑' k : ℕ, g k)
      exact (finiteReadout_l1_summable f).of_norm.tsum_add (finiteReadout_l1_summable g).of_norm
    map_smul' := by
      intro c f
      change (∑' k : ℕ, c*f k) = c*∑' k : ℕ, f k
      exact tsum_mul_left} : L₁ →ₗ[𝕜] 𝕜).mkContinuous 1 (fun f => by
    rw [one_mul, finiteReadout_l1_norm f]
    exact norm_tsum_le_tsum_norm (finiteReadout_l1_summable f))

theorem finiteReadoutOnes_apply (f : L₁) :
    finiteReadoutOnes f = ∑' k : ℕ, f k := rfl

theorem finiteReadoutPrefix_reading (f : L₁) (N : ℕ) :
    finiteReadoutPair f (finiteReadoutPrefix N) = ∑ k ∈ Finset.range (N+1), f k := by
  rw [finiteReadoutPair_apply]
  calc
    (∑' k : ℕ, f k * finiteReadoutPrefix (𝕜:=𝕜) N k) =
        ∑ k ∈ Finset.range (N+1), f k * finiteReadoutPrefix (𝕜:=𝕜) N k := by
      apply tsum_eq_sum
      intro k hk
      have hn : ¬ k ≤ N := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      simp [finiteReadoutPrefix_apply, hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hn : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [finiteReadoutPrefix_apply, hn]

theorem finiteReadoutTail_summable (f : L₁) (N : ℕ) :
    Summable (fun k : ℕ => ‖f (k+(N+1))‖) :=
  (summable_nat_add_iff (N+1)).2 (finiteReadout_l1_summable f)

theorem finiteReadoutTail_exact (f : L₁) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), f k) + ∑' k : ℕ, f (k+(N+1)) =
      ∑' k : ℕ, f k :=
  (finiteReadout_l1_summable f).of_norm.sum_add_tsum_nat_add (N+1)

/-- Math Workspace anchor: h-1826b6e067d072d5 Exact tail bound for each readout. -/
theorem finiteReadoutTail_bound (f : L₁) (N : ℕ) :
    ‖finiteReadoutPair f (finiteReadoutPrefix N) - finiteReadoutOnes f‖ ≤
      ∑' k : ℕ, ‖f (k+(N+1))‖ := by
  rw [finiteReadoutPrefix_reading, finiteReadoutOnes_apply, ← finiteReadoutTail_exact f N]
  rw [sub_add_cancel_left, norm_neg]
  exact norm_tsum_le_tsum_norm (finiteReadoutTail_summable f N)

theorem finiteReadoutTail_zero (f : L₁) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, ‖f (k+(N+1))‖) atTop (𝓝 0) := by
  have hs := (finiteReadout_l1_summable f).hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun N => by change N ≤ N+1; omega) tendsto_id
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∑' k : ℕ, ‖f k‖) atTop (𝓝 (∑' k : ℕ, ‖f k‖))).sub (hs.comp hshift)
  change Tendsto (fun N : ℕ => (∑' k : ℕ, ‖f k‖) -
      ∑ k ∈ Finset.range (N+1), ‖f k‖) atTop (𝓝 ((∑' k : ℕ, ‖f k‖) - ∑' k : ℕ, ‖f k‖)) at h
  simp only [sub_self] at h
  refine h.congr ?_
  intro N
  rw [← (finiteReadout_l1_summable f).sum_add_tsum_nat_add (N+1)]
  abel

/-- Actual least eventual tail threshold, one for each test. -/
theorem finiteReadoutThreshold_exists (f : L₁) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (∑' k : ℕ, ‖f (k+(n+1))‖) < ε :=
  eventually_atTop.mp ((finiteReadoutTail_zero f).eventually_lt_const hε)

def finiteReadoutThreshold (f : L₁) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  by classical exact Nat.find (finiteReadoutThreshold_exists f ε hε)

theorem finiteReadoutThreshold_spec (f : L₁) (ε : ℝ) (hε : 0 < ε) :
    ∀ n ≥ finiteReadoutThreshold f ε hε, (∑' k : ℕ, ‖f (k+(n+1))‖) < ε :=
  by classical exact Nat.find_spec (finiteReadoutThreshold_exists f ε hε)

def finiteReadoutCommonThreshold {m : ℕ} (f : Fin m → L₁) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  Finset.univ.sup (fun i => finiteReadoutThreshold (f i) ε hε)

/-- Math Workspace anchor: h-11c809c24686c646
Explicit maximum of all individual tail thresholds for the finite test list. -/
theorem finiteReadoutCommonThreshold_spec {m : ℕ} (f : Fin m → L₁) (ε : ℝ) (hε : 0 < ε) :
    let N := finiteReadoutCommonThreshold f ε hε
    ‖finiteReadoutPrefix (𝕜:=𝕜) N‖ = 1 ∧
      ∀ i, ‖finiteReadoutPair (f i) (finiteReadoutPrefix N) - finiteReadoutOnes (f i)‖ < ε := by
  dsimp only
  refine ⟨finiteReadoutPrefix_norm _, ?_⟩
  intro i
  apply (finiteReadoutTail_bound (f i) _).trans_lt
  apply finiteReadoutThreshold_spec (f i) ε hε
  exact Finset.le_sup (f := fun i => finiteReadoutThreshold (f i) ε hε) (Finset.mem_univ i)

/-- Coordinate ℓ¹ tests are actual dual vectors. -/
def finiteReadoutUnit (j : ℕ) : L₁ := lp.single 1 j 1

theorem finiteReadoutUnit_eval (j : ℕ) (x : C0) :
    finiteReadoutPair (finiteReadoutUnit j) x = x j := by
  rw [finiteReadoutPair_apply, tsum_eq_single j]
  · rw [finiteReadoutUnit, lp.single_apply_self, one_mul]
  · intro k hk
    rw [finiteReadoutUnit, lp.single_apply_ne _ _ _ hk, zero_mul]

theorem finiteReadoutUnit_target (j : ℕ) :
    finiteReadoutOnes (finiteReadoutUnit (𝕜:=𝕜) j) = 1 := by
  rw [finiteReadoutOnes_apply, tsum_eq_single j]
  · exact lp.single_apply_self 1 j 1
  · intro k hk
    exact lp.single_apply_ne 1 j 1 hk

/-- Math Workspace anchor: h-1826b6e067d072d5 No original c0 point realizes all the readouts. -/
theorem finiteReadoutNoSimultaneousPoint :
    ¬ ∃ x : C0, ∀ f : L₁, finiteReadoutPair f x = finiteReadoutOnes f := by
  rintro ⟨x,hx⟩
  have hall (j : ℕ) : x j = 1 := by
    simpa only [finiteReadoutUnit_eval, finiteReadoutUnit_target] using hx (finiteReadoutUnit j)
  have ht : Tendsto x atTop (𝓝 0) := by
    simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x
  have h1 : Tendsto (fun _ : ℕ => (1:𝕜)) atTop (𝓝 0) := ht.congr hall
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Math Workspace anchor: h-11c809c24686c646 No actual weak limit in c0. -/
theorem finiteReadoutPrefix_not_weakLimit (x : C0) :
    ¬ Tendsto (fun N => toWeakSpace 𝕜 C0 (finiteReadoutPrefix N))
      atTop (𝓝 (toWeakSpace 𝕜 C0 x)) := by
  intro h
  apply finiteReadoutNoSimultaneousPoint (𝕜:=𝕜)
  refine ⟨x, ?_⟩
  intro f
  have hc : Continuous (fun z : WeakSpace 𝕜 C0 =>
      (topDualPairing 𝕜 C0).flip z (finiteReadoutPair f)) :=
    WeakBilin.eval_continuous _ _
  have hw := (hc.tendsto (toWeakSpace 𝕜 C0 x)).comp h
  change Tendsto (fun N => finiteReadoutPair f (finiteReadoutPrefix N)) atTop
    (𝓝 (finiteReadoutPair f x)) at hw
  have hshift : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun N => by change N ≤ N+1; omega) tendsto_id
  have hf := (finiteReadout_l1_summable f).of_norm.hasSum.tendsto_sum_nat.comp hshift
  rw [← finiteReadoutOnes_apply f] at hf
  simp only [finiteReadoutPrefix_reading] at hw
  exact tendsto_nhds_unique hw hf

end MathLibrary.FunctionalAnalysis
