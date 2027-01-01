import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.RCLike.Lemmas

set_option autoImplicit false
noncomputable section
open Filter Set TopologicalSpace
open scoped Topology ENNReal
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "I" => Set ℕ
local notation "X" => lp (fun _ : Set ℕ => 𝕜) 1

theorem powerset_l1_norm (x : X) : ‖x‖ = ∑' A : I, ‖x A‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    (lp.norm_eq_tsum_rpow (p:=1) (by simp) x)

theorem powerset_l1_summable (x : X) : Summable (fun A : I => ‖x A‖) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp x).summable (by simp : 0 < (1:ℝ≥0∞).toReal)

theorem powerset_l1_countable_support (x : X) :
    (Function.support (fun A : I => x A)).Countable := by
  simpa only [Function.support, norm_ne_zero_iff] using (powerset_l1_summable x).countable_support

def powerset_indicator (n : ℕ) (A : I) : 𝕜 := by
  classical
  exact if n ∈ A then 1 else 0

theorem powerset_indicator_norm_le (n : ℕ) (A : I) :
    ‖powerset_indicator (𝕜:=𝕜) n A‖ ≤ 1 := by
  classical
  unfold powerset_indicator
  split <;> simp

theorem powerset_indicator_summable (n : ℕ) (x : X) :
    Summable (fun A : I => ‖powerset_indicator (𝕜:=𝕜) n A * x A‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (powerset_l1_summable x)
  intro A
  rw [norm_mul]
  calc
    ‖powerset_indicator (𝕜:=𝕜) n A‖ * ‖x A‖ ≤ 1 * ‖x A‖ :=
      mul_le_mul_of_nonneg_right (powerset_indicator_norm_le n A) (norm_nonneg _)
    _ = ‖x A‖ := one_mul _

/-- Actual ℓ¹(P(ℕ)) dual continuous linear functional h_n. -/
def powerset_indicator_functional (n : ℕ) : X →L[𝕜] 𝕜 :=
  ({toFun := fun x => ∑' A : I, powerset_indicator (𝕜:=𝕜) n A * x A
    map_add' := by
      intro x y
      change (∑' A : I, powerset_indicator (𝕜:=𝕜) n A * (x A + y A)) =
        (∑' A : I, powerset_indicator (𝕜:=𝕜) n A * x A) +
        ∑' A : I, powerset_indicator (𝕜:=𝕜) n A * y A
      simp only [mul_add]
      exact (powerset_indicator_summable n x).of_norm.tsum_add
        (powerset_indicator_summable n y).of_norm
    map_smul' := by
      intro c x
      change (∑' A : I, powerset_indicator (𝕜:=𝕜) n A * (c * x A)) =
        c * ∑' A : I, powerset_indicator (𝕜:=𝕜) n A * x A
      simp_rw [← mul_assoc, mul_comm (powerset_indicator n _) c, mul_assoc, tsum_mul_left]} :
      X →ₗ[𝕜] 𝕜).mkContinuous 1 (fun x => by
        rw [one_mul, powerset_l1_norm x]
        exact (norm_tsum_le_tsum_norm (powerset_indicator_summable n x)).trans
          ((powerset_indicator_summable n x).tsum_le_tsum (fun A => by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (powerset_indicator_norm_le n A)
              (norm_nonneg _)).trans_eq (one_mul _)) (powerset_l1_summable x)))

theorem powerset_indicator_functional_apply (n : ℕ) (x : X) :
    powerset_indicator_functional n x =
      ∑' A : I, powerset_indicator n A * x A := rfl

theorem powerset_indicator_functional_norm_le (n : ℕ) :
    ‖powerset_indicator_functional (𝕜:=𝕜) n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, powerset_indicator_functional_apply, powerset_l1_norm x]
  exact (norm_tsum_le_tsum_norm (powerset_indicator_summable n x)).trans
    ((powerset_indicator_summable n x).tsum_le_tsum (fun A => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (powerset_indicator_norm_le n A)
        (norm_nonneg _)).trans_eq (one_mul _)) (powerset_l1_summable x))

def powerset_unit_vector (A : I) : X := lp.single 1 A 1

theorem powerset_unit_vector_norm (A : I) :
    ‖powerset_unit_vector (𝕜:=𝕜) A‖ = 1 := by
  rw [powerset_unit_vector, lp.norm_single (by norm_num), norm_one]

theorem powerset_indicator_unit_reading (n : ℕ) (A : I) :
    powerset_indicator_functional n (powerset_unit_vector (𝕜:=𝕜) A) =
      powerset_indicator n A := by
  rw [powerset_indicator_functional_apply, tsum_eq_single A]
  · rw [powerset_unit_vector, lp.single_apply_self, mul_one]
  · intro B hB
    rw [powerset_unit_vector, lp.single_apply_ne _ _ _ hB, mul_zero]

/-- Math Workspace anchor: h-79d7b3398eb6ab66
The uncountably indexed unit coordinate vectors have pairwise distance two. -/
theorem powerset_unit_vector_dist (A B : I) (h : A ≠ B) :
    dist (powerset_unit_vector (𝕜:=𝕜) A) (powerset_unit_vector B) = 2 := by
  classical
  rw [dist_eq_norm, powerset_l1_norm]
  calc
    (∑' C : I, ‖powerset_unit_vector (𝕜:=𝕜) A C - powerset_unit_vector (𝕜:=𝕜) B C‖) =
      ∑ C ∈ ({A,B} : Finset I), ‖powerset_unit_vector (𝕜:=𝕜) A C - powerset_unit_vector (𝕜:=𝕜) B C‖ := by
        apply tsum_eq_sum
        intro C hC
        have hCA : C ≠ A := fun hh => hC (by simp [hh])
        have hCB : C ≠ B := fun hh => hC (by simp [hh])
        change ‖powerset_unit_vector (𝕜:=𝕜) A C - powerset_unit_vector B C‖ = 0
        rw [powerset_unit_vector, powerset_unit_vector, lp.single_apply_ne _ _ _ hCA,
          lp.single_apply_ne _ _ _ hCB, sub_zero, norm_zero]
    _ = 2 := by
      rw [Finset.sum_insert (by simp [h]), Finset.sum_singleton]
      change ‖powerset_unit_vector (𝕜:=𝕜) A A - powerset_unit_vector B A‖ +
        ‖powerset_unit_vector (𝕜:=𝕜) A B - powerset_unit_vector B B‖ = 2
      unfold powerset_unit_vector
      rw [lp.single_apply_self, lp.single_apply_ne _ _ _ h,
        lp.single_apply_ne _ _ _ h.symm, lp.single_apply_self]
      norm_num

theorem powerset_l1_not_separable : ¬ SeparableSpace (lp (fun _ : Set ℕ => 𝕜) 1) := by
  intro hs
  letI := hs
  have hd : Pairwise (fun A B : I => Disjoint
      (Metric.ball (powerset_unit_vector (𝕜:=𝕜) A) 1)
      (Metric.ball (powerset_unit_vector (𝕜:=𝕜) B) 1)) := by
    intro A B h
    apply Metric.ball_disjoint_ball
    rw [powerset_unit_vector_dist A B h]
    norm_num
  have hc : Countable I :=
    hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
      (fun A => ⟨powerset_unit_vector A, Metric.mem_ball_self zero_lt_one⟩)
  letI := hc
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  exact Function.cantor_surjective f hf

def powerset_subsequence_test (φ : ℕ → ℕ) : I :=
  Set.range (fun j : ℕ => φ (2*j))

theorem powerset_subsequence_even (φ : ℕ → ℕ) (j : ℕ) :
    powerset_indicator (𝕜:=𝕜) (φ (2*j)) (powerset_subsequence_test φ) = 1 := by
  classical
  unfold powerset_indicator powerset_subsequence_test
  simp only [Set.mem_range, if_pos (show ∃ k : ℕ, φ (2*k) = φ (2*j) from ⟨j,rfl⟩)]

theorem powerset_subsequence_odd (φ : ℕ → ℕ) (hφ : StrictMono φ) (j : ℕ) :
    powerset_indicator (𝕜:=𝕜) (φ (2*j+1)) (powerset_subsequence_test φ) = 0 := by
  classical
  unfold powerset_indicator powerset_subsequence_test
  apply if_neg
  rintro ⟨k,hk⟩
  have he := hφ.injective hk
  omega

/-- Math Workspace anchor: h-79d7b3398eb6ab66
True weak-star unit ball is compact despite failure of sequential compactness. -/
theorem powerset_weakstar_closed_ball_compact :
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact WeakDual.isCompact_closedBall _ _

theorem powerset_indicator_in_weakstar_ball (n : ℕ) :
    StrongDual.toWeakDual (powerset_indicator_functional (𝕜:=𝕜) n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
  change powerset_indicator_functional (𝕜:=𝕜) n ∈ Metric.closedBall 0 1
  rw [Metric.mem_closedBall, dist_zero_right]
  exact powerset_indicator_functional_norm_le n

/-- Math Workspace anchor: h-9c81e8fc13094568
No strictly increasing subsequence of the actual unit-dual-ball sequence converges weak-star. -/
theorem powerset_no_weakstar_convergent_subsequence (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (g : WeakDual 𝕜 X) :
    ¬ Tendsto (fun j => StrongDual.toWeakDual (powerset_indicator_functional (φ j)))
      atTop (𝓝 g) := by
  intro h
  let A := powerset_subsequence_test φ
  let x : X := powerset_unit_vector A
  have hr := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp h) x
  change Tendsto (fun j => powerset_indicator_functional (𝕜:=𝕜) (φ j) x) atTop (𝓝 (g x)) at hr
  have he : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j => by change j ≤ 2*j; omega) tendsto_id
  have ho : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => by change j ≤ 2*j+1; omega) tendsto_id
  have hEven := hr.comp he
  have hOdd := hr.comp ho
  change Tendsto (fun j => powerset_indicator_functional (𝕜:=𝕜) (φ (2*j)) x) atTop (𝓝 (g x)) at hEven
  change Tendsto (fun j => powerset_indicator_functional (𝕜:=𝕜) (φ (2*j+1)) x) atTop (𝓝 (g x)) at hOdd
  simp only [x, A, powerset_indicator_unit_reading, powerset_subsequence_even] at hEven
  simp only [x, A, powerset_indicator_unit_reading, powerset_subsequence_odd φ hφ] at hOdd
  have h1 := tendsto_nhds_unique hEven (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:𝕜)) atTop (𝓝 1))
  have h0 := tendsto_nhds_unique hOdd (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:𝕜)) atTop (𝓝 0))
  exact one_ne_zero (h1.symm.trans h0)

end MathLibrary.FunctionalAnalysis
