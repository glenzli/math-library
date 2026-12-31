import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Scheffé's lemma for nonnegative real-valued integrable functions -/

open Filter MeasureTheory
open scoped MeasureTheory Topology

namespace MathLibrary.MeasureIntegration

variable {α : Type*} [MeasurableSpace α] {η : Measure α}

/-- Math Workspace anchor: h-23287ac769b8072a
The overlap formula for the integral of an absolute difference. -/
theorem integral_abs_sub_eq_integral_add_sub_two_mul_integral_min {f g : α → ℝ}
    (hf : Integrable f η) (hg : Integrable g η) :
    (∫ x, |f x - g x| ∂η) =
      (∫ x, f x ∂η) + (∫ x, g x ∂η) - 2 * (∫ x, min (f x) (g x) ∂η) := by
  have hmin : Integrable (fun x ↦ min (f x) (g x)) η := hf.inf hg
  calc
    (∫ x, |f x - g x| ∂η) = ∫ x, f x + g x - 2 * min (f x) (g x) ∂η := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        change |f x - g x| = f x + g x - 2 * min (f x) (g x)
        rcases le_total (f x) (g x) with h | h
        · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
          ring
    _ = _ := by
      have hadd : Integrable (fun x => f x + g x) η := hf.add hg
      have hmul : Integrable (fun x => 2 * min (f x) (g x)) η := hmin.const_mul 2
      rw [integral_sub hadd hmul, integral_add hf hg, integral_const_mul]

/-- Math Workspace anchor: h-23287ac769b8072a
Scheffé's lemma for almost-everywhere convergence with converging masses. -/
theorem scheffe_of_tendsto_ae {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) η) (hg : Integrable g η)
    (hf0 : ∀ n, ∀ᵐ x ∂η, 0 ≤ f n x) (hg0 : ∀ᵐ x ∂η, 0 ≤ g x)
    (hae : ∀ᵐ x ∂η, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hmass : Tendsto (fun n ↦ ∫ x, f n x ∂η) atTop (𝓝 (∫ x, g x ∂η))) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂η) atTop (𝓝 0) := by
  have hmin (n : ℕ) : Integrable (fun x ↦ min (f n x) (g x)) η := (hf n).inf hg
  have hoverlap : Tendsto (fun n ↦ ∫ x, min (f n x) (g x) ∂η) atTop (𝓝 (∫ x, g x ∂η)) := by
    apply tendsto_integral_of_dominated_convergence g (fun n ↦ (hmin n).aestronglyMeasurable) hg
    · intro n
      filter_upwards [hf0 n, hg0] with x hfx hgx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hfx hgx)]
      exact min_le_right _ _
    · filter_upwards [hae] with x hx
      exact hx.min_left
  have hconst : Tendsto (fun _ : ℕ ↦ ∫ x, g x ∂η) atTop (𝓝 (∫ x, g x ∂η)) :=
    tendsto_const_nhds
  have htwo : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h := (hmass.add hconst).sub (htwo.mul hoverlap)
  have hzero : (∫ x, g x ∂η) + (∫ x, g x ∂η) - 2 * (∫ x, g x ∂η) = 0 := by ring
  rw [hzero] at h
  have hformula (n : ℕ) : (∫ x, |f n x - g x| ∂η) =
      (∫ x, f n x ∂η) + (∫ x, g x ∂η) - 2 * (∫ x, min (f n x) (g x) ∂η) :=
    integral_abs_sub_eq_integral_add_sub_two_mul_integral_min (hf n) hg
  simp_rw [hformula]
  exact h

/-- Math Workspace anchor: h-23287ac769b8072a
The strict real threshold in the source expresses convergence in measure. -/
theorem tendsto_in_measure_iff_measure_abs_gt_tendsto_zero {f : ℕ → α → ℝ} {g : α → ℝ} :
    TendstoInMeasure η f atTop g ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ η {x | ε < |f n x - g x|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le _) ?_
    intro n
    apply measure_mono
    intro x hx
    change ε < |f n x - g x| at hx
    change ε ≤ dist (f n x) (g x)
    rw [Real.dist_eq]
    exact hx.le
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ ↦ zero_le _) ?_
    intro n
    apply measure_mono
    intro x hx
    change ε ≤ dist (f n x) (g x) at hx
    change ε / 2 < |f n x - g x|
    rw [Real.dist_eq] at hx
    exact (half_lt_self hε).trans_le hx

/-- Math Workspace anchor: h-23287ac769b8072a
Scheffé's lemma for convergence in measure with converging masses. -/
theorem scheffe_of_tendsto_in_measure {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) η) (hg : Integrable g η)
    (hf0 : ∀ n, ∀ᵐ x ∂η, 0 ≤ f n x) (hg0 : ∀ᵐ x ∂η, 0 ≤ g x)
    (hfg : TendstoInMeasure η f atTop g)
    (hmass : Tendsto (fun n ↦ ∫ x, f n x ∂η) atTop (𝓝 (∫ x, g x ∂η))) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂η) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae (hfg.comp hns)
  exact ⟨ms, scheffe_of_tendsto_ae (fun n ↦ hf (ns (ms n))) hg
    (fun n ↦ hf0 (ns (ms n))) hg0 hae ((hmass.comp hns).comp hms.tendsto_atTop)⟩

/-- Math Workspace anchor: h-23287ac769b8072a
Integration is continuous for the L¹ convergence expressed by the source. -/
theorem tendsto_integral_of_tendsto_integral_abs_sub {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) η) (hg : Integrable g η)
    (hL1 : Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂η) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x ∂η) atTop (𝓝 (∫ x, g x ∂η)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hL1
  intro n
  simpa only [integral_sub (hf n) hg, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := η) (fun x ↦ f n x - g x)

end MathLibrary.MeasureIntegration
