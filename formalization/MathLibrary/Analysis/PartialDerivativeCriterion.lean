import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Differentiability from continuous coordinate partials

The partial derivatives are defined on a neighborhood. Continuity at the
base point suffices.
-/

open Filter Set Asymptotics
open scoped BigOperators Topology

namespace MathLibrary.Analysis

/-- Partial derivatives along finitely many coordinate lines determine the
Fréchet derivative if they exist near the base point and are continuous there. -/
theorem hasFDerivAt_of_continuousAt_coordinate_partials {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a : Fin n → ℝ} {p : Fin n → (Fin n → ℝ) → ℝ}
    (hpartial : ∀ᶠ x in 𝓝 a, ∀ i,
      HasDerivAt (fun t : ℝ => f (Function.update x i t)) (p i x) (x i))
    (hcont : ∀ i, ContinuousAt (p i) a) :
    HasFDerivAt f (∑ i, p i a • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  let δ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hp_close : ∀ᶠ x in 𝓝 a, ∀ i, ‖p i x - p i a‖ < δ := by
    apply eventually_all.mpr
    intro i
    have hset : ∀ᶠ x in 𝓝 a, p i x ∈ Metric.ball (p i a) δ :=
      (hcont i).tendsto (Metric.ball_mem_nhds _ hδ)
    exact hset.mono fun _ hx => by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hpartial.and hp_close)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hr] with h hh
  have hhr : ‖h‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  -- Keep the increment in the first k coordinates.
  let corner (k : ℕ) : Fin n → ℝ := fun j => a j + if (j : ℕ) < k then h j else 0
  have hcorner_zero : corner 0 = a := by
    funext j
    simp [corner]
  have hcorner_end : corner n = a + h := by
    funext j
    simp [corner, j.isLt]
  have hsegment (i : Fin n) :
      ‖f (corner ((i : ℕ) + 1)) - f (corner i) - p i a * h i‖ ≤ δ * ‖h‖ := by
    -- The parameter in [0, 1] follows this segment in either direction.
    let segment (t : ℝ) := Function.update (corner i) i (a i + t * h i)
    have hsegment_zero : segment 0 = corner i := by
      simp [segment, corner]
    have hsegment_one : segment 1 = corner ((i : ℕ) + 1) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [segment, corner]
      · have hlt : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ) := by
          have hne : (j : ℕ) ≠ (i : ℕ) := fun he => hji (Fin.ext he)
          omega
        simp [segment, corner, Function.update_of_ne hji, hlt]
    have hsegment_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : segment t ∈ Metric.ball a r := by
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr ?_) hhr
      intro j
      by_cases hji : j = i
      · subst j
        change ‖segment t i - a i‖ ≤ ‖h‖
        simp only [segment, Function.update_self, add_sub_cancel_left, norm_mul]
        rw [Real.norm_eq_abs t, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg (h i)) ht.2).trans (norm_le_pi_norm h i)
      · change ‖segment t j - a j‖ ≤ ‖h‖
        simp only [segment, Function.update_of_ne hji, corner, add_sub_cancel_left]
        split_ifs
        · exact norm_le_pi_norm h j
        · simpa only [norm_zero] using norm_nonneg h
    have hsegment_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun u => f (segment u)) (p i (segment t) * h i) t := by
      have hslice : HasDerivAt (fun u : ℝ => f (Function.update (corner i) i u))
          (p i (segment t)) (a i + t * h i) := by
        simpa only [segment, Function.update_idem, Function.update_self] using (hball (hsegment_mem t ht)).1 i
      have hparam : HasDerivAt (fun u : ℝ => a i + u * h i) (h i) t := by
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (h i)).const_add (a i)
      exact hslice.comp t hparam
    have hfuncont : ContinuousOn (fun t => f (segment t)) (Icc (0 : ℝ) 1) :=
      fun t ht => (hsegment_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun u => f (segment u)) (fun u => p i (segment u) * h i)
        zero_lt_one hfuncont (fun u hu => hsegment_deriv u (Ioo_subset_Icc_self hu))
    have hincrement : f (corner ((i : ℕ) + 1)) - f (corner i) = p i (segment t) * h i := by
      simpa only [hsegment_one, hsegment_zero, sub_zero, div_one] using hslope.symm
    rw [hincrement, ← sub_mul, norm_mul]
    exact mul_le_mul ((hball (hsegment_mem t (Ioo_subset_Icc_self ht))).2 i).le
      (norm_le_pi_norm h i) (norm_nonneg _) hδ.le
  have htelescoping : (∑ i : Fin n, (f (corner ((i : ℕ) + 1)) - f (corner i))) = f (a + h) - f a := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (corner (k + 1)) - f (corner k)),
      Finset.sum_range_sub (fun k => f (corner k)), hcorner_end, hcorner_zero]
  have hlinear : (∑ i, p i a • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) h =
      ∑ i, p i a * h i := by simp
  have hnδ : (n : ℝ) * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  change ‖f (a + h) - f a - (∑ i, p i a • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) h‖ ≤
    ε * ‖h‖
  rw [← htelescoping, hlinear, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin n, ‖f (corner ((i : ℕ) + 1)) - f (corner i) - p i a * h i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, δ * ‖h‖ := Finset.sum_le_sum fun i _ => hsegment i
    _ = ((n : ℝ) * δ) * ‖h‖ := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hnδ (norm_nonneg h)

end MathLibrary.Analysis
