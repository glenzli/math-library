import MathLibrary.Analysis.RiemannStieltjesJumps
import MathLibrary.Analysis.StieltjesHellyBray
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Moving jumps, endpoint oscillation, and shrinking pulses

All integrals use actual endpoint increments and closed-cell Riemann tags.
-/

open BoxIntegral Filter Metric Set
open scoped BoxIntegral ENNReal Topology

namespace MathLibrary.Analysis.RiemannStieltjes

open Darboux (Cell intervalBox)

private theorem variation_eq_of_monotoneOn {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : MonotoneOn g (Icc a b)) :
    eVariationOn g (Icc a b) = ENNReal.ofReal (g b - g a) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  refine le_antisymm (by simpa only [inter_self] using hg.eVariationOn_le ha hb) ?_
  rw [← abs_of_nonneg (sub_nonneg.mpr (hg ha hb hab)), ← Real.dist_eq, ← edist_dist]
  exact eVariationOn.edist_le g hb ha

private theorem variation_neg_eq (g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t => -g t) s = eVariationOn g s := by
  simp only [eVariationOn, edist_neg_neg]

private theorem variation_eq_of_antitoneOn {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : AntitoneOn g (Icc a b)) :
    eVariationOn g (Icc a b) = ENNReal.ofReal (g a - g b) := by
  rw [← variation_neg_eq]
  have hng : MonotoneOn (fun t => -g t) (Icc a b) := fun _ hx _ hy hxy => neg_le_neg (hg hx hy hxy)
  rw [variation_eq_of_monotoneOn hab hng]
  congr 1
  ring

private theorem closed_step_monotone (c : ℝ) : Monotone ((Ici c).indicator (1 : ℝ → ℝ)) := by
  intro x y hxy
  by_cases hx : c ≤ x
  · simp [indicator, hx, hx.trans hxy]
  · by_cases hy : c ≤ y <;> simp [indicator, hx, hy]

private theorem closed_step_variation_le_one {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    eVariationOn ((Ici c).indicator (1 : ℝ → ℝ)) (Icc a b) ≤ 1 := by
  rw [variation_eq_of_monotoneOn hab ((closed_step_monotone c).monotoneOn (Icc a b)), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  by_cases ha : c ≤ a <;> by_cases hb : c ≤ b <;> simp [indicator, ha, hb]

private theorem not_tendsto_of_alternating_pair_values {w : ℕ → ℝ} {u v : ℝ}
    (huv : u ≠ v) (hPairs : ∀ n, (w (2 * n) = u ∧ w (2 * n + 1) = v) ∨
      (w (2 * n) = v ∧ w (2 * n + 1) = u)) (ℓ : ℝ) :
    ¬ Tendsto w atTop (𝓝 ℓ) := by
  intro h
  have hPos : 0 < dist u v := dist_pos.mpr huv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (dist u v / 3) (by positivity)
  have hEven := hN (2 * N) (by omega)
  have hOdd := hN (2 * N + 1) (by omega)
  have hTri := dist_triangle_right u v ℓ
  rcases hPairs N with ⟨hE, hO⟩ | ⟨hE, hO⟩ <;> rw [hE] at hEven <;> rw [hO] at hOdd <;> linarith

private theorem tendsto_closed_step_off_threshold {c : ℝ} {cn : ℕ → ℝ}
    (hcn : Tendsto cn atTop (𝓝 c)) {t : ℝ} (ht : t ≠ c) :
    Tendsto (fun n => (Ici (cn n)).indicator (1 : ℝ → ℝ) t) atTop
      (𝓝 ((Ici c).indicator (1 : ℝ → ℝ) t)) := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [indicator_of_notMem (show t ∉ Ici c from not_le_of_gt hlt)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hcn.eventually_const_lt hlt] with n hn
    rw [indicator_of_notMem (show t ∉ Ici (cn n) from not_le_of_gt hn)]
  · rw [indicator_of_mem (show t ∈ Ici c from hgt.le), Pi.one_apply]
    apply tendsto_const_nhds.congr'
    filter_upwards [hcn.eventually_lt_const hgt] with n hn
    rw [indicator_of_mem (show t ∈ Ici (cn n) from hn.le), Pi.one_apply]

/-- Strict crossing in each pair of indices forces nonconvergence at the
limiting threshold, regardless of the starting side. -/
theorem moving_closed_step_no_limit_at_crossings {c : ℝ} {cn : ℕ → ℝ}
    (hCross : ∀ n, (cn (2 * n) < c ∧ c < cn (2 * n + 1)) ∨
      (c < cn (2 * n) ∧ cn (2 * n + 1) < c)) :
    ∀ ℓ : ℝ, ¬ Tendsto (fun n => (Ici (cn n)).indicator (1 : ℝ → ℝ) c) atTop (𝓝 ℓ) := by
  apply not_tendsto_of_alternating_pair_values (u := 1) (v := 0) one_ne_zero
  intro n
  have onLeft {x : ℝ} (h : x < c) : (Ici x).indicator (1 : ℝ → ℝ) c = 1 := by
    rw [indicator_of_mem (show c ∈ Ici x from h.le), Pi.one_apply]
  have onRight {x : ℝ} (h : c < x) : (Ici x).indicator (1 : ℝ → ℝ) c = 0 :=
    indicator_of_notMem (not_le_of_gt h) _
  rcases hCross n with h | h
  · exact Or.inl ⟨onLeft h.1, onRight h.2⟩
  · exact Or.inr ⟨onRight h.1, onLeft h.2⟩

/-- Moving closed thresholds converge off the limiting threshold. Their actual
integrals converge by Helly–Bray. Eventually the single-jump formula applies,
giving the direct computation by continuity as well. -/
theorem moving_closed_step_convergence {a b c : ℝ} {cn : ℕ → ℝ} {f : ℝ → ℝ}
    (hc : c ∈ Ioo a b) (hcn : Tendsto cn atTop (𝓝 c)) (hf : ContinuousOn f (Icc a b)) :
    let I := intervalBox (hc.1.trans hc.2)
    let F := fun x : Fin 1 → ℝ => f (x 0)
    let α := (Ici c).indicator (1 : ℝ → ℝ)
    let β := fun n => (Ici (cn n)).indicator (1 : ℝ → ℝ)
    (∀ t ∈ Icc a b, t ≠ c → Tendsto (fun n => β n t) atTop (𝓝 (α t))) ∧
    (∀ n, Integrable I IntegrationParams.Riemann F (increments (β n)).toSMul) ∧
    HasIntegral I IntegrationParams.Riemann F (increments α).toSMul (f c) ∧
    (∀ᶠ n in atTop, HasIntegral I IntegrationParams.Riemann F (increments (β n)).toSMul (f (cn n))) ∧
    Tendsto (fun n => integral I IntegrationParams.Riemann F (increments (β n)).toSMul)
      atTop (𝓝 (integral I IntegrationParams.Riemann F (increments α).toSMul)) ∧
    Tendsto (fun n => f (cn n)) atTop (𝓝 (f c)) ∧
    Tendsto (fun n => integral I IntegrationParams.Riemann F (increments (β n)).toSMul) atTop (𝓝 (f c)) := by
  have hab : a < b := hc.1.trans hc.2
  let D := Ioo a b ∩ ({c} : Set ℝ)ᶜ
  let I := intervalBox hab
  let F := fun x : Fin 1 → ℝ => f (x 0)
  let α := (Ici c).indicator (1 : ℝ → ℝ)
  let β := fun n => (Ici (cn n)).indicator (1 : ℝ → ℝ)
  have hDense : Ioo a b ⊆ closure D :=
    ((Set.countable_singleton c).dense_compl ℝ).open_subset_closure_inter isOpen_Ioo
  have hβ (n : ℕ) : BoundedVariationOn (β n) (Icc a b) :=
    ((closed_step_variation_le_one hab.le (cn n)).trans_lt ENNReal.one_lt_top).ne
  have hα : BoundedVariationOn α (Icc a b) :=
    ((closed_step_variation_le_one hab.le c).trans_lt ENNReal.one_lt_top).ne
  have hV : BddAbove (range fun n => (eVariationOn (β n) (Icc a b)).toReal) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (closed_step_variation_le_one hab.le (cn n))
  have hBray := tendsto_integral_hellyBray hab (fun _ ht => ht.1 : D ⊆ Ioo a b) hDense hβ hα hV
    (tendsto_closed_step_off_threshold hcn hc.1.ne) (tendsto_closed_step_off_threshold hcn hc.2.ne')
    (fun t ht => tendsto_closed_step_off_threshold hcn (t := t) ht.2) hf
  have hLim : HasIntegral I IntegrationParams.Riemann F (increments α).toSMul (f c) :=
    hasIntegral_closedStep hab hc.1 hc.2.le (hf c (Ioo_subset_Icc_self hc))
  have hLocal : ∀ᶠ n in atTop, cn n ∈ Ioo a b := hcn.eventually (Ioo_mem_nhds hc.1 hc.2)
  have hEval : ∀ᶠ n in atTop, HasIntegral I IntegrationParams.Riemann F (increments (β n)).toSMul (f (cn n)) :=
    hLocal.mono fun _ hn => hasIntegral_closedStep hab hn.1 hn.2.le (hf _ (Ioo_subset_Icc_self hn))
  have hCont : Tendsto (fun n => f (cn n)) atTop (𝓝 (f c)) :=
    ((hf c (Ioo_subset_Icc_self hc)).continuousAt (Icc_mem_nhds hc.1 hc.2)).tendsto.comp hcn
  exact ⟨fun _ _ ht => tendsto_closed_step_off_threshold hcn ht, hBray.1, hLim, hEval, hBray.2.2,
    hCont, hCont.congr' (hEval.mono fun _ h => h.integral_eq.symm)⟩

/-- The thresholds of exercise 21.1, indexed by the nonnegative integers. -/
noncomputable def alternatingStieltjesThreshold (n : ℕ) : ℝ :=
  1 / 2 + (-1 : ℝ) ^ n / ((n : ℝ) + 4)

private theorem abs_alternating_displacement (n : ℕ) :
    |(-1 : ℝ) ^ n / ((n : ℝ) + 4)| = 1 / ((n : ℝ) + 4) := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

private theorem alternating_threshold_interior (n : ℕ) : alternatingStieltjesThreshold n ∈ Ioo 0 1 := by
  have hNonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hInv : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hAmp := abs_le.mp ((abs_alternating_displacement n).le.trans hInv)
  exact ⟨by unfold alternatingStieltjesThreshold; linarith [hAmp.1],
    by unfold alternatingStieltjesThreshold; linarith [hAmp.2]⟩

private theorem alternating_threshold_tendsto :
    Tendsto alternatingStieltjesThreshold atTop (𝓝 (1 / 2 : ℝ)) := by
  have hInv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 4)
  have hTerm : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 4)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs, abs_alternating_displacement] using hInv
  simpa only [alternatingStieltjesThreshold, add_zero] using
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hTerm

private theorem neg_one_pow_even_index (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by
  rw [pow_mul]
  norm_num

private theorem neg_one_pow_odd_index (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
  rw [pow_succ, neg_one_pow_even_index, one_mul]

private theorem alternating_threshold_sides (n : ℕ) :
    (1 / 2 : ℝ) < alternatingStieltjesThreshold (2 * n) ∧
      alternatingStieltjesThreshold (2 * n + 1) < 1 / 2 := by
  constructor
  · unfold alternatingStieltjesThreshold
    rw [neg_one_pow_even_index]
    linarith [div_pos (one_pos : (0 : ℝ) < 1) (show 0 < ((2 * n : ℕ) : ℝ) + 4 by positivity)]
  · unfold alternatingStieltjesThreshold
    rw [neg_one_pow_odd_index]
    linarith [div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num)
      (show 0 < ((2 * n + 1 : ℕ) : ℝ) + 4 by positivity)]

/-- At the midpoint the even threshold gives zero and the odd threshold gives one. -/
theorem alternating_threshold_midpoint_values (n : ℕ) :
    (Ici (alternatingStieltjesThreshold (2 * n))).indicator (1 : ℝ → ℝ) (1 / 2) = 0 ∧
      (Ici (alternatingStieltjesThreshold (2 * n + 1))).indicator (1 : ℝ → ℝ) (1 / 2) = 1 := by
  obtain ⟨he, ho⟩ := alternating_threshold_sides n
  exact ⟨indicator_of_notMem (not_le_of_gt he) _,
    indicator_of_mem (show (1 / 2 : ℝ) ∈ Ici (alternatingStieltjesThreshold (2 * n + 1)) from ho.le) _⟩

private theorem alternating_threshold_hasIntegral (n : ℕ) :
    HasIntegral (intervalBox (a := 0) (b := 1) zero_lt_one) IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ => (x 0) ^ 2)
      (increments ((Ici (alternatingStieltjesThreshold n)).indicator 1)).toSMul
      (alternatingStieltjesThreshold n ^ 2) := by
  obtain ⟨h₀, h₁⟩ := alternating_threshold_interior n
  have hC : ContinuousWithinAt (fun t : ℝ => t ^ 2) (Icc 0 1) (alternatingStieltjesThreshold n) :=
    (continuous_id.pow 2).continuousWithinAt
  exact hasIntegral_closedStep (a := 0) (b := 1) (c := alternatingStieltjesThreshold n)
    (f := fun t : ℝ => t ^ 2) zero_lt_one h₀ h₁.le hC

/-- Exercise 21.1. The sole failure of pointwise convergence is at the
midpoint, and the actual Stieltjes integrals of t² converge to 1/4. -/
theorem alternating_threshold_exercise :
    let I := intervalBox (a := 0) (b := 1) zero_lt_one
    let F := fun x : Fin 1 → ℝ => (x 0) ^ 2
    let β := fun n => (Ici (alternatingStieltjesThreshold n)).indicator (1 : ℝ → ℝ)
    (∀ t ∈ Icc 0 1, t ≠ 1 / 2 → Tendsto (fun n => β n t) atTop (𝓝 ((Ici (1 / 2 : ℝ)).indicator 1 t))) ∧
    (∀ ℓ : ℝ, ¬ Tendsto (fun n => β n (1 / 2)) atTop (𝓝 ℓ)) ∧
    (∀ n, HasIntegral I IntegrationParams.Riemann F (increments (β n)).toSMul
      (alternatingStieltjesThreshold n ^ 2)) ∧
    Tendsto (fun n => integral I IntegrationParams.Riemann F (increments (β n)).toSMul)
      atTop (𝓝 (1 / 4)) := by
  have hc : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hF : ContinuousOn (fun t : ℝ => t ^ 2) (Icc 0 1) :=
    (continuous_id.pow 2).continuousOn
  obtain ⟨hPoint, _, _, _, _, _, hReadings⟩ := moving_closed_step_convergence hc alternating_threshold_tendsto hF
  refine ⟨hPoint, moving_closed_step_no_limit_at_crossings (fun n => Or.inr (alternating_threshold_sides n)),
    alternating_threshold_hasIntegral, ?_⟩
  have hValue : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  simpa only [hValue] using hReadings

/-- The integrators of exercise 21.2 put the oscillating weight at the right endpoint. -/
noncomputable def oscillatingStieltjesEndpoint (n : ℕ) : ℝ → ℝ :=
  (Ici (1 : ℝ)).indicator (fun _ => (-1 : ℝ) ^ n)

private theorem oscillating_endpoint_interior (n : ℕ) {t : ℝ} (ht : t < 1) :
    oscillatingStieltjesEndpoint n t = 0 :=
  indicator_of_notMem (not_le_of_gt ht) _

private theorem oscillating_endpoint_at_one (n : ℕ) :
    oscillatingStieltjesEndpoint n 1 = (-1 : ℝ) ^ n :=
  indicator_of_mem (show (1 : ℝ) ∈ Ici 1 from (le_rfl : (1 : ℝ) ≤ 1)) _

private theorem oscillating_endpoint_variation (n : ℕ) :
    eVariationOn (oscillatingStieltjesEndpoint n) (Icc 0 1) = 1 := by
  let u := (Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)
  have hU : eVariationOn u (Icc 0 1) = 1 := by
    rw [variation_eq_of_monotoneOn zero_le_one ((closed_step_monotone 1).monotoneOn (Icc 0 1))]
    norm_num [u, indicator]
  rcases Nat.even_or_odd n with h | h
  · have hEq : oscillatingStieltjesEndpoint n = u := by
      funext t
      by_cases ht : 1 ≤ t <;> simp [oscillatingStieltjesEndpoint, u, indicator, ht, h.neg_one_pow]
    exact hEq.symm ▸ hU
  · have hEq : oscillatingStieltjesEndpoint n = fun t => -u t := by
      funext t
      by_cases ht : 1 ≤ t <;> simp [oscillatingStieltjesEndpoint, u, indicator, ht, h.neg_one_pow]
    rw [hEq, variation_neg_eq]
    exact hU

/-- The constant-one tagged sum telescopes to the oscillating right-endpoint value. -/
theorem oscillating_right_endpoint_tagged_sum (n : ℕ)
    {π : TaggedPrepartition (intervalBox (a := 0) (b := 1) zero_lt_one)} (hπ : π.IsPartition) :
    integralSum (fun _ => (1 : ℝ)) (increments (oscillatingStieltjesEndpoint n)).toSMul π =
      (-1 : ℝ) ^ n := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, mul_one]
  rw [(increments (oscillatingStieltjesEndpoint n)).sum_partition_boxes le_top hπ, increments_apply]
  change oscillatingStieltjesEndpoint n 1 - oscillatingStieltjesEndpoint n 0 = (-1 : ℝ) ^ n
  rw [oscillating_endpoint_at_one, oscillating_endpoint_interior n zero_lt_one, sub_zero]

/-- Exercise 21.2. The right-endpoint oscillation survives in the actual integral
of the continuous constant-one function, with total variation one and
uniform convergence away from the right endpoint. -/
theorem oscillating_right_endpoint_exercise :
    let I := intervalBox (a := 0) (b := 1) zero_lt_one
    (∀ n, BoundedVariationOn (oscillatingStieltjesEndpoint n) (Icc 0 1) ∧
      eVariationOn (oscillatingStieltjesEndpoint n) (Icc 0 1) = 1) ∧
    TendstoUniformlyOn oscillatingStieltjesEndpoint (fun _ => 0) atTop (Ico 0 1) ∧
    (∀ n, HasIntegral I IntegrationParams.Riemann (fun _ => (1 : ℝ))
      (increments (oscillatingStieltjesEndpoint n)).toSMul ((-1 : ℝ) ^ n)) ∧
    (∀ n, oscillatingStieltjesEndpoint n 0 = 0) ∧
    (∀ ℓ, ¬ Tendsto (fun n => oscillatingStieltjesEndpoint n 1) atTop (𝓝 ℓ)) ∧
    ∀ ℓ, ¬ Tendsto (fun n => integral I IntegrationParams.Riemann (fun _ => (1 : ℝ))
      (increments (oscillatingStieltjesEndpoint n)).toSMul) atTop (𝓝 ℓ) := by
  let I := intervalBox (a := 0) (b := 1) zero_lt_one
  have hI (n : ℕ) : HasIntegral I IntegrationParams.Riemann (fun _ => (1 : ℝ))
      (increments (oscillatingStieltjesEndpoint n)).toSMul ((-1 : ℝ) ^ n) := by
    exact tendsto_const_nhds.congr'
      ((IntegrationParams.Riemann.eventually_isPartition I).mono fun _ hπ =>
        (oscillating_right_endpoint_tagged_sum n hπ).symm)
  have hRight : ∀ ℓ, ¬ Tendsto (fun n => oscillatingStieltjesEndpoint n 1) atTop (𝓝 ℓ) := by
    apply not_tendsto_of_alternating_pair_values (u := 1) (v := -1) (by norm_num)
    intro n
    exact Or.inl ⟨(oscillating_endpoint_at_one _).trans (neg_one_pow_even_index n),
      (oscillating_endpoint_at_one _).trans (neg_one_pow_odd_index n)⟩
  refine ⟨fun n => ⟨?_, oscillating_endpoint_variation n⟩, ?_, hI,
    (fun n => oscillating_endpoint_interior n zero_lt_one), hRight, ?_⟩
  · change eVariationOn (oscillatingStieltjesEndpoint n) (Icc 0 1) ≠ ⊤
    rw [oscillating_endpoint_variation]
    exact ENNReal.one_ne_top
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Filter.Eventually.of_forall ?_
    intro n t ht
    simpa only [oscillating_endpoint_interior n ht.2, dist_self] using hε
  · have hEq : (fun n => integral I IntegrationParams.Riemann (fun _ => (1 : ℝ))
        (increments (oscillatingStieltjesEndpoint n)).toSMul) = fun n => oscillatingStieltjesEndpoint n 1 :=
      funext fun n => (hI n).integral_eq.trans (oscillating_endpoint_at_one n).symm
    change ∀ ℓ, ¬ Tendsto (fun n => integral I IntegrationParams.Riemann (fun _ => (1 : ℝ))
      (increments (oscillatingStieltjesEndpoint n)).toSMul) atTop (𝓝 ℓ)
    rw [hEq]
    exact hRight

/-- The shrinking rectangular pulses of exercise 21.4. Conclusions at
individual indices are stated for n ≥ 3. -/
noncomputable def shrinkingStieltjesPulse (n : ℕ) : ℝ → ℝ :=
  (Ico (1 / (n : ℝ)) (2 / (n : ℝ))).indicator 1

private theorem pulse_thresholds {n : ℕ} (hn : 3 ≤ n) :
    0 < (1 : ℝ) / n ∧ (1 : ℝ) / n < 2 / n ∧ (2 : ℝ) / n < 1 := by
  have hThree : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hPos : 0 < (n : ℝ) := by linarith
  exact ⟨one_div_pos.mpr hPos, div_lt_div_of_pos_right (by norm_num) hPos,
    (div_lt_iff₀ hPos).mpr (by linarith)⟩

/-- The pulses tend pointwise to zero on the entire closed interval. -/
theorem shrinking_pulse_pointwise_limit {t : ℝ} (ht : t ∈ Icc 0 1) :
    Tendsto (fun n => shrinkingStieltjesPulse n t) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  rcases ht.1.lt_or_eq with hPos | hZero
  · filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_lt_const hPos] with n hn
    exact (indicator_of_notMem (s := Ico (1 / (n : ℝ)) (2 / (n : ℝ)))
      (fun hh => (not_lt_of_ge hn.le) hh.2) (1 : ℝ → ℝ)).symm
  · subst t
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    exact (indicator_of_notMem (s := Ico (1 / (n : ℝ)) (2 / (n : ℝ)))
      (fun hh => (not_le_of_gt (pulse_thresholds hn).1) hh.1) (1 : ℝ → ℝ)).symm

/-- The ascending and descending pieces each contribute exactly one unit of variation. -/
theorem shrinking_pulse_variation {n : ℕ} (hn : 3 ≤ n) :
    eVariationOn (shrinkingStieltjesPulse n) (Icc 0 1) = 2 := by
  let u : ℝ := 1 / (n : ℝ)
  let v : ℝ := 2 / (n : ℝ)
  let g := shrinkingStieltjesPulse n
  obtain ⟨hu, huv, hv⟩ := pulse_thresholds hn
  have hg₀ : g 0 = 0 := indicator_of_notMem
    (fun (h : (0 : ℝ) ∈ Ico u v) => (not_le_of_gt hu) h.1) (1 : ℝ → ℝ)
  have hgu : g u = 1 := indicator_of_mem (show u ∈ Ico u v from ⟨le_rfl, huv⟩) (1 : ℝ → ℝ)
  have hg₁ : g 1 = 0 := indicator_of_notMem
    (fun (h : (1 : ℝ) ∈ Ico u v) => (not_lt_of_ge hv.le) h.2) (1 : ℝ → ℝ)
  have hMono : MonotoneOn g (Icc 0 u) := by
    intro x hx y hy hxy
    change (Ico u v).indicator (1 : ℝ → ℝ) x ≤ (Ico u v).indicator (1 : ℝ → ℝ) y
    by_cases h : x ∈ Ico u v
    · rw [indicator_of_mem h, indicator_of_mem (show y ∈ Ico u v from
        ⟨h.1.trans hxy, hy.2.trans_lt huv⟩), Pi.one_apply, Pi.one_apply]
    · simp only [indicator_of_notMem h]
      by_cases hy' : y ∈ Ico u v <;> simp [hy']
  have hAnti : AntitoneOn g (Icc u 1) := by
    intro x hx y hy hxy
    change (Ico u v).indicator (1 : ℝ → ℝ) y ≤ (Ico u v).indicator (1 : ℝ → ℝ) x
    by_cases h : y ∈ Ico u v
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ Ico u v from ⟨hx.1, hxy.trans_lt h.2⟩), Pi.one_apply, Pi.one_apply]
    · simp only [indicator_of_notMem h]
      by_cases hx' : x ∈ Ico u v <;> simp [hx']
  have hSplit : eVariationOn g (Icc 0 u) + eVariationOn g (Icc u 1) = eVariationOn g (Icc 0 1) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc g (s := univ) hu.le (huv.trans hv).le
      (mem_univ u)
  change eVariationOn g (Icc 0 1) = 2
  rw [← hSplit, variation_eq_of_monotoneOn hu.le hMono,
    variation_eq_of_antitoneOn (huv.trans hv).le hAnti, hg₀, hgu, hg₁]
  norm_num

private theorem variation_const_zero : eVariationOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) = 0 :=
  (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self 0

/-- In this example the comparison between the variation of the limit and the
lower limit of the variations is strict. -/
theorem shrinking_pulse_strict_variation_liminf :
    let L := fun n => (eVariationOn (shrinkingStieltjesPulse n) (Icc 0 1)).toReal
    eVariationOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) = 0 ∧ liminf L atTop = 2 ∧
    (eVariationOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1)).toReal < liminf L atTop := by
  have h : Tendsto (fun n => (eVariationOn (shrinkingStieltjesPulse n) (Icc 0 1)).toReal)
      atTop (𝓝 (2 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    rw [shrinking_pulse_variation hn]
    norm_num
  exact ⟨variation_const_zero, h.liminf_eq, by rw [variation_const_zero, ENNReal.toReal_zero, h.liminf_eq]; norm_num⟩

private theorem pulse_indicator_as_difference {u v : ℝ} (huv : u ≤ v) :
    (Ico u v).indicator (1 : ℝ → ℝ) =
      ((Ici u).indicator (1 : ℝ → ℝ)) + (-1 : ℝ) • ((Ici v).indicator (1 : ℝ → ℝ)) := by
  funext t
  by_cases hv : v ≤ t
  · simp [indicator, huv.trans hv, hv, not_lt_of_ge hv]
  · by_cases hu : u ≤ t <;> simp [indicator, hu, hv, lt_of_not_ge hv]

/-- Direct evaluation by the two closed jumps. -/
theorem shrinking_pulse_hasIntegral {n : ℕ} (hn : 3 ≤ n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    HasIntegral (intervalBox (a := 0) (b := 1) zero_lt_one) IntegrationParams.Riemann
      (fun x => f (x 0)) (increments (shrinkingStieltjesPulse n)).toSMul (f (1 / n) - f (2 / n)) := by
  obtain ⟨hu, huv, hv⟩ := pulse_thresholds hn
  have hU := hasIntegral_closedStep zero_lt_one hu (huv.trans hv).le (hf _ ⟨hu.le, (huv.trans hv).le⟩)
  have hV := hasIntegral_closedStep zero_lt_one (hu.trans huv) hv.le (hf _ ⟨(hu.trans huv).le, hv.le⟩)
  rw [shrinkingStieltjesPulse, pulse_indicator_as_difference huv.le]
  simpa only [neg_one_mul, sub_eq_add_neg] using hasIntegral_add_smul_integrator hU hV (-1)

/-- The direct Stieltjes computation tends to the actual integral of the
pointwise limit, the constant-zero integrator. -/
theorem shrinking_pulse_integrals_tendsto {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    let I := intervalBox (a := 0) (b := 1) zero_lt_one
    let F := fun x : Fin 1 → ℝ => f (x 0)
    HasIntegral I IntegrationParams.Riemann F (increments (fun _ => 0)).toSMul 0 ∧
      Tendsto (fun n => integral I IntegrationParams.Riemann F
        (increments (shrinkingStieltjesPulse n)).toSMul) atTop (𝓝 0) := by
  have hEventually (u : ℕ → ℝ) (hU : ∀ n ≥ 3, u n ∈ Icc 0 1) :
      ∀ᶠ n in atTop, u n ∈ Icc 0 1 :=
    (eventually_ge_atTop (3 : ℕ)).mono fun n hn => hU n hn
  have hUPoint := hEventually (fun n => 1 / (n : ℝ)) fun _ hn =>
    ⟨(pulse_thresholds hn).1.le, ((pulse_thresholds hn).2.1.trans (pulse_thresholds hn).2.2).le⟩
  have hVPoint := hEventually (fun n => 2 / (n : ℝ)) fun _ hn =>
    ⟨((pulse_thresholds hn).1.trans (pulse_thresholds hn).2.1).le, (pulse_thresholds hn).2.2.le⟩
  have hF0 := hf 0 (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  have hUWithin : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ), hUPoint⟩
  have hVWithin : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ), hVPoint⟩
  have hU := hF0.tendsto.comp hUWithin
  have hV := hF0.tendsto.comp hVWithin
  refine ⟨?_, ?_⟩
  · dsimp only
    unfold HasIntegral
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall ?_)
    intro π
    simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, increments_apply,
      sub_self, zero_mul, Finset.sum_const_zero]
  · have hDiff : Tendsto (fun n : ℕ => f (1 / n) - f (2 / n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using hU.sub hV
    exact hDiff.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun _ hn =>
      (shrinking_pulse_hasIntegral hn hf).integral_eq.symm)

end MathLibrary.Analysis.RiemannStieltjes
