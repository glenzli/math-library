import MathLibrary.MathematicalRelativity.SchwarzschildCriticalWinding

/-! # Continuous and integer winding counts near the Schwarzschild threshold -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter
open scoped Topology

private theorem critical_impact_loss_strict_mono : StrictMonoOn schwarzschildCriticalImpactLoss (Icc 0 2) := by
  have hd (δ : ℝ) : HasDerivAt schwarzschildCriticalImpactLoss (3 / 4 * δ * (2 - δ)) δ := by
    have h2 := ((hasDerivAt_pow 2 δ).const_mul (3 : ℝ)).div_const 4
    have h3 := (hasDerivAt_pow 3 δ).div_const (4 : ℝ)
    convert h2.sub h3 using 1
    norm_num
    ring
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr hx.2)

private theorem critical_impact_radicand_positive {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 2) :
    0 < 1 - schwarzschildCriticalImpactLoss δ := by
  have hEq : 1 - schwarzschildCriticalImpactLoss δ = (1 - δ / 2) ^ 2 * (1 + δ) := by
    unfold schwarzschildCriticalImpactLoss
    ring
  rw [hEq]
  exact mul_pos (sq_pos_of_pos (by linarith [hδ.2])) (by linarith [hδ.1])

/-- The physically normalized impact excess is strictly increasing in the
exterior gap, and runs through all positive values.
Math Workspace anchor: h-a5693880c27b4ad5 -/
theorem schwarzschild_critical_excess_range :
    StrictMonoOn schwarzschildCriticalImpactExcess (Ioo (0 : ℝ) 2) ∧
      ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) 2, schwarzschildCriticalImpactExcess δ = ε := by
  constructor
  · intro s hs t ht hst
    have hQ := critical_impact_loss_strict_mono (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst
    have hS := critical_impact_radicand_positive hs
    have hT := critical_impact_radicand_positive ht
    have hLt := Real.sqrt_lt_sqrt hT.le (sub_lt_sub_left hQ 1)
    unfold schwarzschildCriticalImpactExcess
    exact sub_lt_sub_right ((inv_lt_inv₀ (Real.sqrt_pos.mpr hS) (Real.sqrt_pos.mpr hT)).2 hLt) _
  · intro ε hε
    let u := (1 + ε)⁻¹
    let target := 1 - u ^ 2
    have hu : 0 < u := inv_pos.mpr (by positivity)
    have hu1 : u < 1 := (inv_lt_one₀ (by positivity)).2 (by linarith)
    have hSq : u ^ 2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ hu.le (by norm_num)).2 hu1
    have ht : target ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hSq,sub_lt_self _ (sq_pos_of_pos hu)⟩
    have hC : Continuous schwarzschildCriticalImpactLoss := by unfold schwarzschildCriticalImpactLoss; fun_prop
    have hL : schwarzschildCriticalImpactLoss 0 = 0 := by norm_num [schwarzschildCriticalImpactLoss]
    have hR : schwarzschildCriticalImpactLoss 2 = 1 := by norm_num [schwarzschildCriticalImpactLoss]
    have hRange : target ∈ Icc (schwarzschildCriticalImpactLoss 0) (schwarzschildCriticalImpactLoss 2) := by
      rw [hL,hR]
      exact Ioo_subset_Icc_self ht
    obtain ⟨δ,hδ,hEq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hC.continuousOn hRange
    have hNeL : schwarzschildCriticalImpactLoss δ ≠ schwarzschildCriticalImpactLoss 0 := by
      rw [hEq,hL]
      exact ht.1.ne'
    have hNeR : schwarzschildCriticalImpactLoss δ ≠ schwarzschildCriticalImpactLoss 2 := by
      rw [hEq,hR]
      exact ht.2.ne
    refine ⟨δ,⟨lt_of_le_of_ne hδ.1 (fun h => hNeL (congrArg _ h.symm)),
      lt_of_le_of_ne hδ.2 (fun h => hNeR (congrArg _ h))⟩,?_⟩
    unfold schwarzschildCriticalImpactExcess
    rw [hEq,show (1 : ℝ) - target = u ^ 2 by dsimp only [target]; ring,Real.sqrt_sq hu.le]
    simp [u]

/-- The unique exterior gap associated with a positive physical impact
excess. Its value outside the physical domain is irrelevant to the limit.
Math Workspace anchor: h-a5693880c27b4ad5 -/
noncomputable def schwarzschildCriticalGapAtExcess (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (schwarzschild_critical_excess_range.2 ε h) else 1

private theorem critical_gap_at_excess_spec {ε : ℝ} (hε : 0 < ε) :
    schwarzschildCriticalGapAtExcess ε ∈ Ioo (0 : ℝ) 2 ∧
      schwarzschildCriticalImpactExcess (schwarzschildCriticalGapAtExcess ε) = ε := by
  unfold schwarzschildCriticalGapAtExcess
  rw [dif_pos hε]
  exact Classical.choose_spec (schwarzschild_critical_excess_range.2 ε hε)

/-- The unrounded count of revolutions at the given physical impact excess.
Math Workspace anchor: h-a5693880c27b4ad5 -/
def schwarzschildCriticalTurns (ε : ℝ) : ℝ :=
  schwarzschildCriticalAzimuthAtGap (schwarzschildCriticalGapAtExcess ε) / (2 * Real.pi)

/-- Reading the unwrapped angle through the impact or the turning gap gives
exactly the same physical winding count.
Math Workspace anchor: h-a5693880c27b4ad5 -/
theorem schwarzschild_critical_turns_at_gap {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 2) :
    schwarzschildCriticalTurns (schwarzschildCriticalImpactExcess δ) =
      schwarzschildCriticalAzimuthAtGap δ / (2 * Real.pi) := by
  have hε : 0 < schwarzschildCriticalImpactExcess δ :=
    (div_pos (sq_pos_of_pos hδ.1) (by norm_num)).trans_le (schwarzschild_critical_impact_excess_lower hδ)
  obtain ⟨hG,hE⟩ := critical_gap_at_excess_spec hε
  have hId := schwarzschild_critical_excess_range.1.injOn hG hδ hE
  unfold schwarzschildCriticalTurns
  rw [hId]

private theorem critical_turns_normalized_limit :
    Tendsto (fun ε => schwarzschildCriticalTurns ε + Real.log ε / (2 * Real.pi)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log schwarzschildStrongDeflectionConstant / (2 * Real.pi))) := by
  let R := 2 * Real.pi
  let δ := schwarzschildCriticalGapAtExcess
  have hPhase : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), δ ε ∈ Ioo (0 : ℝ) 2 ∧
      schwarzschildCriticalImpactExcess (δ ε) = ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact critical_gap_at_excess_spec hε
  have hSqrt : Tendsto (fun ε : ℝ => Real.sqrt (8 * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hC : Continuous (fun ε : ℝ => Real.sqrt (8 * ε)) := by fun_prop
    simpa only [mul_zero,Real.sqrt_zero] using hC.continuousAt.tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ δ ε ∧ δ ε ≤ Real.sqrt (8 * ε) := by
    filter_upwards [hPhase,self_mem_nhdsWithin] with ε h hε
    have hw := schwarzschild_critical_impact_excess_lower h.1
    rw [h.2] at hw
    refine ⟨h.1.1.le,(sq_le_sq₀ h.1.1.le (Real.sqrt_nonneg _)).1 ?_⟩
    have hε' : 0 < ε := hε
    rw [Real.sq_sqrt (by positivity)]
    linarith only [hw]
  have hLim : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (hBound.mono (fun _ h => h.1)) (hBound.mono (fun _ h => h.2)) hSqrt
  have hWithin : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hLim,hPhase.mono (fun _ h => h.1.1)⟩
  have hShift := (schwarzschild_critical_deflection_gap_limit.comp hWithin).add_const Real.pi
  have hNorm := hShift.div_const R
  rw [sub_add_cancel] at hNorm
  apply hNorm.congr'
  filter_upwards [hPhase] with ε h
  change (schwarzschildDeflectionAngle ((2 - δ ε) / 3) +
      Real.log (schwarzschildCriticalImpactExcess (δ ε)) + Real.pi) / R = _
  rw [h.2]
  unfold schwarzschildCriticalTurns schwarzschildCriticalAzimuthAtGap schwarzschildDeflectionAngle
  change (schwarzschildDeflectionAzimuth ((2 - δ ε) / 3) - Real.pi + Real.log ε + Real.pi) / R =
    schwarzschildDeflectionAzimuth ((2 - δ ε) / 3) / R + Real.log ε / R
  ring

/-- Taking the floor changes the leading logarithmic winding count only by
a bounded quantity as the physical impact excess tends to zero.
Math Workspace anchor: h-a5693880c27b4ad5 -/
theorem schwarzschild_critical_floor_turns_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(⌊schwarzschildCriticalTurns ε⌋ : ℝ) - Real.log (1 / ε) / (2 * Real.pi)| ≤ C := by
  let K := Real.log schwarzschildStrongDeflectionConstant / (2 * Real.pi)
  refine ⟨|K| + 2,by positivity,?_⟩
  have hNear := critical_turns_normalized_limit.eventually (Metric.ball_mem_nhds K (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hNear] with ε hε
  rw [Real.dist_eq] at hε
  obtain ⟨hL,hH⟩ := abs_lt.mp hε
  have hFloor := Int.floor_le (schwarzschildCriticalTurns ε)
  have hFloor' := Int.lt_floor_add_one (schwarzschildCriticalTurns ε)
  rw [one_div,Real.log_inv,neg_div,sub_neg_eq_add]
  exact abs_le.2 ⟨by linarith only [hL,hFloor',neg_abs_le K],by linarith only [hH,hFloor,le_abs_self K]⟩

/-- Multiplying the small positive excess by a fixed positive factor
changes the limiting unrounded turn count by the exact logarithmic shift.
Math Workspace anchor: h-a5693880c27b4ad5 -/
theorem schwarzschild_critical_turns_rescale {scale : ℝ} (hscale : 0 < scale) :
    Tendsto (fun ε => schwarzschildCriticalTurns (scale * ε) - schwarzschildCriticalTurns ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.log scale / (2 * Real.pi))) := by
  let K := Real.log schwarzschildStrongDeflectionConstant / (2 * Real.pi)
  have hOrd : Tendsto (fun ε : ℝ => scale * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => scale * ε) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hc.continuousAt.tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hη : Tendsto (fun ε : ℝ => scale * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hOrd,by
      filter_upwards [self_mem_nhdsWithin] with ε h
      exact mul_pos hscale h⟩
  have hShift := (critical_turns_normalized_limit.comp hη).sub critical_turns_normalized_limit
  have hMove := hShift.sub_const (Real.log scale / (2 * Real.pi))
  change Tendsto _ _ (𝓝 (K - K - Real.log scale / (2 * Real.pi))) at hMove
  rw [sub_self,zero_sub,← neg_div] at hMove
  apply hMove.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  change (schwarzschildCriticalTurns (scale * ε) + Real.log (scale * ε) / (2 * Real.pi)) -
    (schwarzschildCriticalTurns ε + Real.log ε / (2 * Real.pi)) - Real.log scale / (2 * Real.pi) = _
  rw [Real.log_mul hscale.ne' hp.ne']
  ring

private theorem critical_turn_phase_sequence (κ : ℝ) : ∃ ε : ℕ → ℝ,
    Tendsto ε atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᶠ n in atTop, schwarzschildCriticalTurns (ε n) = (n : ℝ) + κ := by
  let β := 2 * Real.pi * κ
  obtain ⟨δ,hPhase⟩ := schwarzschild_critical_winding_gap_schedule β
  let ε := fun n => schwarzschildCriticalImpactExcess (δ n)
  have hGap := (schwarzschild_critical_winding_limits β δ hPhase).1
  have hGap0 : Tendsto δ atTop (𝓝 (0 : ℝ)) := hGap.mono_right nhdsWithin_le_nhds
  let S := fun δ => Real.sqrt (1 - schwarzschildCriticalImpactLoss δ)
  have hC : Continuous S := by dsimp only [S,schwarzschildCriticalImpactLoss]; fun_prop
  have hS0 : S 0 = 1 := by norm_num [S,schwarzschildCriticalImpactLoss]
  have hEpsC : ContinuousAt schwarzschildCriticalImpactExcess 0 :=
    ((hC.continuousAt.inv₀ (by rw [hS0]; norm_num)).sub continuousAt_const)
  have hEps0 : schwarzschildCriticalImpactExcess 0 = 0 := by norm_num [schwarzschildCriticalImpactExcess,
    schwarzschildCriticalImpactLoss]
  have hEps : Tendsto ε atTop (𝓝 0) := by
    rw [← hEps0]
    exact hEpsC.tendsto.comp hGap0
  refine ⟨ε,tendsto_nhdsWithin_iff.2 ⟨hEps,?_⟩,?_⟩
  · filter_upwards [hPhase] with n hn
    exact (div_pos (sq_pos_of_pos hn.1.1) (by norm_num)).trans_le (schwarzschild_critical_impact_excess_lower hn.1)
  · filter_upwards [hPhase] with n hn
    change schwarzschildCriticalTurns (schwarzschildCriticalImpactExcess (δ n)) = _
    rw [schwarzschild_critical_turns_at_gap hn.1,hn.2]
    unfold β
    field_simp [Real.pi_ne_zero]

/-- A half-turn rescaling has two sequences with incompatible integer
increments. The unrounded count shifts by one half on both sequences.
Math Workspace anchor: h-a5693880c27b4ad5 -/
theorem schwarzschild_critical_floor_rescale_no_limit :
    ¬ ∃ c : ℝ, Tendsto
      (fun ε => (⌊schwarzschildCriticalTurns (Real.exp (-Real.pi) * ε)⌋ : ℝ) -
        (⌊schwarzschildCriticalTurns ε⌋ : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  let scale := Real.exp (-Real.pi)
  let F := schwarzschildCriticalTurns
  let N := fun ε => (⌊F (scale * ε)⌋ : ℝ) - (⌊F ε⌋ : ℝ)
  have hHalf : Tendsto (fun ε => F (scale * ε) - F ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have h := schwarzschild_critical_turns_rescale (Real.exp_pos (-Real.pi))
    have hVal : -Real.log scale / (2 * Real.pi) = 1 / 2 := by
      unfold scale
      rw [Real.log_exp,neg_neg]
      field_simp [Real.pi_ne_zero]
    rw [hVal] at h
    exact h
  obtain ⟨ε₁,hLim₁,hPhase₁⟩ := critical_turn_phase_sequence (1 / 4)
  obtain ⟨ε₂,hLim₂,hPhase₂⟩ := critical_turn_phase_sequence (3 / 4)
  have hClose (ε : ℕ → ℝ) (hLim : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
      ∀ᶠ n in atTop, F (scale * ε n) - F (ε n) ∈ Ioo (3 / 8 : ℝ) (5 / 8) :=
    (hHalf.comp hLim).eventually (isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
  have hZero : ∀ᶠ n in atTop, N (ε₁ n) = 0 := by
    filter_upwards [hClose ε₁ hLim₁,hPhase₁] with n hn hPhase
    let j : ℤ := n
    change F (ε₁ n) = (n : ℝ) + 1 / 4 at hPhase
    have hj : (j : ℝ) = n := by norm_cast
    have h0 : ⌊F (ε₁ n)⌋ = j := Int.floor_eq_iff.2 (by rw [hj,hPhase]; constructor <;> linarith)
    have h1 : ⌊F (scale * ε₁ n)⌋ = j := Int.floor_eq_iff.2 (by
      rw [hj]
      constructor <;> linarith only [hn.1,hn.2,hPhase])
    simp only [N,h0,h1,sub_self]
  have hOne : ∀ᶠ n in atTop, N (ε₂ n) = 1 := by
    filter_upwards [hClose ε₂ hLim₂,hPhase₂] with n hn hPhase
    let j : ℤ := n
    change F (ε₂ n) = (n : ℝ) + 3 / 4 at hPhase
    have hj : (j : ℝ) = n := by norm_cast
    have h0 : ⌊F (ε₂ n)⌋ = j := Int.floor_eq_iff.2 (by rw [hj,hPhase]; constructor <;> linarith)
    have h1 : ⌊F (scale * ε₂ n)⌋ = j + 1 := Int.floor_eq_iff.2 (by
      rw [Int.cast_add,Int.cast_one,hj]
      constructor <;> linarith only [hn.1,hn.2,hPhase])
    simp only [N,h0,h1,Int.cast_add,Int.cast_one,add_sub_cancel_left]
  rintro ⟨c,hc⟩
  change Tendsto N (𝓝[>] (0 : ℝ)) (𝓝 c) at hc
  have hZ : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun n => N (ε₁ n)) := hZero.mono (fun _ h => h.symm)
  have hO : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] (fun n => N (ε₂ n)) := hOne.mono (fun _ h => h.symm)
  have hT₀ : Tendsto (fun n => N (ε₁ n)) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' hZ
  have hT₁ : Tendsto (fun n => N (ε₂ n)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr' hO
  have hc₀ := tendsto_nhds_unique (hc.comp hLim₁) hT₀
  have hc₁ := tendsto_nhds_unique (hc.comp hLim₂) hT₁
  linarith only [hc₀,hc₁]

end

end MathLibrary.MathematicalRelativity
