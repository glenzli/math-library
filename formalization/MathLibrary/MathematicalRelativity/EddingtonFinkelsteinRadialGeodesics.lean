import MathLibrary.MathematicalRelativity.EddingtonFinkelsteinCausalDirections
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-! # Radial affine null geodesics for the regular advanced metric -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The derivative of the actual radial metric coefficient.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem schwarzschildF_hasDerivAt (rₛ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildF rₛ) (rₛ / r ^ 2) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_inv hr).const_mul rₛ)
  simpa [schwarzschildF, div_eq_mul_inv, mul_comm] using h

/-- The time–radial restriction of the advanced-coordinate metric.
Math Workspace anchor: h-2b792b242ae70cc0 -/
def efRadialPairing (c rₛ r : ℝ) (u w : ℝ × ℝ) : ℝ :=
  c ^ 2 * schwarzschildF rₛ r * u.1 * w.1 - c * (u.1 * w.2 + u.2 * w.1)

/-- The radial Christoffel bilinear expression in the advanced chart.
Math Workspace anchor: h-2b792b242ae70cc0 -/
def efRadialConnection (c rₛ r : ℝ) (u w : ℝ × ℝ) : ℝ × ℝ :=
  let f' := rₛ / r ^ 2
  ((c * f' / 2) * u.1 * w.1,
   (c ^ 2 * schwarzschildF rₛ r * f' / 2) * u.1 * w.1 -
     (c * f' / 2) * (u.1 * w.2 + u.2 * w.1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ef_radial_pair_left (c rₛ r : ℝ) (angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u : ℝ × ℝ) (w : ℝ × ℝ × E) :
    efAdvancedPairing c rₛ r angular (u.1,u.2,0) w =
      efRadialPairing c rₛ r u (w.1,w.2.1) := by
  simp [efAdvancedPairing, efRadialPairing]

private theorem ef_radial_pair_derivative (c rₛ : ℝ) {r : ℝ} (hr : r ≠ 0) (u w : ℝ × ℝ) :
    HasDerivAt (fun s => efRadialPairing c rₛ s u w)
      (c ^ 2 * (rₛ / r ^ 2) * u.1 * w.1) r := by
  have h := ((((schwarzschildF_hasDerivAt rₛ hr).const_mul (c ^ 2)).mul_const u.1).mul_const w.1).sub_const
    (c * (u.1 * w.2 + u.2 * w.1))
  exact h

/-- The expression satisfies the metric Koszul identity for two radial
directions and an arbitrary test direction. Even variable angular coefficients
give zero angular acceleration for these radial directions.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem ef_radial_connection_koszul (c rₛ : ℝ) {r : ℝ} (hr : r ≠ 0)
    (angular : ℝ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) (w : ℝ × ℝ × E) :
    let Γ := efRadialConnection c rₛ r u v
    2 * efAdvancedPairing c rₛ r (angular r) (Γ.1, Γ.2, 0) w =
      u.2 * deriv (fun s => efAdvancedPairing c rₛ s (angular s) (v.1,v.2,0) w) r +
      v.2 * deriv (fun s => efAdvancedPairing c rₛ s (angular s) (u.1,u.2,0) w) r -
      w.2.1 * deriv (fun s => efAdvancedPairing c rₛ s (angular s) (u.1,u.2,0) (v.1,v.2,0)) r := by
  intro Γ
  simp_rw [ef_radial_pair_left]
  rw [(ef_radial_pair_derivative c rₛ hr v (w.1,w.2.1)).deriv,
    (ef_radial_pair_derivative c rₛ hr u (w.1,w.2.1)).deriv,
    (ef_radial_pair_derivative c rₛ hr u v).deriv]
  simp only [Γ, efRadialConnection, efRadialPairing]
  ring

/-- The actual radial null condition factors into the constant-`v` direction
and the branch `dr/dv = cF(r)/2`.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem ef_radial_null_direction {c : ℝ} (hc : 0 < c) (rₛ r : ℝ) (u : ℝ × ℝ) :
    efRadialPairing c rₛ r u u = 0 ↔
      u.1 = 0 ∨ u.2 = (c * schwarzschildF rₛ r / 2) * u.1 := by
  have hFormula : efRadialPairing c rₛ r u u =
      (c * u.1) * (c * schwarzschildF rₛ r * u.1 - 2 * u.2) := by
    simp only [efRadialPairing]
    ring
  constructor
  · intro h
    rw [hFormula, mul_eq_zero, mul_eq_zero] at h
    rcases h with (hc0 | ht) | hrad
    · exact (hc.ne' hc0).elim
    · exact Or.inl ht
    · exact Or.inr (by linarith only [hrad])
  · rintro (ht | hrad)
    · simp [hFormula, ht]
    · rw [hFormula, hrad]
      ring

/-- A constant-`v` decreasing-radius ray has an actual affine parametrization
and satisfies the radial geodesic equation.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem ef_incoming_radial_affine (c rₛ v₀ r₀ s₀ : ℝ) :
    let γ := fun s : ℝ => (v₀,r₀-s)
    let k : ℝ × ℝ := (0,-1)
    HasDerivAt γ k s₀ ∧ HasDerivAt (fun s => deriv γ s) 0 s₀ ∧
      efRadialConnection c rₛ (r₀-s₀) k k = 0 ∧ efRadialPairing c rₛ (r₀-s₀) k k = 0 := by
  intro γ k
  have hVel (s : ℝ) : HasDerivAt γ k s := by
    simpa [γ, k] using HasDerivAt.prodMk (hasDerivAt_const s v₀)
      ((hasDerivAt_id s).neg.const_add r₀)
  refine ⟨hVel s₀, ?_, ?_, ?_⟩
  · simp_rw [fun s => (hVel s).deriv]
    exact hasDerivAt_const s₀ k
  · simp [k, efRadialConnection]
  · simp [k, efRadialPairing]

/-- An affine-radius representative of the second null branch, away from the
horizon. Only differences of the extended real logarithmic tortoise expression
are used on each side.
Math Workspace anchor: h-2b792b242ae70cc0 -/
def efOutwardRadialPath (c rₛ r₀ v₀ s₀ : ℝ) : ℝ × ℝ :=
  (v₀ + (2 / c) * (schwarzschildTortoise rₛ s₀ - schwarzschildTortoise rₛ r₀), s₀)

private theorem schwarzschildF_ne_zero {rₛ r : ℝ} (hr : r ≠ 0) (hApart : r ≠ rₛ) :
    schwarzschildF rₛ r ≠ 0 := by
  have h : schwarzschildF rₛ r = (r - rₛ) / r := by unfold schwarzschildF; field_simp
  rw [h]
  exact div_ne_zero (sub_ne_zero.mpr hApart) hr

private theorem efOutwardRadialPath_derivative {c rₛ r : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ)
    (hr : 0 < r) (hApart : r ≠ rₛ) (r₀ v₀ : ℝ) :
    HasDerivAt (efOutwardRadialPath c rₛ r₀ v₀) ((2 / (c * schwarzschildF rₛ r),1) : ℝ × ℝ) r := by
  have hU := (((schwarzschildTortoise_hasDerivAt hₛ hr hApart).sub_const
    (schwarzschildTortoise rₛ r₀)).const_mul (2 / c)).const_add v₀
  change HasDerivAt (fun s => (v₀ + (2 / c) * (schwarzschildTortoise rₛ s -
    schwarzschildTortoise rₛ r₀),s)) _ r
  convert HasDerivAt.prodMk hU (hasDerivAt_id r) using 1
  apply Prod.ext
  · simp only
    field_simp
  · rfl

/-- Off the horizon the second branch is an actual affine null geodesic
with its radial coordinate as affine parameter.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem ef_outward_radial_affine {c rₛ r : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ)
    (hr : 0 < r) (hApart : r ≠ rₛ) (r₀ v₀ : ℝ) :
    let γ := efOutwardRadialPath c rₛ r₀ v₀
    let k : ℝ × ℝ := (2 / (c * schwarzschildF rₛ r),1)
    let A : ℝ × ℝ := (-(2 / c) * ((rₛ / r ^ 2) / schwarzschildF rₛ r ^ 2),0)
    HasDerivAt γ k r ∧ HasDerivAt (fun s => deriv γ s) A r ∧
      A + efRadialConnection c rₛ r k k = 0 ∧ efRadialPairing c rₛ r k k = 0 := by
  intro γ k A
  have hF := schwarzschildF_ne_zero hr.ne' hApart
  have hD := efOutwardRadialPath_derivative hc hₛ hr hApart r₀ v₀
  have hNear : ∀ᶠ s in 𝓝 r, 0 < s ∧ s ≠ rₛ := by
    have hPos : ∀ᶠ s in 𝓝 r, 0 < s := Ioi_mem_nhds hr
    have hDifferent : ∀ᶠ s in 𝓝 r, s ≠ rₛ :=
      isClosed_singleton.isOpen_compl.mem_nhds hApart
    exact hPos.and hDifferent
  have hSpecific : (fun s => deriv γ s) =ᶠ[𝓝 r]
      (fun s => (2 / (c * schwarzschildF rₛ s), (1 : ℝ))) := by
    filter_upwards [hNear] with s hs
    exact (efOutwardRadialPath_derivative hc hₛ hs.1 hs.2 r₀ v₀).deriv
  have hInv := ((schwarzschildF_hasDerivAt rₛ hr.ne').inv hF).const_mul (2 / c)
  have hAcc : HasDerivAt (fun s => (2 / (c * schwarzschildF rₛ s), (1 : ℝ))) A r := by
    convert HasDerivAt.prodMk hInv (hasDerivAt_const r (1 : ℝ)) using 1
    · funext s
      apply Prod.ext
      · change 2 / (c * schwarzschildF rₛ s) = 2 / c * (schwarzschildF rₛ s)⁻¹
        ring
      · rfl
    · apply Prod.ext
      · simp only [A]
        ring
      · rfl
  refine ⟨hD, hAcc.congr_of_eventuallyEq hSpecific, ?_, ?_⟩
  · apply Prod.ext
    · simp only [A, k, efRadialConnection, Prod.fst_add, Prod.fst_zero]
      field_simp [hF]
      ring
    · simp only [A, k, efRadialConnection, Prod.snd_add, Prod.snd_zero]
      field_simp [hF]
      ring
  · simp only [k, efRadialPairing]
    field_simp [hF]
    ring

/-- The second branch at the horizon is the constant-radius null generator.
A logarithmic advanced-time label gives an affine parametrization.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem ef_horizon_generator_affine {c rₛ s₀ : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ)
    (hs₀ : 0 < s₀) (v₀ : ℝ) :
    let γ := fun s : ℝ => (v₀ + (2 * rₛ / c) * Real.log s,rₛ)
    let k : ℝ × ℝ := ((2 * rₛ / c) / s₀,0)
    let A : ℝ × ℝ := (-(2 * rₛ / c) / s₀ ^ 2,0)
    HasDerivAt γ k s₀ ∧ HasDerivAt (fun s => deriv γ s) A s₀ ∧
      A + efRadialConnection c rₛ rₛ k k = 0 ∧ efRadialPairing c rₛ rₛ k k = 0 := by
  intro γ k A
  have hVel (s : ℝ) (hs : 0 < s) : HasDerivAt γ ((2 * rₛ / c) / s,0) s := by
    have hLog := ((Real.hasDerivAt_log hs.ne').const_mul (2 * rₛ / c)).const_add v₀
    change HasDerivAt (fun x => (v₀ + (2 * rₛ / c) * Real.log x,rₛ)) _ s
    simpa only [div_eq_mul_inv] using HasDerivAt.prodMk hLog (hasDerivAt_const s rₛ)
  have hActual : (fun s => deriv γ s) =ᶠ[𝓝 s₀] (fun s => ((2 * rₛ / c) / s, (0 : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs
    exact (hVel s hs).deriv
  have hInv := (hasDerivAt_inv hs₀.ne').const_mul (2 * rₛ / c)
  have hAcc : HasDerivAt (fun s => ((2 * rₛ / c) / s, (0 : ℝ))) A s₀ := by
    simpa only [A, div_eq_mul_inv, mul_neg, neg_mul] using
      HasDerivAt.prodMk hInv (hasDerivAt_const s₀ (0 : ℝ))
  have hF : schwarzschildF rₛ rₛ = 0 := by simp [schwarzschildF, hₛ.ne']
  refine ⟨hVel s₀ hs₀, hAcc.congr_of_eventuallyEq hActual, ?_, ?_⟩
  · apply Prod.ext
    · simp only [A, k, efRadialConnection, Prod.fst_add, Prod.fst_zero]
      field_simp
      ring
    · simp [A, k, efRadialConnection, hF]
  · simp [k, efRadialPairing, hF]

/-- The incoming affine path has events on both sides of its horizon event,
remaining at positive radius for the stated parameter increment.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem ef_incoming_crosses_horizon {rₛ r₀ ε : ℝ} (hε : 0 < ε) (hSize : ε < rₛ) (v₀ : ℝ) :
    let γ := fun s : ℝ => (v₀,r₀-s)
    let s₀ := r₀-rₛ
    rₛ < (γ (s₀-ε)).2 ∧ (γ s₀).2 = rₛ ∧ 0 < (γ (s₀+ε)).2 ∧ (γ (s₀+ε)).2 < rₛ := by
  intro γ s₀
  dsimp only [γ, s₀]
  exact ⟨by linarith, by ring, by linarith, by linarith⟩

/-- A continuous future causal curve in the regular chart stays at or below
its initial radius if that radius is strictly inside the horizon. The proof
uses the first crossing of any larger level below the horizon.
Math Workspace anchor: h-2b792b242ae70cc0 -/
theorem ef_future_curve_no_outward_return {c rₛ a b : ℝ} (hc : 0 < c) (hab : a ≤ b)
    (γ : ℝ → ℝ × ℝ × E) (hCont : ContinuousOn γ (Icc a b))
    (angular : ℝ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hAngular : ∀ s z, z ≠ 0 → 0 < angular s z z)
    (hRadius : ∀ s ∈ Icc a b, 0 < (γ s).2.1) (hStart : (γ a).2.1 < rₛ)
    (hCausal : ∀ s ∈ Ioo a b, ∃ u, HasDerivAt γ u s ∧ EFFutureCausal c rₛ (γ s).2.1 (angular s) u) :
    (γ b).2.1 ≤ (γ a).2.1 := by
  let r := fun s => (γ s).2.1
  have hRadCont : ContinuousOn r (Icc a b) := (continuous_fst.comp continuous_snd).comp_continuousOn hCont
  have hRate (s : ℝ) (hs : s ∈ Ioo a b) :
      ∃ d, HasDerivAt r d s ∧ (r s < rₛ → d < 0) := by
    obtain ⟨u, hu, hC⟩ := hCausal s hs
    let radialProjection := (ContinuousLinearMap.fst ℝ ℝ E).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
    have hProj : HasFDerivAt radialProjection radialProjection (γ s) := radialProjection.hasFDerivAt
    have hDer := hProj.comp_hasDerivAt s hu
    change HasDerivAt r u.2.1 s at hDer
    exact ⟨u.2.1, hDer, fun hin => ef_future_causal_interior hc
      (hRadius s (Ioo_subset_Icc_self hs)) hin (hAngular s) hC⟩
  change r b ≤ r a
  by_contra! hEnd
  let L := (r a + min (r b) rₛ) / 2
  have hLow : r a < L := by
    have h := lt_min hEnd hStart
    dsimp only [L]
    linarith
  have hHigh : L < rₛ := by
    have h := min_le_right (r b) rₛ
    dsimp only [L]
    linarith
  have hEndAbove : L < r b := by
    have h := min_le_left (r b) rₛ
    dsimp only [L]
    linarith
  let D := Icc a b
  let level := (fun t : D => r t) ⁻¹' ({L} : Set ℝ)
  let hits := Subtype.val '' level
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  have hRestrict : Continuous (fun t : D => r t) :=
    continuousOn_iff_continuous_restrict.mp hRadCont
  have hLevel : IsClosed level := isClosed_singleton.preimage hRestrict
  have hHits : IsCompact hits := hLevel.isCompact.image continuous_subtype_val
  have hNonempty : hits.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc hab hRadCont ⟨hLow.le, hEndAbove.le⟩
    exact ⟨s, ⟨⟨s, hs⟩, he, rfl⟩⟩
  obtain ⟨m, hm, hFirst⟩ := hHits.exists_isLeast hNonempty
  obtain ⟨⟨q, hq⟩, hqVal, rfl⟩ := hm
  change r q = L at hqVal
  have hBefore (s : ℝ) (hs : s ∈ Ioo a q) : r s < L := by
    by_contra! he
    have hSubset : Icc a s ⊆ Icc a b := Icc_subset_Icc_right (hs.2.le.trans hq.2)
    obtain ⟨u, hu, hEq⟩ := intermediate_value_Icc hs.1.le (hRadCont.mono hSubset) ⟨hLow.le, he⟩
    have huHit : u ∈ hits := ⟨⟨u, hSubset hu⟩, hEq, rfl⟩
    exact (not_lt_of_ge (hFirst huHit)) (hu.2.trans_lt hs.2)
  have hAnti : AntitoneOn r (Icc a q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a q) (hRadCont.mono (Icc_subset_Icc_right hq.2))
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hD, _⟩ := hRate t ⟨ht.1, ht.2.trans_le hq.2⟩
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hD, hSign⟩ := hRate t ⟨ht.1, ht.2.trans_le hq.2⟩
      exact hD.deriv ▸ (hSign ((hBefore t ht).trans hHigh)).le
  have hLe := hAnti (left_mem_Icc.mpr hq.1) (right_mem_Icc.mpr hq.1) hq.1
  exact (not_le_of_gt hLow) (hqVal ▸ hLe)

end

end MathLibrary.MathematicalRelativity
