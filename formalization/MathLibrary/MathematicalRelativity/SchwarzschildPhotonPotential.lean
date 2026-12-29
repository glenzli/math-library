import MathLibrary.MathematicalRelativity.SchwarzschildEquatorialGeodesics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! # The exterior null effective potential and its turning radii -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- Differentiate the actual zero-norm potential before using its shape.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_potential_hasDerivAt (M ℓ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildEffectivePotential M 0 ℓ) (2 * ℓ ^ 2 * (3 * M - r) / r ^ 4) r := by
  convert schwarzschild_effective_potential_hasDerivAt M 0 ℓ hr using 1
  unfold schwarzschildF
  field_simp
  ring

/-- The second derivative at the peak is strictly negative for every
nonzero angular momentum.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_peak_second_derivative {M ℓ : ℝ} (hM : 0 < M) (hℓ : ℓ ≠ 0) :
    HasDerivAt (deriv (schwarzschildEffectivePotential M 0 ℓ))
      (-2 * ℓ ^ 2 / (3 * M) ^ 4) (3 * M) ∧ -2 * ℓ ^ 2 / (3 * M) ^ 4 < 0 := by
  have hr : (3 * M : ℝ) ≠ 0 := by positivity
  have hTop := ((hasDerivAt_id (3 * M)).const_sub (3 * M)).const_mul (2 * ℓ ^ 2)
  have h := hTop.div (hasDerivAt_pow 4 (3 * M)) (pow_ne_zero _ hr)
  have hCalc : HasDerivAt (fun r : ℝ => 2 * ℓ ^ 2 * (3 * M - r) / r ^ 4)
      (-2 * ℓ ^ 2 / (3 * M) ^ 4) (3 * M) := by
    convert h using 1
    simp only [mul_neg, mul_one, sub_self, mul_zero, id_eq, Nat.cast_ofNat,
      Nat.reduceSub]
    field_simp
    ring
  refine ⟨hCalc.congr_of_eventuallyEq ?_,
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hℓ)) (by positivity)⟩
  filter_upwards [continuousAt_id.eventually_ne hr] with r hr'
  exact (schwarzschild_null_potential_hasDerivAt M ℓ hr').deriv

/-- The potential vanishes at the exterior boundary and asymptotically,
and has the exact stated value at the critical radius.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_potential_endpoints {M : ℝ} (hM : 0 < M) (ℓ : ℝ) :
    schwarzschildEffectivePotential M 0 ℓ (2 * M) = 0 ∧
      schwarzschildEffectivePotential M 0 ℓ (3 * M) = ℓ ^ 2 / (27 * M ^ 2) ∧
      Tendsto (schwarzschildEffectivePotential M 0 ℓ) (𝓝[>] (2 * M)) (𝓝 0) ∧
      Tendsto (schwarzschildEffectivePotential M 0 ℓ) atTop (𝓝 0) := by
  have h2 : (2 * M : ℝ) ≠ 0 := by positivity
  have h3 : (3 * M : ℝ) ≠ 0 := by positivity
  have hHorizon : schwarzschildEffectivePotential M 0 ℓ (2 * M) = 0 := by
    simp [schwarzschildEffectivePotential, schwarzschildF, h2]
  have hPeak : schwarzschildEffectivePotential M 0 ℓ (3 * M) = ℓ ^ 2 / (27 * M ^ 2) := by
    unfold schwarzschildEffectivePotential schwarzschildF
    field_simp
    ring
  have hCont := (schwarzschild_null_potential_hasDerivAt M ℓ h2).continuousAt
  have hInv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hFirst : Tendsto (fun r : ℝ => 1 - (2 * M) * r⁻¹) atTop (𝓝 1) := by
    simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := 2 * M)).mul hInv)
  have hSecond : Tendsto (fun r : ℝ => ℓ ^ 2 * (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ℓ ^ 2)).mul (hInv.pow 2)
  refine ⟨hHorizon, hPeak, ?_, ?_⟩
  · simpa only [hHorizon] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  · have hFun : schwarzschildEffectivePotential M 0 ℓ =
        fun r => (1 - (2 * M) * r⁻¹) * (ℓ ^ 2 * (r⁻¹) ^ 2) := by
      funext r
      simp [schwarzschildEffectivePotential, schwarzschildF, div_eq_mul_inv, inv_pow]
    rw [hFun]
    simpa only [one_mul] using hFirst.mul hSecond

/-- Strict increase below three masses and strict decrease above it.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_potential_monotonicity {M ℓ : ℝ} (hM : 0 < M) (hℓ : ℓ ≠ 0) :
    StrictMonoOn (schwarzschildEffectivePotential M 0 ℓ) (Icc (2 * M) (3 * M)) ∧
      StrictAntiOn (schwarzschildEffectivePotential M 0 ℓ) (Ici (3 * M)) := by
  have hC (r : ℝ) (hr : 0 < r) :
      ContinuousAt (schwarzschildEffectivePotential M 0 ℓ) r :=
    (schwarzschild_null_potential_hasDerivAt M ℓ hr.ne').continuousAt
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => (hC r ((show 0 < 2 * M by positivity).trans_le hr.1)).continuousWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    have hPos : 0 < r := (show 0 < 2 * M by positivity).trans hr.1
    rw [(schwarzschild_null_potential_hasDerivAt M ℓ hPos.ne').deriv]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr hr.2)) (by positivity)
  · refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun r hr => (hC r ((show 0 < 3 * M by positivity).trans_le hr)).continuousWithinAt) ?_
    intro r hr
    rw [interior_Ici] at hr
    have hPos : 0 < r := (show 0 < 3 * M by positivity).trans hr
    rw [(schwarzschild_null_potential_hasDerivAt M ℓ hPos.ne').deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hr)) (by positivity)

/-- The unique global exterior maximum, inclusive of the boundary value.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_potential_peak {M ℓ r : ℝ} (hM : 0 < M) (hℓ : ℓ ≠ 0)
    (hr : 2 * M ≤ r) :
    schwarzschildEffectivePotential M 0 ℓ r ≤ schwarzschildEffectivePotential M 0 ℓ (3 * M) ∧
      (schwarzschildEffectivePotential M 0 ℓ r =
        schwarzschildEffectivePotential M 0 ℓ (3 * M) ↔ r = 3 * M) := by
  obtain ⟨hLo, hHi⟩ := schwarzschild_null_potential_monotonicity hM hℓ
  rcases lt_trichotomy r (3 * M) with h | rfl | h
  · have hp := hLo (show r ∈ Icc _ _ from ⟨hr,h.le⟩)
      (show 3 * M ∈ Icc (2 * M) (3 * M) from ⟨by linarith,le_rfl⟩) h
    exact ⟨hp.le, ⟨fun he => (hp.ne he).elim, fun he => (h.ne he).elim⟩⟩
  · exact ⟨le_rfl, by simp⟩
  · have hp := hHi (show 3 * M ∈ Ici (3 * M) from mem_Ici.mpr le_rfl) (show r ∈ Ici (3 * M) from h.le) h
    exact ⟨hp.le, ⟨fun he => (hp.ne he).elim, fun he => (h.ne he.symm).elim⟩⟩

/-- The impact parameter with the normalization of the affine energy.
Math Workspace anchor: h-11485d8099523af4 -/
def schwarzschildImpactParameter (e ℓ : ℝ) : ℝ := |ℓ| / e

/-- The positive impact threshold compares exactly with the maximum
of the radial potential in all three cases.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_photon_threshold_iff {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e) :
    let threshold := 3 * Real.sqrt 3 * M
    let peak := schwarzschildEffectivePotential M 0 ℓ (3 * M)
    (schwarzschildImpactParameter e ℓ < threshold ↔ peak < e ^ 2) ∧
      (threshold < schwarzschildImpactParameter e ℓ ↔ e ^ 2 < peak) ∧
      (schwarzschildImpactParameter e ℓ = threshold ↔ e ^ 2 = peak) := by
  intro threshold peak
  have hb : 0 ≤ schwarzschildImpactParameter e ℓ := div_nonneg (abs_nonneg _) he.le
  have ht : 0 < threshold := by dsimp [threshold]; positivity
  have hp : peak = ℓ ^ 2 / (27 * M ^ 2) := (schwarzschild_null_potential_endpoints hM ℓ).2.1
  have htSq : threshold ^ 2 = 27 * M ^ 2 := by
    dsimp [threshold]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hbSq : schwarzschildImpactParameter e ℓ ^ 2 = ℓ ^ 2 / e ^ 2 := by
    rw [schwarzschildImpactParameter, div_pow, sq_abs]
  have hden : 0 < 27 * M ^ 2 := by positivity
  have heSq : 0 < e ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_lt_sq₀ hb ht.le, hbSq, htSq, hp,
      div_lt_iff₀ heSq, div_lt_iff₀ hden, mul_comm (27 * M ^ 2)]
  · rw [← sq_lt_sq₀ ht.le hb, hbSq, htSq, hp,
      lt_div_iff₀ heSq, lt_div_iff₀ hden, mul_comm (27 * M ^ 2)]
  · rw [← sq_eq_sq₀ hb ht.le, hbSq, htSq, hp,
      div_eq_iff heSq.ne', eq_div_iff hden.ne', mul_comm (27 * M ^ 2), eq_comm]

/-- A common rescaling by a positive affine rate preserves the impact parameter.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_impact_parameter_rescale {e ℓ k : ℝ} (he : 0 < e) (hk : 0 < k) :
    schwarzschildImpactParameter (k * e) (k * ℓ) = schwarzschildImpactParameter e ℓ := by
  unfold schwarzschildImpactParameter
  rw [abs_mul, abs_of_pos hk]
  field_simp

private theorem null_potential_continuousOn_above_horizon {M : ℝ} (hM : 0 < M) (ℓ : ℝ) :
    ContinuousOn (schwarzschildEffectivePotential M 0 ℓ) (Ici (2 * M)) := by
  intro r hr
  have hPos : 0 < r := (show 0 < 2 * M by positivity).trans_le hr
  exact (schwarzschild_null_potential_hasDerivAt M ℓ hPos.ne').continuousAt.continuousWithinAt

/-- Above the impact threshold there are exactly two exterior turning radii.
Between them the first radial equation forbids motion.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_two_turning_roots {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hℓ : ℓ ≠ 0) (hHigh : e ^ 2 < schwarzschildEffectivePotential M 0 ℓ (3 * M)) :
    ∃ inner outer : ℝ, 2 * M < inner ∧ inner < 3 * M ∧ 3 * M < outer ∧
      schwarzschildEffectivePotential M 0 ℓ inner = e ^ 2 ∧
      schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2 ∧
      (∀ r, 2 * M < r → (schwarzschildEffectivePotential M 0 ℓ r = e ^ 2 ↔
        r = inner ∨ r = outer)) ∧
      ∀ r ∈ Ioo inner outer, e ^ 2 < schwarzschildEffectivePotential M 0 ℓ r := by
  let V := schwarzschildEffectivePotential M 0 ℓ
  have h23 : 2 * M < 3 * M := by linarith
  obtain ⟨hHorizon, _, _, hInfinity⟩ := schwarzschild_null_potential_endpoints hM ℓ
  change V (2 * M) = 0 at hHorizon
  obtain ⟨hMono,hAnti⟩ := schwarzschild_null_potential_monotonicity hM hℓ
  have hCont := null_potential_continuousOn_above_horizon hM ℓ
  have heSq : 0 < e ^ 2 := by positivity
  have hAtLarge : ∀ᶠ r in atTop, V r < e ^ 2 := hInfinity.eventually (Iio_mem_nhds heSq)
  obtain ⟨large, hLarge, hLargeV⟩ := ((eventually_gt_atTop (3 * M)).and hAtLarge).exists
  obtain ⟨inner, hInnerDomain, hInnerEq⟩ :=
    intermediate_value_Icc h23.le (hCont.mono (fun _ hs => hs.1))
      (show e ^ 2 ∈ Icc (V (2 * M)) (V (3 * M)) from ⟨by rw [hHorizon]; exact heSq.le,hHigh.le⟩)
  obtain ⟨outer, hOuterDomain, hOuterEq⟩ :=
    intermediate_value_Icc' hLarge.le (hCont.mono (fun _ hs => h23.le.trans hs.1))
      (show e ^ 2 ∈ Icc (V large) (V (3 * M)) from ⟨hLargeV.le,hHigh.le⟩)
  change V inner = e ^ 2 at hInnerEq
  change V outer = e ^ 2 at hOuterEq
  have hi : 2 * M < inner := by
    refine lt_of_le_of_ne hInnerDomain.1 ?_
    intro heq
    rw [← heq, hHorizon] at hInnerEq
    exact heSq.ne' hInnerEq.symm
  have hi3 : inner < 3 * M := by
    refine lt_of_le_of_ne hInnerDomain.2 ?_
    intro heq
    rw [heq] at hInnerEq
    exact hHigh.ne hInnerEq.symm
  have ho : 3 * M < outer := by
    refine lt_of_le_of_ne hOuterDomain.1 ?_
    intro heq
    rw [← heq] at hOuterEq
    exact hHigh.ne hOuterEq.symm
  refine ⟨inner,outer,hi,hi3,ho,hInnerEq,hOuterEq,?_,?_⟩
  · intro r hr
    constructor
    · intro hRoot
      rcases le_total r (3 * M) with h | h
      · exact Or.inl (hMono.injOn ⟨hr.le,h⟩ hInnerDomain (hRoot.trans hInnerEq.symm))
      · exact Or.inr (hAnti.injOn h ho.le (hRoot.trans hOuterEq.symm))
    · rintro (rfl | rfl) <;> assumption
  · intro r hr
    rcases le_total r (3 * M) with h | h
    · rw [← hInnerEq]
      exact hMono hInnerDomain ⟨hi.le.trans hr.1.le,h⟩ hr.1
    · rw [← hOuterEq]
      exact hAnti h ho.le hr.2

/-- The normalized null potential evaluated at a turning radius of six masses.
Math Workspace anchor: h-7cd92049726ee73e -/
theorem schwarzschild_null_six_mass_impact {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ (6 * M) = e ^ 2) :
    schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 6 * M := by
  have hM' : M ≠ 0 := hM.ne'
  have h : schwarzschildEffectivePotential M 0 ℓ (6 * M) = ℓ ^ 2 / (54 * M ^ 2) := by
    unfold schwarzschildEffectivePotential schwarzschildF
    field_simp
    ring
  have hSq : schwarzschildImpactParameter e ℓ ^ 2 = (3 * Real.sqrt 6 * M) ^ 2 := by
    rw [schwarzschildImpactParameter, div_pow, sq_abs, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have hDen : (54 * M ^ 2 : ℝ) ≠ 0 := by positivity
    have hEnergy := (div_eq_iff hDen).mp (h.symm.trans hRoot)
    apply (div_eq_iff (pow_ne_zero 2 he.ne')).2
    linarith only [hEnergy]
  exact (sq_eq_sq₀ (div_nonneg (abs_nonneg _) he.le) (by positivity)).mp hSq

/-- A future exterior null segment containing a turning point at six masses
cannot enter the forbidden interval or reach the inner exterior root.
Math Workspace anchor: h-7cd92049726ee73e -/
theorem schwarzschild_null_six_mass_turning {M a b s₀ : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve)
    (hGeodesic : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X s)
    (hNull : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0)
    (hE : 0 < schwarzschildEquatorialEnergy M X a)
    (hS : s₀ ∈ Icc a b) (hSix : X.radius s₀ = 6 * M) (hStall : deriv X.radius s₀ = 0) :
    schwarzschildImpactParameter (schwarzschildEquatorialEnergy M X a)
      (schwarzschildEquatorialAngularMomentum X a) = 3 * Real.sqrt 6 * M ∧
      (∀ s ∈ Icc a b, 6 * M ≤ X.radius s) ∧
      ∀ s ∈ Icc a b, deriv X.radius s = 0 → X.radius s = 6 * M := by
  let e := schwarzschildEquatorialEnergy M X a
  let ℓ := schwarzschildEquatorialAngularMomentum X a
  have hEquations := schwarzschild_equatorial_radial_equations hM X hGeodesic hNull
  have hRoot : schwarzschildEffectivePotential M 0 ℓ (6 * M) = e ^ 2 := by
    simpa only [hSix,hStall,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] using
      (hEquations s₀ hS).2.2.1
  have hℓ : ℓ ≠ 0 := by
    intro hz
    have heSq : 0 < e ^ 2 := sq_pos_of_pos hE
    simp [schwarzschildEffectivePotential, hz] at hRoot
    exact heSq.ne' hRoot.symm
  have hHigh : e ^ 2 < schwarzschildEffectivePotential M 0 ℓ (3 * M) := by
    rw [← hRoot]
    exact (schwarzschild_null_potential_monotonicity hM hℓ).2
      (show 3 * M ∈ Ici (3 * M) from mem_Ici.mpr le_rfl) (show 6 * M ∈ Ici (3 * M) from mem_Ici.mpr (by linarith))
      (by linarith)
  obtain ⟨inner, outer, _, hInner, hOuter, _, _, hOnly, hBan⟩ :=
    schwarzschild_null_two_turning_roots hM hE hℓ hHigh
  have hOuterSix : outer = 6 * M := by
    rcases (hOnly (6 * M) (by linarith)).1 hRoot with h | h
    · linarith
    · exact h.symm
  have hBound (s : ℝ) (hs : s ∈ Icc a b) : 6 * M ≤ X.radius s := by
    by_contra! hSmall
    let mid := (max inner (X.radius s) + 6 * M) / 2
    have hMid : mid ∈ Ioo inner outer := by
      have hMax : max inner (X.radius s) < 6 * M := max_lt (by linarith) hSmall
      have hI := le_max_left inner (X.radius s)
      dsimp only [mid]
      rw [hOuterSix]
      constructor <;> linarith
    have hRadiusMid : X.radius s < mid := by
      have hMax : max inner (X.radius s) < 6 * M := max_lt (by linarith) hSmall
      have hSMax := le_max_right inner (X.radius s)
      dsimp only [mid]
      linarith
    have hCont : ContinuousOn X.radius (Icc a b) := fun t ht =>
      (hGeodesic t ht).radius_diff.continuousAt.continuousWithinAt
    have hReach : ∃ t ∈ Icc a b, X.radius t = mid := by
      rcases le_total s s₀ with h | h
      · obtain ⟨t,ht,he⟩ := intermediate_value_Icc h
          (hCont.mono (Icc_subset_Icc hs.1 hS.2))
          (show mid ∈ Icc (X.radius s) (X.radius s₀) from
            ⟨hRadiusMid.le, by rw [hSix, ← hOuterSix]; exact hMid.2.le⟩)
        exact ⟨t,Icc_subset_Icc hs.1 hS.2 ht,he⟩
      · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' h
          (hCont.mono (Icc_subset_Icc hS.1 hs.2))
          (show mid ∈ Icc (X.radius s) (X.radius s₀) from
            ⟨hRadiusMid.le, by rw [hSix, ← hOuterSix]; exact hMid.2.le⟩)
        exact ⟨t,Icc_subset_Icc hS.1 hs.2 ht,he⟩
    obtain ⟨t,ht,he⟩ := hReach
    have hK := (hEquations t ht).2.2.1
    rw [he] at hK
    exact (not_lt_of_ge (by linarith [sq_nonneg (deriv X.radius t)] : _ ≤ e ^ 2)) (hBan mid hMid)
  refine ⟨schwarzschild_null_six_mass_impact hM hE hRoot, hBound, ?_⟩
  intro s hs hZero
  have hV := (hEquations s hs).2.2.1
  rw [hZero] at hV
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] at hV
  rcases (hOnly (X.radius s) (hGeodesic s hs).exterior).1 hV with h | h
  · have hSBound := hBound s hs
    linarith
  · exact h.trans hOuterSix

end

end MathLibrary.MathematicalRelativity
