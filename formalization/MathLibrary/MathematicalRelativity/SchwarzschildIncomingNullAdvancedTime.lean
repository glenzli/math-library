import MathLibrary.MathematicalRelativity.SchwarzschildEquatorialGeodesics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Advanced-coordinate rate of an inward equatorial null geodesic -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The negative radial square root furnished by genuine null normalization.
Math Workspace anchor: h-4796fab77338cd7c -/
def schwarzschildIncomingNullRadialSpeed (M e ℓ r : ℝ) : ℝ :=
  -Real.sqrt (e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r)

/-- The rate prior to cancellation of the vanishing exterior coefficient.
Math Workspace anchor: h-4796fab77338cd7c -/
def schwarzschildIncomingNullAdvancedRate (M e ℓ r : ℝ) : ℝ :=
  (e + schwarzschildIncomingNullRadialSpeed M e ℓ r) / schwarzschildF (2 * M) r

/-- The advanced time of the actual equatorial chart curve, with light
speed one, using the tortoise coordinate from the radial chapter.
Math Workspace anchor: h-4796fab77338cd7c -/
def schwarzschildEquatorialAdvancedTime (M : ℝ) (X : SchwarzschildEquatorialCurve) (s : ℝ) : ℝ :=
  X.time s + schwarzschildTortoise (2 * M) (X.radius s)

/-- The rate is regular after using the actual null energy equation.
Math Workspace anchor: h-4796fab77338cd7c -/
theorem schwarzschild_null_advanced_rate_rationalized {M e ℓ r : ℝ} (hM : 0 < M)
    (he : 0 < e) (hr : 2 * M < r)
    (hAllowed : 0 ≤ e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r) :
    schwarzschildIncomingNullAdvancedRate M e ℓ r =
      ℓ ^ 2 / (r ^ 2 * (e - schwarzschildIncomingNullRadialSpeed M e ℓ r)) := by
  let F := schwarzschildF (2 * M) r
  let w := schwarzschildIncomingNullRadialSpeed M e ℓ r
  have hF : F ≠ 0 := (schwarzschild_equatorial_F_pos hM hr).ne'
  have hr0 : 0 < r := (show 0 < 2 * M by positivity).trans hr
  have hw : w ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hDen : 0 < e - w := sub_pos.mpr (hw.trans_lt he)
  have hR : 0 < r ^ 2 := by positivity
  have hSq : w ^ 2 = e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r := by
    dsimp only [w, schwarzschildIncomingNullRadialSpeed]
    rw [neg_sq, Real.sq_sqrt hAllowed]
  change (e + w) / F = ℓ ^ 2 / (r ^ 2 * (e - w))
  apply (div_eq_div_iff hF (mul_ne_zero hR.ne' hDen.ne')).2
  calc
    _ = r ^ 2 * (e ^ 2 - w ^ 2) := by ring
    _ = _ := by
      rw [hSq]
      simp only [sub_sub_cancel, schwarzschildEffectivePotential, zero_add, F]
      field_simp

/-- On a genuine affinely parametrized inward null segment the radial
square root is the true radial derivative, and the rationalized function
is the derivative of the genuine advanced coordinate.
Math Workspace anchor: h-4796fab77338cd7c -/
theorem schwarzschild_equatorial_incoming_null_advanced_rate {M a b s : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve)
    (hGeodesic : ∀ u ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X u)
    (hNull : ∀ u ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius u) (X.tangent u) (X.tangent u) = 0)
    (he : 0 < schwarzschildEquatorialEnergy M X a)
    (hs : s ∈ Icc a b) (hIn : deriv X.radius s ≤ 0) :
    let e := schwarzschildEquatorialEnergy M X a
    let ℓ := schwarzschildEquatorialAngularMomentum X a
    let r := X.radius s
    deriv X.radius s = schwarzschildIncomingNullRadialSpeed M e ℓ r ∧
      HasDerivAt (schwarzschildEquatorialAdvancedTime M X)
        (ℓ ^ 2 / (r ^ 2 * (e - schwarzschildIncomingNullRadialSpeed M e ℓ r))) s := by
  intro e ℓ r
  have hex := (hGeodesic s hs).exterior
  have hF := schwarzschild_equatorial_F_pos hM hex
  have hS := schwarzschild_equatorial_radial_equations hM X hGeodesic hNull s hs
  have hEnergy : schwarzschildF (2 * M) r * deriv X.time s = e := hS.1
  have hAllowed : 0 ≤ e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r := by
    linarith only [hS.2.2.1, sq_nonneg (deriv X.radius s)]
  have hMagnitude : (-deriv X.radius s) ^ 2 =
      (Real.sqrt (e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r)) ^ 2 := by
    rw [neg_sq, Real.sq_sqrt hAllowed]
    linarith only [hS.2.2.1]
  have hw : deriv X.radius s = schwarzschildIncomingNullRadialSpeed M e ℓ r := by
    have h := (sq_eq_sq₀ (neg_nonneg.mpr hIn) (Real.sqrt_nonneg _)).1 hMagnitude
    exact neg_eq_iff_eq_neg.mp h
  refine ⟨hw, ?_⟩
  have hT : deriv X.time s = e / schwarzschildF (2 * M) r :=
    (eq_div_iff hF.ne').2 (by rw [mul_comm]; exact hEnergy)
  have h2 : 0 < 2 * M := by positivity
  have hTortoise := (schwarzschildTortoise_hasDerivAt h2 (h2.trans hex) hex.ne').comp s
    (hGeodesic s hs).radius_diff.hasDerivAt
  have hChart := (hGeodesic s hs).time_diff.hasDerivAt.add hTortoise
  change HasDerivAt (schwarzschildEquatorialAdvancedTime M X)
    (deriv X.time s + (schwarzschildF (2 * M) r)⁻¹ * deriv X.radius s) s at hChart
  rw [hT,hw] at hChart
  rw [← schwarzschild_null_advanced_rate_rationalized hM he hex hAllowed]
  convert hChart using 1
  unfold schwarzschildIncomingNullAdvancedRate
  ring

/-- The actual radial branch and the regularized advanced rate have the
one-sided exterior limits, at every positive energy.
Math Workspace anchor: h-4796fab77338cd7c -/
theorem schwarzschild_incoming_null_advanced_limits {M e : ℝ} (hM : 0 < M) (he : 0 < e) (ℓ : ℝ) :
    Tendsto (schwarzschildIncomingNullRadialSpeed M e ℓ) (𝓝[>] (2 * M)) (𝓝 (-e)) ∧
      Tendsto (schwarzschildIncomingNullAdvancedRate M e ℓ) (𝓝[>] (2 * M))
        (𝓝 (ℓ ^ 2 / (8 * e * M ^ 2))) := by
  let R := 2 * M
  let V := schwarzschildEffectivePotential M 0 ℓ
  have hR : 0 < R := by dsimp [R]; positivity
  have hV : ContinuousAt V R :=
    (schwarzschild_effective_potential_hasDerivAt M 0 ℓ hR.ne').continuousAt
  have hZero : V R = 0 := by
    simp [V, R, schwarzschildEffectivePotential, schwarzschildF,
      (show (2 * M : ℝ) ≠ 0 from hR.ne')]
  have hNeg : ContinuousAt (schwarzschildIncomingNullRadialSpeed M e ℓ) R :=
    (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub hV)).neg
  have hVal : schwarzschildIncomingNullRadialSpeed M e ℓ R = -e := by
    change -Real.sqrt (e ^ 2 - V R) = -e
    rw [hZero, sub_zero, Real.sqrt_sq he.le]
  have hDen : ContinuousAt
      (fun r => r ^ 2 * (e - schwarzschildIncomingNullRadialSpeed M e ℓ r)) R :=
    (continuousAt_id.pow 2).mul (continuousAt_const.sub hNeg)
  have hDenValue : R ^ 2 * (e - schwarzschildIncomingNullRadialSpeed M e ℓ R) =
      8 * e * M ^ 2 := by
    rw [hVal]
    dsimp only [R]
    ring
  have hReg : Tendsto (fun r => ℓ ^ 2 / (r ^ 2 * (e - schwarzschildIncomingNullRadialSpeed M e ℓ r)))
      (𝓝[>] R) (𝓝 (ℓ ^ 2 / (8 * e * M ^ 2))) := by
    rw [← hDenValue]
    exact (continuousAt_const.div hDen (by rw [hDenValue]; positivity)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨?_, hReg.congr' ?_⟩
  · simpa only [hVal] using hNeg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi R))
  · have hExt : ∀ᶠ r in 𝓝[>] R, R < r := self_mem_nhdsWithin
    have hNear : ∀ᶠ r in 𝓝[>] R, V r < e ^ 2 := by
      have hPos : V R < e ^ 2 := by rw [hZero]; positivity
      exact (hV.eventually (Iio_mem_nhds hPos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hExt,hNear] with r hr hGap
    exact (schwarzschild_null_advanced_rate_rationalized hM he hr (sub_nonneg.mpr hGap.le)).symm

/-- Composition with the radius along the genuine approaching curve gives
the advanced-time derivative limit on its affine parameter filter.
Math Workspace anchor: h-4796fab77338cd7c -/
theorem schwarzschild_null_advanced_tendsto_along_curve {M a b : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve)
    (hGeodesic : ∀ u ∈ Ico a b, IsSchwarzschildEquatorialAffineAt M X u)
    (hNull : ∀ u ∈ Ico a b,
      schwarzschildEquatorialMetric M (X.radius u) (X.tangent u) (X.tangent u) = 0)
    (he : 0 < schwarzschildEquatorialEnergy M X a)
    (l : Filter ℝ) (hIn : ∀ᶠ s in l, s ∈ Ico a b ∧ deriv X.radius s ≤ 0)
    (hRadius : Tendsto X.radius l (𝓝[>] (2 * M))) :
    Tendsto (deriv (schwarzschildEquatorialAdvancedTime M X)) l
      (𝓝 (schwarzschildEquatorialAngularMomentum X a ^ 2 /
        (8 * schwarzschildEquatorialEnergy M X a * M ^ 2))) := by
  let e := schwarzschildEquatorialEnergy M X a
  let ℓ := schwarzschildEquatorialAngularMomentum X a
  have h := (schwarzschild_incoming_null_advanced_limits hM he ℓ).2.comp hRadius
  apply h.congr'
  filter_upwards [hIn] with s hs
  have hSeg (u : ℝ) (hu : u ∈ Icc a s) : u ∈ Ico a b := ⟨hu.1,hu.2.trans_lt hs.1.2⟩
  have hGeo (u : ℝ) (hu : u ∈ Icc a s) := hGeodesic u (hSeg u hu)
  have hN (u : ℝ) (hu : u ∈ Icc a s) := hNull u (hSeg u hu)
  have hMem : s ∈ Icc a s := ⟨hs.1.1,le_rfl⟩
  have hEq := (schwarzschild_equatorial_radial_equations hM X hGeo hN s hMem).2.2.1
  have hAllowed : 0 ≤ e ^ 2 - schwarzschildEffectivePotential M 0 ℓ (X.radius s) := by
    linarith only [hEq,sq_nonneg (deriv X.radius s)]
  have hRate := (schwarzschild_equatorial_incoming_null_advanced_rate hM X hGeo hN he hMem hs.2).2.deriv
  change schwarzschildIncomingNullAdvancedRate M e ℓ (X.radius s) =
    deriv (schwarzschildEquatorialAdvancedTime M X) s
  rw [hRate]
  exact schwarzschild_null_advanced_rate_rationalized hM he (hGeodesic s hs.1).exterior hAllowed

/-- The purely radial inward affine null curve has constant advanced time
on its entire exterior segment.
Math Workspace anchor: h-4796fab77338cd7c -/
theorem schwarzschild_radial_null_advanced_constant {M a b : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve)
    (hGeodesic : ∀ u ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X u)
    (hNull : ∀ u ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius u) (X.tangent u) (X.tangent u) = 0)
    (he : 0 < schwarzschildEquatorialEnergy M X a)
    (hℓ : schwarzschildEquatorialAngularMomentum X a = 0)
    (hIn : ∀ u ∈ Icc a b, deriv X.radius u ≤ 0) :
    ∀ s ∈ Icc a b, schwarzschildEquatorialAdvancedTime M X s = schwarzschildEquatorialAdvancedTime M X a := by
  have hRate (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (schwarzschildEquatorialAdvancedTime M X) 0 s := by
    simpa [hℓ] using (schwarzschild_equatorial_incoming_null_advanced_rate
      hM X hGeodesic hNull he hs (hIn s hs)).2
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hRate s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hRate s (mem_Icc_of_Ico hs)).hasDerivWithinAt)

end

end MathLibrary.MathematicalRelativity
