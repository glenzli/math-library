import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Actual past-directed radial FLRW null geodesics, conserved frequency and conformal distance. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- The physical radial block `-dt² + a(t)² dχ²` of the FLRW metric.
Math Workspace anchor: h-d7836da786021971 -/
def flrwRadialPairing (a : ℝ → ℝ) (t : ℝ) (u v : ℝ × ℝ) : ℝ :=
  -u.1 * v.1 + a t ^ 2 * u.2 * v.2

/-- The radial Christoffel bilinear expression, with the usual cosmic time convention.
Math Workspace anchor: h-d7836da786021971 -/
noncomputable def flrwRadialConnection (a : ℝ → ℝ) (t : ℝ) (u v : ℝ × ℝ) : ℝ × ℝ :=
  (a t * deriv a t * u.2 * v.2, (deriv a t / a t) * (u.1 * v.2 + u.2 * v.1))

private theorem flrw_radial_metric_time_derivative {a : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t)
    (u v : ℝ × ℝ) : HasDerivAt (fun t => flrwRadialPairing a t u v)
    (2 * a t * deriv a t * u.2 * v.2) t := by
  have h := (hasDerivAt_const t (-u.1*v.1)).add ((ha.hasDerivAt.pow 2).mul_const u.2 |>.mul_const v.2)
  convert h using 1
  ring

/-- The written radial connection is the one obtained by the actual Koszul identity.
Math Workspace anchor: h-d7836da786021971 -/
theorem flrw_radial_connection_koszul {a : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t)
    (hpos : 0 < a t) (u v w : ℝ × ℝ) :
    2 * flrwRadialPairing a t (flrwRadialConnection a t u v) w =
      u.1 * deriv (fun q => flrwRadialPairing a q v w) t +
        v.1 * deriv (fun q => flrwRadialPairing a q u w) t -
        w.1 * deriv (fun q => flrwRadialPairing a q u v) t := by
  rw [(flrw_radial_metric_time_derivative ha v w).deriv, (flrw_radial_metric_time_derivative ha u w).deriv,
    (flrw_radial_metric_time_derivative ha u v).deriv]
  simp only [flrwRadialPairing, flrwRadialConnection]
  field_simp [hpos.ne']
  ring

/-- The sign is fixed by increasing affine parameter into the past and increasing radius.
Math Workspace anchor: h-d7836da786021971 -/
def IsFLRWPastRadialNullOn (a : ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I,
    DifferentiableAt ℝ γ u ∧
    HasDerivAt (deriv γ) (-(flrwRadialConnection a (γ u).1 (deriv γ u) (deriv γ u))) u ∧
    flrwRadialPairing a (γ u).1 (deriv γ u) (deriv γ u) = 0 ∧
    (deriv γ u).1 < 0 ∧ 0 < (deriv γ u).2

/-- Actual frequency measured by a comoving clock in the chosen affine normalization.
Math Workspace anchor: h-d7836da786021971 -/
noncomputable def flrwRadialFrequency (γ : ℝ → ℝ × ℝ) (u : ℝ) : ℝ := |(deriv γ u).1|

/-- The comoving clock's metric frequency readout is the absolute cosmic time component.
Math Workspace anchor: h-d7836da786021971 -/
theorem flrw_comoving_frequency_eq (a : ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (u : ℝ) :
    |flrwRadialPairing a (γ u).1 (deriv γ u) (1, 0)| = flrwRadialFrequency γ u := by
  simp [flrwRadialPairing, flrwRadialFrequency]

private theorem flrw_hasDerivAt_fst {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ} (hf : HasDerivAt f v u) :
    HasDerivAt (fun q => (f q).1) v.1 u :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hf

private theorem flrw_hasDerivAt_snd {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ} (hf : HasDerivAt f v u) :
    HasDerivAt (fun q => (f q).2) v.2 u :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hf

/-- The actual coordinate and frequency evolution along a past-directed affine null geodesic.
Math Workspace anchor: h-d7836da786021971 -/
theorem flrw_radial_frequency_equations {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ} {u : ℝ}
    (hγ : IsFLRWPastRadialNullOn a γ I) (hu : u ∈ I) (ha : 0 < a (γ u).1) :
    0 < flrwRadialFrequency γ u ∧
    HasDerivAt (fun x => (γ x).1) (-(flrwRadialFrequency γ u)) u ∧
    HasDerivAt (fun x => (γ x).2) (flrwRadialFrequency γ u / a (γ u).1) u ∧
    HasDerivAt (flrwRadialFrequency γ)
      (deriv a (γ u).1 / a (γ u).1 * flrwRadialFrequency γ u ^ 2) u := by
  obtain ⟨hD, hDD, hNull, hNeg, hPos⟩ := hγ u hu
  let A := a (γ u).1
  let v := deriv γ u
  let ω := flrwRadialFrequency γ u
  have hω : ω = -v.1 := abs_of_neg hNeg
  have hωpos : 0 < ω := hω ▸ neg_pos.mpr hNeg
  have hNull' : (A * v.2)^2 = ω^2 := by
    rw [hω]
    change -v.1 * v.1 + A^2 * v.2 * v.2 = 0 at hNull
    linarith only [hNull, show (A*v.2)^2 - (-v.1)^2 = -v.1 * v.1 + A^2 * v.2 * v.2 by ring]
  have hProd : (A*v.2 - ω) * (A*v.2 + ω) = 0 := by
    calc
      _ = (A*v.2)^2 - ω^2 := by ring
      _ = 0 := sub_eq_zero.mpr hNull'
  have hPlus : A*v.2 + ω ≠ 0 := (add_pos (mul_pos ha hPos) hωpos).ne'
  have hSpeed : v.2 = ω/A := (eq_div_iff ha.ne').mpr (by
    rw [mul_comm]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hPlus))
  refine ⟨hωpos, ?_, ?_, ?_⟩
  · change HasDerivAt (fun x => (γ x).1) (-ω) u
    rw [hω, neg_neg]
    exact flrw_hasDerivAt_fst hD.hasDerivAt
  · change HasDerivAt (fun x => (γ x).2) (ω/A) u
    rw [← hSpeed]
    exact flrw_hasDerivAt_snd hD.hasDerivAt
  · have hv := flrw_hasDerivAt_fst hDD
    have hAbs := (hasDerivAt_abs_neg hNeg).comp u hv
    convert hAbs using 1
    change deriv a (γ u).1 / A * ω^2 = -1 * (-(A * deriv a (γ u).1 * v.2 * v.2))
    rw [hSpeed]
    field_simp [ha.ne']

/-- The conserved frequency scale `aω` comes from the actual affine geodesic equations.
Math Workspace anchor: h-d7836da786021971 -/
theorem flrw_scale_frequency_hasDerivAt_zero {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ} {u : ℝ}
    (hγ : IsFLRWPastRadialNullOn a γ I) (hu : u ∈ I)
    (ha : 0 < a (γ u).1) (haDiff : DifferentiableAt ℝ a (γ u).1) :
    HasDerivAt (fun x => a (γ x).1 * flrwRadialFrequency γ x) 0 u := by
  obtain ⟨_, htime, _, homega⟩ := flrw_radial_frequency_equations hγ hu ha
  have hh := (haDiff.hasDerivAt.comp u htime).mul homega
  convert hh using 1
  simp only [Function.comp_apply]
  field_simp [ha.ne']
  ring

/-- The usual redshift, read from two actual events on one affinely parametrized null geodesic.
Math Workspace anchor: h-d7836da786021971 -/
noncomputable def flrwRadialRedshift (γ : ℝ → ℝ × ℝ) (emission observation : ℝ) : ℝ :=
  flrwRadialFrequency γ emission / flrwRadialFrequency γ observation - 1

/-- Comoving redshift conservation, proper time order and the actual conformal-distance integral
for the same past-directed radial affine null curve.
Math Workspace anchor: h-d7836da786021971 -/
theorem flrw_radial_comoving_redshift {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {D : Set ℝ} {obs em : ℝ}
    (hoe : obs < em) (hγ : IsFLRWPastRadialNullOn a γ (Icc obs em))
    (hγD : MapsTo (fun u => (γ u).1) (Icc obs em) D)
    (hapos : ∀ q ∈ D, 0 < a q) (hadiff : ∀ q ∈ D, DifferentiableAt ℝ a q) :
    (γ em).1 < (γ obs).1 ∧
    (∀ u ∈ Icc obs em, a (γ u).1 * flrwRadialFrequency γ u = a (γ obs).1 * flrwRadialFrequency γ obs) ∧
    1 + flrwRadialRedshift γ em obs = a (γ obs).1 / a (γ em).1 ∧
    (γ em).2 - (γ obs).2 = ∫ t in (γ em).1..(γ obs).1, (a t)⁻¹ := by
  let t : ℝ → ℝ := fun q => (γ q).1
  let χ : ℝ → ℝ := fun q => (γ q).2
  let ω := flrwRadialFrequency γ
  have huI : uIcc obs em = Icc obs em := uIcc_of_le hoe.le
  have ho : obs ∈ Icc obs em := ⟨le_rfl, hoe.le⟩
  have he : em ∈ Icc obs em := ⟨hoe.le, le_rfl⟩
  have hr (u : ℝ) (hu : u ∈ Icc obs em) := flrw_radial_frequency_equations hγ hu (hapos (t u) (hγD hu))
  have ht (u : ℝ) (hu : u ∈ Icc obs em) : HasDerivAt t (-(ω u)) u := (hr u hu).2.1
  have hχ (u : ℝ) (hu : u ∈ Icc obs em) : HasDerivAt χ (ω u / a (t u)) u := (hr u hu).2.2.1
  have hωCont : ContinuousOn ω (Icc obs em) := fun u hu => (hr u hu).2.2.2.continuousAt.continuousWithinAt
  have horder : t em < t obs := strictAntiOn_of_deriv_neg (convex_Icc obs em)
    (fun u hu => (ht u hu).continuousAt.continuousWithinAt) (fun u hu => by
      rw [(ht u (interior_subset hu)).deriv]
      exact neg_lt_zero.mpr (hr u (interior_subset hu)).1) ho he hoe
  have hsv (u : ℝ) (hu : u ∈ Icc obs em) :=
    flrw_scale_frequency_hasDerivAt_zero hγ hu (hapos (t u) (hγD hu)) (hadiff (t u) (hγD hu))
  have hConst (u : ℝ) (hu : u ∈ Icc obs em) : a (t u)*ω u = a (t obs)*ω obs := by
    have hn := (convex_Icc obs em).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun q hq => (hsv q hq).differentiableAt) (fun q hq => by simp [(hsv q hq).deriv]) ho hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hn))
  have hRatio : ω em / ω obs = a (t obs) / a (t em) :=
    (div_eq_div_iff (hr obs ho).1.ne' (hapos (t em) (hγD he)).ne').mpr (by
      simpa only [mul_comm] using hConst em he)
  refine ⟨horder, hConst, ?_, ?_⟩
  · change 1 + (ω em / ω obs - 1) = a (t obs) / a (t em)
    linarith only [hRatio]
  have hContA : ContinuousOn a D := fun q hq => (hadiff q hq).continuousAt.continuousWithinAt
  have hInv : ContinuousOn (fun q => (a q)⁻¹) D := hContA.inv₀ (fun q hq => (hapos q hq).ne')
  have hInvImage : ContinuousOn (fun q => (a q)⁻¹) (t '' uIcc obs em) := by
    rw [huI]
    exact hInv.mono (mapsTo_iff_image_subset.mp hγD)
  have hSub := intervalIntegral.integral_comp_mul_deriv' (fun u hu => ht u (huI ▸ hu))
    (huI.symm ▸ hωCont.neg) hInvImage
  have hχCont : ContinuousOn (fun u => ω u / a (t u)) (Icc obs em) := by
    simpa only [div_eq_mul_inv] using
      hωCont.mul (hInv.comp (fun u hu => (ht u hu).continuousAt.continuousWithinAt) hγD)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hχ u (huI ▸ hu))
    (hχCont.intervalIntegrable_of_Icc hoe.le)
  have hIntEq : (∫ u in obs..em, ((fun q => (a q)⁻¹) ∘ t) u * (-ω u)) =
      -(∫ u in obs..em, ω u / a (t u)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    simp [div_eq_mul_inv, mul_comm]
  have hrev : (∫ q in t obs..t em, (a q)⁻¹) = -(∫ q in t em..t obs, (a q)⁻¹) :=
    intervalIntegral.integral_symm (t em) (t obs)
  rw [hIntEq, hFTC, hrev] at hSub
  exact neg_injective hSub

/-- Read the same physical radial curve in the positively affinely rescaled coordinate.
Math Workspace anchor: h-d7836da786021971 -/
noncomputable def flrwAffineRadialReadout (γ : ℝ → ℝ × ℝ) (c b v : ℝ) : ℝ × ℝ := γ ((v-b)/c)

/-- An actual affine rescaling multiplies every measured comoving frequency by the same factor.
Math Workspace anchor: h-d7836da786021971 -/
theorem flrw_affine_frequency {γ : ℝ → ℝ × ℝ} {c : ℝ} (hc : 0 < c) (b u : ℝ)
    (hγ : DifferentiableAt ℝ γ u) :
    flrwRadialFrequency (flrwAffineRadialReadout γ c b) (c*u + b) = flrwRadialFrequency γ u / c := by
  have ht : (c*u+b-b)/c = u := by
    field_simp
    ring
  have hId : HasDerivAt (id : ℝ → ℝ) 1 (c*u+b) := hasDerivAt_id _
  have hD : HasDerivAt (fun v => (v-b)/c) c⁻¹ (c*u+b) := by
    simpa only [one_div] using (hId.sub_const b).div_const c
  have hγ' : HasDerivAt γ (deriv γ u) ((c*u+b-b)/c) := ht.symm ▸ hγ.hasDerivAt
  have hvel : deriv (flrwAffineRadialReadout γ c b) (c*u+b) = c⁻¹ • deriv γ u :=
    (hγ'.scomp (c*u+b) hD).deriv
  rw [flrwRadialFrequency, hvel, flrwRadialFrequency]
  change |c⁻¹*(deriv γ u).1| = |(deriv γ u).1|/c
  rw [abs_mul, abs_inv, abs_of_pos hc, div_eq_mul_inv, mul_comm]

/-- The frequency ratio and redshift are independent of the common positive affine normalization.
Math Workspace anchor: h-d7836da786021971 -/
theorem flrw_affine_redshift {γ : ℝ → ℝ × ℝ} {c : ℝ} (hc : 0 < c) (b em obs : ℝ)
    (he : DifferentiableAt ℝ γ em) (ho : DifferentiableAt ℝ γ obs) (hω : flrwRadialFrequency γ obs ≠ 0) :
    flrwRadialRedshift (flrwAffineRadialReadout γ c b) (c*em+b) (c*obs+b) =
      flrwRadialRedshift γ em obs := by
  rw [flrwRadialRedshift, flrw_affine_frequency hc b em he, flrw_affine_frequency hc b obs ho, flrwRadialRedshift]
  field_simp [hc.ne', hω]

end MathLibrary.MathematicalRelativity
