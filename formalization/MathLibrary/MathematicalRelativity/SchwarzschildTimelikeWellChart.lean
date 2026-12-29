import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeCircularData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # A signed square-root chart for the stable timelike radial well -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The regular quadratic factor of the radial potential near a stable circle.
Math Workspace anchor: h-816d7f373ad9519c -/
def schwarzschildTimelikeWellFactor (M R r : ℝ) : ℝ :=
  M * ((R - 4 * M) * r - 2 * M * R) / (R * (R - 3 * M) * r ^ 3)

/-- The potential difference has the explicit double root at the fixed
angular momentum of the circle.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_potential_well_factorization {M R ℓ r : ℝ} (hM : 0 < M)
    (hR : 6 * M < R) (hr : 2 * M < r) (hℓ : ℓ ^ 2 = M * R ^ 2 / (R - 3 * M)) :
    schwarzschildEffectivePotential M 1 ℓ r - schwarzschildEffectivePotential M 1 ℓ R =
      (r - R) ^ 2 * schwarzschildTimelikeWellFactor M R r := by
  have hR0 : 0 < R := (show 0 < 6 * M by positivity).trans hR
  have hr0 : 0 < r := (show 0 < 2 * M by positivity).trans hr
  have hGap : 0 < R - 3 * M := by linarith
  unfold schwarzschildTimelikeWellFactor schwarzschildEffectivePotential schwarzschildF
  rw [hℓ]
  generalize hd : R - 3 * M = d
  have hd0 : d ≠ 0 := hd ▸ hGap.ne'
  field_simp [hR0.ne',hr0.ne',hd0]
  rw [← hd]
  ring

/-- The actual inverse signed square-root coordinate and the forward
Jacobian, defined on a neighborhood of the nondegenerate circular well.
Math Workspace anchor: h-816d7f373ad9519c -/
structure SchwarzschildTimelikeWellChart (M R ℓ : ℝ) where
  radius : ℝ → ℝ
  speed : ℝ → ℝ
  reach : ℝ
  reach_pos : 0 < reach
  radius_zero : radius 0 = R
  speed_zero : speed 0 =
    Real.sqrt (deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) R / 2)
  speed_continuous : ContinuousOn speed (Metric.ball 0 reach)
  speed_pos : ∀ u ∈ Metric.ball 0 reach, 0 < speed u
  derivative : ∀ u ∈ Metric.ball 0 reach, HasDerivAt radius (speed u)⁻¹ u
  exterior : ∀ u ∈ Metric.ball 0 reach, 2 * M < radius u
  potential : ∀ u ∈ Metric.ball 0 reach,
    schwarzschildEffectivePotential M 1 ℓ (radius u) = schwarzschildEffectivePotential M 1 ℓ R + u ^ 2
  force : ∀ u ∈ Metric.ball 0 reach,
    deriv (schwarzschildEffectivePotential M 1 ℓ) (radius u) = 2 * u * speed u
  chart_eq : ∀ u ∈ Metric.ball 0 reach,
    (radius u - R) * Real.sqrt (schwarzschildTimelikeWellFactor M R (radius u)) = u ∧ 0 < schwarzschildTimelikeWellFactor M R (radius u)

/-- For fixed angular momentum the exact quadratic vanishing factors the
rational potential. Invert its signed square root using the real inverse
function theorem and differentiate the original potential on the chart.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_well_chart {M R e ℓ : ℝ} (hM : 0 < M)
    (hR : 6 * M < R)
    (hStationary : deriv (schwarzschildEffectivePotential M 1 ℓ) R = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ R = e ^ 2) :
    Nonempty (SchwarzschildTimelikeWellChart M R ℓ) := by
  let V := schwarzschildEffectivePotential M 1 ℓ
  let H := schwarzschildTimelikeWellFactor M R
  let A := R * (R - 3 * M)
  let N := fun r => M * ((R - 4 * M) * r - 2 * M * R)
  let D := fun r : ℝ => A * r ^ 3
  let H' := fun r => (M * (R - 4 * M) * D r - N r * (A * (3 * r ^ 2))) / (D r ^ 2)
  let ξ := fun r => (r - R) * Real.sqrt (H r)
  let rate := fun r => Real.sqrt (H r) + (r - R) * (H' r / (2 * Real.sqrt (H r)))
  have h3 : 3 * M < R := by linarith
  have h2 : 2 * M < R := by linarith
  have hR0 : 0 < R := (show 0 < 2 * M by positivity).trans h2
  have hA : 0 < A := mul_pos hR0 (sub_pos.mpr h3)
  obtain ⟨_,hℓ,_⟩ := (schwarzschild_timelike_circular_conditions hM h2).1 ⟨hStationary,hEnergy⟩
  have hValue : H R = deriv (deriv V) R / 2 := by
    change schwarzschildTimelikeWellFactor M R R = deriv (deriv V) R / 2
    rw [schwarzschild_timelike_circular_curvature hM h3 hℓ]
    unfold schwarzschildTimelikeWellFactor
    generalize hd : R - 3 * M = d
    have hd0 : d ≠ 0 := hd ▸ (sub_pos.mpr h3).ne'
    field_simp [hR0.ne',hd0]
    ring
  have hPositive : 0 < H R := by
    rw [hValue,schwarzschild_timelike_circular_curvature hM h3 hℓ]
    exact div_pos (div_pos (mul_pos (by positivity) (sub_pos.mpr hR))
      (mul_pos (pow_pos hR0 3) (sub_pos.mpr h3))) (by norm_num)
  have hContN : Continuous N := by dsimp [N]; fun_prop
  have hContD : Continuous D := by dsimp [D]; fun_prop
  have hD0 (r : ℝ) (hr : 2 * M < r) : D r ≠ 0 :=
    (mul_pos hA (pow_pos ((show 0 < 2 * M by positivity).trans hr) 3)).ne'
  have hHCont (r : ℝ) (hr : 2 * M < r) : ContinuousAt H r :=
    hContN.continuousAt.div hContD.continuousAt (hD0 r hr)
  have hH'Cont (r : ℝ) (hr : 2 * M < r) : ContinuousAt H' r := by
    have hPower : ContinuousAt (fun x : ℝ => A * (3 * x ^ 2)) r := by fun_prop
    exact ((continuousAt_const.mul hContD.continuousAt).sub
      (hContN.continuousAt.mul hPower)).div (hContD.continuousAt.pow 2) (pow_ne_zero 2 (hD0 r hr))
  have hHDeriv (r : ℝ) (hr : 2 * M < r) : HasDerivAt H (H' r) r := by
    have hN : HasDerivAt N (M * (R - 4 * M)) r := by
      simpa only [N, id, mul_one] using
        ((((hasDerivAt_id r).const_mul (R - 4 * M)).sub_const (2 * M * R)).const_mul M)
    have hD : HasDerivAt D (A * (3 * r ^ 2)) r := by
      convert (hasDerivAt_pow 3 r).const_mul A using 1
    exact hN.div hD (hD0 r hr)
  have hRateCont (r : ℝ) (hr : 2 * M < r) (hPos : 0 < H r) : ContinuousAt rate r := by
    have hS := Real.continuous_sqrt.continuousAt.comp (hHCont r hr)
    have hS' : ContinuousAt (fun u => Real.sqrt (H u)) r := hS
    exact hS'.add ((continuousAt_id.sub continuousAt_const).mul
      ((hH'Cont r hr).div (continuousAt_const.mul hS') (mul_ne_zero (by norm_num)
        (Real.sqrt_pos.mpr hPos).ne')))
  have hξDeriv (r : ℝ) (hr : 2 * M < r) (hPos : 0 < H r) : HasDerivAt ξ (rate r) r := by
    have hS := (Real.hasDerivAt_sqrt hPos.ne').comp r (hHDeriv r hr)
    convert ((hasDerivAt_id r).sub_const R).mul hS using 1
    dsimp [rate]
    ring
  have hRate0 : rate R = Real.sqrt (H R) := by simp [rate]
  have hRatePos : 0 < rate R := hRate0 ▸ Real.sqrt_pos.mpr hPositive
  have hExt : ∀ᶠ r in 𝓝 R, 2 * M < r := Ioi_mem_nhds h2
  have hHP : ∀ᶠ r in 𝓝 R, 0 < H r := (hHCont R h2).eventually (Ioi_mem_nhds hPositive)
  have hξStrict : HasStrictDerivAt ξ (rate R) R := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_ (hRateCont R h2 hPositive)
    filter_upwards [hExt,hHP] with r hr hp
    exact hξDeriv r hr hp
  let change := (hξStrict.hasStrictFDerivAt_equiv hRatePos.ne').toOpenPartialHomeomorph ξ
  have hChange : (change : ℝ → ℝ) = ξ :=
    (hξStrict.hasStrictFDerivAt_equiv hRatePos.ne').toOpenPartialHomeomorph_coe
  have hSource : R ∈ change.source :=
    (hξStrict.hasStrictFDerivAt_equiv hRatePos.ne').mem_toOpenPartialHomeomorph_source
  have hChange0 : change R = 0 := by simp [hChange,ξ]
  have hTarget : 0 ∈ change.target := hChange0 ▸ change.map_source hSource
  let ρ := change.symm
  have hρ0 : ρ 0 = R := by rw [← hChange0]; exact change.left_inv hSource
  have hρCont : ContinuousAt ρ 0 := change.symm.continuousAt hTarget
  have hRadProps : ∀ᶠ r in 𝓝 R, 2 * M < r ∧ 0 < H r ∧ 0 < rate r := by
    filter_upwards [hExt,hHP,(hRateCont R h2 hPositive).eventually (Ioi_mem_nhds hRatePos)] with r he hp hg
    exact ⟨he,hp,hg⟩
  have hSet : {u | u ∈ change.target ∧ 2 * M < ρ u ∧ 0 < H (ρ u) ∧ 0 < rate (ρ u)} ∈ 𝓝 (0 : ℝ) := by
    have hProps : ∀ᶠ u in 𝓝 (0 : ℝ), 2 * M < ρ u ∧ 0 < H (ρ u) ∧ 0 < rate (ρ u) := by
      have hNear : ∀ᶠ r in 𝓝 (ρ 0), 2 * M < r ∧ 0 < H r ∧ 0 < rate r := by
        rwa [hρ0]
      exact hρCont.eventually hNear
    have hTargetNear : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ change.target :=
      change.open_target.mem_nhds hTarget
    exact hTargetNear.and hProps
  obtain ⟨δ,hδ,hδSub⟩ := Metric.mem_nhds_iff.mp hSet
  have hξ (u : ℝ) (hu : u ∈ Metric.ball 0 δ) : ξ (ρ u) = u := by
    rw [← hChange]
    exact change.right_inv (hδSub hu).1
  refine ⟨⟨ρ,rate ∘ ρ,δ,hδ,hρ0,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [Function.comp_apply,hρ0,hRate0,hValue,V]
  · intro u hu
    obtain ⟨ht,hr,hp,_⟩ := hδSub hu
    exact ((hRateCont _ hr hp).comp (change.symm.continuousAt ht)).continuousWithinAt
  · intro u hu
    exact (hδSub hu).2.2.2
  · intro u hu
    obtain ⟨ht,hr,hp,hg⟩ := hδSub hu
    apply change.hasDerivAt_symm ht hg.ne'
    rw [hChange]
    exact hξDeriv _ hr hp
  · intro u hu
    exact (hδSub hu).2.1
  · intro u hu
    obtain ⟨_,hr,hp,_⟩ := hδSub hu
    have hSq : ξ (ρ u) ^ 2 = (ρ u - R) ^ 2 * H (ρ u) := by
      dsimp [ξ]
      rw [mul_pow,Real.sq_sqrt hp.le]
    have hEq := schwarzschild_timelike_potential_well_factorization hM hR hr hℓ
    change V (ρ u) - V R = _ at hEq
    rw [← hSq,hξ u hu] at hEq
    linarith only [hEq]
  · intro u hu
    obtain ⟨_,hr,hp,_⟩ := hδSub hu
    have hV : V =ᶠ[𝓝 (ρ u)] fun r => V R + ξ r ^ 2 := by
      filter_upwards [Ioi_mem_nhds hr,(hHCont _ hr).eventually (Ioi_mem_nhds hp)] with r he hpos
      have hEq := schwarzschild_timelike_potential_well_factorization hM hR he hℓ
      change V r - V R = _ at hEq
      dsimp only [ξ]
      rw [mul_pow,Real.sq_sqrt hpos.le]
      linarith only [hEq]
    have hDeriv := (((hξDeriv _ hr hp).pow 2).const_add (V R)).congr_of_eventuallyEq hV
    rw [hDeriv.deriv]
    simp [hξ u hu]
  · exact fun u hu => ⟨hξ u hu,(hδSub hu).2.2.1⟩

end

end MathLibrary.MathematicalRelativity
