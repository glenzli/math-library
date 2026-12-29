import MathLibrary.MathematicalRelativity.FLRWDistanceDrift
import MathLibrary.MathematicalRelativity.FLRWExponentialDrift

/-! Direct observer-time distances on a fixed exponential-model light path. -/

open MeasureTheory
open scoped Interval

namespace MathLibrary.MathematicalRelativity

/-- The two physical distances as actual time functions along the same flat exponential
light path, from the emission clock computed by the direct travel integral.
Math Workspace anchor: h-6691a727e9487743 -/
theorem flrw_exponential_source_distances {H χ energy interval : ℝ}
    {sky : OpticalScreenMatrix} (hH : 0 < H) (hχ : 0 < χ)
    (hE : 0 < energy) (hInt : 0 < interval) (hSky : sky.det ≠ 0) :
    let a := flrwExponentialScale H 0
    let emit := flrwExponentialEmission H χ
    let profile := flrwSpatialRadius .zero χ
    let X := fun t : ℝ => 1+H*χ*Real.exp (H*t)
    let N := fun t : ℝ => χ*Real.exp (H*t)
    (∀ t, (∫ s in emit t..t, (a s)⁻¹) = χ) ∧
      (∀ t, 1+flrwSameSourceRedshift a emit t = X t) ∧
      (flrwSameSourceAngularDistance a emit profile sky = fun t => N t/X t) ∧
      (flrwSameSourceLuminosityDistance a emit profile energy interval = fun t => N t*X t) := by
  let a := flrwExponentialScale H 0
  let emit := flrwExponentialEmission H χ
  let profile := flrwSpatialRadius .zero χ
  let X : ℝ → ℝ := fun t => 1+H*χ*Real.exp (H*t)
  let N : ℝ → ℝ := fun t => χ*Real.exp (H*t)
  have hPath (t : ℝ) : (∫ s in emit t..t, (a s)⁻¹) = χ :=
    (flrw_exponential_same_source_drift hH hχ t).2.2.1
  have hX (t : ℝ) : 1+flrwSameSourceRedshift a emit t = X t := by
    change 1+flrwSameSourceRedshift a emit t = 1+H*χ*Real.exp (H*t)
    rw [(flrw_exponential_same_source_drift hH hχ t).2.2.2.1]
  have hP : profile = χ := (flrw_spatial_profiles χ).2.1
  have hPos (t : ℝ) : 0 < a t := Real.exp_pos _
  have hA (t : ℝ) : a t = Real.exp (H*t) := by simp [a, flrwExponentialScale]
  have hSourceValue (t : ℝ) : a (emit t) = Real.exp (H*t)/X t := by
    have hRatio : a t/a (emit t) = 1 + flrwSameSourceRedshift a emit t := by
      simp [flrwSameSourceRedshift]
    have hXpos : 0 < X t := by dsimp [X]; positivity
    apply (eq_div_iff hXpos.ne').mpr
    rw [← hX t, ← hRatio, hA t]
    field_simp [(hPos (emit t)).ne']
  refine ⟨hPath, hX, funext ?_, funext ?_⟩
  · intro t
    have hV := flrw_same_source_distance_values (hPos t) (hPos (emit t))
      (hP.symm ▸ hχ) hE hInt hSky
    change flrwSameSourceAngularDistance a emit profile sky t = N t/X t
    rw [hV.1, hSourceValue, hP]
    dsimp [N]
    ring
  · intro t
    have hV := flrw_same_source_distance_values (hPos t) (hPos (emit t))
      (hP.symm ▸ hχ) hE hInt hSky
    have hL := hV.2.2.1
    change flrwSameSourceLuminosityDistance a emit profile energy interval t =
      (1+flrwSameSourceRedshift a emit t)*flrwSameSourceTransverseDistance a emit profile sky t at hL
    change flrwSameSourceLuminosityDistance a emit profile energy interval t = N t*X t
    rw [hL, hV.2.1, hX, hA, hP]
    dsimp [N]
    ring

/-- Direct differentiation of the two physical time functions agrees with the general
same-source logarithmic distance rates in the exponential model.
Math Workspace anchor: h-6691a727e9487743 -/
theorem flrw_exponential_source_log_distance_drift {H χ energy interval : ℝ}
    {sky : OpticalScreenMatrix} (hH : 0 < H) (hχ : 0 < χ)
    (hE : 0 < energy) (hInt : 0 < interval) (hSky : sky.det ≠ 0) (obs : ℝ) :
    let a := flrwExponentialScale H 0
    let emit := flrwExponentialEmission H χ
    let X := 1+H*χ*Real.exp (H*obs)
    let η := 1+flrwSameSourceRedshift a emit obs
    let Ho := flrwCosmicHubble a obs
    let Hs := flrwCosmicHubble a (emit obs)
    let profile := flrwSpatialRadius .zero χ
    let DA := flrwSameSourceAngularDistance a emit profile sky
    let DL := flrwSameSourceLuminosityDistance a emit profile energy interval
    HasDerivAt (Real.log ∘ DA) (H/X) obs ∧
      HasDerivAt (Real.log ∘ DL) (2*H-H/X) obs ∧
      H/X = Hs/η ∧ 2*H-H/X = 2*Ho-Hs/η := by
  let a := flrwExponentialScale H 0
  let emit := flrwExponentialEmission H χ
  let profile := flrwSpatialRadius .zero χ
  let X : ℝ → ℝ := fun t => 1+H*χ*Real.exp (H*t)
  let N : ℝ → ℝ := fun t => χ*Real.exp (H*t)
  let DA := flrwSameSourceAngularDistance a emit profile sky
  let DL := flrwSameSourceLuminosityDistance a emit profile energy interval
  have hXp : 0 < X obs := by dsimp [X]; positivity
  have hNp : 0 < N obs := mul_pos hχ (Real.exp_pos _)
  have hExp : HasDerivAt (fun q => Real.exp (H*q)) (Real.exp (H*obs)*H) obs := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id obs).const_mul H).exp
  have hXd : HasDerivAt X (H*(X obs-1)) obs := by
    convert (hExp.const_mul (H*χ)).const_add 1 using 1
    dsimp [X]
    ring
  have hNd : HasDerivAt N (H*N obs) obs := by
    convert hExp.const_mul χ using 1
    dsimp [N]
    ring
  obtain ⟨_, hη, hAA, hLL⟩ := flrw_exponential_source_distances hH hχ hE hInt hSky
  change DA = (fun t => N t/X t) at hAA
  change DL = (fun t => N t*X t) at hLL
  have hLogA : HasDerivAt (Real.log ∘ DA) (H/X obs) obs := by
    rw [hAA]
    convert (hNd.div hXd hXp.ne').log (div_pos hNp hXp).ne' using 1
    simp only [Pi.div_apply]
    field_simp [hXp.ne', hNp.ne']
    ring
  have hLogL : HasDerivAt (Real.log ∘ DL) (2*H-H/X obs) obs := by
    rw [hLL]
    convert (hNd.mul hXd).log (mul_pos hNp hXp).ne' using 1
    simp only [Pi.mul_apply]
    field_simp [hXp.ne', hNp.ne']
    ring
  refine ⟨hLogA, hLogL, ?_, ?_⟩
  · rw [flrw_exponential_hubble, hη]
  · rw [flrw_exponential_hubble, hη]

end MathLibrary.MathematicalRelativity
