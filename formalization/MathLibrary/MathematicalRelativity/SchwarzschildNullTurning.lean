import MathLibrary.MathematicalRelativity.SchwarzschildNullQuadrature

/-! # Finite affine turning of a supercritical exterior null trajectory -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The positive residual after removing the simple exterior root from
the actual radial energy deficit.
Math Workspace anchor: h-11485d8099523af4 -/
def schwarzschildNullTurningFactor (e ℓ outer r : ℝ) : ℝ :=
  (e ^ 2 * (r ^ 2 + outer * r + outer ^ 2) - ℓ ^ 2) / r ^ 3

/-- The exterior root of the radial potential gives an exact simple-root
factorization for all nonzero radii.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_turning_factorization {M e ℓ outer r : ℝ} (hOuter : outer ≠ 0)
    (hr : r ≠ 0) (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2) :
    e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r =
      (r - outer) * schwarzschildNullTurningFactor e ℓ outer r := by
  have hEq : e ^ 2 * outer ^ 3 = ℓ ^ 2 * (outer - 2 * M) := by
    calc
      _ = schwarzschildEffectivePotential M 0 ℓ outer * outer ^ 3 := by rw [hRoot]
      _ = _ := by
        unfold schwarzschildEffectivePotential schwarzschildF
        field_simp
        ring
  unfold schwarzschildEffectivePotential schwarzschildF schwarzschildNullTurningFactor
  field_simp
  linear_combination hEq

private theorem turning_factor_differentiableAt {e ℓ outer r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (schwarzschildNullTurningFactor e ℓ outer) r := by
  have hDen : r ^ 3 ≠ 0 := pow_ne_zero 3 hr
  unfold schwarzschildNullTurningFactor
  fun_prop (disch := assumption)

/-- The simple-root factor at the turning point is the negative derivative
of the actual potential there.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_turning_factor_at_root {M e ℓ outer : ℝ} (hOuter : outer ≠ 0)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2) :
    schwarzschildNullTurningFactor e ℓ outer outer =
      -deriv (schwarzschildEffectivePotential M 0 ℓ) outer := by
  let V := schwarzschildEffectivePotential M 0 ℓ
  let H := schwarzschildNullTurningFactor e ℓ outer
  have hH : DifferentiableAt ℝ H outer := turning_factor_differentiableAt hOuter
  have hRight : HasDerivAt (fun r => (r - outer) * H r) (H outer) outer := by
    simpa only [id_eq, sub_self, zero_mul, one_mul, add_zero] using
      (((hasDerivAt_id outer).sub_const outer).mul hH.hasDerivAt)
  have hV : DifferentiableAt ℝ V outer :=
    (schwarzschild_null_potential_hasDerivAt M ℓ hOuter).differentiableAt
  have hLeft : HasDerivAt (fun r => e ^ 2 - V r) (-deriv V outer) outer :=
    hV.hasDerivAt.const_sub (e ^ 2)
  have hAlmost : (fun r => e ^ 2 - V r) =ᶠ[𝓝 outer] (fun r => (r - outer) * H r) := by
    filter_upwards [continuousAt_id.eventually_ne hOuter] with r hr
    exact schwarzschild_null_turning_factorization hOuter hr hRoot
  exact (hRight.congr_of_eventuallyEq hAlmost).unique hLeft

/-- On the entire outside of the outer turning point the factor is
strictly positive, including the turning point itself.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_turning_factor_positive {M e ℓ outer r : ℝ} (hM : 0 < M)
    (hℓ : ℓ ≠ 0) (hOuter : 3 * M < outer) (hr : outer ≤ r)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2) :
    0 < schwarzschildNullTurningFactor e ℓ outer r := by
  have hO : 0 < outer := (show 0 < 3 * M by positivity).trans hOuter
  have hR : 0 < r := hO.trans_le hr
  have hAtRoot : 0 < schwarzschildNullTurningFactor e ℓ outer outer := by
    rw [schwarzschild_null_turning_factor_at_root hO.ne' hRoot,
      (schwarzschild_null_potential_hasDerivAt M ℓ hO.ne').deriv]
    exact neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hOuter)) (by positivity))
  have hNumerator : 0 < e ^ 2 * (outer ^ 2 + outer * outer + outer ^ 2) - ℓ ^ 2 := by
    unfold schwarzschildNullTurningFactor at hAtRoot
    have h := (lt_div_iff₀ (by positivity : 0 < outer ^ 3)).1 hAtRoot
    simpa only [zero_mul] using h
  have hPower := (sq_le_sq₀ hO.le hR.le).2 hr
  have hPoly : outer ^ 2 + outer * outer + outer ^ 2 ≤ r ^ 2 + outer * r + outer ^ 2 :=
    by linarith only [hPower,mul_le_mul_of_nonneg_left hr hO.le]
  have hBound := sub_le_sub_right (mul_le_mul_of_nonneg_left hPoly (sq_nonneg e)) (ℓ ^ 2)
  exact div_pos (hNumerator.trans_le hBound) (by positivity)

/-- The square-root displacement coordinate regularizes the turning point
and continues the actual geodesic from inward to outward motion.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_turning_quadrature {M e ℓ outer q₀ : ℝ} (hM : 0 < M)
    (hℓ : ℓ ≠ 0) (hOuter : 3 * M < outer)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2) :
    let radius := fun q => outer + q ^ 2
    let speed := fun q => Real.sqrt (schwarzschildNullTurningFactor e ℓ outer (radius q)) / 2
    let clock := schwarzschildNullAffineClock speed q₀
    let X := schwarzschildNullQuadratureCurve M e ℓ q₀ radius speed univ
    clock q₀ = 0 ∧ StrictAnti clock ∧ Continuous clock ∧ ∀ q,
      X.radius (clock q) = outer + q ^ 2 ∧
      HasDerivAt X.radius (-speed q * (2 * q)) (clock q) ∧
      IsSchwarzschildEquatorialAffineAt M X (clock q) ∧
      schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = 0 ∧
      schwarzschildEquatorialEnergy M X (clock q) = e ∧
      schwarzschildEquatorialAngularMomentum X (clock q) = ℓ := by
  intro radius speed clock X
  let V := schwarzschildEffectivePotential M 0 ℓ
  let H := schwarzschildNullTurningFactor e ℓ outer
  let W := fun q => -speed q * (2 * q)
  have hOuterP : 0 < outer := (show 0 < 3 * M by positivity).trans hOuter
  have hAbove (q : ℝ) : outer ≤ radius q := by dsimp only [radius]; linarith [sq_nonneg q]
  have hR (q : ℝ) : 0 < radius q := hOuterP.trans_le (hAbove q)
  have hHP (q : ℝ) : 0 < H (radius q) :=
    schwarzschild_null_turning_factor_positive hM hℓ hOuter (hAbove q) hRoot
  have hG (q : ℝ) : 0 < speed q := half_pos (Real.sqrt_pos.mpr (hHP q))
  have hRs (q : ℝ) : HasDerivAt radius (2 * q) q := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,radius] using
      ((hasDerivAt_pow 2 q).const_add outer)
  have hMeasR : Measurable radius := by dsimp [radius]; fun_prop
  have hMeasH : Measurable H := by
    change Measurable (fun r => (e ^ 2 * (r ^ 2 + outer * r + outer ^ 2) - ℓ ^ 2) / r ^ 3)
    fun_prop
  have hMeasG : Measurable speed :=
    (Real.continuous_sqrt.measurable.comp (hMeasH.comp hMeasR)).div_const 2
  have hGDiff (q : ℝ) : DifferentiableAt ℝ speed q := by
    have hD : DifferentiableAt ℝ H (radius q) := turning_factor_differentiableAt (hR q).ne'
    exact (((Real.hasDerivAt_sqrt (hHP q).ne').differentiableAt).comp q
      (hD.comp q (hRs q).differentiableAt)).div_const 2
  have hGCont : Continuous speed := continuous_iff_continuousAt.2 fun q => (hGDiff q).continuousAt
  have hEnergy (q : ℝ) : W q ^ 2 + V (radius q) = e ^ 2 := by
    have h := schwarzschild_null_turning_factorization hOuterP.ne' (hR q).ne' hRoot
    change e ^ 2 - V (radius q) = (radius q - outer) * H (radius q) at h
    have hsq : W q ^ 2 = (radius q - outer) * H (radius q) := by
      have hr : radius q - outer = q ^ 2 := by dsimp [radius]; ring
      rw [hr]
      change (-(Real.sqrt (H (radius q)) / 2) * (2 * q)) ^ 2 = _
      rw [mul_pow,neg_sq,div_pow,Real.sq_sqrt (hHP q).le]
      ring
    linarith only [h,hsq]
  have hAcceleration (q : ℝ) :
      HasDerivAt W (deriv V (radius q) / (2 * speed q)) q := by
    have hWdiff : DifferentiableAt ℝ W q :=
      (hGDiff q).neg.mul (((hasDerivAt_id q).const_mul 2).differentiableAt)
    have hRadial : HasDerivAt (V ∘ radius) (deriv V (radius q) * (2 * q)) q :=
      ((schwarzschild_null_potential_hasDerivAt M ℓ (hR q).ne').differentiableAt.hasDerivAt
        (f := V)).comp q (hRs q)
    have hBalance := (hWdiff.hasDerivAt.pow 2).add hRadial
    have hEnergyF : (fun q => W q ^ 2 + V (radius q)) = fun _ => e ^ 2 := funext hEnergy
    have hBalance' : HasDerivAt (fun x => W x ^ 2 + V (radius x))
        (2 * W q * deriv W q + deriv V (radius q) * (2 * q)) q := by
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using hBalance
    rw [hEnergyF] at hBalance'
    have hz := hBalance'.unique (hasDerivAt_const q (e ^ 2))
    by_cases hq : q = 0
    · subst q
      have hAtZero := ((hGDiff 0).hasDerivAt.neg.mul ((hasDerivAt_id (0 : ℝ)).const_mul 2))
      have hW0 : HasDerivAt W (-(speed 0) * 2) 0 := by
        simpa only [W,id_eq,mul_zero,zero_mul,mul_one,zero_add] using hAtZero
      have hr0 : radius 0 = outer := by simp [radius]
      have hDer := schwarzschild_null_turning_factor_at_root hOuterP.ne' hRoot
      have hSquare : (speed 0) ^ 2 = H outer / 4 := by
        change (Real.sqrt (H (radius 0)) / 2) ^ 2 = _
        rw [hr0, div_pow, Real.sq_sqrt (hr0 ▸ (hHP 0)).le]
        norm_num
      convert hW0 using 1
      rw [hr0, show deriv V outer = -H outer from neg_eq_iff_eq_neg.mp hDer.symm]
      apply (div_eq_iff (mul_ne_zero (by norm_num) (hG 0).ne')).2
      nlinarith only [hSquare]
    · have hZero : (2 * q) * (deriv V (radius q) - 2 * speed q * deriv W q) = 0 := by
        dsimp only [W] at hz
        linear_combination hz
      have hEq := (mul_eq_zero.mp hZero).resolve_left (mul_ne_zero (by norm_num) hq)
      have hDer : deriv W q = deriv V (radius q) / (2 * speed q) := by
        apply (eq_div_iff (mul_ne_zero (by norm_num) (hG q).ne')).2
        linarith only [hEq]
      rw [← hDer]
      exact hWdiff.hasDerivAt
  have hData := schwarzschild_null_quadrature_geodesic hM
    (D := (univ : Set ℝ)) (exterior := univ) isOpen_univ convex_univ isOpen_univ convex_univ
    Subset.rfl (mem_univ q₀) hMeasR hMeasG hGCont.continuousOn (fun q _ => hG q)
    (fun q _ => (show 2 * M < 3 * M by linarith).trans (hOuter.trans_le (hAbove q)))
    (fun q _ => (hRs q).differentiableAt)
    (by intro q _; rw [(hRs q).deriv]; exact hEnergy q)
    (by
      intro q _
      have hEq : deriv radius = fun u => 2 * u := funext fun u => (hRs u).deriv
      simp only [hEq]
      exact hAcceleration q)
  have hI := schwarzschild_null_affine_clock_inverse isOpen_univ convex_univ
    (mem_univ q₀) hMeasG hGCont.continuousOn (fun q _ => hG q)
  have hClockC : Continuous clock := by
    unfold clock schwarzschildNullAffineClock
    exact (intervalIntegral.differentiable_integral_of_continuous
      (hGCont.inv₀ fun q => (hG q).ne')).continuous.neg
  refine ⟨hI.1, strictAntiOn_univ.mp hI.2.2.1, hClockC, ?_⟩
  intro q
  have h := hData q (mem_univ q)
  rw [(hRs q).deriv] at h
  exact h

/-- An initially inward supercritical null geodesic reaches the outer root
in finite affine time, then returns outward, with positive radial
acceleration at the actual turning instant.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_supercritical_incoming_geodesic {M e ℓ initial : ℝ} (hM : 0 < M)
    (he : 0 < e) (hℓ : ℓ ≠ 0) (hInitial : 3 * M < initial)
    (hAllowed : schwarzschildEffectivePotential M 0 ℓ initial < e ^ 2)
    (hSuper : 3 * Real.sqrt 3 * M < schwarzschildImpactParameter e ℓ) :
    ∃ X : SchwarzschildEquatorialCurve, ∃ outer turn finish : ℝ,
      3 * M < outer ∧
      (∀ r > 3 * M, schwarzschildEffectivePotential M 0 ℓ r = e ^ 2 ↔ r = outer) ∧
      0 < turn ∧ turn < finish ∧
      X.radius 0 = initial ∧ X.radius turn = outer ∧ X.radius finish = initial ∧
      deriv X.radius turn = 0 ∧ 0 < deriv (deriv X.radius) turn ∧
      (∀ s ∈ Icc 0 finish,
        IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ) ∧
      (∀ s ∈ Ico 0 turn, deriv X.radius s < 0) ∧
      ∀ s ∈ Ioc turn finish, 0 < deriv X.radius s := by
  obtain ⟨inner,outer,_,hInner,hOuter,_,hRoot,hRoots,_⟩ :=
    schwarzschild_null_two_turning_roots hM he hℓ
      ((schwarzschild_photon_threshold_iff hM he).2.1.mp hSuper)
  have hUnique (r : ℝ) (hr : 3 * M < r) :
      schwarzschildEffectivePotential M 0 ℓ r = e ^ 2 ↔ r = outer := by
    rw [hRoots r ((show 2 * M < 3 * M by linarith).trans hr)]
    exact or_iff_right (by intro h; linarith)
  have hOuterBelow : outer < initial := by
    by_contra! hNot
    have hBound := (schwarzschild_null_potential_monotonicity hM hℓ).2.antitoneOn
      (mem_Ici.mpr hInitial.le) (mem_Ici.mpr hOuter.le) hNot
    rw [hRoot] at hBound
    exact hAllowed.not_ge hBound
  let q₀ := Real.sqrt (initial - outer)
  let radius := fun q : ℝ => outer + q ^ 2
  let speed := fun q => Real.sqrt (schwarzschildNullTurningFactor e ℓ outer (radius q)) / 2
  let clock := schwarzschildNullAffineClock speed q₀
  let X := schwarzschildNullQuadratureCurve M e ℓ q₀ radius speed univ
  let turn := clock 0
  let finish := clock (-q₀)
  have hQ : 0 < q₀ := Real.sqrt_pos.mpr (sub_pos.mpr hOuterBelow)
  have hS := schwarzschild_null_turning_quadrature (q₀ := q₀) hM hℓ hOuter hRoot
  have hZero : clock q₀ = 0 := hS.1
  have hAnti : StrictAnti clock := hS.2.1
  have hC : Continuous clock := hS.2.2.1
  have hTurn : 0 < turn := by
    rw [← hZero]
    exact hAnti hQ
  have hFinish : turn < finish := hAnti (neg_lt_zero.mpr hQ)
  have hRStart : X.radius 0 = initial := by
    rw [← hZero]
    have h : X.radius (clock q₀) = outer + q₀ ^ 2 := (hS.2.2.2 q₀).1
    rw [h,Real.sq_sqrt (sub_nonneg.mpr hOuterBelow.le)]
    ring
  have hRTurn : X.radius turn = outer := by
    have h : X.radius turn = outer + (0 : ℝ) ^ 2 := (hS.2.2.2 0).1
    simpa using h
  have hRFinish : X.radius finish = initial := by
    have h : X.radius finish = outer + (-q₀) ^ 2 := (hS.2.2.2 (-q₀)).1
    rw [h,neg_sq,Real.sq_sqrt (sub_nonneg.mpr hOuterBelow.le)]
    ring
  have hVel (q : ℝ) : deriv X.radius (clock q) = -speed q * (2 * q) :=
    (hS.2.2.2 q).2.1.deriv
  have hVelTurn : deriv X.radius turn = 0 := by
    have h := hVel 0
    simpa only [mul_zero] using h
  have hSpeed (q : ℝ) : 0 < speed q := half_pos (Real.sqrt_pos.mpr
    (schwarzschild_null_turning_factor_positive hM hℓ hOuter
      (by dsimp [radius]; linarith [sq_nonneg q]) hRoot))
  have hReach (s : ℝ) (hs : s ∈ Icc 0 finish) : ∃ q, clock q = s := by
    have hInterval : s ∈ Icc (clock q₀) (clock (-q₀)) := ⟨hZero.symm ▸ hs.1,hs.2⟩
    obtain ⟨q,_,hTime⟩ := intermediate_value_Icc' (by linarith : -q₀ ≤ q₀) hC.continuousOn hInterval
    exact ⟨q,hTime⟩
  have hAt (s : ℝ) (hs : s ∈ Icc 0 finish) :
      IsSchwarzschildEquatorialAffineAt M X s ∧
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
      schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ := by
    obtain ⟨q,hTime⟩ := hReach s hs
    rw [← hTime]
    exact (hS.2.2.2 q).2.2
  have hAcc : 0 < deriv (deriv X.radius) turn := by
    have hO : 0 < outer := (show 0 < 3 * M by positivity).trans hOuter
    have hInit : (0 : ℝ) ∈ Icc 0 finish := ⟨le_rfl,(hTurn.trans hFinish).le⟩
    have hEq := schwarzschild_equatorial_radial_equations (a := 0) (b := finish) hM X
      (fun s hs => (hAt s hs).1) (fun s hs => (hAt s hs).2.1)
      turn ⟨hTurn.le,hFinish.le⟩
    have h := hEq.2.2.2.deriv
    rw [h,(hAt 0 hInit).2.2.2,hRTurn,
      (schwarzschild_null_potential_hasDerivAt M ℓ
        ((show 0 < 3 * M by positivity).trans hOuter).ne').deriv]
    exact div_pos (neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hOuter)) (pow_pos hO 4))) (by norm_num)
  refine ⟨X,outer,turn,finish,hOuter,hUnique,hTurn,hFinish,hRStart,hRTurn,hRFinish,
    hVelTurn,hAcc,hAt,?_,?_⟩
  · intro s hs
    obtain ⟨q,hTime⟩ := hReach s ⟨hs.1,hs.2.le.trans hFinish.le⟩
    have hq : 0 < q := by
      by_contra! hn
      have h := hAnti.antitone hn
      exact hs.2.not_ge (by simpa only [hTime] using h)
    rw [← hTime,hVel q]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hSpeed q)) (by positivity)
  · intro s hs
    obtain ⟨q,hTime⟩ := hReach s ⟨(hTurn.trans hs.1).le,hs.2⟩
    have hq : q < 0 := by
      by_contra! hn
      have h := hAnti.antitone hn
      exact hs.1.not_ge (by simpa only [hTime] using h)
    rw [← hTime,hVel q]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hSpeed q)) (mul_neg_of_pos_of_neg (by norm_num) hq)

/-- All sufficiently large finite radii allow the prescribed inward
null initial velocity at positive energy.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_large_radius_allowed {M e : ℝ} (hM : 0 < M) (he : 0 < e) (ℓ : ℝ) :
    ∃ cutoff > 3 * M, ∀ r ≥ cutoff, schwarzschildEffectivePotential M 0 ℓ r < e ^ 2 := by
  have hLimit := (schwarzschild_null_potential_endpoints hM ℓ).2.2.2
  have hNear : ∀ᶠ r in atTop, schwarzschildEffectivePotential M 0 ℓ r < e ^ 2 :=
    hLimit.eventually (Iio_mem_nhds (sq_pos_of_pos he))
  obtain ⟨w,hW⟩ := eventually_atTop.1 hNear
  let cutoff := max (3 * M + 1) w
  have hTop : 3 * M < cutoff := (by linarith : 3 * M < 3 * M + 1).trans_le (le_max_left _ _)
  exact ⟨cutoff,hTop,fun r hr => hW r ((le_max_right _ _).trans hr)⟩


end

end MathLibrary.MathematicalRelativity
