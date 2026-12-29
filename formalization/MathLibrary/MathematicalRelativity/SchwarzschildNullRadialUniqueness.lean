import MathLibrary.MathematicalRelativity.SchwarzschildPhotonPotential
import Mathlib.Analysis.ODE.Gronwall

/-! # Uniqueness of the exterior affine null radial phase curve -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set

private def nullRadialAcceleration (M ℓ r : ℝ) : ℝ :=
  ℓ ^ 2 * (r - 3 * M) / r ^ 4

private theorem null_radial_acceleration_hasDerivAt {M ℓ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (nullRadialAcceleration M ℓ)
      (-(3 * ℓ ^ 2 / r ^ 4) + 12 * M * ℓ ^ 2 / r ^ 5) r := by
  have h3 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)
  have h4 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 4 r) (pow_ne_zero 4 hr)
  have h := (h3.sub (h4.const_mul (3 * M))).const_mul (ℓ ^ 2)
  have hEq : nullRadialAcceleration M ℓ =ᶠ[nhds r]
      (fun x => ℓ ^ 2 * (1 / x ^ 3 - 3 * M * (1 / x ^ 4))) := by
    filter_upwards [continuousAt_id.eventually_ne hr] with x hx
    unfold nullRadialAcceleration
    field_simp
  apply (h.congr_of_eventuallyEq hEq).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, zero_mul, zero_sub, one_mul]
  field_simp
  ring

private theorem null_radial_phase_field_lipschitz {M : ℝ} (hM : 0 < M) (ℓ : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun z : ℝ × ℝ => (z.2, nullRadialAcceleration M ℓ z.1))
      {z | 2 * M ≤ z.1} := by
  let lower := 2 * M
  let C := 3 * ℓ ^ 2 / lower ^ 4 + 12 * M * ℓ ^ 2 / lower ^ 5
  have hLower : 0 < lower := by dsimp [lower]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let L : NNReal := ⟨C,hC⟩
  have hScalar : LipschitzOnWith L (nullRadialAcceleration M ℓ) (Ici lower) := by
    apply (convex_Ici lower).lipschitzOnWith_of_nnnorm_deriv_le
    · intro r hr
      exact (null_radial_acceleration_hasDerivAt (hLower.trans_le hr).ne').differentiableAt
    · intro r hr
      have hR : 0 < r := hLower.trans_le hr
      have hD := null_radial_acceleration_hasDerivAt (M := M) (ℓ := ℓ) hR.ne'
      have hBounds : |deriv (nullRadialAcceleration M ℓ) r| ≤ C := by
        rw [hD.deriv]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 3 * ℓ ^ 2 / r ^ 4),
          abs_of_nonneg (by positivity : 0 ≤ 12 * M * ℓ ^ 2 / r ^ 5)]
        exact add_le_add
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hLower.le hr 4))
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hLower.le hr 5))
      change (‖deriv (nullRadialAcceleration M ℓ) r‖₊ : ℝ) ≤ (L : ℝ)
      simpa only [coe_nnnorm, Real.norm_eq_abs] using hBounds
  let D : Set (ℝ × ℝ) := {z | 2 * M ≤ z.1}
  have hFst : LipschitzOnWith 1 (Prod.fst : ℝ × ℝ → ℝ) D :=
    LipschitzWith.prod_fst.lipschitzOnWith
  have hSnd : LipschitzOnWith 1 (Prod.snd : ℝ × ℝ → ℝ) D :=
    LipschitzWith.prod_snd.lipschitzOnWith
  have hComp : LipschitzOnWith L (fun z : ℝ × ℝ => nullRadialAcceleration M ℓ z.1) D := by
    simpa only [mul_one] using hScalar.comp hFst (fun z hz => hz)
  exact ⟨max 1 L,hSnd.prodMk hComp⟩

/-- Two actual exterior null geodesics with the same initial radial phase
and angular momentum agree on their overlapping affine segment.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_radial_unique {M a b : ℝ} (hM : 0 < M)
    (X Y : SchwarzschildEquatorialCurve)
    (hX : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X s)
    (hY : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M Y s)
    (hNX : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0)
    (hNY : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (Y.radius s) (Y.tangent s) (Y.tangent s) = 0)
    (hA : schwarzschildEquatorialAngularMomentum X a = schwarzschildEquatorialAngularMomentum Y a)
    (hR₀ : X.radius a = Y.radius a) (hV₀ : deriv X.radius a = deriv Y.radius a) :
    ∀ s ∈ Icc a b, X.radius s = Y.radius s ∧ deriv X.radius s = deriv Y.radius s := by
  let ℓ := schwarzschildEquatorialAngularMomentum X a
  let phase := fun (Z : SchwarzschildEquatorialCurve) s => (Z.radius s, deriv Z.radius s)
  let D : Set (ℝ × ℝ) := {z | 2 * M ≤ z.1}
  let field : ℝ × ℝ → ℝ × ℝ := fun z => (z.2, nullRadialAcceleration M ℓ z.1)
  have hPhase (Z : SchwarzschildEquatorialCurve)
      (hZ : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M Z s)
      (hN : ∀ s ∈ Icc a b, schwarzschildEquatorialMetric M (Z.radius s) (Z.tangent s) (Z.tangent s) = 0)
      (hL : schwarzschildEquatorialAngularMomentum Z a = ℓ) (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (phase Z) (field (phase Z s)) s := by
    have hRad := (hZ s hs).radius_diff.hasDerivAt
    have hAcc := (schwarzschild_equatorial_radial_equations hM Z hZ hN s hs).2.2.2
    have hPos : 0 < Z.radius s := (show 0 < 2 * M by positivity).trans (hZ s hs).exterior
    rw [hL,(schwarzschild_null_potential_hasDerivAt M ℓ hPos.ne').deriv] at hAcc
    have hAcc' : HasDerivAt (deriv Z.radius) (nullRadialAcceleration M ℓ (Z.radius s)) s := by
      convert hAcc using 1
      unfold nullRadialAcceleration
      ring
    exact hRad.prodMk hAcc'
  have hXD := hPhase X hX hNX rfl
  have hYD := hPhase Y hY hNY hA.symm
  obtain ⟨K,hLip⟩ := null_radial_phase_field_lipschitz hM ℓ
  have hSame := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => D) (v := fun _ => field) (K := K)
    (fun _ _ => hLip) (HasDerivAt.continuousOn hXD)
    (fun s hs => (hXD s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
    (fun s hs => (hX s (mem_Icc_of_Ico hs)).exterior.le)
    (HasDerivAt.continuousOn hYD)
    (fun s hs => (hYD s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
    (fun s hs => (hY s (mem_Icc_of_Ico hs)).exterior.le)
    (Prod.ext hR₀ hV₀ : phase X a = phase Y a)
  intro s hs
  exact ⟨congrArg Prod.fst (hSame hs),congrArg Prod.snd (hSame hs)⟩

/-- The initial radius, positive energy and angular momentum together with
the inward sign uniquely determine the radial phase of the actual null
geodesic on every common exterior segment.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_incoming_radial_unique {M a b : ℝ} (hM : 0 < M) (hab : a ≤ b)
    (X Y : SchwarzschildEquatorialCurve)
    (hX : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X s)
    (hY : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M Y s)
    (hNX : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0)
    (hNY : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (Y.radius s) (Y.tangent s) (Y.tangent s) = 0)
    (hE : schwarzschildEquatorialEnergy M X a = schwarzschildEquatorialEnergy M Y a)
    (hL : schwarzschildEquatorialAngularMomentum X a = schwarzschildEquatorialAngularMomentum Y a)
    (hR : X.radius a = Y.radius a) (hVX : deriv X.radius a ≤ 0) (hVY : deriv Y.radius a ≤ 0) :
    ∀ s ∈ Icc a b, X.radius s = Y.radius s ∧ deriv X.radius s = deriv Y.radius s := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hEnergyX := (schwarzschild_equatorial_radial_equations hM X hX hNX a ha).2.2.1
  have hEnergyY := (schwarzschild_equatorial_radial_equations hM Y hY hNY a ha).2.2.1
  rw [hE,hL,hR] at hEnergyX
  have hSquare : (-deriv X.radius a) ^ 2 = (-deriv Y.radius a) ^ 2 := by
    rw [neg_sq,neg_sq]
    linarith only [hEnergyX,hEnergyY]
  have hV := (sq_eq_sq₀ (neg_nonneg.mpr hVX) (neg_nonneg.mpr hVY)).1 hSquare
  exact schwarzschild_null_radial_unique hM X Y hX hY hNX hNY hL hR (neg_inj.mp hV)


end

end MathLibrary.MathematicalRelativity
