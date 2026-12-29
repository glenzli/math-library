import MathLibrary.MathematicalRelativity.ProperTime
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Velocity-parameter Lorentz maps and the future timelike cone -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

/-- The positive normalization factor for a velocity of absolute value below one.
Math Workspace anchor: h-2c82f9eb04b08b48 -/
def velocityFactor (β : ℝ) : ℝ :=
  (Real.sqrt (1 - β ^ 2))⁻¹

/-- The velocity convention has a negative off-diagonal coefficient.
Math Workspace anchor: h-2c82f9eb04b08b48 -/
def velocityMap (β : ℝ) : MinkowskiPlane →ₗ[ℝ] MinkowskiPlane where
  toFun v := (velocityFactor β * (v.1 - β * v.2), velocityFactor β * (v.2 - β * v.1))
  map_add' u v := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a v := by
    ext <;> simp [Prod.smul_def, smul_eq_mul] <;> ring

/-- Both null coordinates are positive exactly on the future timelike cone.
Math Workspace anchor: h-2c82f9eb04b08b48 -/
theorem futureTimelike_iff_null_pos (v : MinkowskiPlane) :
    IsFutureTimelike v ↔ 0 < (nullCoordinates v).1 ∧ 0 < (nullCoordinates v).2 := by
  change |v.2| < v.1 ↔ 0 < v.1 + v.2 ∧ 0 < v.1 - v.2
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The two actual null-coordinate factors of the velocity map.
Math Workspace anchor: h-2c82f9eb04b08b48 -/
theorem velocityMap_nullCoordinates (β : ℝ) (v : MinkowskiPlane) :
    nullCoordinates (velocityMap β v) =
      (velocityFactor β * (1 - β) * (nullCoordinates v).1,
        velocityFactor β * (1 + β) * (nullCoordinates v).2) := by
  ext <;> dsimp [nullCoordinates, velocityMap] <;> ring

/-- A subluminal velocity map preserves the quadratic form and the future timelike cone.
Math Workspace anchor: h-2c82f9eb04b08b48 -/
theorem velocityMap_preserves (β : ℝ) (hβ : |β| < 1) :
    (∀ v, quadraticForm (velocityMap β v) = quadraticForm v) ∧
    (∀ v, IsFutureTimelike v → IsFutureTimelike (velocityMap β v)) := by
  have hβsq : β ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  have hpositive : 0 < 1 - β ^ 2 := sub_pos.mpr (by simpa using hβsq)
  have hscale : 0 < velocityFactor β := inv_pos.mpr (Real.sqrt_pos.2 hpositive)
  have hnorm : velocityFactor β ^ 2 * (1 - β ^ 2) = 1 := by
    simp only [velocityFactor, inv_pow, Real.sq_sqrt hpositive.le, inv_mul_cancel₀ hpositive.ne']
  constructor
  · intro v
    rw [quadraticForm_eq_null_product (velocityMap β v), velocityMap_nullCoordinates,
      quadraticForm_eq_null_product v]
    change (velocityFactor β * (1 - β) * (nullCoordinates v).1) *
      (velocityFactor β * (1 + β) * (nullCoordinates v).2) = _
    calc
      _ = (velocityFactor β ^ 2 * (1 - β ^ 2)) *
          ((nullCoordinates v).1 * (nullCoordinates v).2) := by ring
      _ = _ := by rw [hnorm, one_mul]
  · intro v hv
    have hnull := (futureTimelike_iff_null_pos v).1 hv
    have hbounds := abs_lt.mp hβ
    rw [futureTimelike_iff_null_pos, velocityMap_nullCoordinates]
    exact ⟨mul_pos (mul_pos hscale (sub_pos.mpr hbounds.2)) hnull.1,
      mul_pos (mul_pos hscale (by linarith [hbounds.1])) hnull.2⟩

private theorem affine_curve_future_iff (P v : MinkowskiPlane) {a b : ℝ} (hab : a < b) :
    IsPiecewiseFutureTimelike (fun s : ℝ => P + s • v) a b ↔ IsFutureTimelike v := by
  have hC : ContDiff ℝ 1 (fun s : ℝ => P + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv (s : ℝ) : HasDerivAt (fun t : ℝ => P + t • v) v s := by
    apply (hasDerivAt_const_add_iff P).2
    simpa using (hasDerivAt_id s).smul (hasDerivAt_const s v)
  constructor
  · rintro ⟨_, _, ⟨p⟩⟩
    have hp : 0 < p.size := Nat.pos_of_ne_zero (by
      intro hn
      have he := p.last
      rw [hn, p.first] at he
      exact hab.ne he)
    have hsegment := p.ordered 0 hp
    obtain ⟨s, hleft, hright⟩ := exists_between hsegment
    have hfuture := p.future 0 hp s ⟨hleft, hright⟩
    rw [(hderiv s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hsegment s ⟨hleft.le, hright.le⟩)] at hfuture
    exact hfuture
  · intro hv
    refine ⟨hab, hC.continuous.continuousOn, ⟨{
      size := 1
      point := fun i => if i = 0 then a else b
      first := rfl
      last := rfl
      ordered := ?_
      smooth := fun _ _ => hC.contDiffOn
      future := ?_
    }⟩⟩
    · intro i hi
      have he : i = 0 := by omega
      subst i
      simpa using hab
    · intro i hi s hs
      have he : i = 0 := by omega
      subst i
      change s ∈ Ioo a b at hs
      change IsFutureTimelike (derivWithin (fun t : ℝ => P + t • v) (Icc a b) s)
      rw [(hderiv s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s (Ioo_subset_Icc_self hs))]
      exact hv

/-- Minus the identity preserves the quadratic form, but reverses the actual unit-time curve.
Math Workspace anchor: h-2c82f9eb04b08b48 -/
theorem negation_fails_time_orientation :
    let L : MinkowskiPlane →ₗ[ℝ] MinkowskiPlane := -LinearMap.id
    (∀ v, quadraticForm (L v) = quadraticForm v) ∧
    IsFutureTimelike (1, 0) ∧ ¬IsFutureTimelike (L (1, 0)) ∧
    IsPiecewiseFutureTimelike (fun s : ℝ => (s, 0)) 0 1 ∧
    ¬IsPiecewiseFutureTimelike (fun s : ℝ => L (s, 0)) 0 1 := by
  intro L
  have hf : (fun s : ℝ => (0 : MinkowskiPlane) + s • ((1, 0) : MinkowskiPlane)) =
      (fun s : ℝ => (s, 0)) := by
    funext s
    simp [Prod.smul_def, smul_eq_mul]
  have hb : (fun s : ℝ => (0 : MinkowskiPlane) + s • ((-1, 0) : MinkowskiPlane)) =
      (fun s : ℝ => L (s, 0)) := by
    funext s
    simp [L, Prod.smul_def, smul_eq_mul]
  refine ⟨fun v => quadraticForm.map_neg v, ?_, ?_, ?_, ?_⟩
  · norm_num [IsFutureTimelike]
  · norm_num [L, IsFutureTimelike]
  · rw [← hf, affine_curve_future_iff _ _ zero_lt_one]
    norm_num [IsFutureTimelike]
  · rw [← hb, affine_curve_future_iff _ _ zero_lt_one]
    norm_num [IsFutureTimelike]

end

end MathLibrary.MathematicalRelativity
