import MathLibrary.MathematicalRelativity.LorentzBoost
import MathLibrary.MathematicalRelativity.TimelikeVelocity

/-! # The unique boost to rest for a future timelike vector -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- The rest parameter in the convention with positive off-diagonal hyperbolic sine.
Math Workspace anchor: h-6e7ba91a5096872a -/
def restRapidity (v : MinkowskiPlane) : ℝ :=
  (1 / 2) * Real.log ((nullCoordinates v).2 / (nullCoordinates v).1)

private theorem boost_space_zero_iff_exp (v : MinkowskiPlane) (η : ℝ)
    (hp : 0 < (nullCoordinates v).1) :
    (boost η v).2 = 0 ↔
      Real.exp (2 * η) = (nullCoordinates v).2 / (nullCoordinates v).1 := by
  have hup := congrArg Prod.fst (nullCoordinates_boost η v)
  have hdown := congrArg Prod.snd (nullCoordinates_boost η v)
  change (boost η v).1 + (boost η v).2 = Real.exp η * (nullCoordinates v).1 at hup
  change (boost η v).1 - (boost η v).2 = Real.exp (-η) * (nullCoordinates v).2 at hdown
  have hequiv : (boost η v).2 = 0 ↔
      Real.exp η * (nullCoordinates v).1 = Real.exp (-η) * (nullCoordinates v).2 := by
    constructor <;> intro h <;> linarith
  rw [hequiv, eq_div_iff hp.ne', two_mul, Real.exp_add, mul_assoc]
  have hcancel : Real.exp η * (Real.exp (-η) * (nullCoordinates v).2) = (nullCoordinates v).2 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  constructor
  · intro he
    rw [he, hcancel]
  · intro he
    exact mul_left_cancel₀ (Real.exp_ne_zero η) (he.trans hcancel.symm)

/-- The spatial coordinate vanishes exactly at the logarithmic rest parameter.
Math Workspace anchor: h-6e7ba91a5096872a -/
theorem boost_space_zero_iff_restRapidity {v : MinkowskiPlane} (hv : IsFutureTimelike v)
    (η : ℝ) : (boost η v).2 = 0 ↔ η = restRapidity v := by
  obtain ⟨hp, hm⟩ := (futureTimelike_iff_null_pos v).1 hv
  rw [boost_space_zero_iff_exp v η hp]
  have hrest : Real.exp (2 * restRapidity v) =
      (nullCoordinates v).2 / (nullCoordinates v).1 := by
    have hlog : 2 * restRapidity v =
        Real.log ((nullCoordinates v).2 / (nullCoordinates v).1) := by
      unfold restRapidity
      ring
    rw [hlog, Real.exp_log (div_pos hm hp)]
  constructor
  · intro he
    have h := Real.exp_injective (he.trans hrest.symm)
    linarith
  · rintro rfl
    exact hrest

/-- The rest parameter exists and is unique for a future timelike vector.
Math Workspace anchor: h-6e7ba91a5096872a -/
theorem rest_boost_existsUnique {v : MinkowskiPlane} (hv : IsFutureTimelike v) :
    ∃! η : ℝ, (boost η v).2 = 0 :=
  ⟨restRapidity v, (boost_space_zero_iff_restRapidity hv _).2 rfl,
    fun η h => (boost_space_zero_iff_restRapidity hv η).1 h⟩

/-- The rest boost has positive time coordinate equal to the nonnegative square root.
Math Workspace anchor: h-6e7ba91a5096872a -/
theorem boost_rest_vector {v : MinkowskiPlane} (hv : IsFutureTimelike v) :
    boost (restRapidity v) v = (Real.sqrt (quadraticForm v), 0) := by
  let w := boost (restRapidity v) v
  have hx : w.2 = 0 := (boost_space_zero_iff_restRapidity hv _).2 rfl
  obtain ⟨hp, hm⟩ := (futureTimelike_iff_null_pos v).1 hv
  have hfuture : IsFutureTimelike w := by
    rw [futureTimelike_iff_null_pos]
    change 0 < (nullCoordinates (boost (restRapidity v) v)).1 ∧
      0 < (nullCoordinates (boost (restRapidity v) v)).2
    rw [nullCoordinates_boost]
    exact ⟨mul_pos (Real.exp_pos _) hp, mul_pos (Real.exp_pos _) hm⟩
  have ht : 0 ≤ w.1 := (abs_nonneg _).trans ((show |w.2| < w.1 from hfuture).le)
  have hq : quadraticForm w = quadraticForm v := boost_isLorentz (restRapidity v) v
  have hsq : w.1 ^ 2 = quadraticForm v := by
    simpa [quadraticForm_apply w, hx] using hq
  refine Prod.ext ?_ hx
  change w.1 = Real.sqrt (quadraticForm v)
  rw [← hsq, Real.sqrt_sq ht]

/-- A nonzero spacelike or lightlike vector cannot acquire a zero spatial coordinate.
Math Workspace anchor: h-6e7ba91a5096872a -/
theorem no_rest_boost_of_nonpos {v : MinkowskiPlane} (hv : v ≠ 0)
    (hq : quadraticForm v ≤ 0) (η : ℝ) : (boost η v).2 ≠ 0 := by
  intro hspace
  have hn : boost η v ≠ 0 := by
    intro h
    apply hv
    apply (boost η).injective
    rwa [map_zero]
  have ht : (boost η v).1 ≠ 0 := by
    intro h
    exact hn (Prod.ext h hspace)
  have hp : 0 < (boost η v).1 ^ 2 := sq_pos_of_ne_zero ht
  have hpres : quadraticForm (boost η v) = quadraticForm v := boost_isLorentz η v
  rw [quadraticForm_apply, hspace] at hpres
  nlinarith

end

end MathLibrary.MathematicalRelativity
