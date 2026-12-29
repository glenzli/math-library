import MathLibrary.MathematicalRelativity.CoordinateTimeBound
import MathLibrary.MathematicalRelativity.RestBoost
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # The proper-time maximum and the full straight-line equality criterion -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

/-- The positive dilations in null coordinates preserve the future timelike cone.
Math Workspace anchor: h-d7975e971a28b052 -/
theorem boost_preserves_future (η : ℝ) {v : MinkowskiPlane} (hv : IsFutureTimelike v) :
    IsFutureTimelike (boost η v) := by
  obtain ⟨hp, hm⟩ := (futureTimelike_iff_null_pos v).1 hv
  rw [futureTimelike_iff_null_pos, nullCoordinates_boost]
  exact ⟨mul_pos (Real.exp_pos _) hp, mul_pos (Real.exp_pos _) hm⟩

/-- Among actual piecewise future timelike curves with the stated endpoints, a straight
path is necessary and sufficient for equality in the proper-time bound.
Math Workspace anchor: h-d7975e971a28b052 -/
theorem straight_properTime_maximum {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    {A B : MinkowskiPlane} (hγ : IsPiecewiseFutureTimelike γ a b)
    (hA : γ a = A) (hB : γ b = B) (hAB : |B.2 - A.2| < B.1 - A.1) :
    let T := B.1 - A.1
    let X := B.2 - A.2
    let w := X / T
    properTime γ a b ≤ Real.sqrt (T ^ 2 - X ^ 2) ∧
    (properTime γ a b = Real.sqrt (T ^ 2 - X ^ 2) ↔
      ∀ s ∈ Icc a b, (γ s).2 = A.2 + w * ((γ s).1 - A.1)) := by
  intro T X w
  have hT : 0 < T := (abs_nonneg (B.2 - A.2)).trans_lt hAB
  have hδ : IsFutureTimelike (B - A) := hAB
  let η := restRapidity (B - A)
  let L := boost η
  let φ (s : ℝ) := L (γ s)
  have hφ : IsPiecewiseFutureTimelike φ a b ∧ properTime φ a b = properTime γ a b := by
    simpa only [φ, LinearEquiv.coe_coe, add_zero] using
      properTime_affine_preservation hγ L.toLinearMap 0 (boost_isLorentz η)
        (fun v hv => boost_preserves_future η (v := v) hv)
  have hrest : L (B - A) = (Real.sqrt (T ^ 2 - X ^ 2), 0) := by
    simpa only [quadraticForm_apply, Prod.fst_sub, Prod.snd_sub] using boost_rest_vector hδ
  have htime : (φ b).1 - (φ a).1 = Real.sqrt (T ^ 2 - X ^ 2) := by
    change (L (γ b)).1 - (L (γ a)).1 = _
    rw [hA, hB]
    simpa only [map_sub, Prod.fst_sub] using congrArg Prod.fst hrest
  have hrel : Real.sinh η * T + Real.cosh η * X = 0 := by
    have h := congrArg Prod.snd hrest
    change (boost η (B - A)).2 = 0 at h
    rw [boost_apply] at h
    exact h
  have hsinh : Real.sinh η = -(Real.cosh η * w) := by
    have h := (eq_div_iff hT.ne').2
      (show Real.sinh η * T = -(Real.cosh η * X) from by linarith only [hrel])
    change Real.sinh η = -(Real.cosh η * (X / T))
    rw [h, neg_div, mul_div_assoc]
  have hcoordinate (s : ℝ) :
      (φ s).2 = (φ a).2 ↔ (γ s).2 = A.2 + w * ((γ s).1 - A.1) := by
    have hfactor : (φ s).2 - (φ a).2 =
        Real.cosh η * ((γ s).2 - A.2 - w * ((γ s).1 - A.1)) := by
      change (boost η (γ s)).2 - (boost η (γ a)).2 = _
      rw [hA, boost_apply η (γ s), boost_apply η A]
      dsimp only
      rw [hsinh]
      ring
    rw [← sub_eq_zero, hfactor]
    simp only [mul_eq_zero, (Real.cosh_pos η).ne', false_or]
    constructor <;> intro h <;> linarith
  have hbound := properTime_le_coordinateTime hφ.1
  rw [hφ.2, htime] at hbound
  refine ⟨hbound.1, ?_⟩
  rw [hbound.2]
  exact ⟨fun h s hs => (hcoordinate s).1 (h s hs), fun h s hs => (hcoordinate s).2 (h s hs)⟩

/-- The straight segment with its affine parameterization on the given interval.
Math Workspace anchor: h-d7975e971a28b052 -/
def straightTimeSegment (A B : MinkowskiPlane) (a b s : ℝ) : MinkowskiPlane :=
  A + ((s - a) / (b - a)) • (B - A)

/-- The actual straight segment is admissible and attains the maximal proper time.
Math Workspace anchor: h-d7975e971a28b052 -/
theorem straightTimeSegment_attains {A B : MinkowskiPlane} {a b : ℝ} (hab : a < b)
    (hAB : |B.2 - A.2| < B.1 - A.1) :
    let γ := straightTimeSegment A B a b
    γ a = A ∧ γ b = B ∧ IsPiecewiseFutureTimelike γ a b ∧
      properTime γ a b = Real.sqrt ((B.1 - A.1) ^ 2 - (B.2 - A.2) ^ 2) := by
  intro γ
  have hlen : 0 < b - a := sub_pos.2 hab
  have hT : 0 < B.1 - A.1 := (abs_nonneg (B.2 - A.2)).trans_lt hAB
  have hA : γ a = A := by simp [γ, straightTimeSegment]
  have hB : γ b = B := by simp [γ, straightTimeSegment, hlen.ne']
  have hC : ContDiff ℝ 1 γ := by
    change ContDiff ℝ 1 (fun s : ℝ => A + ((s - a) / (b - a)) • (B - A))
    fun_prop
  let v := (b - a)⁻¹ • (B - A)
  have hv : IsFutureTimelike v := by
    have hInv : 0 < (b - a)⁻¹ := inv_pos.2 hlen
    change |(b - a)⁻¹ * (B.2 - A.2)| < (b - a)⁻¹ * (B.1 - A.1)
    rw [abs_mul, abs_of_pos hInv]
    exact mul_lt_mul_of_pos_left hAB hInv
  have hd (s : ℝ) : HasDerivAt γ v s := by
    have h : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (b - a)⁻¹ s := by
      simpa only [one_div] using ((hasDerivAt_id s).sub_const a).div_const (b - a)
    simpa [γ, straightTimeSegment, v] using
      (hasDerivAt_const s A).add (h.smul (hasDerivAt_const s (B - A)))
  have hvalid : IsPiecewiseFutureTimelike γ a b := by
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
      change IsFutureTimelike (derivWithin γ (Icc a b) s)
      rw [(hd s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s (Ioo_subset_Icc_self hs))]
      exact hv
  refine ⟨hA, hB, hvalid, (straight_properTime_maximum hvalid hA hB hAB).2.2 ?_⟩
  intro s _
  let r := (s - a) / (b - a)
  change A.2 + r * (B.2 - A.2) =
    A.2 + (B.2 - A.2) / (B.1 - A.1) * (A.1 + r * (B.1 - A.1) - A.1)
  field_simp [hT.ne']
  ring

end

end MathLibrary.MathematicalRelativity
