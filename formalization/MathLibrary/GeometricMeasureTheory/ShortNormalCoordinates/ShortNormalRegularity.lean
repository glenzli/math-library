import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalEmbeddedChart
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalLocalCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Continuous unit normals in regular embedded coordinates are continuously differentiable -/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

/-- Continuously orienting the unit normal of a twice continuously
differentiable chart fixes the sign of a locally smooth normalized covector. -/
theorem contDiffAt_short_normal_from_augmentation {m : ℕ}
    {f n : P[m] → E[m]} {p : P[m]}
    (hf : ContDiffAt ℝ 2 f p) (hn : ContinuousAt n p)
    (hunit : ∀ q, ‖n q‖ = 1)
    (horth : ∀ᶠ q in 𝓝 p, ∀ v, inner ℝ (n q) (fderiv ℝ f q v) = 0)
    (haug : (shortNormalChartDerivative (fderiv ℝ f p) (n p)).IsInvertible) :
    ContDiffAt ℝ 1 n p := by
  let pr₁ := ContinuousLinearMap.fst ℝ P[m] ℝ
  let pr₂ := ContinuousLinearMap.snd ℝ P[m] ℝ
  let L (q : P[m]) := shortNormalChartDerivative (fderiv ℝ f q) (n p)
  have hLapply (q : P[m]) (z : P[m] × ℝ) : L q z = fderiv ℝ f q z.1 + z.2 • n p := rfl
  have hL : ContDiffAt ℝ 1 L p :=
    (hf.fderiv_right_succ.clm_comp contDiffAt_const).add contDiffAt_const
  have hinv : (L p).IsInvertible := haug
  have hnear : ∀ᶠ q in 𝓝 p, (L q).IsInvertible :=
    hL.continuousAt.tendsto.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  let ℓ (q : P[m]) : StrongDual ℝ E[m] := pr₂.comp (L q).inverse
  have hℓ : ContDiffAt ℝ 1 ℓ p :=
    contDiffAt_const.clm_comp (hinv.contDiffAt_map_inverse.comp p hL)
  let dual := (InnerProductSpace.toDual ℝ E[m]).toContinuousLinearEquiv
  let riesz : StrongDual ℝ E[m] →L[ℝ] E[m] :=
    { toFun := dual.symm
      map_add' := dual.symm.map_add
      map_smul' := fun r x => by simp [dual.symm.map_smulₛₗ]
      cont := dual.symm.continuous }
  let w (q : P[m]) := riesz (ℓ q)
  have hw : ContDiffAt ℝ 1 w p := riesz.contDiff.contDiffAt.comp p hℓ
  have hpos₀ : 0 < inner ℝ (n p) (n p) := by
    rw [real_inner_self_eq_norm_sq, hunit p]
    norm_num
  have hpos : ∀ᶠ q in 𝓝 p, 0 < inner ℝ (n q) (n p) :=
    (hn.inner continuousAt_const).tendsto.eventually (isOpen_Ioi.mem_nhds hpos₀)
  let normalized (q : P[m]) : E[m] := ‖w q‖⁻¹ • w q
  have hmatch : n =ᶠ[𝓝 p] normalized := by
    filter_upwards [horth, hnear, hpos] with q hqOrth hqInv hqPos
    let g := inner ℝ (n q) (n p)
    have hline : n q = g • w q := by
      apply ext_inner_right ℝ
      intro y
      let z := (L q).inverse y
      have hz : L q z = y := hqInv.self_apply_inverse y
      have hwy : inner ℝ (w q) y = z.2 :=
        InnerProductSpace.toDual_symm_apply
      calc
        inner ℝ (n q) y = inner ℝ (n q) (L q z) := by rw [hz]
        _ = z.2 * g := by rw [hLapply, inner_add_right, hqOrth, zero_add, real_inner_smul_right]
        _ = inner ℝ (g • w q) y := by rw [real_inner_smul_left, hwy, mul_comm]
    have hprod : g * ‖w q‖ = 1 := by
      have hnorm := congrArg norm hline
      rwa [hunit q, norm_smul, Real.norm_eq_abs, abs_of_pos hqPos, eq_comm] at hnorm
    exact hline.trans (congrArg (fun a : ℝ => a • w q) (eq_inv_of_mul_eq_one_left hprod))
  have hnonzero : w p ≠ 0 := by
    intro hp
    have heq : n p = ‖w p‖⁻¹ • w p := hmatch.self_of_nhds
    rw [hp, smul_zero] at heq
    simpa [heq] using hunit p
  have hwNorm := ContDiffAt.norm ℝ hw hnonzero
  have hnormalized : ContDiffAt ℝ 1 normalized p :=
    (hwNorm.inv (norm_ne_zero_iff.mpr hnonzero)).smul hw
  exact hnormalized.congr_of_eventuallyEq hmatch

end MathLibrary.GeometricMeasureTheory
