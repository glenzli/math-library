import MathLibrary.UncertaintyQuantification.StieltjesQuantileBounds
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped Topology

/-- Math Workspace anchor: h-e1ef7d33d85620a4

The atom-sensitive pair of inequalities used in the proof of Theorem 22.4. -/
theorem cdfLeftQuantile_jump_bracket (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    Function.leftLim F (cdfLeftQuantile F u) ≤ u ∧ u ≤ F (cdfLeftQuantile F u) := by
  let q := cdfLeftQuantile F u
  have hThresh (x : ℝ) : q ≤ x ↔ u ≤ F x := cdfLeftQuantile_le_iff F hBot hTop hu hu₁ x
  refine ⟨le_of_tendsto (F.mono.tendsto_leftLim q) ?_, (hThresh q).1 le_rfl⟩
  filter_upwards [@self_mem_nhdsWithin ℝ _ q (Iio q)] with x hx
  exact (lt_of_not_ge (fun h => (not_le_of_gt (mem_Iio.mp hx)) ((hThresh x).2 h))).le

/-- Math Workspace anchor: h-18b41af6290d8e0c

The actual closed interval counts both endpoint atoms. Its mass bounds the uniform spacing. -/
theorem closed_quantile_interval_content (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    let a := cdfLeftQuantile F u
    let b := cdfLeftQuantile F v
    F.measure.real (Icc a b) = F b - Function.leftLim F a ∧ v - u ≤ F.measure.real (Icc a b) := by
  have hL := (cdfLeftQuantile_jump_bracket F hBot hTop hu (huv.trans_lt hv)).1
  have hR := (cdfLeftQuantile_jump_bracket F hBot hTop (hu.trans_le huv) hv).2
  have hMass : F.measure.real (Icc (cdfLeftQuantile F u) (cdfLeftQuantile F v)) =
      F (cdfLeftQuantile F v) - Function.leftLim F (cdfLeftQuantile F u) := by
    rw [measureReal_def, StieltjesFunction.measure_Icc, ENNReal.toReal_ofReal (by linarith)]
  exact ⟨hMass, by rw [hMass]; linarith⟩

/-- With one infinite endpoint, the corresponding CDF value is zero or one. -/
theorem closed_quantile_ray_content (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    let q := cdfLeftQuantile F u
    (F.measure.real (Iic q) = F q ∧ u ≤ F.measure.real (Iic q)) ∧
    (F.measure.real (Ici q) = 1 - Function.leftLim F q ∧ 1 - u ≤ F.measure.real (Ici q)) := by
  obtain ⟨hL, hR⟩ := cdfLeftQuantile_jump_bracket F hBot hTop hu hu₁
  have hLeftRay : F.measure.real (Iic (cdfLeftQuantile F u)) = F (cdfLeftQuantile F u) := by
    rw [measureReal_def, StieltjesFunction.measure_Iic _ hBot, sub_zero, ENNReal.toReal_ofReal (by linarith)]
  have hRightRay : F.measure.real (Ici (cdfLeftQuantile F u)) =
      1 - Function.leftLim F (cdfLeftQuantile F u) := by
    rw [measureReal_def, StieltjesFunction.measure_Ici _ hTop, ENNReal.toReal_ofReal (by linarith)]
  exact ⟨⟨hLeftRay, hLeftRay ▸ hR⟩, ⟨hRightRay, by rw [hRightRay]; linarith⟩⟩

end MathLibrary.UncertaintyQuantification
