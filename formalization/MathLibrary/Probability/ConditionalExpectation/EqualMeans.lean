import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal ProbabilityTheory

namespace MathLibrary.Probability

/-- With a fair independent sign and a fair observable bit, the scaled sign has conditional
mean zero and two distinct conditional second moments, and is dependent on the bit. -/
theorem fair_sign_scaled_by_bit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y U : Ω → ℝ) (hY : Measurable Y) (hU : Measurable U)
    (hBit : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) (hSign : ∀ᵐ ω ∂μ, U ω = -1 ∨ U ω = 1)
    (hBitHalf : μ {ω | Y ω = 1} = 1 / 2) (hSignHalf : μ {ω | U ω = 1} = 1 / 2)
    (hInd : U ⟂ᵢ[μ] Y) :
    let X := fun ω => (1 + Y ω) * U ω
    let m := MeasurableSpace.comap Y inferInstance
    (μ[X | m] =ᵐ[μ] fun _ => 0) ∧
      (μ[(fun ω => X ω ^ 2) | m] =ᵐ[μ] fun ω => if Y ω = 1 then 4 else 1) ∧
      ¬ (X ⟂ᵢ[μ] Y) := by
  classical
  let X := fun ω => (1 + Y ω) * U ω
  let m := MeasurableSpace.comap Y inferInstance
  let C := fun ω => (1 : ℝ) + Y ω
  change (μ[X | m] =ᵐ[μ] fun _ => 0) ∧
    (μ[(fun ω => X ω ^ 2) | m] =ᵐ[μ] fun ω => if Y ω = 1 then 4 else 1) ∧ ¬ (X ⟂ᵢ[μ] Y)
  have hm : m ≤ mΩ := hY.comap_le
  have hYinfo : Measurable[m] Y := Measurable.of_comap_le le_rfl
  have hCinfo : Measurable[m] C := measurable_const.add hYinfo
  have hCbound : ∀ᵐ ω ∂μ, ‖C ω‖ ≤ 2 := by
    filter_upwards [hBit] with ω hω
    rcases hω with h | h <;> norm_num [C, h, Real.norm_eq_abs]
  let A := {ω | U ω = 1}
  have hA : MeasurableSet[mΩ] A := measurableSet_eq_fun hU measurable_const
  let s := A.indicator (fun _ => (1 : ℝ))
  have hs : Integrable s μ := (integrable_const 1).indicator hA
  have hUmodel : U =ᵐ[μ] fun ω => 2 * s ω - 1 := by
    filter_upwards [hSign] with ω hω
    rcases hω with h | h <;> norm_num [s, A, indicator, h]
  have hUintegrable : Integrable U μ := ((hs.const_mul 2).sub (integrable_const 1)).congr hUmodel.symm
  have hUmean : (∫ ω, U ω ∂μ) = 0 := by
    rw [integral_congr_ae hUmodel, integral_sub (hs.const_mul 2) (integrable_const 1),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    simp only [s, integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def]
    norm_num [A, hSignHalf, ENNReal.toReal_div]
  have hcondU : μ[U | m] =ᵐ[μ] fun _ => 0 := by
    have hUinfo : Measurable[MeasurableSpace.comap U inferInstance] U := Measurable.of_comap_le le_rfl
    simpa only [hUmean] using condExp_indep_eq hU.comap_le hm hUinfo.stronglyMeasurable hInd
  have hC2integrable : Integrable (fun ω => C ω ^ 2) μ :=
    (integrable_const (4 : ℝ)).mono ((hCinfo.mono hm le_rfl).pow_const 2).aestronglyMeasurable (by
      filter_upwards [hBit] with ω hω
      rcases hω with h | h <;> norm_num [C, h, Real.norm_eq_abs])
  refine ⟨?_, ?_, ?_⟩
  · have hPull := condExp_stronglyMeasurable_mul_of_bound hm hCinfo.stronglyMeasurable
      hUintegrable 2 hCbound
    exact hPull.trans (by filter_upwards [hcondU] with ω hω; simp [hω])
  · have hSquare : (fun ω => X ω ^ 2) =ᵐ[μ] fun ω => C ω ^ 2 := by
      filter_upwards [hSign] with ω hω
      rcases hω with h | h
      · simp only [X, C, h]
        ring
      · simp [X, C, h]
    refine (condExp_congr_ae hSquare).trans ?_
    rw [condExp_of_stronglyMeasurable hm (hCinfo.pow_const 2).stronglyMeasurable hC2integrable]
    filter_upwards [hBit] with ω hω
    rcases hω with h | h <;> norm_num [C, h]
  · intro h
    let xs : Set ℝ := {x | |x| = 2}
    let ys : Set ℝ := {1}
    have hxs : MeasurableSet xs := measurableSet_eq_fun continuous_abs.measurable measurable_const
    have hys : MeasurableSet ys := measurableSet_singleton _
    have hEvent : X ⁻¹' xs =ᵐ[μ] Y ⁻¹' ys := by
      filter_upwards [hBit, hSign] with ω hy hu
      apply propext
      change |(1 + Y ω) * U ω| = 2 ↔ Y ω = 1
      rcases hy with hy | hy <;> rcases hu with hu | hu <;>
        norm_num [hy, hu]
    have hInter : ((X ⁻¹' xs) ∩ (Y ⁻¹' ys) : Set Ω) =ᵐ[μ] Y ⁻¹' ys := by
      filter_upwards [hEvent] with ω hω
      change ((X ⁻¹' xs) ω ∧ (Y ⁻¹' ys) ω) = (Y ⁻¹' ys) ω
      simp only [hω, and_self]
    have hy : μ (Y ⁻¹' ys) = 1 / 2 := hBitHalf
    have he := h.measure_inter_preimage_eq_mul (s := xs) (t := ys) hxs hys
    rw [measure_congr hInter, measure_congr hEvent, hy] at he
    have hreal := congrArg ENNReal.toReal he
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at hreal

end MathLibrary.Probability
