import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.JointInformation.DataProcessing
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Finite quantization in quadratic mean
-/

open scoped ENNReal Topology
open Filter MeasureTheory Set

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def squareEnergy (μ : Measure Ω) (f : Ω → E) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ

theorem squareEnergy_map (μ : Measure Ω) {u : Ω → Ξ} (hu : Measurable u)
    {f : Ξ → E} (hf : Measurable f) :
    squareEnergy (μ.map u) f = squareEnergy μ (f ∘ u) := by
  have h : Measurable (fun w => ENNReal.ofReal (‖f w‖^2)) :=
    ENNReal.measurable_ofReal.comp (hf.norm.pow_const _)
  exact lintegral_map h hu

omit [MeasurableSpace E] [BorelSpace E] in
private theorem squareEnergy_eq_eLpNorm (μ : Measure Ω) (f : Ω → E) :
    squareEnergy μ f = (eLpNorm f 2 μ)^2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  unfold squareEnergy
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem memLp_two_iff_energy_ne_top [SecondCountableTopology E] (μ : Measure Ω) {f : Ω → E} (hf : Measurable f) :
    MemLp f 2 μ ↔ squareEnergy μ f ≠ ⊤ := by
  rw [squareEnergy_eq_eLpNorm, ENNReal.pow_ne_top_iff]
  simp [MemLp,hf.aestronglyMeasurable,lt_top_iff_ne_top]

theorem squareEnergy_add_le [SecondCountableTopology E] (μ : Measure Ω) {f g : Ω → E} (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (ht : 0 < t) :
    squareEnergy μ (f+g) ≤ ENNReal.ofReal (1+t) * squareEnergy μ f +
      ENNReal.ofReal (1+t⁻¹) * squareEnergy μ g := by
  have hF : Measurable (fun w => ENNReal.ofReal (‖f w‖^2)) :=
    ENNReal.measurable_ofReal.comp (hf.norm.pow_const _)
  have hG : Measurable (fun w => ENNReal.ofReal (‖g w‖^2)) :=
    ENNReal.measurable_ofReal.comp (hg.norm.pow_const _)
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ((1+t)*‖f w‖^2+(1+t⁻¹)*‖g w‖^2) ∂μ := by
      refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_
      have hn := norm_add_le (f w) (g w)
      have hp : ‖f w+g w‖^2 ≤ (‖f w‖+‖g w‖)^2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      apply hp.trans
      have hsq := sq_nonneg (t * ‖f w‖ - ‖g w‖)
      apply (le_of_mul_le_mul_right ?_ ht)
      calc
        (‖f w‖ + ‖g w‖)^2 * t ≤
            (‖f w‖ + ‖g w‖)^2 * t + (t * ‖f w‖ - ‖g w‖)^2 := by linarith only [hsq]
        _ = ((1+t)*‖f w‖^2+(1+t⁻¹)*‖g w‖^2)*t := by
          field_simp [ht.ne']
          ring
    _ = _ := by
      simp_rw [ENNReal.ofReal_add (by positivity : 0 ≤ (1+t)*‖f _‖^2)
        (by positivity : 0 ≤ (1+t⁻¹)*‖g _‖^2), ENNReal.ofReal_mul (by positivity : 0 ≤ 1+t),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 1+t⁻¹)]
      rw [lintegral_add_left ((measurable_const).mul hF),
        lintegral_const_mul _ hF, lintegral_const_mul _ hG]
      rfl

theorem exists_simpleFunc_squareEnergy_lt [SecondCountableTopology E] (μ : Measure Ω) {f : Ω → E} (hf : Measurable f)
    (hLp : MemLp f 2 μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s : SimpleFunc Ω E, squareEnergy μ (⇑s - f) < ε := by
  let a (k : ℕ) := SimpleFunc.approxOn f hf (Set.range f ∪ {0}) 0 (by simp) k
  have ht := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm
    (p := (2:ℝ≥0∞)) (by norm_num) hf hLp.2
  have ht' : Tendsto (fun k => squareEnergy μ (⇑(a k) - f)) atTop (𝓝 0) := by
    simp only [squareEnergy_eq_eLpNorm]
    simpa [a] using ((ENNReal.continuous_pow 2).tendsto 0).comp ht
  obtain ⟨k,hk⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
  exact ⟨a k,hk⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem squareEnergy_neg (μ : Measure Ω) (f : Ω → E) :
    squareEnergy μ (-f) = squareEnergy μ f := by simp [squareEnergy]

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
