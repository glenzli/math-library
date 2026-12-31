import MathLibrary.DifferentialGeometry.EuclideanWeightedRadial

namespace MathLibrary.DifferentialGeometry.WeightedBallBound
open Set MeasureTheory
open scoped ENNReal
open MathLibrary.DifferentialGeometry.WeightedBishopAverage
open MathLibrary.DifferentialGeometry.EuclideanWeightedRadial (flat_model_volume)
noncomputable section

/-- The actual model integral used in the preceding comparison,
not the volume of a normalized probability ball. -/
theorem model_volume_four {R : ℝ} (hR : 0<R) :
    modelVolume 4 0 R=R^4/4 := by
  calc
    _ = R^((4:ℕ):ℝ)/4 := flat_model_volume (N:=4) (by norm_num) hR
    _ = _ := by rw [Real.rpow_natCast]

theorem model_values : modelVolume 4 0 2=4 ∧ modelVolume 4 0 5=625/4 := by
  constructor
  · rw [model_volume_four (by norm_num : (0:ℝ)<2)]
    norm_num
  · rw [model_volume_four (by norm_num : (0:ℝ)<5)]
    norm_num

theorem model_ratio : modelVolume 4 0 5/modelVolume 4 0 2=625/16 := by
  rw [model_values.1,model_values.2]
  norm_num

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
variable (μ : Measure M) (o : M)

/-- The numerical specialization of the already established (50.9),
with genuine weighted ball measures. -/
theorem compare_ball
    (hcompare : μ.real (Metric.ball o 5)/modelVolume 4 0 5≤
      μ.real (Metric.ball o 2)/modelVolume 4 0 2) :
    μ.real (Metric.ball o 5)≤(625/16:ℝ)*μ.real (Metric.ball o 2) := by
  rw [model_values.2,model_values.1] at hcompare
  linarith

/-- A finite actual ball bound translates without changing its measure
normalization; the finiteness is ensured by the source's complete
Riemannian manifold and smooth positive weight. -/
theorem bound_from_comparison
    (hcompare : μ.real (Metric.ball o 5)/modelVolume 4 0 5≤
      μ.real (Metric.ball o 2)/modelVolume 4 0 2)
    (hfinite : μ (Metric.ball o 5)≠∞)
    (hsmall : μ (Metric.ball o 2)≤ENNReal.ofReal 3) :
    μ.real (Metric.ball o 5)≤(1875/16:ℝ) ∧
      μ (Metric.ball o 5)≤ENNReal.ofReal (1875/16:ℝ) := by
  have h2 : μ.real (Metric.ball o 2)≤(3:ℝ) := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
  have h5 := compare_ball μ o hcompare
  have H : μ.real (Metric.ball o 5)≤(1875/16:ℝ) := by linarith
  refine ⟨H,(ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mp ?_⟩
  simpa only [measureReal_def,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1875/16)] using H

/-- Math Workspace anchor: h-9363e1c65352943f
Exercise 50.3. The preceding polar representation and nonincreasing
profile are the precisely stated antecedents from §50.5; the previous
verified result supplies the comparison (50.9), rather than assuming
the required numerical upper bound. -/
theorem original_exercise {U : Type*} [MeasurableSpace U]
    (ν : Measure U) (J : ℝ→U→ℝ)
    (hA : IntegrableOn (angularArea ν J) (Ioc 0 5))
    (hpolar : ∀ t∈Ioc (0:ℝ) 5, μ.real (Metric.ball o t)=acc (angularArea ν J) 0 t)
    (hanti : AntitoneOn (profile ν 4 0 J) (Ioc 0 5))
    (hfinite : μ (Metric.ball o 5)≠∞)
    (hsmall : μ (Metric.ball o 2)≤ENNReal.ofReal 3) :
    modelVolume 4 0 5/modelVolume 4 0 2=625/16 ∧
    μ.real (Metric.ball o 5)≤(625/16:ℝ)*μ.real (Metric.ball o 2) ∧
    μ.real (Metric.ball o 5)≤(1875/16:ℝ) ∧
    μ (Metric.ball o 5)≤ENNReal.ofReal (1875/16:ℝ) := by
  have h := MathLibrary.DifferentialGeometry.WeightedBishopAverage.original_exercise ν μ
    (N:=4) (κ:=0) (r:=2) (R:=5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o J hA hpolar hanti
  exact ⟨model_ratio,compare_ball μ o h.2.2.1,bound_from_comparison μ o h.2.2.1 hfinite hsmall⟩

end
end MathLibrary.DifferentialGeometry.WeightedBallBound
