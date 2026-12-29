import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.Sums.WeightedProjection

/-!
# The sharp Fisher bound for the original two prescribed scalar informations
-/

open scoped BigOperators ENNReal NNReal MeasureTheory
open Classical MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

def singleCenteredGaussian (d : ℝ) (hd : 0 < d) : RealGaussianMixture (Fin 1) where
  weight := fun _ => 1
  mean := fun _ => 0
  variance := fun _ => d
  weight_pos := fun _ => zero_lt_one
  weight_sum := by simp
  variance_pos := fun _ => hd

theorem singleCenteredGaussian_density (d : ℝ) (hd : 0 < d) :
    (singleCenteredGaussian d hd).density 0 = normalDensity 0 d := by
  funext x
  simp [RealGaussianMixture.density, RealGaussianMixture.component, singleCenteredGaussian]

theorem singleCenteredGaussian_law (d : ℝ) (hd : 0 < d) :
    (singleCenteredGaussian d hd).law 0 = gaussianReal 0 ⟨d,hd.le⟩ := by
  have h : d.toNNReal = ⟨d,hd.le⟩ := NNReal.eq (Real.coe_toNNReal _ hd.le)
  simp [RealGaussianMixture.law, singleCenteredGaussian, h]

theorem fisher_exercise_19_4_weights (u v : ℝ) (h : u+v = 1) :
    8/5 ≤ 2*u^2 + 8*v^2 ∧ (2*u^2 + 8*v^2 = 8/5 → u = 4/5 ∧ v = 1/5) := by
  have hu : u = 1-v := by linarith
  have he : 2*u^2+8*v^2 = 8/5+10*(v-1/5)^2 := by rw [hu]; ring
  refine ⟨?_,?_⟩
  · rw [he]
    linarith only [sq_nonneg (v-1/5)]
  · intro hmin
    have hzero : (v-1/5)^2 = 0 := by linarith only [he,hmin]
    have hv : v = 1/5 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)
    exact ⟨by rw [hu,hv]; norm_num,hv⟩

/-- Math Workspace anchor: #h-e35c49917d28ebbe

The unique minimizer in the source yields the sharp upper bound 8/5, and
independent real Gaussians of variances 1/2 and 1/8 attain it. -/
theorem fisher_minimization_exercise_19_4 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ)
    (hp : scalarFisher (P.density 0) = 2) (hq : scalarFisher (Q.density 0) = 8) :
    scalarFisher (P.sumDensity Q) ≤ 8/5 ∧
    (∀ u v : ℝ, u+v = 1 → 8/5 ≤ 2*u^2+8*v^2 ∧ (2*u^2+8*v^2 = 8/5 → u=4/5 ∧ v=1/5)) ∧
    ((4/5 : ℝ) + 1/5 = 1 ∧ 2*(4/5 : ℝ)^2+8*(1/5 : ℝ)^2 = 8/5) ∧
    let L := singleCenteredGaussian (1/2) (by norm_num)
    let R := singleCenteredGaussian (1/8) (by norm_num)
    scalarFisher (L.density 0) = 2 ∧ scalarFisher (R.density 0) = 8 ∧
    scalarFisher (L.sumDensity R) = 8/5 := by
  have hBound := P.fisher_sum_upper Q (4/5) (1/5) (by norm_num)
  rw [hp,hq] at hBound
  norm_num at hBound
  refine ⟨hBound,fisher_exercise_19_4_weights,by norm_num,?_⟩
  let L := singleCenteredGaussian (1/2) (by norm_num)
  let R := singleCenteredGaussian (1/8) (by norm_num)
  have hv : 0 < (5/8 : ℝ) := by norm_num
  have hL : scalarFisher (L.density 0) = 2 := by
    rw [singleCenteredGaussian_density, normalDensity_fisher _ (by norm_num)]
    norm_num
  have hR : scalarFisher (R.density 0) = 8 := by
    rw [singleCenteredGaussian_density, normalDensity_fisher _ (by norm_num)]
    norm_num
  change scalarFisher (L.density 0) = 2 ∧ scalarFisher (R.density 0) = 8 ∧ scalarFisher (L.sumDensity R) = 8/5
  refine ⟨hL,hR,?_⟩
  have hlaw : L.law 0 ∗ R.law 0 = gaussianReal 0 ⟨5/8,hv.le⟩ := by
    rw [singleCenteredGaussian_law, singleCenteredGaussian_law, gaussianReal_conv_gaussianReal, zero_add]
    congr 1
    apply NNReal.eq
    norm_num
  have he : L.sumDensity R = normalDensity 0 (5/8) := by
    apply RealGaussianMixture.eq_continuous_densities (L.continuous_sumDensity R) (continuous_normalDensity _ _)
      (fun x => (L.sumDensity_pos R x).le) (fun x => (normalDensity_pos 0 hv x).le)
    exact (L.sumLaw_withDensity R).symm.trans (hlaw.trans (normalDensity_gaussianLaw 0 hv))
  rw [he,normalDensity_fisher 0 hv]
  norm_num

end

end MathLibrary.InformationTheory.GaussianHeatFlow
