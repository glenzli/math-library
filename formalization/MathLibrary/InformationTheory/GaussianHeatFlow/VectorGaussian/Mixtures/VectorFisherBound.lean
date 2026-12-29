import MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussian.Mixtures.VectorMoments

/-!
# The finite-dimensional score identities and strict Fisher bound
-/

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix Filter
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussianMixture

noncomputable section

variable {n : ℕ} {ι : Type*} [Fintype ι] (P : VectorGaussianMixture n ι)

def expectation : GaussianSpace n := ∫ x, x ∂P.law

def covarianceMatrix : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  covarianceBilin P.law (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private theorem covarianceBilin_pos {u : GaussianSpace n} (hu : u ≠ 0) :
    0 < covarianceBilin P.law u u := by
  rw [covarianceBilin_self P.identity_memLp]
  let f (x : GaussianSpace n) := ⟪u,x⟫
  change 0 < Var[f; P.law]
  have hLp : MemLp f 2 P.law := P.identity_memLp.const_inner u
  by_contra! h
  have hConst := ae_eq_integral_of_variance_eq_zero hLp (le_antisymm h (variance_nonneg _ _))
  classical
  letI := P.nonempty_components
  let i : ι := Classical.choice inferInstance
  have hMeasure : (P.weight i : ℝ≥0∞) • P.componentLaw i ≤ P.law :=
    Finset.single_le_sum (f := fun j => (P.weight j : ℝ≥0∞) • P.componentLaw j)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  have hAbs : P.componentLaw i ≪ P.law :=
    (Measure.absolutelyContinuous_smul (by exact_mod_cast (P.weight_pos i).ne')).trans
      (Measure.absolutelyContinuous_of_le hMeasure)
  have hEq : Var[f; P.componentLaw i] = 0 := by
    rw [variance_congr (hAbs.ae_le hConst), variance_eq_integral (by fun_prop), integral_const]
    simp
  rw [← covarianceBilin_self IsGaussian.memLp_two_id, componentLaw,
    covarianceBilin_multivariateGaussian (P.covariance_pos i).posSemidef] at hEq
  have hNonzero : u.ofLp ≠ 0 := fun he => hu ((WithLp.ofLp_injective 2) he)
  have hPos := (P.covariance_pos i).dotProduct_mulVec_pos hNonzero
  exact hPos.ne' (by simpa only [star_trivial] using hEq)

theorem covarianceMatrix_posDef : P.covarianceMatrix.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, covarianceMatrix]
    exact covarianceBilin_comm _ _
  · intro x hx
    let u : GaussianSpace n := WithLp.toLp 2 x
    let e (i : Fin n) := EuclideanSpace.single (𝕜 := ℝ) i 1
    have hU : u ≠ 0 := fun hu => hx (congrArg WithLp.ofLp hu)
    have hRep : ∑ i, x i • e i = u := by
      simpa only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u
    have hForm : covarianceBilin P.law u u = x ⬝ᵥ (P.covarianceMatrix *ᵥ x) := by
      calc
        _ = covarianceBilin P.law (∑ i, x i • e i) (∑ i, x i • e i) := by rw [hRep]
        _ = _ := by
          simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul, Matrix.mulVec, dotProduct, covarianceMatrix, e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [covarianceBilin_comm (e j) (e i)]
          ring
    rw [star_trivial, ← hForm]
    exact P.covarianceBilin_pos hU

theorem trace_covarianceMatrix :
    Matrix.trace P.covarianceMatrix = ∫ x, ‖x-P.expectation‖^2 ∂P.law := by
  let e (i : Fin n) : GaussianSpace n := EuclideanSpace.single i 1
  let c := P.expectation
  have hCoord (i : Fin n) (x : GaussianSpace n) : ⟪e i,x⟫ = x i := by
    simpa only [map_one, one_mul] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 x
  have hMean (i : Fin n) : (∫ x, ⟪e i,x⟫ ∂P.law) = ⟪e i,c⟫ :=
    (innerSL ℝ (e i)).integral_comp_comm (P.identity_memLp.integrable (by norm_num))
  have hLp (i : Fin n) : MemLp (fun x => ⟪e i,x-c⟫) 2 P.law :=
    (P.identity_memLp.sub (memLp_const c)).const_inner (e i)
  have hInt (i : Fin n) : Integrable (fun x => ((x-c) i)^2) P.law := by
    simp_rw [← hCoord i ( _ - c)]
    exact (hLp i).integrable_sq
  change (∑ i, covarianceBilin P.law (e i) (e i)) = ∫ x, ‖x-c‖^2 ∂P.law
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finset_sum _ (fun i _ => hInt i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covarianceBilin_self P.identity_memLp, variance_eq_integral (X := fun x => ⟪e i,x⟫) (by fun_prop)]
  simp_rw [hMean, ← inner_sub_right, hCoord]

theorem centered_second_pos (hn : 0 < n) (c : GaussianSpace n) :
    0 < ∫ x, ‖x-c‖^2 ∂P.law := by
  have hLp : MemLp (fun x => x-c) 2 P.law := P.identity_memLp.sub (memLp_const c)
  have hInt : Integrable (fun x => ‖x-c‖^2) P.law :=
    (memLp_two_iff_integrable_sq_norm hLp.1).mp hLp
  have hN : 0 ≤ ∫ x, ‖x-c‖^2 ∂P.law := integral_nonneg fun _ => sq_nonneg _
  by_contra! h
  have hZero : (∫ x, ‖x-c‖^2 ∂P.law) = 0 := le_antisymm h hN
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hInt).mp hZero
  have hInner : (fun x => ⟪x-c,vectorScore P.density x⟫) =ᵐ[P.law] 0 := by
    filter_upwards [hae] with x hx
    have hx' : ‖x-c‖^2 = 0 := hx
    rw [norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx'), inner_zero_left, Pi.zero_apply]
  have hEq : (∫ x, ⟪x-c,vectorScore P.density x⟫ ∂P.law) = 0 :=
    (integral_congr_ae hInner).trans (integral_zero _ _)
  rw [P.score_centered_moment c, neg_eq_zero] at hEq
  exact (Nat.ne_of_gt hn) (by exact_mod_cast hEq)

theorem fisher_lower_bound (hn : 0 < n) (c : GaussianSpace n) :
    (n : ℝ)^2 / (∫ x, ‖x-c‖^2 ∂P.law) ≤ vectorFisher P.density := by
  let V := ∫ x, ‖x-c‖^2 ∂P.law
  let S := vectorScore P.density
  let a := (n : ℝ) / V
  have hV := P.centered_second_pos hn c
  have hShift : MemLp (fun x => x-c) 2 P.law := P.identity_memLp.sub (memLp_const c)
  have hNorm : Integrable (fun x => ‖x-c‖^2) P.law :=
    (memLp_two_iff_integrable_sq_norm hShift.1).mp hShift
  have hS : Integrable (fun x => ‖S x‖^2) P.law :=
    (memLp_two_iff_integrable_sq_norm P.score_memLp.1).mp P.score_memLp
  have hCross : Integrable (fun x => ⟪x-c,S x⟫) P.law := by
    refine (hShift.norm.integrable_mul P.score_memLp.norm).mono'
      (hShift.1.inner P.score_memLp.1) (.of_forall fun x => ?_)
    exact abs_real_inner_le_norm _ _
  have hNonnegative : 0 ≤ ∫ x, ‖S x‖^2 + (2*a)*⟪x-c,S x⟫ + a^2*‖x-c‖^2 ∂P.law := by
    apply integral_nonneg
    intro x
    change 0 ≤ ‖S x‖^2 + (2*a)*⟪x-c,S x⟫ + a^2*‖x-c‖^2
    rw [show ‖S x‖^2 + (2*a)*⟪x-c,S x⟫ + a^2*‖x-c‖^2 = ‖S x+a • (x-c)‖^2 by
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (S x) (x-c), norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring]
    exact sq_nonneg _
  have hSum := integral_add (hS.add (hCross.const_mul (2*a))) (hNorm.const_mul (a^2))
  simp only [Pi.add_apply] at hSum
  rw [hSum, integral_add hS (hCross.const_mul (2*a)), integral_const_mul, integral_const_mul] at hNonnegative
  change 0 ≤ (∫ x, ‖vectorScore P.density x‖^2 ∂P.law) +
    (2*a)*(∫ x, ⟪x-c,vectorScore P.density x⟫ ∂P.law) + a^2*V at hNonnegative
  rw [P.score_centered_moment c, ← P.fisher_eq_law] at hNonnegative
  change 0 ≤ vectorFisher P.density + (2*a)*(-(n:ℝ)) + a^2*V at hNonnegative
  have hCalc : vectorFisher P.density + (2*a)*(-(n:ℝ)) + a^2*V =
      vectorFisher P.density - (n:ℝ)^2/V := by
    dsimp only [a]
    field_simp [hV.ne']
    ring
  rw [hCalc] at hNonnegative
  exact sub_nonneg.mp hNonnegative

/-- Math Workspace anchor: #h-0ee7fba338935b9a

For actual finite mixtures with positive-definite Gaussian components, the score is centered
and its centered position moment is minus the dimension. The Fisher information is bounded
below by the square of the dimension divided by the covariance trace. -/
theorem vector_score_fisher_19_3 (hn : 0 < n) :
    (∫ x, vectorScore P.density x ∂P.law) = 0 ∧
    (∫ x, ⟪x-P.expectation,vectorScore P.density x⟫ ∂P.law) = -(n : ℝ) ∧
    P.covarianceMatrix.PosDef ∧
    Matrix.trace P.covarianceMatrix = ∫ x, ‖x-P.expectation‖^2 ∂P.law ∧
    0 < Matrix.trace P.covarianceMatrix ∧
    0 < (n : ℝ)^2 / Matrix.trace P.covarianceMatrix ∧
    (n : ℝ)^2 / Matrix.trace P.covarianceMatrix ≤ vectorFisher P.density := by
  have hVar := P.centered_second_pos hn P.expectation
  rw [P.trace_covarianceMatrix]
  exact ⟨P.score_mean_zero, P.score_centered_moment _, P.covarianceMatrix_posDef, rfl, hVar,
    div_pos (pow_pos (by exact_mod_cast hn) _) hVar, P.fisher_lower_bound hn _⟩

end

end MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussianMixture
