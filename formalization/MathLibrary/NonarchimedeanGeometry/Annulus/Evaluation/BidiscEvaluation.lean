import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.BidiscMonomials
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Evaluation on the closed bidisc

Every pair of coordinates of norm at most one defines a contractive algebra
homomorphism into a complete nonarchimedean extension of the ground field.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u v

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {L : Type v} [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra K L] [CompleteSpace L]

/-- The terms of a bivariate series after substituting for both coordinates. -/
noncomputable def evaluationTerm (t u : L) (f : Coefficients K) (p : Index) : L :=
  algebraMap K L (f p) * t ^ p.1 * u ^ p.2

omit [IsUltrametricDist K] [IsUltrametricDist L] [CompleteSpace L] in
theorem norm_evaluationTerm_le {t u : L} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (f : Coefficients K) (p : Index) : ‖evaluationTerm t u f p‖ ≤ ‖f p‖ := by
  rw [evaluationTerm, norm_mul, norm_mul, norm_algebraMap, norm_one, mul_one, norm_pow, norm_pow]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg (f p)) (pow_nonneg (norm_nonneg t) p.1))
      (pow_le_one₀ (norm_nonneg _) hu)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))

omit [IsUltrametricDist K] in
theorem summable_evaluationTerm {t u : L} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (f : Coefficients K) : Summable (evaluationTerm t u f) := by
  letI := IsUltrametricDist.nonarchimedeanAddGroup (M := L)
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have hf : Tendsto (fun p : Index => f p) cofinite (𝓝 0) := by
    rw [← Filter.cocompact_eq_cofinite Index]
    exact f.zero_at_infty'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with p hp
  rw [dist_zero_right] at hp ⊢
  exact (norm_evaluationTerm_le ht hu f p).trans_lt hp

omit [IsUltrametricDist K] [CompleteSpace L] in
private theorem norm_finite_evaluation_le {t u : L} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (f : Coefficients K) (s : Finset Index) :
    ‖∑ p ∈ s, evaluationTerm t u f p‖ ≤ ‖f‖ := by
  by_cases h : s.Nonempty
  · exact (IsUltrametricDist.isNonarchimedean_norm.apply_sum_le_sup_of_isNonarchimedean h).trans
      (Finset.sup'_le h _ (fun p _ => (norm_evaluationTerm_le ht hu f p).trans (coeff_norm_le f p)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, norm_zero]
    exact norm_nonneg _

omit [IsUltrametricDist K] in
theorem norm_sum_evaluation_le {t u : L} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) (f : Coefficients K) :
    ‖∑' p, evaluationTerm t u f p‖ ≤ ‖f‖ := by
  have h : Tendsto (fun s : Finset Index => ∑ p ∈ s, evaluationTerm t u f p) atTop
      (𝓝 (∑' p, evaluationTerm t u f p)) := (summable_evaluationTerm ht hu f).hasSum
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp h)
    (Eventually.of_forall (norm_finite_evaluation_le ht hu f))

section ClosedBidisc
variable {t u : L} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1)

private noncomputable def evaluateCoefficients : Coefficients K →ₗ[K] L where
  toFun f := ∑' p, evaluationTerm t u f p
  map_add' f g := by
    simp only [evaluationTerm, ZeroAtInftyContinuousMap.add_apply, map_add, add_mul]
    exact (summable_evaluationTerm ht hu f).tsum_add (summable_evaluationTerm ht hu g)
  map_smul' c f := by
    change (∑' p, evaluationTerm t u (c • f) p) = c • (∑' p, evaluationTerm t u f p)
    rw [Algebra.smul_def]
    simp only [evaluationTerm, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      tsum_mul_left]

/-- Evaluation as a continuous linear map before verifying the ring laws. -/
noncomputable def bidiscEvaluationLinear : Bidisc K →L[K] L :=
  ((evaluateCoefficients ht hu).comp toBidiscLinear.symm.toLinearMap).mkContinuous 1 (by
    intro f
    change ‖∑' p, evaluationTerm t u (toBidiscLinear.symm f) p‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact norm_sum_evaluation_le ht hu _)

theorem bidiscEvaluationLinear_apply (f : Coefficients K) :
    bidiscEvaluationLinear ht hu (toBidisc f) = ∑' p, evaluationTerm t u f p := by
  change (∑' p, evaluationTerm t u (toBidiscLinear.symm (toBidisc f)) p) = _
  rw [toBidiscLinear_symm_apply]

theorem norm_bidiscEvaluationLinear_le (f : Bidisc K) : ‖bidiscEvaluationLinear ht hu f‖ ≤ ‖f‖ :=
  norm_sum_evaluation_le ht hu (toBidiscLinear.symm f)

theorem bidiscEvaluationLinear_monomial (p : Index) (c : K) :
    bidiscEvaluationLinear ht hu (bidiscMonomial p c) =
      algebraMap K L c * t ^ p.1 * u ^ p.2 := by
  rw [bidiscMonomial, bidiscEvaluationLinear_apply]
  rw [tsum_eq_single p]
  · simp [evaluationTerm]
  · intro q hq
    simp [evaluationTerm, Ne.symm hq]

private theorem bidiscEvaluationLinear_monomial_mul (p q : Index) (c d : K) :
    bidiscEvaluationLinear ht hu (bidiscMonomial p c * bidiscMonomial q d) =
      bidiscEvaluationLinear ht hu (bidiscMonomial p c) *
        bidiscEvaluationLinear ht hu (bidiscMonomial q d) := by
  rw [bidiscMonomial_mul]
  simp only [bidiscEvaluationLinear_monomial, map_mul, Prod.fst_add, Prod.snd_add, pow_add]
  ac_rfl

private theorem bidiscEvaluationLinear_finite_mul (f g : Index →₀ K) :
    bidiscEvaluationLinear ht hu (toBidisc (ofFiniteSupport f) * toBidisc (ofFiniteSupport g)) =
      bidiscEvaluationLinear ht hu (toBidisc (ofFiniteSupport f)) *
        bidiscEvaluationLinear ht hu (toBidisc (ofFiniteSupport g)) := by
  simp only [finite_bidisc_expansion, Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  exact bidiscEvaluationLinear_monomial_mul ht hu q p (f q) (g p)

variable [CompleteSpace K]

private theorem bidiscEvaluationLinear_mul (f g : Bidisc K) :
    bidiscEvaluationLinear ht hu (f * g) =
      bidiscEvaluationLinear ht hu f * bidiscEvaluationLinear ht hu g := by
  let ev : Bidisc K →L[K] L := bidiscEvaluationLinear ht hu
  have dense : DenseRange (fun p : Index →₀ K => toBidisc (ofFiniteSupport p)) :=
    (bidisc_gauss_norm_and_density (K := K)).2.2.2.2
  have eq : (fun x : Bidisc K × Bidisc K => ev (x.1 * x.2)) =
      (fun x => ev x.1 * ev x.2) :=
    (dense.prodMap dense).equalizer
      (ev.continuous.comp (continuous_fst.mul continuous_snd))
      ((ev.continuous.comp continuous_fst).mul (ev.continuous.comp continuous_snd))
      (funext (fun x => bidiscEvaluationLinear_finite_mul ht hu x.1 x.2))
  exact congrFun eq (f, g)

/-- Evaluation of restricted double series at a point of the closed bidisc. -/
noncomputable def bidiscEvaluation : Bidisc K →ₐ[K] L where
  toFun := bidiscEvaluationLinear ht hu
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [← map_one (algebraMap K (Bidisc K)), ← bidiscMonomial_origin, bidiscEvaluationLinear_monomial]
    simp
  map_mul' := bidiscEvaluationLinear_mul ht hu
  commutes' c := by
    rw [← bidiscMonomial_origin, bidiscEvaluationLinear_monomial]
    simp

theorem bidiscEvaluation_apply (f : Coefficients K) :
    bidiscEvaluation ht hu (toBidisc f) = ∑' p, evaluationTerm t u f p :=
  bidiscEvaluationLinear_apply ht hu f

theorem norm_bidiscEvaluation_le (f : Bidisc K) : ‖bidiscEvaluation ht hu f‖ ≤ ‖f‖ :=
  norm_bidiscEvaluationLinear_le ht hu f

theorem bidiscEvaluation_T : bidiscEvaluation ht hu (bidiscT (K := K)) = t := by
  change bidiscEvaluationLinear ht hu (bidiscMonomial (1, 0) (1 : K)) = t
  rw [bidiscEvaluationLinear_monomial]
  simp

theorem bidiscEvaluation_U : bidiscEvaluation ht hu (bidiscU (K := K)) = u := by
  change bidiscEvaluationLinear ht hu (bidiscMonomial (0, 1) (1 : K)) = u
  rw [bidiscEvaluationLinear_monomial]
  simp

end ClosedBidisc
end MathLibrary.NonarchimedeanGeometry.Annulus
