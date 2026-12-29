import MathLibrary.GeometricMeasureTheory.SmoothArea.InjectiveAreaEquality
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Function MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The fine-mesh Gram labels have the explicit integral error estimate over
any Borel subset of the compact parameter set.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem smoothArea_gramLabelSum_error {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {U Q S : Set 𝔼[m]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hQU : Q ⊆ U) (hQ : IsCompact Q)
    (hS : MeasurableSet S) (hSQ : S ⊆ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ι : Type*} [Fintype ι] (P : ι → Set 𝔼[m]) (z : ι → 𝔼[m]),
      (∀ i, MeasurableSet (P i)) → Pairwise (Disjoint on P) → (⋃ i, P i) = S →
      (∀ i, z i ∈ Q) → (∀ i, ∀ x ∈ P i, dist x (z i) < δ) →
      |(∑ i, rectangular_gram_jacobian (fderiv ℝ F (z i)) * volume.real (P i)) -
        ∫ x in S, rectangular_gram_jacobian (fderiv ℝ F x)| ≤ ε * volume.real S := by
  classical
  let J (x : 𝔼[m]) := rectangular_gram_jacobian (fderiv ℝ F x)
  let μ : Measure 𝔼[m] := volume.restrict S
  have hJ : ContinuousOn J Q := (continuous_areaGramJacobian m n).comp_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hQU)
  have hJInt : Integrable J μ := (hJ.integrableOn_compact (μ := volume) hQ).mono_set hSQ
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hSQ).trans_lt hQ.measure_lt_top
  obtain ⟨δ, hδ, hClose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hQ.uniformContinuousOn_of_continuous hJ) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro ι _ P z hMeas hDisj hCover hz hNear
  let L (i : ι) := (P i).indicator (fun _ => J (z i))
  let G (x : 𝔼[m]) := ∑ i, L i x
  have hSub (i : ι) : P i ⊆ S := (subset_iUnion P i).trans hCover.subset
  have hLInt (i : ι) : Integrable (L i) μ :=
    (integrable_const _).indicator (hMeas i)
  have hGInt : Integrable G μ := integrable_finset_sum _ (fun i _ => hLInt i)
  have hIntegral : (∫ x, G x ∂μ) = ∑ i, J (z i) * volume.real (P i) := by
    change (∫ x, ∑ i, L i x ∂μ) = _
    rw [integral_finset_sum _ (fun i _ => hLInt i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (∫ x, (P i).indicator (fun _ => J (z i)) x ∂μ) = _
    rw [integral_indicator (hMeas i), integral_const]
    dsimp only [μ]
    rw [Measure.restrict_restrict (hMeas i), inter_eq_left.mpr (hSub i), Measure.real_def,
      Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    rfl
  have herr : ∀ᵐ x ∂μ, ‖G x - J x‖ ≤ ε := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hxCover : x ∈ ⋃ i, P i := by rwa [hCover]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxCover
    have hgx : G x = J (z i) := by
      change (∑ j, L j x) = _
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ hji
        exact indicator_of_notMem (fun hj => (Set.disjoint_left.mp (hDisj hji)) hj hi) _
      · intro hiUniv
        exact (hiUniv (Finset.mem_univ i)).elim
    have hdist := (hClose x (hSQ hx) (z i) (hz i) (hNear i x hi)).le
    simpa [hgx, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using hdist
  have hnorm := norm_integral_le_of_norm_le_const herr
  rw [integral_sub hGInt hJInt, hIntegral] at hnorm
  simpa only [J, μ, Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ] using hnorm

end MathLibrary.GeometricMeasureTheory
