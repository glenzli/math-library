import MathLibrary.MathematicalRheology.FirstTwoHausdorffMoments
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two singular certificates for unit-interval moment data -/

namespace MathLibrary.MathematicalRheology

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem unit_interval_value_memLp {μ : Measure unitInterval} [IsFiniteMeasure μ] :
    MemLp (fun x : unitInterval => (x : ℝ)) 2 μ :=
  MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg x.2.1]
    exact x.2.2)

/-- Both blocks for the one-third example are feasible. The Hankel block has
the nonzero kernel vector corresponding to `x-1/3`.

Math Workspace anchor: h-3d6e875eb17fba6b
-/
theorem one_third_moment_kernel :
    let H := twoMomentHankel (1 / 3) (1 / 9)
    let K := twoMomentLocalizing (1 / 3) (1 / 9)
    let v : Fin 2 → ℝ := ![-(1 / 3), 1]
    H.PosSemidef ∧ K.PosSemidef ∧ H.det = 0 ∧ K 0 0 = 2 / 9 ∧ v ≠ 0 ∧ H *ᵥ v = 0 := by
  obtain ⟨hH, hK⟩ := (first_two_moment_psd_iff (1 / 3) (1 / 9)).mpr (by norm_num)
  refine ⟨hH, hK, by norm_num [twoMomentHankel, Matrix.det_fin_two_of],
    by norm_num [twoMomentLocalizing], ?_, ?_⟩
  · intro hv
    have h := congrFun hv (1 : Fin 2)
    norm_num at h
  · funext i
    fin_cases i <;> norm_num [twoMomentHankel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The unique candidate node for the data with vanishing variance.

Math Workspace anchor: h-3d6e875eb17fba6b
-/
noncomputable def oneThirdMomentNode : unitInterval := ⟨1 / 3, by norm_num [unitInterval]⟩

/-- The first and second moment of the point measure at `1/3` are the given
values. For any feasible measure, the kernel square has zero integral and
forces the first coordinate to equal `1/3` almost everywhere.

Math Workspace anchor: h-3d6e875eb17fba6b
-/
theorem one_third_moment_unique_dirac :
    let ν := Measure.dirac oneThirdMomentNode
    (ν univ = 1 ∧ (∫ x : unitInterval, (x : ℝ) ∂ν) = 1 / 3 ∧
      (∫ x : unitInterval, (x : ℝ) ^ 2 ∂ν) = 1 / 9) ∧
    ∀ μ : Measure unitInterval, μ univ = 1 →
      (∫ x : unitInterval, (x : ℝ) ∂μ) = 1 / 3 →
      (∫ x : unitInterval, (x : ℝ) ^ 2 ∂μ) = 1 / 9 → μ = ν := by
  refine ⟨⟨by simp, by norm_num [oneThirdMomentNode], by norm_num [oneThirdMomentNode]⟩, ?_⟩
  intro μ hMass hm hs
  letI : IsProbabilityMeasure μ := ⟨hMass⟩
  have hValue := unit_interval_value_memLp (μ := μ)
  have hVar : variance (fun x : unitInterval => (x : ℝ)) μ = 0 := by
    rw [variance_eq_sub hValue]
    change (∫ x : unitInterval, (x : ℝ) ^ 2 ∂μ) - (∫ x : unitInterval, (x : ℝ) ∂μ) ^ 2 = 0
    rw [hm, hs]
    norm_num
  have hCoordinate := ae_eq_integral_of_variance_eq_zero hValue hVar
  have hNode : ∀ᵐ x ∂μ, x ∈ ({oneThirdMomentNode} : Finset unitInterval) := by
    filter_upwards [hCoordinate] with x hx
    exact Finset.mem_singleton.mpr (Subtype.ext (hx.trans hm))
  have hDecomp := Measure.ae_mem_finset_iff.mp hNode
  rw [Finset.sum_singleton] at hDecomp
  have hWeight := congrArg (fun ν : Measure unitInterval => ν univ) hDecomp
  simp only [hMass, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
    mul_one] at hWeight
  rw [← hWeight, one_smul] at hDecomp
  exact hDecomp

/-- The quarter example has a strictly positive Hankel block and a zero
localizing block. The latter has the nonzero one-coordinate kernel vector.

Math Workspace anchor: h-7a164c839ce0562c
-/
theorem quarter_endpoint_matrix_certificate :
    let H := twoMomentHankel (1 / 4) (1 / 4)
    let K := twoMomentLocalizing (1 / 4) (1 / 4)
    let v : Fin 1 → ℝ := ![1]
    H.PosDef ∧ H.det = 3 / 16 ∧ K = 0 ∧ K.PosSemidef ∧ v ≠ 0 ∧ K *ᵥ v = 0 := by
  have hZero : twoMomentLocalizing (1 / 4) (1 / 4) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [twoMomentLocalizing]
  have hK := ((first_two_moment_psd_iff (1 / 4) (1 / 4)).mpr (by norm_num)).2
  refine ⟨?_, by norm_num [twoMomentHankel, Matrix.det_fin_two_of], hZero, hK, ?_, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · change (twoMomentHankel (1 / 4) (1 / 4))ᴴ = twoMomentHankel (1 / 4) (1 / 4)
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [twoMomentHankel]
    · have hForm : star v ⬝ᵥ (twoMomentHankel (1 / 4) (1 / 4) *ᵥ v) =
          (v 0 + (1 / 4) * v 1) ^ 2 + (3 / 16) * (v 1) ^ 2 := by
        simp [twoMomentHankel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hForm]
      by_cases hv₁ : v 1 = 0
      · have hv₀ : v 0 ≠ 0 := by
          intro h
          apply hv
          funext i
          fin_cases i <;> simp [h, hv₁]
        simpa [hv₁] using sq_pos_of_ne_zero hv₀
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero hv₁))
  · intro h
    have hEntry := congrFun h (0 : Fin 1)
    norm_num at hEntry
  · change twoMomentLocalizing (1 / 4) (1 / 4) *ᵥ (![1] : Fin 1 → ℝ) = 0
    rw [hZero, Matrix.zero_mulVec]

/-- The endpoint distribution specified in the answer to Exercise 41.4.

Math Workspace anchor: h-7a164c839ce0562c
-/
noncomputable def quarterEndpointMeasure : Measure unitInterval :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1

private theorem integral_two_dirac_measures {a b : unitInterval} {p q : ℝ≥0∞}
    (hp : p ≠ ∞) (hq : q ≠ ∞) (f : unitInterval → ℝ) :
    ∫ x, f x ∂(p • Measure.dirac a + q • Measure.dirac b) = p.toReal * f a + q.toReal * f b := by
  have ha : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  have hb : Integrable f (Measure.dirac b) := integrable_dirac (by simp)
  rw [integral_add_measure (ha.smul_measure hp) (hb.smul_measure hq)]
  simp [smul_eq_mul]

/-- All feasible quarter-moment measures are supported on the two endpoints,
and the unique endpoint measure has weights `3/4` and `1/4`.

Math Workspace anchor: h-7a164c839ce0562c
-/
theorem quarter_endpoint_moment_unique :
    (quarterEndpointMeasure univ = 1 ∧ (∫ x : unitInterval, (x : ℝ) ∂quarterEndpointMeasure) = 1 / 4 ∧
      (∫ x : unitInterval, (x : ℝ) ^ 2 ∂quarterEndpointMeasure) = 1 / 4) ∧
    ∀ μ : Measure unitInterval, μ univ = 1 →
      (∫ x : unitInterval, (x : ℝ) ∂μ) = 1 / 4 →
      (∫ x : unitInterval, (x : ℝ) ^ 2 ∂μ) = 1 / 4 → μ = quarterEndpointMeasure := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [quarterEndpointMeasure, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · rw [quarterEndpointMeasure, integral_two_dirac_measures ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    change (ENNReal.ofReal (3 / 4)).toReal * 0 + (ENNReal.ofReal (1 / 4)).toReal * 1 = 1 / 4
    norm_num [ENNReal.toReal_ofReal]
  · rw [quarterEndpointMeasure, integral_two_dirac_measures ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    change (ENNReal.ofReal (3 / 4)).toReal * (0 : ℝ) ^ 2 +
      (ENNReal.ofReal (1 / 4)).toReal * (1 : ℝ) ^ 2 = 1 / 4
    norm_num [ENNReal.toReal_ofReal]
  · intro μ hMass hm hs
    letI : IsProbabilityMeasure μ := ⟨hMass⟩
    let f := fun x : unitInterval => (x : ℝ) * (1 - (x : ℝ))
    have hf : f = (fun x : unitInterval => (x : ℝ) - (x : ℝ) ^ 2) := by
      funext x
      unfold f
      ring
    have hLp := unit_interval_value_memLp (μ := μ)
    have hInt := hLp.integrable (by norm_num)
    have hSquare := hLp.integrable_sq
    have hIntF : Integrable f μ := by rw [hf]; exact hInt.sub hSquare
    have hZero : (∫ x, f x ∂μ) = 0 := by
      rw [hf, integral_sub hInt hSquare, hm, hs, sub_self]
    have hAE := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2))
      hIntF).mp hZero
    have hSupport : ∀ᵐ x ∂μ, x = 0 ∨ x = 1 := by
      filter_upwards [hAE] with x hx
      have hx' : (x : ℝ) * (1 - (x : ℝ)) = 0 := hx
      rcases mul_eq_zero.mp hx' with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (by change (x : ℝ) = 1; linarith))
    have hDistinct : (0 : unitInterval) ≠ 1 := by
      intro h
      have h' := congrArg (fun x : unitInterval => (x : ℝ)) h
      change (0 : ℝ) = 1 at h'
      norm_num at h'
    have hSplit := (Measure.ae_eq_or_eq_iff_eq_dirac_add_dirac hDistinct).mp hSupport
    have hA : μ {(0 : unitInterval)} ≠ ∞ := measure_ne_top _ _
    have hB : μ {(1 : unitInterval)} ≠ ∞ := measure_ne_top _ _
    have hMassSplit := congrArg (fun ν : Measure unitInterval => ν univ) hSplit
    simp only [hMass, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one] at hMassSplit
    have hBReal : (μ {(1 : unitInterval)}).toReal = 1 / 4 := by
      have h := integral_two_dirac_measures (a := 0) (b := 1) hA hB (fun x : unitInterval => (x : ℝ))
      rw [← hSplit, hm] at h
      change (1 / 4 : ℝ) = (μ {(0 : unitInterval)}).toReal * 0 + (μ {(1 : unitInterval)}).toReal * 1 at h
      simpa using h.symm
    have hAReal : (μ {(0 : unitInterval)}).toReal = 3 / 4 := by
      have h := congrArg ENNReal.toReal hMassSplit
      rw [ENNReal.toReal_one, ENNReal.toReal_add hA hB, hBReal] at h
      linarith
    rw [hSplit, quarterEndpointMeasure, ← hAReal, ← hBReal, ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hB]

end MathLibrary.MathematicalRheology
