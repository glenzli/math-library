import MathLibrary.GeometricMeasureTheory.CompactFrostman.CompactFrostmanMeasure
import MathLibrary.GeometricMeasureTheory.RieszBallCounting.RieszBallEnergyBound
import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergyDimension

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Every positive exponent below the dimension of a compact Euclidean
set has a probability on that set with finite Riesz energy.

Math Workspace anchor: h-853f77a1c33c3182
-/
theorem exists_compact_probability_finite_rieszEnergy {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {t : ℝ} (ht : 0 < t) (hDim : ENNReal.ofReal t < dimH E) :
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      (ν : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 ∧
      rieszEnergy (ν : Measure (EuclideanSpace ℝ (Fin d))) t < ∞ := by
  obtain ⟨u,hTU,hUD⟩ := exists_between hDim
  have hUTop : u ≠ ∞ := (hUD.trans_le le_top).ne
  let s := u.toReal
  have hts : t < s := by
    simpa only [s,ENNReal.toReal_ofReal ht.le] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hUTop).2 hTU
  have hs : 0 < s := ht.trans hts
  have hsDim : (s.toNNReal : ℝ≥0∞) < dimH E := by
    have heq : (s.toNNReal : ℝ≥0∞) = u := ENNReal.ofReal_toReal hUTop
    rwa [heq]
  have hH : 0 < μH[s] E := by
    have heq := hausdorffMeasure_of_lt_dimH hsDim
    rw [Real.coe_toNNReal s hs.le] at heq
    rw [heq]
    exact zero_lt_one.trans_le le_top
  obtain ⟨μ,hFinite,hNonzero,hSupport,_,hGrowth⟩ := exists_compact_frostman_measure hd hE hs hH
  letI : IsFiniteMeasure μ := hFinite
  let M := (μ univ).toReal
  let C := (5 : ℝ)^d*(2 : ℝ)^s
  have hMass : μ univ ≠ 0 := Measure.measure_univ_ne_zero.2 hNonzero
  have hM : 0 < M := ENNReal.toReal_pos hMass (measure_ne_top μ univ)
  have hOfM : ENNReal.ofReal M = μ univ := ENNReal.ofReal_toReal (measure_ne_top μ univ)
  let f : FiniteMeasure (EuclideanSpace ℝ (Fin d)) := ⟨μ,hFinite⟩
  have hf : f ≠ 0 := fun hf => hNonzero (congrArg FiniteMeasure.toMeasure hf)
  let ν := f.normalize
  have hNormalize : (ν : Measure (EuclideanSpace ℝ (Fin d))) = (μ univ)⁻¹ • μ := by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero f hf,← Measure.coe_nnreal_smul,
      ENNReal.coe_inv (f.mass_nonzero_iff.2 hf),FiniteMeasure.ennreal_mass]
    rfl
  have hνSupport : (ν : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 := by
    rw [hNormalize,Measure.smul_apply,hSupport,smul_zero]
  let A := C/M
  have hνGrowth (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
      (ν : Measure (EuclideanSpace ℝ (Fin d))) (closedBall x r) ≤ ENNReal.ofReal (A*r^s) := by
    rw [hNormalize,Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ (μ univ)⁻¹ * ENNReal.ofReal (C*r^s) := mul_le_mul_right (hGrowth x r hr) _
      _ = _ := by
        rw [← hOfM,← ENNReal.ofReal_inv_of_pos hM,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
        change ENNReal.ofReal (M⁻¹*(C*r^s)) = ENNReal.ofReal ((C/M)*r^s)
        congr 1
        ring
  have hEnergy := rieszEnergy_le_of_closedBall_growth (ν : Measure (EuclideanSpace ℝ (Fin d)))
    ht hts (fun x r hr _ => hνGrowth x r hr)
  rw [measure_univ,mul_one,one_pow] at hEnergy
  refine ⟨ν,hνSupport,hEnergy.trans_lt ?_⟩
  apply ENNReal.add_lt_top.2
  refine ⟨ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.2 (sub_pos.2 hts)).ne',ENNReal.one_lt_top⟩

/-- The supremum is taken in the nonnegative extended reals, so the
empty exponent set contributes exactly zero.

Math Workspace anchor: h-853f77a1c33c3182
-/
theorem dimH_eq_sSup_finite_probability_rieszEnergy {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    dimH E = sSup {a : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ a = ENNReal.ofReal t ∧
      ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        (ν : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 ∧
        rieszEnergy (ν : Measure (EuclideanSpace ℝ (Fin d))) t < ∞} := by
  let A : Set ℝ≥0∞ := {a | ∃ t : ℝ, 0 < t ∧ a = ENNReal.ofReal t ∧
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      (ν : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 ∧
      rieszEnergy (ν : Measure (EuclideanSpace ℝ (Fin d))) t < ∞}
  change dimH E = sSup A
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha,hDim⟩ := exists_between h
    have hAPos : 0 < a := bot_lt_of_lt ha
    have hATop : a ≠ ∞ := (hDim.trans_le le_top).ne
    let t := a.toReal
    have ht : 0 < t := ENNReal.toReal_pos hAPos.ne' hATop
    have hT : ENNReal.ofReal t = a := ENNReal.ofReal_toReal hATop
    obtain ⟨ν,hSupport,hFinite⟩ :=
      exists_compact_probability_finite_rieszEnergy hd hE ht (hT.symm ▸ hDim)
    exact ha.not_ge (le_sSup (show a ∈ A from ⟨t,ht,hT.symm,ν,hSupport,hFinite⟩))
  · apply sSup_le
    rintro _ ⟨t,ht,rfl,ν,hSupport,hEnergy⟩
    have hν : (ν : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
      Measure.measure_univ_ne_zero.1 (by simp)
    exact (hausdorffMeasure_pos_and_le_dimH_of_finite_rieszEnergy
      (ν : Measure (EuclideanSpace ℝ (Fin d))) hE.measurableSet hSupport hν ht hEnergy).2

end MathLibrary.GeometricMeasureTheory
