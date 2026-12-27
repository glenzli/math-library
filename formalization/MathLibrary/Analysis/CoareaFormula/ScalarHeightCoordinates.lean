import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal NNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Use a scalar height in the selected coordinate while retaining all the
other Euclidean coordinates. -/
noncomputable def scalar_chart_replace {m : ℕ} (j : Fin (m + 1)) (u : 𝔼[m + 1] → ℝ)
    (x : 𝔼[m + 1]) : 𝔼[m + 1] :=
  x + (u x - x j) • EuclideanSpace.single j 1

/-- Replace one coordinate of a Euclidean linear map by a linear readout. -/
noncomputable def scalar_chart_linear {m : ℕ} (j : Fin (m + 1)) (L : 𝔼[m + 1] →L[ℝ] ℝ) :
    𝔼[m + 1] →L[ℝ] 𝔼[m + 1] :=
  ContinuousLinearMap.id ℝ _ + (L - EuclideanSpace.proj j).smulRight (EuclideanSpace.single j 1)

theorem scalar_chart_linear_apply {m : ℕ} (j : Fin (m + 1))
    (L : 𝔼[m + 1] →L[ℝ] ℝ) (v : 𝔼[m + 1]) : scalar_chart_linear j L v = scalar_chart_replace j L v :=
  rfl

@[simp] theorem scalar_chart_replace_same {m : ℕ} (j : Fin (m + 1)) (u : 𝔼[m + 1] → ℝ)
    (x : 𝔼[m + 1]) : scalar_chart_replace j u x j = u x := by
  simp [scalar_chart_replace]

@[simp] theorem scalar_chart_replace_other {m : ℕ} {i j : Fin (m + 1)}
    (h : i ≠ j) (u : 𝔼[m + 1] → ℝ) (x : 𝔼[m + 1]) :
    scalar_chart_replace j u x i = x i := by
  simp [scalar_chart_replace, h]

/-- The derivative of a height chart is the corresponding linear coordinate replacement. -/
theorem has_fderiv_at_scalar_chart_replace {m : ℕ} (j : Fin (m + 1))
    {u : 𝔼[m + 1] → ℝ} {L : 𝔼[m + 1] →L[ℝ] ℝ} {x : 𝔼[m + 1]}
    (h : HasFDerivAt u L x) : HasFDerivAt (scalar_chart_replace j u) (scalar_chart_linear j L) x := by
  simpa only [scalar_chart_replace, scalar_chart_linear] using
    (hasFDerivAt_id x).add ((h.sub (EuclideanSpace.proj j).hasFDerivAt).smul_const
      (EuclideanSpace.single j 1))

/-- The derivative of the coordinate chart at an actual differentiability point. -/
theorem fderiv_scalar_chart_replace {m : ℕ} (j : Fin (m + 1))
    {u : 𝔼[m + 1] → ℝ} {x : 𝔼[m + 1]} (h : DifferentiableAt ℝ u x) :
    fderiv ℝ (scalar_chart_replace j u) x = scalar_chart_linear j (fderiv ℝ u x) :=
  (has_fderiv_at_scalar_chart_replace j h.hasFDerivAt).fderiv

/-- A nonzero partial derivative in the replaced coordinate makes the linear
height chart injective. -/
theorem scalar_chart_linear_injective {m : ℕ} (j : Fin (m + 1))
    {L : 𝔼[m + 1] →L[ℝ] ℝ} (hL : L (EuclideanSpace.single j 1) ≠ 0) :
    Function.Injective (scalar_chart_linear j L) := by
  intro x y hxy
  have hReadout : L x = L y := by
    simpa only [scalar_chart_linear_apply, scalar_chart_replace_same] using
      congrArg (fun z : 𝔼[m + 1] => z j) hxy
  have hOther (i : Fin (m + 1)) (hi : i ≠ j) : x i = y i := by
    simpa only [scalar_chart_linear_apply, scalar_chart_replace_other hi] using
      congrArg (fun z : 𝔼[m + 1] => z i) hxy
  have hDiff : x - y = (x j - y j) • EuclideanSpace.single j 1 := by
    apply PiLp.ext
    intro i
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi, hOther i hi]
  have hProduct : (x j - y j) * L (EuclideanSpace.single j 1) = 0 := by
    rw [← smul_eq_mul, ← L.map_smul, ← hDiff, L.map_sub, hReadout, sub_self]
  have hScalar := (mul_eq_zero.mp hProduct).resolve_right hL
  exact sub_eq_zero.mp (by rw [hDiff, hScalar, zero_smul])

/-- A nonzero linear functional has a nonzero readout along a coordinate axis. -/
theorem exists_nonzero_scalar_partial {m : ℕ} {L : 𝔼[m + 1] →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ j : Fin (m + 1), L (EuclideanSpace.single j 1) ≠ 0 := by
  by_contra! h
  apply hL
  have hEq : L.toLinearMap = 0 := by
    apply (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.ext
    intro j
    simpa only [EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearMap.coe_coe, LinearMap.zero_apply] using h j
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hEq x

/-- A Lipschitz scalar readout gives a Lipschitz coordinate replacement. -/
theorem exists_lipschitz_scalar_chart_replace {m : ℕ} (j : Fin (m + 1))
    {g : 𝔼[m + 1] → ℝ} {K : ℝ≥0} (h : LipschitzWith K g) :
    ∃ K' : ℝ≥0, LipschitzWith K' (scalar_chart_replace j g) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))
  let proj : 𝔼[m + 1] →L[ℝ] ℝ := EuclideanSpace.proj j
  have hLip := LipschitzWith.id.add (L.lipschitz.comp (h.sub proj.lipschitz))
  exact ⟨_, hLip⟩

/-- Insert the fixed height in a vector of the remaining coordinates. -/
noncomputable def scalar_chart_parameter {m : ℕ} (j : Fin (m + 1)) (t : ℝ)
    (y : 𝔼[m]) : 𝔼[m + 1] := WithLp.toLp 2 (j.insertNth t y.ofLp)

@[simp] theorem scalar_chart_parameter_height {m : ℕ} (j : Fin (m + 1)) (t : ℝ)
    (y : 𝔼[m]) : scalar_chart_parameter j t y j = t := by
  simp [scalar_chart_parameter]

@[simp] theorem scalar_chart_parameter_other {m : ℕ} (j : Fin (m + 1)) (t : ℝ)
    (y : 𝔼[m]) (i : Fin m) : scalar_chart_parameter j t y (j.succAbove i) = y i := by
  simp [scalar_chart_parameter]

/-- The fixed-height coordinate insertion is measurable. -/
theorem measurable_scalar_chart_parameter {m : ℕ} (j : Fin (m + 1)) (t : ℝ) :
    Measurable (scalar_chart_parameter j t) := by
  apply (WithLp.measurable_toLp 2 (Fin (m + 1) → ℝ)).comp
  apply measurable_pi_lambda
  rw [j.forall_iff_succAbove]
  refine ⟨?_, fun i => ?_⟩
  · simpa only [Fin.insertNth_apply_same] using (measurable_const : Measurable (fun _ : 𝔼[m] => t))
  · simpa only [Fin.insertNth_apply_succAbove] using (EuclideanSpace.proj i : 𝔼[m] →L[ℝ] ℝ).continuous.measurable

/-- Inserting the selected coordinate after deleting it recovers the vector. -/
theorem scalar_chart_parameter_remove {m : ℕ} (j : Fin (m + 1)) (x : 𝔼[m + 1]) :
    scalar_chart_parameter j (x j) (WithLp.toLp 2 (j.removeNth x.ofLp)) = x := by
  apply PiLp.ext
  intro i
  exact congrFun (Fin.insertNth_self_removeNth j x.ofLp) i

end MathLibrary.Analysis
