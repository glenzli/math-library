import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Error.Jet
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Full tensor trapezoids converge to the actual cube integral -/

open Filter MeasureTheory Set intervalIntegral
open scoped Topology
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Lebesgue measure restricted to the unit interval. -/
def unitMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure, Real.volume_Icc]

/-- The product of restricted Lebesgue measures. -/
def cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ => unitMeasure)

private instance (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  unfold cubeMeasure
  infer_instance

/-- The actual Lebesgue integral (If) from the source. -/
def cubeIntegral {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, f x ∂cubeMeasure d

private theorem cube_measure_restrict (d : ℕ) :
    cubeMeasure d = volume.restrict (unitCube d) := by
  have box : unitCube d = (univ : Set (Fin d)).pi (fun _ => Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun h i _ => ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => (h i (mem_univ i)).1, fun i => (h i (mem_univ i)).2⟩⟩
  rw [box, volume_pi, Measure.restrict_pi_pi]
  rfl

/-- Math Workspace anchor: h-3ced95fe45ef36b9
The product-measure definition is the ordinary integral over the closed box. -/
theorem cubeIntegral_as_setIntegral {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    cubeIntegral f = ∫ x in unitCube d, f x ∂volume := by
  rw [cubeIntegral, cube_measure_restrict]

private theorem cube_ae (d : ℕ) : ∀ᵐ x ∂cubeMeasure d, x ∈ unitCube d := by
  rw [cube_measure_restrict]
  exact ae_restrict_mem measurableSet_Icc

private theorem cube_integrable {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube d)) : Integrable f (cubeMeasure d) := by
  rw [cube_measure_restrict]
  exact hf.integrableOn_compact isCompact_Icc

private theorem interval_unit (g : ℝ → ℝ) :
    (∫ x, g x ∂unitMeasure) = ∫ x in (0 : ℝ)..1, g x := by
  rw [unitMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private theorem cons_equiv {d : ℕ} (p : ℝ × (Fin d → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p =
      Fin.cons p.1 p.2 := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.zero_succAbove]

private theorem cube_integrable_prod {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube (d + 1))) :
    Integrable (fun p : ℝ × (Fin d → ℝ) => f (Fin.cons p.1 p.2)) (unitMeasure.prod (cubeMeasure d)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have preserve : MeasurePreserving e.symm (unitMeasure.prod (cubeMeasure d)) (cubeMeasure (d + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => unitMeasure) 0).symm
  have result := (preserve.integrable_comp_emb e.symm.measurableEmbedding).mpr (cube_integrable hf)
  simpa only [Function.comp_def, e, cons_equiv] using result

private theorem cube_fubini {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube (d + 1))) :
    cubeIntegral f = ∫ z, ∫ x, f (Fin.cons x z) ∂unitMeasure ∂cubeMeasure d := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have preserve : MeasurePreserving e.symm (unitMeasure.prod (cubeMeasure d)) (cubeMeasure (d + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => unitMeasure) 0).symm
  calc
    _ = ∫ p : ℝ × (Fin d → ℝ), f (e.symm p) ∂unitMeasure.prod (cubeMeasure d) :=
      (preserve.integral_comp' f).symm
    _ = ∫ p : ℝ × (Fin d → ℝ), f (Fin.cons p.1 p.2) ∂unitMeasure.prod (cubeMeasure d) := by
      simp only [e, cons_equiv]
    _ = _ := integral_prod_symm _ (cube_integrable_prod hf)

private theorem axisEval_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {rules : AxisRule} {F : ℝ → X → ℝ} (h : ∀ p ∈ rules, Integrable (F p.1) μ) :
    Integrable (fun z => axisEval rules (fun x => F x z)) μ := by
  induction rules with
  | nil => simp [axisEval]
  | cons p rules ih =>
    exact ((h p List.mem_cons_self).const_mul p.2).add
      (ih (fun q hq => h q (List.mem_cons_of_mem p hq)))

private theorem axisEval_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {rules : AxisRule} {F : ℝ → X → ℝ} (h : ∀ p ∈ rules, Integrable (F p.1) μ) :
    axisEval rules (fun x => ∫ z, F x z ∂μ) = ∫ z, axisEval rules (fun x => F x z) ∂μ := by
  induction rules with
  | nil => simp [axisEval]
  | cons p rules ih =>
    have tail (q : ℝ × ℝ) (hq : q ∈ rules) := h q (List.mem_cons_of_mem p hq)
    change p.2 * (∫ z, F p.1 z ∂μ) + axisEval rules (fun x => ∫ z, F x z ∂μ) =
      ∫ z, p.2 * F p.1 z + axisEval rules (fun x => F x z) ∂μ
    rw [integral_add ((h p List.mem_cons_self).const_mul p.2) (axisEval_integrable tail),
      MeasureTheory.integral_const_mul, ih tail]

private theorem axis_error {g first second : ℝ → ℝ} {M : ℝ} (K : ℕ)
    (hM : 0 ≤ M) (smooth : C2OnInterval g first second 0 1)
    (point : ∀ x ∈ Icc (0 : ℝ) 1, |second x| ≤ M) :
    |dyadicTrapezoid K g - ∫ x, g x ∂unitMeasure| ≤ M * (1 / 4 : ℝ) ^ K := by
  rw [interval_unit, dyadicTrapezoid, ← trapezoidal_error]
  have h := composite_error_bound (by norm_num) (pow_pos (by decide : (0 : ℕ) < 2) K) smooth hM point
  have pow : ((↑((2 : ℕ) ^ K) : ℝ)) ^ 2 = (4 : ℝ) ^ K := by
    push_cast
    rw [← pow_mul, mul_comm K 2, pow_mul]
    norm_num
  rw [sub_zero, one_pow, mul_one, pow] at h
  refine h.trans ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  have hp : 0 < (4 : ℝ) ^ K := by positivity
  exact div_le_div_of_nonneg_left hM hp (by linarith)

/-- The full tensor trapezoid converges with a coordinatewise summable error bound. -/
theorem tensorTrapezoid_error {d : ℕ} {M : ℝ} {f : (Fin d → ℝ) → ℝ}
    (K : ℕ) (hM : 0 ≤ M) (hf : MixedRegular M f) :
    |tensorTrapezoid K f - cubeIntegral f| ≤ (d : ℝ) * M * (1 / 4 : ℝ) ^ K := by
  induction d with
  | zero =>
    let empty : Fin 0 → ℝ := fun i => i.elim0
    have h : ∀ x : Fin 0 → ℝ, x = empty := fun _ => Subsingleton.elim _ _
    change |f empty - ∫ x, f x ∂cubeMeasure 0| ≤ _
    rw [integral_eq_const (Eventually.of_forall (fun x => congrArg f (h x))), sub_self, abs_zero]
    simp
  | succ d ih =>
    have cont := hf.continuousOn
    obtain ⟨_, slices, second, _, derivatives, active⟩ := hf
    let F := fun (x : ℝ) (z : Fin d → ℝ) => f (Fin.cons x z)
    let A := fun x => cubeIntegral (F x)
    let B := fun x => tensorTrapezoid K (F x)
    let E := M * (1 / 4 : ℝ) ^ K
    have lhs : tensorTrapezoid K f = dyadicTrapezoid K B := dyadicStencil_eval K B
    have first_part : |dyadicTrapezoid K B - dyadicTrapezoid K A| ≤ (d : ℝ) * E := by
      rw [← dyadicStencil_eval K B, ← dyadicStencil_eval K A, ← axisEval_sub, dyadicStencil_eval]
      exact dyadic_abs K (fun x hx => (ih (slices x hx)).trans_eq (by unfold E; ring))
    have input (p : ℝ × ℝ) (hp : p ∈ dyadicStencil K) : Integrable (F p.1) (cubeMeasure d) :=
      cube_integrable ((slices p.1 (dyadicStencil_support K p hp).1).continuousOn)
    have first_int : Integrable (fun z => axisEval (dyadicStencil K) (fun x => F x z)) (cubeMeasure d) :=
      axisEval_integrable input
    have second_int :
        Integrable (fun z => ∫ x, F x z ∂unitMeasure) (cubeMeasure d) :=
      (cube_integrable_prod cont).integral_prod_right
    have second_part : |dyadicTrapezoid K A - cubeIntegral f| ≤ E := by
      rw [← dyadicStencil_eval, show A = (fun x => ∫ z, F x z ∂cubeMeasure d) from rfl,
        axisEval_integral input, cube_fubini cont, ← integral_sub first_int second_int]
      have pointwise : ∀ᵐ z ∂cubeMeasure d,
          ‖axisEval (dyadicStencil K) (fun x => F x z) - ∫ x, F x z ∂unitMeasure‖ ≤ E := by
        filter_upwards [cube_ae d] with z hz
        obtain ⟨first, hfirst⟩ := derivatives z hz
        rw [Real.norm_eq_abs, dyadicStencil_eval]
        exact axis_error K hM hfirst (fun x hx => (active x hx).pointwise z hz)
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const pointwise
    rw [lhs, show dyadicTrapezoid K B - cubeIntegral f =
      (dyadicTrapezoid K B - dyadicTrapezoid K A) + (dyadicTrapezoid K A - cubeIntegral f) by ring]
    exact ((abs_add_le _ _).trans (add_le_add first_part second_part)).trans_eq (by
      push_cast
      unfold E
      ring)

/-- Math Workspace anchor: h-3ced95fe45ef36b9
The full tensor rules tend to the source integral over the cube. -/
theorem tensorTrapezoid_tendsto {d : ℕ} {M : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hM : 0 ≤ M) (hf : MixedRegular M f) :
    Tendsto (fun K => tensorTrapezoid K f) atTop (𝓝 (cubeIntegral f)) := by
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul ((d : ℝ) * M)
  have zero : Tendsto (fun K => tensorTrapezoid K f - cubeIntegral f) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall (fun K => by
      simpa only [Real.norm_eq_abs] using tensorTrapezoid_error K hM hf)) (by simpa only [mul_zero] using limit)
  simpa only [sub_add_cancel, zero_add] using zero.add_const (cubeIntegral f)

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
