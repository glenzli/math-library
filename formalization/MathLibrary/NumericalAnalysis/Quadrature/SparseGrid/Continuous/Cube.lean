import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Error.Cube
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Full dyadic tensor convergence under continuity on the closed cube -/

open Filter Finset MeasureTheory Set intervalIntegral
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

private def OscillationAt {d : ℕ} (f : (Fin d → ℝ) → ℝ) (h ε : ℝ) : Prop :=
  ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, (∀ i, |x i - y i| ≤ h) → |f x - f y| ≤ ε

private theorem panel_oscillation {f : ℝ → ℝ} {a b ε : ℝ}
    (ordered : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (osc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ ε) :
    |trapezoidal_error f 1 a b| ≤ ε * (b - a) := by
  let mid := (f a + f b) / 2
  have diff : trapezoidal_error f 1 a b = ∫ x in a..b, mid - f x := by
    rw [trapezoidal_error, trapezoidal_integral_one,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b) hf,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold mid
    ring
  have h (x : ℝ) (hx : x ∈ Ι a b) : ‖mid - f x‖ ≤ ε := by
    rw [uIoc_of_le ordered] at hx
    have inside : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    have left := osc a (left_mem_Icc.mpr ordered) x inside
    have right := osc b (right_mem_Icc.mpr ordered) x inside
    rw [Real.norm_eq_abs, show mid - f x = ((f a - f x) + (f b - f x)) / 2 by unfold mid; ring,
      abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add left right)) (by norm_num)).trans_eq
      (by ring)
  rw [diff, ← Real.norm_eq_abs]
  simpa only [abs_of_nonneg (sub_nonneg.mpr ordered)] using intervalIntegral.norm_integral_le_of_norm_le_const h

private theorem oned_oscillation {f : ℝ → ℝ} {ε : ℝ} (K : ℕ)
    (cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (osc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x - y| ≤ dyadicStep K → |f x - f y| ≤ ε) :
    |dyadicTrapezoid K f - ∫ x, f x ∂unitMeasure| ≤ ε := by
  let h := dyadicStep K
  let n := (2 : ℕ) ^ K
  have hn : 0 < n := pow_pos (by decide) _
  have hp : 0 < h := inv_pos.mpr (pow_pos (by norm_num) _)
  have last : (n : ℝ) * h = 1 := by
    dsimp [n, h, dyadicStep]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have integrable : IntervalIntegrable f volume 0 (0 + (n : ℝ) * h) := by
    rw [zero_add, last]
    exact cont.intervalIntegrable_of_Icc zero_le_one
  have sum := sum_trapezoidal_error_adjacent_intervals (f := f) (N := n) (a := 0) (h := h) hn integrable
  simp only [zero_add, last] at sum
  rw [unitMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change |trapezoidal_error f n 0 1| ≤ ε
  rw [← sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each (i : ℕ) (hi : i ∈ range n) :
      |trapezoidal_error f 1 ((i : ℝ) * h) (((i : ℝ) + 1) * h)| ≤ ε * h := by
    let a := (i : ℝ) * h
    let b := ((i : ℝ) + 1) * h
    have a0 : 0 ≤ a := by positivity
    have le : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    have b1 : b ≤ 1 := (mul_le_mul_of_nonneg_right le hp.le).trans_eq last
    have ab : a ≤ b := mul_le_mul_of_nonneg_right (by linarith) hp.le
    have delta : b - a = h := by unfold a b; ring
    let bounds := Icc_subset_Icc a0 b1
    have local_int : IntervalIntegrable f volume a b :=
      (cont.mono bounds).intervalIntegrable_of_Icc ab
    have local_osc (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) : |f x - f y| ≤ ε := by
      apply osc x (bounds hx) y (bounds hy)
      exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
    exact (panel_oscillation ab local_int local_osc).trans_eq (by rw [delta])
  refine (Finset.sum_le_sum each).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_left_comm, last, mul_one]

private theorem volume_restrict_cube (d : ℕ) :
    volume.restrict (unitCube d) = cubeMeasure d := by
  have eq : unitCube d = (Set.univ : Set (Fin d)).pi (fun _ => Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun hx i _ => ⟨hx.1 i, hx.2 i⟩,
      fun hx => ⟨fun i => (hx i (mem_univ i)).1, fun i => (hx i (mem_univ i)).2⟩⟩
  rw [eq, volume_pi, Measure.restrict_pi_pi]
  rfl

private instance : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure, Real.volume_Icc]

private instance (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  unfold cubeMeasure
  infer_instance

private theorem integrable_cube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (cont : ContinuousOn f (unitCube d)) : Integrable f (cubeMeasure d) := by
  rw [← volume_restrict_cube]
  exact cont.integrableOn_compact isCompact_Icc

private theorem cube_ae_inside (d : ℕ) : ∀ᵐ x ∂cubeMeasure d, x ∈ unitCube d := by
  rw [← volume_restrict_cube]
  exact ae_restrict_mem measurableSet_Icc

private theorem fubini_for_cons {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (cont : ContinuousOn f (unitCube (d + 1))) :
    let F := fun p : ℝ × (Fin d → ℝ) => f (Fin.cons p.1 p.2)
    Integrable F (unitMeasure.prod (cubeMeasure d)) ∧
      cubeIntegral f = ∫ z, ∫ x, F (x, z) ∂unitMeasure ∂cubeMeasure d := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have preserve : MeasurePreserving e.symm (unitMeasure.prod (cubeMeasure d)) (cubeMeasure (d + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => unitMeasure) 0).symm
  have eq (p : ℝ × (Fin d → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.zero_succAbove]
  have int : Integrable (fun p : ℝ × (Fin d → ℝ) => f (Fin.cons p.1 p.2))
      (unitMeasure.prod (cubeMeasure d)) := by
    simpa only [Function.comp_def, eq] using
      (preserve.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_cube cont)
  refine ⟨int, ?_⟩
  unfold cubeIntegral
  rw [← preserve.integral_comp']
  simp_rw [eq]
  exact integral_prod_symm _ int

private theorem eval_and_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {rules : AxisRule} {F : ℝ → X → ℝ} (h : ∀ p ∈ rules, Integrable (F p.1) μ) :
    Integrable (fun z => axisEval rules (fun x => F x z)) μ ∧
      axisEval rules (fun x => ∫ z, F x z ∂μ) = ∫ z, axisEval rules (fun x => F x z) ∂μ := by
  induction rules with
  | nil => simp [axisEval]
  | cons p rules ih =>
    obtain ⟨int, eq⟩ := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have head := (h p List.mem_cons_self).const_mul p.2
    refine ⟨head.add int, ?_⟩
    change p.2 * (∫ z, F p.1 z ∂μ) + axisEval rules (fun x => ∫ z, F x z ∂μ) =
      ∫ z, p.2 * F p.1 z + axisEval rules (fun x => F x z) ∂μ
    rw [integral_add head int, MeasureTheory.integral_const_mul, eq]

private theorem tensor_oscillation {d : ℕ} {f : (Fin d → ℝ) → ℝ} {ε : ℝ}
    (K : ℕ) (cont : ContinuousOn f (unitCube d)) (osc : OscillationAt f (dyadicStep K) ε) :
    |tensorTrapezoid K f - cubeIntegral f| ≤ (d : ℝ) * ε := by
  induction d with
  | zero =>
    let empty : Fin 0 → ℝ := fun i => i.elim0
    change |f empty - ∫ x, f x ∂cubeMeasure 0| ≤ _
    rw [integral_eq_const (Eventually.of_forall (fun x => congrArg f (Subsingleton.elim x empty))),
      sub_self, abs_zero]
    simp
  | succ d ih =>
    let F := fun (x : ℝ) (z : Fin d → ℝ) => f (Fin.cons x z)
    let A := fun x => cubeIntegral (F x)
    let B := fun x => tensorTrapezoid K (F x)
    have tail_cont (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (F x) (unitCube d) := by
      apply cont.comp (continuous_pi fun i => ?_).continuousOn (fun y hy => cons_in_cube hx hy)
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_const
      · exact continuous_apply j
    have head_cont (z : Fin d → ℝ) (hz : z ∈ unitCube d) :
        ContinuousOn (fun x => F x z) (Icc (0 : ℝ) 1) := by
      apply cont.comp (continuous_pi fun i => ?_).continuousOn (fun y hy => cons_in_cube hy hz)
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_id
      · exact continuous_const
    have tail_osc (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : OscillationAt (F x) (dyadicStep K) ε := by
      intro y hy z hz h
      apply osc _ (cons_in_cube hx hy) _ (cons_in_cube hx hz)
      intro i
      refine Fin.cases ?_ (fun j => h j) i
      change |x - x| ≤ _
      simp [dyadicStep]
    have head_osc (z : Fin d → ℝ) (hz : z ∈ unitCube d)
        (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
        (distance : |x - y| ≤ dyadicStep K) : |F x z - F y z| ≤ ε := by
      apply osc _ (cons_in_cube hx hz) _ (cons_in_cube hy hz)
      intro i
      refine Fin.cases distance (fun j => ?_) i
      change |z j - z j| ≤ _
      simp [dyadicStep]
    have lhs : tensorTrapezoid K f = dyadicTrapezoid K B := dyadicStencil_eval K B
    have a : |dyadicTrapezoid K B - dyadicTrapezoid K A| ≤ (d : ℝ) * ε := by
      rw [← dyadicStencil_eval K B, ← dyadicStencil_eval K A, ← axisEval_sub, dyadicStencil_eval]
      exact dyadic_abs K (fun x hx => ih (tail_cont x hx) (tail_osc x hx))
    obtain ⟨int, fubini⟩ := fubini_for_cons cont
    have measures := eval_and_integral (μ := cubeMeasure d) (rules := dyadicStencil K) (F := F)
      (fun p hp => integrable_cube (tail_cont p.1 (dyadicStencil_support K p hp).1))
    have b : |dyadicTrapezoid K A - cubeIntegral f| ≤ ε := by
      rw [← dyadicStencil_eval, show A = (fun x => ∫ z, F x z ∂cubeMeasure d) from rfl,
        measures.2, fubini, ← MeasureTheory.integral_sub measures.1 int.integral_prod_right]
      have bound : ∀ᵐ z ∂cubeMeasure d,
          ‖axisEval (dyadicStencil K) (fun x => F x z) - ∫ x, F x z ∂unitMeasure‖ ≤ ε := by
        filter_upwards [cube_ae_inside d] with z hz
        rw [Real.norm_eq_abs, dyadicStencil_eval]
        exact oned_oscillation K (head_cont z hz) (head_osc z hz)
      simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_of_norm_le_const bound
    rw [lhs, show dyadicTrapezoid K B - cubeIntegral f =
      (dyadicTrapezoid K B - dyadicTrapezoid K A) + (dyadicTrapezoid K A - cubeIntegral f) by ring]
    exact ((abs_add_le _ _).trans (add_le_add a b)).trans_eq (by push_cast; ring)

/-- Math Workspace anchor: h-a7d6903d4b960923
Continuous inputs suffice for full tensor convergence to the true cube integral. -/
theorem tensorTrapezoid_tendsto_continuous {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube d)) :
    Tendsto (fun K => tensorTrapezoid K f) atTop (𝓝 (cubeIntegral f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := ε / ((d : ℝ) + 1)
  have ηpos : 0 < η := div_pos hε (by positivity)
  have uc : UniformContinuousOn f (unitCube d) := (isCompact_Icc : IsCompact (unitCube d)).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, δpos, near⟩ := Metric.uniformContinuousOn_iff.mp uc η ηpos
  have stepLim : Tendsto dyadicStep atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [dyadicStep, inv_pow] using h
  have event : ∀ᶠ K in atTop, dyadicStep K < δ :=
    (tendsto_order.1 stepLim).2 δ δpos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp event
  refine ⟨K₀, fun K hK => ?_⟩
  have osc : OscillationAt f (dyadicStep K) η := by
    intro x hx y hy point
    have hpos : 0 ≤ dyadicStep K := by unfold dyadicStep; positivity
    have close : dist x y ≤ dyadicStep K :=
      (dist_pi_le_iff hpos).mpr (fun i => by simpa only [Real.dist_eq] using point i)
    exact le_of_lt (by simpa only [Real.dist_eq] using near x hx y hy (close.trans_lt (hK₀ K hK)))
  rw [Real.dist_eq]
  refine (tensor_oscillation K hf osc).trans_lt ?_
  unfold η
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
