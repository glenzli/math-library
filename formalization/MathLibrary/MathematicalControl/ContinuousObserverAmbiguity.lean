import MathLibrary.MathematicalControl.ObserverDetectability
import MathLibrary.MathematicalControl.VariationOfConstants
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Indistinguishable continuous trajectories

The same forcing cancels from the state difference. Its homogeneous output vanishes
exactly on the finite observation kernel. For a detectable plant, every such difference
also solves the Hurwitz observer error equation and hence decays exponentially.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set WithLp
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)

private def matrixReadout (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun M := C *ᵥ (M *ᵥ v)
      map_add' := fun M N => by rw [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun c M => by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, RingHom.id_apply] }

/-- Vanishing homogeneous output on the nonnegative time axis characterizes the finite observation kernel.
Math Workspace anchor: h-a608a9b7192a9215. -/
theorem homogeneousOutput_zero_iff_observationKernel (v : Fin n → ℝ) :
    (∀ (t : ℝ), 0 ≤ t → C *ᵥ (exp (t • A) *ᵥ v) = 0) ↔ v ∈ observationKernel A C n := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let L := matrixReadout C v
  constructor
  · intro he
    have hz (j : ℕ) : EqOn (fun t : ℝ => L (A ^ j * exp (t • A))) 0 (Ioo 0 1) := by
      induction j with
      | zero =>
        intro t ht
        simpa only [pow_zero, Matrix.one_mul] using (show L (exp (t • A)) = 0 from he t ht.1.le)
      | succ j ih =>
        intro t ht
        have hd := L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const' A t).const_mul (A ^ j))
        have hm : ∀ᶠ u in 𝓝 t, u ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
        have hsame : (fun u : ℝ => L (A ^ j * exp (u • A))) =ᶠ[𝓝 t] fun _ => 0 := hm.mono ih
        have hd0 := (hasDerivAt_const t (0 : Fin p → ℝ)).congr_of_eventuallyEq hsame
        simpa only [pow_succ, Matrix.mul_assoc] using hd.unique hd0
    have hΦ : Continuous (fun t : ℝ => exp (t • A)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    refine (mem_observationKernel_iff A C v n).2 fun k => ?_
    have hz0 := (hz (k : ℕ)).closure (L.continuous.comp (continuous_const.mul hΦ)) continuous_const
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hz0
    have h := hz0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    change C *ᵥ ((A ^ (k : ℕ) * exp ((0 : ℝ) • A)) *ᵥ v) = 0 at h
    simpa only [outputAt_eq_power, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using h
  · intro h t _
    have hp (k : ℕ) : L (A ^ k) = 0 := by
      have he := (outputs_eq_all_iff_sub_mem_kernel A C v 0).2 (by simpa only [sub_zero] using h) k
      change C *ᵥ (A ^ k *ᵥ v) = 0
      simpa only [outputAt_eq_power, Matrix.mulVec_zero] using he
    change L (exp (t • A)) = 0
    rw [NormedSpace.exp_eq_tsum ℝ, L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A))]
    simp only [smul_pow, map_smul, hp, smul_zero, tsum_zero]

/-- The difference of two absolutely continuous solutions with the same input is homogeneous.
Math Workspace anchor: h-a608a9b7192a9215. -/
theorem continuous_same_input_state_difference (x₀ y₀ : Fin n → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x y : ℝ → Fin n → ℝ)
    (hx : ∀ T ≥ 0, IsContinuousControlSolution A B T x₀ u x)
    (hy : ∀ T ≥ 0, IsContinuousControlSolution A B T y₀ u y) (t : ℝ) (ht : 0 ≤ t) :
    x t - y t = exp (t • A) *ᵥ (x₀ - y₀) := by
  obtain ⟨hxAC, hx₀, hx'⟩ := hx t ht
  obtain ⟨hyAC, hy₀, hy'⟩ := hy t ht
  let z (s : ℝ) := x s - y s
  let u₀ : ℝ → EuclideanSpace ℝ (Fin m) := 0
  have hz : IsContinuousControlSolution A B t (x₀ - y₀) u₀ z := by
    refine ⟨hxAC.sub hyAC, ?_, ?_⟩
    · change x 0 - y 0 = x₀ - y₀
      rw [hx₀, hy₀]
    filter_upwards [hx', hy'] with r hxr hyr hr
    have hvalue :
        (A *ᵥ x r + B *ᵥ WithLp.ofLp (u r)) - (A *ᵥ y r + B *ᵥ WithLp.ofLp (u r)) =
          A *ᵥ z r + B *ᵥ WithLp.ofLp (u₀ r) := by
      simp only [z, u₀, Pi.zero_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero, Matrix.mulVec_sub]
      abel
    convert (hxr hr).sub (hyr hr) using 1
    exact hvalue.symm
  have hu₀ : MemLp u₀ 2 (volume.restrict (Ioc 0 t)) := MemLp.zero
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  change z t = _
  rw [continuousControlState_unique A B t ht (x₀ - y₀) u₀ hu₀ z hz ht',
    continuousControlState_formula A B t ht (x₀ - y₀) u₀ hu₀ t ht']
  have hzero : horizonDisplacement A B t u₀ = 0 := by
    funext i
    simp [horizonDisplacement, u₀]
  rw [hzero, add_zero]

/-- Equal outputs at every nonnegative time occur exactly for initial differences in the observation kernel.
Math Workspace anchor: h-a608a9b7192a9215. -/
theorem continuous_same_input_outputs_eq_iff (x₀ y₀ : Fin n → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x y : ℝ → Fin n → ℝ)
    (hx : ∀ T ≥ 0, IsContinuousControlSolution A B T x₀ u x)
    (hy : ∀ T ≥ 0, IsContinuousControlSolution A B T y₀ u y) :
    (∀ (t : ℝ), 0 ≤ t → C *ᵥ x t = C *ᵥ y t) ↔ x₀ - y₀ ∈ observationKernel A C n := by
  rw [← homogeneousOutput_zero_iff_observationKernel]
  have hdiff (t : ℝ) (ht : 0 ≤ t) : C *ᵥ (exp (t • A) *ᵥ (x₀ - y₀)) = C *ᵥ x t - C *ᵥ y t := by
    rw [← continuous_same_input_state_difference A B x₀ y₀ u x y hx hy t ht, Matrix.mulVec_sub]
  exact ⟨fun h t ht => by rw [hdiff t ht, h t ht, sub_self],
    fun h t ht => sub_eq_zero.mp ((hdiff t ht).symm.trans (h t ht))⟩

private theorem invisible_exponential_eq_feedback (L : Matrix (Fin n) (Fin p) ℝ) (v : Fin n → ℝ)
    (hv : v ∈ observationKernel A C n) (t : ℝ) :
    exp (t • (A - L * C)) *ᵥ v = exp (t • A) *ᵥ v := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let F := A - L * C
  have hN (k : ℕ) : A ^ k *ᵥ v ∈ observationKernel A C n := by
    induction k with
    | zero => simpa only [pow_zero, Matrix.one_mulVec] using hv
    | succ k ih => rw [pow_succ' A, ← Matrix.mulVec_mulVec]; exact (observationKernel_invariant A C ih).2
  have hp (k : ℕ) : F ^ k *ᵥ v = A ^ k *ᵥ v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' F, pow_succ' A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
      change (A - L * C) *ᵥ (A ^ k *ᵥ v) = A *ᵥ (A ^ k *ᵥ v)
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, (observationKernel_invariant A C (hN k)).1,
        Matrix.mulVec_zero, sub_zero]
  let eval := matrixReadout (1 : Matrix (Fin n) (Fin n) ℝ) v
  have he (M : Matrix (Fin n) (Fin n) ℝ) : eval M = M *ᵥ v := Matrix.one_mulVec _
  change exp (t • F) *ᵥ v = exp (t • A) *ᵥ v
  rw [← he (exp (t • F)), ← he (exp (t • A)), NormedSpace.exp_eq_tsum ℝ,
    eval.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • F)),
    eval.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A))]
  simp only [smul_pow, he, Matrix.smul_mulVec, hp]

/-- Detectability gives uniform exponential decay of the state difference of indistinguishable paths.
Math Workspace anchor: h-a608a9b7192a9215. -/
theorem continuous_indistinguishable_state_decay (hD : IsDetectable A C) (x₀ y₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x y : ℝ → Fin n → ℝ)
    (hx : ∀ T ≥ 0, IsContinuousControlSolution A B T x₀ u x)
    (hy : ∀ T ≥ 0, IsContinuousControlSolution A B T y₀ u y)
    (houtput : ∀ (t : ℝ), 0 ≤ t → C *ᵥ x t = C *ᵥ y t) :
    ∃ M ≥ 1, ∃ α > 0, ∀ (t : ℝ), 0 ≤ t →
      ‖WithLp.toLp 2 (x t - y t)‖ ≤ M * Real.exp (-α * t) * ‖WithLp.toLp 2 (x₀ - y₀)‖ := by
  by_cases hn : 0 < n
  · have hv := (continuous_same_input_outputs_eq_iff A B C x₀ y₀ u x y hx hy).1 houtput
    obtain ⟨L, hL⟩ := (observer_detectable_iff_exists_hurwitz A C).1 hD
    let F := A - L * C
    obtain ⟨M, hM, α, hα, hb⟩ := (isHurwitz_iff_uniform_exponential_decay F hn).1 hL
    refine ⟨M, hM, α, hα, fun t ht => ?_⟩
    rw [continuous_same_input_state_difference A B x₀ y₀ u x y hx hy t ht,
      ← invisible_exponential_eq_feedback A C L _ hv t]
    have hOp := (exp (t • F)).toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 (x₀ - y₀))
    change ‖WithLp.toLp 2 (exp (t • F) *ᵥ (x₀ - y₀))‖ ≤
      ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (exp (t • F))‖ * _ at hOp
    rw [← Matrix.l2_opNorm_def] at hOp
    exact hOp.trans (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))
  · have he : n = 0 := by omega
    subst n
    refine ⟨1, le_rfl, 1, zero_lt_one, fun t _ => ?_⟩
    rw [show x t - y t = 0 from Subsingleton.elim _ _, show x₀ - y₀ = 0 from Subsingleton.elim _ _]
    simp only [WithLp.toLp_zero, norm_zero, mul_zero, le_refl]

end

end MathLibrary.MathematicalControl
