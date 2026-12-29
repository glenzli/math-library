import MathLibrary.GeometricMeasureTheory.CurveImageLengthEquality.CurveImageLengthExcess
import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleFibers

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set MathLibrary.Analysis
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "γ" => unit_circle_parametrization

/-- The exercise's one complete turn, including both original endpoints.

Math Workspace anchor: h-840b5a273f657733
-/
noncomputable def closedFullCircle (t : Icc 0 (2 * Real.pi)) : Plane := γ t.val

/-- Math Workspace anchor: h-840b5a273f657733
-/
theorem closedFullCircle_lipschitz : LipschitzWith 1 closedFullCircle := by
  have hGlobal : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (threeHalfCircle_hasDerivAt t).differentiableAt)
    intro t
    apply NNReal.coe_le_coe.1
    change ‖deriv γ t‖ ≤ 1
    rw [threeHalfCircle_speed]
  exact LipschitzWith.mk_one fun x y => by
    simpa [closedFullCircle] using hGlobal.dist_le_mul x.val y.val

private theorem circle_returns_to_start : γ (2 * Real.pi) = γ 0 := by
  simpa only [zero_add] using unitCircle_add_two_pi 0

/-- The two parameter endpoints witness failure of injectivity.

Math Workspace anchor: h-840b5a273f657733
-/
theorem closedFullCircle_not_injective : ¬ Injective closedFullCircle := by
  let a : Icc 0 (2 * Real.pi) := ⟨0, le_rfl, by positivity⟩
  let b : Icc 0 (2 * Real.pi) := ⟨2 * Real.pi, by positivity, le_rfl⟩
  intro hi
  have hab : b = a := hi circle_returns_to_start
  have h : 2 * Real.pi = 0 := congrArg Subtype.val hab
  linarith only [h, Real.pi_pos]

/-- Except at the start/end image, the original closed one-turn curve
visits each of its image points exactly once.

Math Workspace anchor: h-840b5a273f657733
-/
theorem closedFullCircle_fiber_encard_of_ne_start {y : Plane} (hy : y ∈ range closedFullCircle)
    (hy0 : y ≠ γ 0) : (closedCurveFiber closedFullCircle (Icc 0 (2 * Real.pi)) y).encard = 1 := by
  obtain ⟨t, ht⟩ := hy
  have ht0 : 0 < t.val := by
    by_contra! h
    have htEq : t.val = 0 := le_antisymm h t.2.1
    exact hy0 (ht.symm.trans (congrArg γ htEq))
  have ht2 : t.val < 2 * Real.pi := by
    by_contra! h
    have htEq : t.val = 2 * Real.pi := le_antisymm t.2.2 h
    exact hy0 (ht.symm.trans ((congrArg γ htEq).trans circle_returns_to_start))
  have hFiber : closedCurveFiber closedFullCircle (Icc 0 (2 * Real.pi)) y = {t} := by
    ext s
    constructor
    · intro hs
      have hs' : s.val ∈ threeHalfCircleFiber (γ t.val) := by
        refine ⟨⟨s.2.1, ?_⟩, hs.2.trans ht.symm⟩
        linarith only [s.2.2, Real.pi_pos]
      rcases (threeHalfCircleFiber_firstTurn ⟨ht0.le, ht2⟩ s.val).mp hs' with heq | ⟨_, hOffset⟩
      · exact mem_singleton_iff.mpr (Subtype.ext heq)
      · exfalso
        linarith only [ht0, s.2.2, hOffset]
    · intro hs
      rw [mem_singleton_iff.mp hs]
      exact ⟨t.2, ht⟩
  rw [hFiber, Set.encard_singleton]

/-- At the sole repeated image the fiber consists of exactly the two
original endpoint parameters.

Math Workspace anchor: h-840b5a273f657733
-/
theorem closedFullCircle_start_fiber_encard :
    (closedCurveFiber closedFullCircle (Icc 0 (2 * Real.pi)) (γ 0)).encard = 2 := by
  let a : Icc 0 (2 * Real.pi) := ⟨0, le_rfl, by positivity⟩
  let b : Icc 0 (2 * Real.pi) := ⟨2 * Real.pi, by positivity, le_rfl⟩
  have hItems : closedCurveFiber closedFullCircle (Icc 0 (2 * Real.pi)) (γ 0) = {a, b} := by
    ext s
    have hIn : s ∈ closedCurveFiber closedFullCircle (Icc 0 (2 * Real.pi)) (γ 0) ↔
        s.val ∈ threeHalfCircleFiber (γ 0) := by
      constructor
      · intro hs
        refine ⟨⟨s.2.1, ?_⟩, hs.2⟩
        linarith only [s.2.2, Real.pi_pos]
      · intro hs
        exact ⟨s.2, hs.2⟩
    rw [hIn, threeHalfCircleFiber_firstTurn ⟨le_rfl, by positivity⟩]
    simp [a, b, Real.pi_pos.le, Subtype.ext_iff]
  have hNe : a ≠ b := by
    intro h
    have hVals : 0 = 2 * Real.pi := congrArg Subtype.val h
    linarith only [hVals, Real.pi_pos]
  rw [hItems, Set.encard_pair hNe]

/-- The original noninjective example still has equality of parameter
length and image length, since the sole repeated image is null.

Math Workspace anchor: h-840b5a273f657733
-/
theorem closedFullCircle_imageLength_eq_parameterLength :
    ((Measure.hausdorffMeasure 1 : Measure Plane) (range closedFullCircle)).toReal =
      (eVariationOn (IccExtend (by positivity : 0 ≤ 2 * Real.pi) closedFullCircle)
        (Icc 0 (2 * Real.pi))).toReal := by
  letI : CompactSpace (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : NoAtoms (Measure.hausdorffMeasure 1 : Measure Plane) := Measure.noAtoms_hausdorff _ (by norm_num)
  let μ : Measure Plane := Measure.hausdorffMeasure 1
  have hRange := (isCompact_range closedFullCircle_lipschitz.continuous).isClosed.measurableSet
  have hAvoid : ∀ᵐ y ∂μ, y ∉ ({γ 0} : Set Plane) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  apply ((curveImageLength_excess_and_eq_iff (by positivity : 0 ≤ 2 * Real.pi)
    closedFullCircle_lipschitz).2).2
  filter_upwards [ae_restrict_mem hRange, ae_restrict_of_ae hAvoid] with y hy hNo
  exact closedFullCircle_fiber_encard_of_ne_start hy (fun h => hNo (mem_singleton_iff.mpr h))

end MathLibrary.GeometricMeasureTheory
