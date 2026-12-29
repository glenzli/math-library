import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Module

/-! # Extreme points of finite linear inequality systems -/

open Filter Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The active inequality set separates extreme points of a finite linear inequality system. -/
theorem injOn_active_inequalities_extreme_points {H : Type*} [Finite H]
    (ℓ : H → E →L[ℝ] ℝ) (b : H → ℝ) :
    InjOn (fun x : E => {i : H | ℓ i x = b i})
      (({x : E | ∀ i, ℓ i x ≤ b i} : Set E).extremePoints ℝ) := by
  intro x hx y _ hActive
  change {i : H | ℓ i x = b i} = {i : H | ℓ i y = b i} at hActive
  have hxFeasible : ∀ i, ℓ i x ≤ b i := extremePoints_subset hx
  let d := y - x
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ℓ i (x + t • d) ≤ b i := by
    apply eventually_all.mpr
    intro i
    by_cases hEq : ℓ i x = b i
    · have hEqY : ℓ i y = b i := by
        change i ∈ {j : H | ℓ j y = b j}
        rw [← hActive]
        exact hEq
      have hZero : ℓ i d = 0 := by
        simp [d, hEq, hEqY]
      exact Eventually.of_forall fun t => by simp [hEq, hZero]
    · have hStrict : ℓ i x < b i := lt_of_le_of_ne (hxFeasible i) hEq
      have hOpen : IsOpen {t : ℝ | ℓ i (x + t • d) < b i} :=
        isOpen_lt ((ℓ i).continuous.comp (by fun_prop)) continuous_const
      have hAtZero : (0 : ℝ) ∈ {t : ℝ | ℓ i (x + t • d) < b i} := by
        simpa only [mem_setOf_eq, zero_smul, add_zero] using hStrict
      have hEventually : ∀ᶠ t : ℝ in 𝓝 0, ℓ i (x + t • d) < b i := hOpen.mem_nhds hAtZero
      exact hEventually.mono fun _ h => h.le
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have htSmall : t < r := half_lt_self hr
  have hPlus : x + t • d ∈ ({p : E | ∀ i, ℓ i p ≤ b i} : Set E) := hBall (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htSmall)
  have hMinus : x + (-t) • d ∈ ({p : E | ∀ i, ℓ i p ≤ b i} : Set E) := hBall (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht] using htSmall)
  have hSegment : x ∈ openSegment ℝ (x + t • d) (x + (-t) • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have hEndpoint := (mem_extremePoints.mp hx).2 _ hPlus _ hMinus hSegment |>.1
  have hSmulZero : t • d = 0 := add_left_cancel (hEndpoint.trans (add_zero x).symm)
  have hDirectionZero : d = 0 := (smul_eq_zero.mp hSmulZero).resolve_left ht.ne'
  exact (sub_eq_zero.mp hDirectionZero).symm

/-- A finite system of continuous linear inequalities has finitely many extreme points. -/
theorem finite_inequality_extreme_points {H : Type*} [Finite H]
    (ℓ : H → E →L[ℝ] ℝ) (b : H → ℝ) :
    (({x : E | ∀ i, ℓ i x ≤ b i} : Set E).extremePoints ℝ).Finite := by
  let vertices := ({x : E | ∀ i, ℓ i x ≤ b i} : Set E).extremePoints ℝ
  change Finite ↥vertices
  refine Finite.of_injective (fun x : vertices => {i : H | ℓ i (x : E) = b i}) ?_
  intro x y h
  exact Subtype.ext (injOn_active_inequalities_extreme_points ℓ b x.property y.property h)

/-- A continuous linear objective on a nonempty compact set attains its minimum at an extreme
point of that set. -/
theorem exists_extreme_point_minimizing_continuousLinearMap {P : Set E}
    (hCompact : IsCompact P) (hNonempty : P.Nonempty) (objective : E →L[ℝ] ℝ) :
    ∃ x ∈ P.extremePoints ℝ, ∀ y ∈ P, objective x ≤ objective y := by
  let minFace := {x ∈ P | ∀ y ∈ P, objective x ≤ objective y}
  have hFace : IsExposed ℝ P minFace := by
    intro _
    refine ⟨-objective, ?_⟩
    ext x
    simp [minFace]
  obtain ⟨z, hz, hMin⟩ :=
    hCompact.exists_isMinOn hNonempty objective.continuous.continuousOn
  obtain ⟨x, hx⟩ := (hFace.isCompact hCompact).extremePoints_nonempty ⟨z, hz, hMin⟩
  exact ⟨x, hFace.isExtreme.extremePoints_subset_extremePoints hx, hx.1.2⟩

end MathLibrary.GeometricMeasureTheory
