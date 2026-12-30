import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-step extensions controlled by a sublinear function

The endpoint functions come from testing vectors with new coordinate `-1` and `1`.
Nonnegative homogeneity gives the bound at every other coordinate.
-/

open Set

namespace MathLibrary.FunctionalAnalysis

/-- A finite real-valued subadditive and nonnegatively homogeneous function. -/
structure RealSublinear {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E → ℝ) : Prop where
  subadditive (x y : E) : p (x + y) ≤ p x + p y
  hom_nonneg (r : ℝ) (hr : 0 ≤ r) (x : E) : p (r • x) = r * p x

section OneStep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The domain obtained by adjoining one vector to `M`. -/
def oneStepSubspace (M : Submodule ℝ E) (z : E) : Submodule ℝ E :=
  M ⊔ Submodule.span ℝ {z}

/-- The vector `m + t • z`, regarded as an element of the enlarged domain. -/
def oneStepVector (M : Submodule ℝ E) (z : E) (m : M) (t : ℝ) : oneStepSubspace M z :=
  ⟨(m : E) + t • z, Submodule.add_mem_sup m.property
    (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩)⟩

/-- Every vector in the enlarged domain has coordinates in the original domain and the new line. -/
theorem exists_oneStepVector {M : Submodule ℝ E} {z : E} (x : oneStepSubspace M z) :
    ∃ (m : M) (t : ℝ), oneStepVector M z m t = x := by
  obtain ⟨m, hm, w, hw, hsum⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨⟨m, hm⟩, t, Subtype.ext hsum⟩

/-- The linear extension with value `c` in the new direction. -/
noncomputable def oneStepLinearForm {M : Submodule ℝ E} (f : M →ₗ[ℝ] ℝ) (z : E)
    (hz : z ∉ M) (c : ℝ) : oneStepSubspace M z →ₗ[ℝ] ℝ :=
  ((⟨M, f⟩ : E →ₗ.[ℝ] ℝ).supSpanSingleton z c hz).toFun

theorem oneStepLinearForm_apply {M : Submodule ℝ E} (f : M →ₗ[ℝ] ℝ) {z : E}
    (hz : z ∉ M) (c : ℝ) (m : M) (t : ℝ) :
    oneStepLinearForm f z hz c (oneStepVector M z m t) = f m + t * c := by
  simpa only [smul_eq_mul] using
    (⟨M, f⟩ : E →ₗ.[ℝ] ℝ).supSpanSingleton_apply_mk z c hz (m : E) m.property t

theorem oneStepLinearForm_injective {M : Submodule ℝ E} (f : M →ₗ[ℝ] ℝ) {z : E}
    (hz : z ∉ M) : Function.Injective (oneStepLinearForm f z hz) := by
  intro c d equality
  have h := LinearMap.congr_fun equality (oneStepVector M z 0 1)
  simpa only [oneStepLinearForm_apply, map_zero, one_mul, zero_add] using h

/-- The supremum of the lower bounds on the new coordinate. -/
noncomputable def oneStepLower {M : Submodule ℝ E} (f : M →ₗ[ℝ] ℝ) (p : E → ℝ) (z : E) : ℝ :=
  sSup (range fun m : M => f m - p ((m : E) - z))

/-- The infimum of the upper bounds on the new coordinate. -/
noncomputable def oneStepUpper {M : Submodule ℝ E} (f : M →ₗ[ℝ] ℝ) (p : E → ℝ) (z : E) : ℝ :=
  sInf (range fun m : M => p ((m : E) + z) - f m)

variable {M : Submodule ℝ E} {f : M →ₗ[ℝ] ℝ} {p : E → ℝ} {z : E}

private theorem oneStep_bound_compatible (hp : RealSublinear p) (hf : ∀ m : M, f m ≤ p (m : E))
    (u v : M) : f u - p ((u : E) - z) ≤ p ((v : E) + z) - f v := by
  have h : f u + f v ≤ p ((u : E) - z) + p ((v : E) + z) := by
    calc
      f u + f v = f (u + v) := (map_add f u v).symm
      _ ≤ p ((u : E) + (v : E)) := hf (u + v)
      _ = p (((u : E) - z) + ((v : E) + z)) := by congr 1; abel
      _ ≤ p ((u : E) - z) + p ((v : E) + z) := hp.subadditive _ _
  linarith

/-- The endpoint sets are nonempty and have the real bounds given in the text.

Math Workspace anchor: h-2a739cd75e57e61f
-/
theorem oneStep_bound_sets (hp : RealSublinear p) (hf : ∀ m : M, f m ≤ p (m : E)) (z : E) :
    let lower := range fun m : M => f m - p ((m : E) - z)
    let upper := range fun m : M => p ((m : E) + z) - f m
    lower.Nonempty ∧ p z ∈ upperBounds lower ∧ upper.Nonempty ∧ -p (-z) ∈ lowerBounds upper := by
  refine ⟨range_nonempty _, ?_, range_nonempty _, ?_⟩
  · rintro _ ⟨m, rfl⟩
    simpa only [Submodule.coe_zero, zero_add, map_zero, sub_zero] using
      (oneStep_bound_compatible (z := z) hp hf m 0)
  · rintro _ ⟨m, rfl⟩
    simpa only [Submodule.coe_zero, zero_sub, map_zero] using
      (oneStep_bound_compatible (z := z) hp hf 0 m)

theorem oneStepLower_le_upper (hp : RealSublinear p) (hf : ∀ m : M, f m ≤ p (m : E)) (z : E) :
    oneStepLower f p z ≤ oneStepUpper f p z := by
  unfold oneStepLower oneStepUpper
  apply le_csInf (range_nonempty _)
  rintro _ ⟨v, rfl⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨u, rfl⟩
  exact oneStep_bound_compatible hp hf u v

theorem oneStep_coordinate_control_iff (hp : RealSublinear p) (hf : ∀ m : M, f m ≤ p (m : E))
    (z : E) (c : ℝ) :
    (∀ (m : M) (t : ℝ), f m + t * c ≤ p ((m : E) + t • z)) ↔
      c ∈ Icc (oneStepLower f p z) (oneStepUpper f p z) := by
  constructor
  · intro h
    refine ⟨csSup_le (range_nonempty _) ?_, le_csInf (range_nonempty _) ?_⟩
    · rintro _ ⟨m, rfl⟩
      have hm := h m (-1)
      rw [neg_smul, one_smul, ← sub_eq_add_neg] at hm
      dsimp
      linarith
    · rintro _ ⟨m, rfl⟩
      have hm := h m 1
      rw [one_smul, one_mul] at hm
      dsimp
      linarith
  · intro hc m t
    obtain ⟨_, hlower, _, hupper⟩ := oneStep_bound_sets hp hf z
    have lower (u : M) : f u - p ((u : E) - z) ≤ c :=
      (le_csSup ⟨p z, hlower⟩ (mem_range_self u)).trans hc.1
    have upper (u : M) : c ≤ p ((u : E) + z) - f u :=
      hc.2.trans (csInf_le ⟨-p (-z), hupper⟩ (mem_range_self u))
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · let r := -t
      have hr : 0 < r := neg_pos.mpr ht
      have hm := lower (r⁻¹ • m)
      have hbound : f (r⁻¹ • m) - c ≤ p (((r⁻¹ • m : M) : E) - z) := by linarith
      calc
        f m + t * c = r * (f (r⁻¹ • m) - c) := by
          rw [map_smul, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
          simp only [r, neg_mul, sub_neg_eq_add]
        _ ≤ r * p (((r⁻¹ • m : M) : E) - z) := mul_le_mul_of_nonneg_left hbound hr.le
        _ = p ((m : E) + t • z) := by
          rw [← hp.hom_nonneg r hr.le, smul_sub, Submodule.coe_smul, smul_smul,
            mul_inv_cancel₀ hr.ne', one_smul]
          simp only [r, neg_smul, sub_neg_eq_add]
    · simpa only [zero_mul, add_zero, zero_smul] using hf m
    · have hm := upper (t⁻¹ • m)
      have hbound : f (t⁻¹ • m) + c ≤ p (((t⁻¹ • m : M) : E) + z) := by linarith
      calc
        f m + t * c = t * (f (t⁻¹ • m) + c) := by
          rw [map_smul, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
        _ ≤ t * p (((t⁻¹ • m : M) : E) + z) := mul_le_mul_of_nonneg_left hbound ht.le
        _ = p ((m : E) + t • z) := by
          rw [← hp.hom_nonneg t ht.le, smul_add, Submodule.coe_smul, smul_smul,
            mul_inv_cancel₀ ht.ne', one_smul]

/-- The closed endpoint interval parametrizes all dominated linear extensions.

Math Workspace anchor: h-2a739cd75e57e61f
-/
theorem controlledOneStepExtensions (hp : RealSublinear p) (hf : ∀ m : M, f m ≤ p (m : E))
    (hz : z ∉ M) (g : oneStepSubspace M z →ₗ[ℝ] ℝ) :
    ((∀ m : M, g (oneStepVector M z m 0) = f m) ∧ ∀ x, g x ≤ p (x : E)) ↔
      ∃ c ∈ Icc (oneStepLower f p z) (oneStepUpper f p z), g = oneStepLinearForm f z hz c := by
  constructor
  · rintro ⟨haxis, hpdom⟩
    let c := g (oneStepVector M z 0 1)
    have hform (m : M) (t : ℝ) : g (oneStepVector M z m t) = f m + t * c := by
      have hvec : oneStepVector M z m t = oneStepVector M z m 0 + t • oneStepVector M z 0 1 := by
        apply Subtype.ext
        simp [oneStepVector]
      rw [hvec, map_add, map_smul, haxis, smul_eq_mul]
    refine ⟨c, (oneStep_coordinate_control_iff hp hf z c).mp ?_, ?_⟩
    · intro m t
      rw [← hform]
      exact hpdom (oneStepVector M z m t)
    · ext x
      obtain ⟨m, t, rfl⟩ := exists_oneStepVector x
      rw [hform, oneStepLinearForm_apply]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun m => ?_, fun x => ?_⟩
    · simp only [oneStepLinearForm_apply, zero_mul, add_zero]
    · obtain ⟨m, t, rfl⟩ := exists_oneStepVector x
      rw [oneStepLinearForm_apply]
      exact (oneStep_coordinate_control_iff hp hf z c).mpr hc m t

/-- Choosing the midpoint of the interval gives a dominated one-step extension. -/
theorem midpoint_controlledOneStep (hp : RealSublinear p) (hf : ∀ m : M, f m ≤ p (m : E))
    (hz : z ∉ M) :
    let c := (oneStepLower f p z + oneStepUpper f p z) / 2
    let g := oneStepLinearForm f z hz c
    (∀ m : M, g (oneStepVector M z m 0) = f m) ∧ ∀ x, g x ≤ p (x : E) := by
  dsimp only
  have hend := oneStepLower_le_upper hp hf z
  exact (controlledOneStepExtensions hp hf hz _).mpr ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

end OneStep

section Plane

/-- The horizontal axis in the real plane. -/
def horizontalAxis : Submodule ℝ (ℝ × ℝ) := (LinearMap.snd ℝ ℝ ℝ).ker

private def horizontalPoint (s : ℝ) : horizontalAxis := ⟨(s, 0), rfl⟩

private theorem horizontalPoint_eq (m : horizontalAxis) : horizontalPoint m.val.1 = m := by
  have hm : m.val.2 = 0 := m.property
  exact Subtype.ext (Prod.ext rfl hm.symm)

/-- The linear functional of slope `a` on the horizontal axis. -/
noncomputable def horizontalForm (a : ℝ) : horizontalAxis →ₗ[ℝ] ℝ :=
  a • (LinearMap.fst ℝ ℝ ℝ).comp horizontalAxis.subtype

/-- The linear functional `(s,t) ↦ a*s + c*t` on the plane. -/
noncomputable def planeForm (a c : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + c • LinearMap.snd ℝ ℝ ℝ

theorem planeForm_apply (a c s t : ℝ) : planeForm a c (s, t) = a * s + c * t := rfl

/-- The unit vector in the new direction for the horizontal axis. -/
def planeVertical : ℝ × ℝ := (0, 1)

private theorem planeForm_of_axis {a : ℝ} (F : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ s : ℝ, F (s, 0) = a * s) : F = planeForm a (F planeVertical) := by
  apply LinearMap.ext
  rintro ⟨s, t⟩
  have hcoord : (s, t) = (s, 0) + t • planeVertical := by
    apply Prod.ext <;> simp [planeVertical, smul_eq_mul]
  rw [planeForm_apply]
  conv_lhs => rw [hcoord, map_add, map_smul, h, smul_eq_mul]
  exact congrArg (a * s + ·) (mul_comm _ _)

private theorem plane_lower_gap (p : ℝ × ℝ → ℝ) (a : ℝ) (m : horizontalAxis) :
    horizontalForm a m - p ((m : ℝ × ℝ) - planeVertical) =
      a * m.val.1 - p (m.val.1, -1) := by
  conv_lhs => rw [← horizontalPoint_eq m]
  change a * m.val.1 - p (m.val.1 - 0, 0 - 1) = _
  rw [sub_zero, zero_sub]

private theorem plane_upper_gap (p : ℝ × ℝ → ℝ) (a : ℝ) (m : horizontalAxis) :
    p ((m : ℝ × ℝ) + planeVertical) - horizontalForm a m =
      p (m.val.1, 1) - a * m.val.1 := by
  conv_lhs => rw [← horizontalPoint_eq m]
  change p (m.val.1 + 0, 0 + 1) - a * m.val.1 = _
  rw [add_zero, zero_add]

private theorem planeForm_dominated_iff {p : ℝ × ℝ → ℝ} (hp : RealSublinear p)
    {a : ℝ} (hf : ∀ m : horizontalAxis, horizontalForm a m ≤ p (m : ℝ × ℝ)) (c : ℝ) :
    (∀ x, planeForm a c x ≤ p x) ↔
      c ∈ Icc (oneStepLower (horizontalForm a) p planeVertical)
        (oneStepUpper (horizontalForm a) p planeVertical) := by
  rw [← oneStep_coordinate_control_iff hp hf]
  constructor
  · intro h m t
    rw [← horizontalPoint_eq m]
    simpa [horizontalPoint, horizontalForm, planeVertical, planeForm_apply, smul_eq_mul, mul_comm]
      using h (m.val.1, t)
  · rintro h ⟨s, t⟩
    simpa [horizontalPoint, horizontalForm, planeVertical, planeForm_apply, smul_eq_mul, mul_comm]
      using h (horizontalPoint s) t

/-- The asymmetric control in Example 4.3. -/
noncomputable def asymmetricControl (x : ℝ × ℝ) : ℝ := 2 * x.2 + |x.1 - x.2| + |x.2|

theorem asymmetricControl_sublinear : RealSublinear asymmetricControl := by
  constructor
  · rintro ⟨s, t⟩ ⟨u, v⟩
    change 2 * (t + v) + |s + u - (t + v)| + |t + v| ≤
      (2 * t + |s - t| + |t|) + (2 * v + |u - v| + |v|)
    rw [show s + u - (t + v) = (s - t) + (u - v) by ring]
    linarith [abs_add_le (s - t) (u - v), abs_add_le t v]
  · rintro r hr ⟨s, t⟩
    change 2 * (r * t) + |r * s - r * t| + |r * t| = r * (2 * t + |s - t| + |t|)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hr]
    ring

theorem asymmetricControl_axis (s : ℝ) : asymmetricControl (s, 0) = |s| := by
  simp [asymmetricControl]

private theorem asymmetricControl_dominates_axis (m : horizontalAxis) :
    horizontalForm 1 m ≤ asymmetricControl (m : ℝ × ℝ) := by
  rw [← horizontalPoint_eq m]
  change 1 * m.val.1 ≤ asymmetricControl (m.val.1, 0)
  rw [one_mul, asymmetricControl_axis]
  exact le_abs_self _

theorem asymmetricControl_shift_gaps (s : ℝ) :
    asymmetricControl (s, 1) - s = 3 + |s - 1| - s ∧
      s - asymmetricControl (s, -1) = s + 1 - |s + 1| := by
  constructor <;> norm_num [asymmetricControl] <;> ring

theorem asymmetricControl_shift_bounds (s : ℝ) :
    2 ≤ asymmetricControl (s, 1) - s ∧ s - asymmetricControl (s, -1) ≤ 0 ∧
      (1 ≤ s → asymmetricControl (s, 1) - s = 2) ∧
      (-1 ≤ s → s - asymmetricControl (s, -1) = 0) := by
  obtain ⟨hup, hlo⟩ := asymmetricControl_shift_gaps s
  rw [hup, hlo]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · linarith [le_abs_self (s - 1)]
  · linarith [le_abs_self (s + 1)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [abs_of_nonneg (show 0 ≤ s + 1 by linarith)]
    ring

/-- Both endpoints are attained, with extremizers on the horizontal axis.

Math Workspace anchor: h-de0404c74572d8bb
-/
theorem asymmetricControl_endpoints :
    oneStepLower (horizontalForm 1) asymmetricControl planeVertical = 0 ∧
      oneStepUpper (horizontalForm 1) asymmetricControl planeVertical = 2 := by
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨horizontalPoint 0, ?_⟩, ?_⟩
    · dsimp only
      rw [plane_lower_gap, one_mul]
      exact (asymmetricControl_shift_bounds 0).2.2.2 (by norm_num)
    · rintro _ ⟨m, rfl⟩
      dsimp only
      rw [plane_lower_gap, one_mul]
      exact (asymmetricControl_shift_bounds m.val.1).2.1
  · apply IsLeast.csInf_eq
    refine ⟨⟨horizontalPoint 1, ?_⟩, ?_⟩
    · dsimp only
      rw [plane_upper_gap, one_mul]
      exact (asymmetricControl_shift_bounds 1).2.2.1 le_rfl
    · rintro _ ⟨m, rfl⟩
      dsimp only
      rw [plane_upper_gap, one_mul]
      exact (asymmetricControl_shift_bounds m.val.1).1

/-- The dominated extensions of `(s,0) ↦ s` have coefficient in `[0,2]`.

Math Workspace anchor: h-de0404c74572d8bb
-/
theorem controlledAsymmetricExtensions (F : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    ((∀ s : ℝ, F (s, 0) = s) ∧ ∀ x, F x ≤ asymmetricControl x) ↔
      ∃ c ∈ Icc (0 : ℝ) 2, F = planeForm 1 c := by
  have hclass (c : ℝ) : (∀ x, planeForm 1 c x ≤ asymmetricControl x) ↔ c ∈ Icc (0 : ℝ) 2 := by
    rw [planeForm_dominated_iff asymmetricControl_sublinear asymmetricControl_dominates_axis,
      asymmetricControl_endpoints.1, asymmetricControl_endpoints.2]
  constructor
  · rintro ⟨haxis, hdom⟩
    have hF := planeForm_of_axis (a := 1) F (by simpa only [one_mul] using haxis)
    rw [hF] at hdom
    exact ⟨F planeVertical, (hclass _).mp hdom, hF⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun s => by simp only [planeForm_apply, one_mul, mul_zero, add_zero], (hclass _).mpr hc⟩

theorem asymmetricControl_vertical_test (c : ℝ) :
    (planeForm 1 c (0, 1) ≤ asymmetricControl (0, 1) ∧
      planeForm 1 c (0, -1) ≤ asymmetricControl (0, -1)) ↔ c ∈ Icc (0 : ℝ) 4 := by
  norm_num [planeForm_apply, asymmetricControl, mem_Icc, and_comm]

theorem asymmetricControl_negative_value : asymmetricControl (-1, -1) = -1 := by
  norm_num [asymmetricControl]

theorem asymmetricControl_no_abs_control (F : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    ¬ ∀ x, |F x| ≤ asymmetricControl x := by
  intro h
  have hneg := (abs_nonneg _).trans (h (-1, -1))
  rw [asymmetricControl_negative_value] at hneg
  norm_num at hneg

/-- The maximum of the three linear functions in Exercise 4.1. -/
noncomputable def maximumPlaneControl (x : ℝ × ℝ) : ℝ := max (x.1 + x.2) (max (x.1 - x.2) (-x.1))

private theorem maximumPlaneControl_components (s t : ℝ) :
    s + t ≤ maximumPlaneControl (s, t) ∧ s - t ≤ maximumPlaneControl (s, t) ∧
      -s ≤ maximumPlaneControl (s, t) :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem maximumPlaneControl_sublinear : RealSublinear maximumPlaneControl := by
  constructor
  · rintro ⟨s, t⟩ ⟨u, v⟩
    obtain ⟨h₁, h₂, h₃⟩ := maximumPlaneControl_components s t
    obtain ⟨h₄, h₅, h₆⟩ := maximumPlaneControl_components u v
    change max (s + u + (t + v)) (max (s + u - (t + v)) (-(s + u))) ≤
      maximumPlaneControl (s, t) + maximumPlaneControl (u, v)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · rintro r hr ⟨s, t⟩
    change max (r * s + r * t) (max (r * s - r * t) (-(r * s))) =
      r * max (s + t) (max (s - t) (-s))
    rw [mul_max_of_nonneg _ _ hr, mul_max_of_nonneg _ _ hr, mul_add, mul_sub, mul_neg]

theorem maximumPlaneControl_axis (s : ℝ) : maximumPlaneControl (s, 0) = |s| := by
  change max (s + 0) (max (s - 0) (-s)) = _
  rw [add_zero, sub_zero, ← max_assoc, max_self, abs_eq_max_neg]

theorem maximumPlaneControl_axis_iff (a : ℝ) :
    (∀ m : horizontalAxis, horizontalForm a m ≤ maximumPlaneControl (m : ℝ × ℝ)) ↔
      a ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · intro h
    have hp : a * 1 ≤ maximumPlaneControl (1, 0) := h (horizontalPoint 1)
    have hn : a * (-1) ≤ maximumPlaneControl (-1, 0) := h (horizontalPoint (-1))
    rw [maximumPlaneControl_axis] at hp hn
    norm_num at hp hn
    exact ⟨by linarith, hp⟩
  · intro ha m
    rw [← horizontalPoint_eq m]
    change a * m.val.1 ≤ maximumPlaneControl (m.val.1, 0)
    rw [maximumPlaneControl_axis]
    calc
      a * m.val.1 ≤ |a * m.val.1| := le_abs_self _
      _ = |a| * |m.val.1| := abs_mul _ _
      _ ≤ |m.val.1| := mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ha)

theorem maximumPlaneControl_shifts (s : ℝ) :
    maximumPlaneControl (s, 1) = max (s + 1) (-s) ∧
      maximumPlaneControl (s, -1) = max (s + 1) (-s) := by
  have hs : s - 1 ≤ s + 1 := by linarith
  change max (s + 1) (max (s - 1) (-s)) = _ ∧ max (s + -1) (max (s - -1) (-s)) = _
  constructor
  · rw [← max_assoc, max_eq_left hs]
  · rw [sub_neg_eq_add, ← sub_eq_add_neg, ← max_assoc, max_eq_right hs]

theorem maximumPlaneControl_gap_left (a s : ℝ) (hs : s ≤ -(1 / 2)) :
    maximumPlaneControl (s, 1) - a * s = (-1 - a) * s := by
  rw [(maximumPlaneControl_shifts s).1, max_eq_right (show s + 1 ≤ -s by linarith)]
  ring

theorem maximumPlaneControl_gap_right (a s : ℝ) (hs : -(1 / 2) ≤ s) :
    maximumPlaneControl (s, 1) - a * s = (1 - a) * s + 1 := by
  rw [(maximumPlaneControl_shifts s).1, max_eq_left (show -s ≤ s + 1 by linarith)]
  ring

/-- The upper gap has its minimum at the intersection of its two affine pieces.

Math Workspace anchor: h-a108bd92f57eeeb2
-/
theorem maximumPlaneControl_gap_min {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    (∀ s : ℝ, (1 + a) / 2 ≤ maximumPlaneControl (s, 1) - a * s) ∧
      maximumPlaneControl (-(1 / 2), 1) - a * (-(1 / 2)) = (1 + a) / 2 := by
  obtain ⟨hal, hau⟩ := ha
  constructor
  · intro s
    rcases le_total s (-(1 / 2)) with hs | hs
    · rw [maximumPlaneControl_gap_left a s hs]
      calc
        (1 + a) / 2 = (-1 - a) * (-(1 / 2)) := by ring
        _ ≤ (-1 - a) * s := mul_le_mul_of_nonpos_left hs (by linarith)
    · rw [maximumPlaneControl_gap_right a s hs]
      calc
        (1 + a) / 2 = (1 - a) * (-(1 / 2)) + 1 := by ring
        _ ≤ (1 - a) * s + 1 := add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hau)) le_rfl
  · rw [maximumPlaneControl_gap_left a _ le_rfl]
    ring

theorem maximumPlaneControl_endpoints {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    oneStepLower (horizontalForm a) maximumPlaneControl planeVertical = -((1 + a) / 2) ∧
      oneStepUpper (horizontalForm a) maximumPlaneControl planeVertical = (1 + a) / 2 := by
  obtain ⟨hmin, hattain⟩ := maximumPlaneControl_gap_min ha
  have hshift (s : ℝ) : maximumPlaneControl (s, -1) = maximumPlaneControl (s, 1) :=
    (maximumPlaneControl_shifts s).2.trans (maximumPlaneControl_shifts s).1.symm
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨horizontalPoint (-(1 / 2)), ?_⟩, ?_⟩
    · dsimp only
      rw [plane_lower_gap]
      change a * (-(1 / 2)) - maximumPlaneControl (-(1 / 2), -1) = _
      rw [hshift]
      linarith
    · rintro _ ⟨m, rfl⟩
      dsimp only
      rw [plane_lower_gap, hshift]
      linarith [hmin m.val.1]
  · apply IsLeast.csInf_eq
    refine ⟨⟨horizontalPoint (-(1 / 2)), ?_⟩, ?_⟩
    · dsimp only
      rw [plane_upper_gap]
      exact hattain
    · rintro _ ⟨m, rfl⟩
      dsimp only
      rw [plane_upper_gap]
      exact hmin m.val.1

/-- The full region of coefficients for the controlled linear forms.

Math Workspace anchor: h-683b6716a68eb70b
-/
theorem maximumPlaneControl_coefficients (a c : ℝ) :
    (∀ x, planeForm a c x ≤ maximumPlaneControl x) ↔
      a ∈ Icc (-1 : ℝ) 1 ∧ c ∈ Icc (-((1 + a) / 2)) ((1 + a) / 2) := by
  have hcriterion (ha : a ∈ Icc (-1 : ℝ) 1) :
      (∀ x, planeForm a c x ≤ maximumPlaneControl x) ↔ c ∈ Icc (-((1 + a) / 2)) ((1 + a) / 2) := by
    rw [planeForm_dominated_iff maximumPlaneControl_sublinear ((maximumPlaneControl_axis_iff a).mpr ha),
      (maximumPlaneControl_endpoints ha).1, (maximumPlaneControl_endpoints ha).2]
  constructor
  · intro h
    have ha : a ∈ Icc (-1 : ℝ) 1 := (maximumPlaneControl_axis_iff a).mp fun m => by
      rw [← horizontalPoint_eq m]
      change a * m.val.1 ≤ maximumPlaneControl (m.val.1, 0)
      simpa only [planeForm_apply, mul_zero, add_zero] using h (m.val.1, 0)
    exact ⟨ha, (hcriterion ha).mp h⟩
  · rintro ⟨ha, hc⟩
    exact (hcriterion ha).mpr hc

theorem controlledMaximumPlaneExtensions (a : ℝ) (F : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    ((∀ s : ℝ, F (s, 0) = a * s) ∧ ∀ x, F x ≤ maximumPlaneControl x) ↔
      a ∈ Icc (-1 : ℝ) 1 ∧ ∃ c ∈ Icc (-((1 + a) / 2)) ((1 + a) / 2), F = planeForm a c := by
  constructor
  · rintro ⟨haxis, hdom⟩
    have hF := planeForm_of_axis F haxis
    rw [hF] at hdom
    obtain ⟨ha, hc⟩ := (maximumPlaneControl_coefficients a (F planeVertical)).mp hdom
    exact ⟨ha, F planeVertical, hc, hF⟩
  · rintro ⟨ha, c, hc, rfl⟩
    exact ⟨fun s => by simp only [planeForm_apply, mul_zero, add_zero],
      (maximumPlaneControl_coefficients a c).mpr ⟨ha, hc⟩⟩

theorem controlledMaximumPlaneAtNegOne (F : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    ((∀ s : ℝ, F (s, 0) = -1 * s) ∧ ∀ x, F x ≤ maximumPlaneControl x) ↔ F = planeForm (-1) 0 := by
  rw [controlledMaximumPlaneExtensions]
  norm_num [Icc_self]

/-- Uniqueness of the actual controlled linear extension occurs exactly at `a = -1`.

Math Workspace anchor: h-a108bd92f57eeeb2
-/
theorem controlledMaximumPlaneExtension_unique_iff (a : ℝ) :
    (∃! F : (ℝ × ℝ) →ₗ[ℝ] ℝ, (∀ s : ℝ, F (s, 0) = a * s) ∧
      ∀ x, F x ≤ maximumPlaneControl x) ↔ a = -1 := by
  constructor
  · rintro ⟨F, hF, huniq⟩
    have ha := ((controlledMaximumPlaneExtensions a F).mp hF).1
    let d := (1 + a) / 2
    have hd : 0 ≤ d := by
      dsimp [d]
      linarith [ha.1]
    have hinterval : -d ≤ d := by linarith
    have hend (c : ℝ) (hc : c ∈ Icc (-d) d) : planeForm a c = F := by
      exact huniq _ ((controlledMaximumPlaneExtensions a (planeForm a c)).mpr ⟨ha, c, hc, rfl⟩)
    have heval := LinearMap.congr_fun ((hend (-d) ⟨le_rfl, hinterval⟩).trans
      (hend d ⟨hinterval, le_rfl⟩).symm) ((0, 1) : ℝ × ℝ)
    have heq : -d = d := by simpa only [planeForm_apply, mul_zero, mul_one, zero_add] using heval
    dsimp [d] at heq
    linarith
  · rintro rfl
    exact ⟨planeForm (-1) 0, (controlledMaximumPlaneAtNegOne _).mpr rfl,
      fun F hF => (controlledMaximumPlaneAtNegOne F).mp hF⟩

end Plane

end MathLibrary.FunctionalAnalysis
