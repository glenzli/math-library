import Mathlib.Data.ZMod.Basic
import MathLibrary.AlgebraicTopology.TorusFundamentalGroup

namespace MathLibrary.AlgebraicTopology

open unitInterval

noncomputable section

private theorem full_turn_ne_zero : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero

/-- A positive power map on the unit circle is a covering map. -/
theorem circle_power_cover (m : ℕ) [NeZero m] : IsCoveringMap (fun z : Circle => z ^ m) :=
  (Circle.isQuotientCoveringMap_npow m).isCoveringMap

/-- The fibre point with angle `2π j / m`, using an integer representative. -/
def circle_power_fibre_point (m : ℕ) [NeZero m] (j : ℤ) : {z : Circle // z ^ m = 1} :=
  ⟨Circle.exp ((2 * Real.pi) * ((j : ℝ) / m)), by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [← Circle.exp_natCast_mul, Circle.exp_eq_one]
    refine ⟨j, ?_⟩
    field_simp [hm]⟩

/-- Two integer labels give the same fibre point exactly when they agree modulo `m`. -/
theorem circle_power_fibre_point_eq_iff (m : ℕ) [NeZero m] (a b : ℤ) :
    circle_power_fibre_point m a = circle_power_fibre_point m b ↔ (a : ZMod m) = b := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [Subtype.ext_iff]
  change Circle.exp ((2 * Real.pi) * ((a : ℝ) / m)) =
    Circle.exp ((2 * Real.pi) * ((b : ℝ) / m)) ↔ _
  rw [Circle.exp_eq_exp, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨n, hn⟩
    have h_ratio : (a : ℝ) / m = (b : ℝ) / m + n := by
      apply mul_left_cancel₀ full_turn_ne_zero
      rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ)]
      exact hn
    refine ⟨-n, Int.cast_injective (α := ℝ) ?_⟩
    push_cast
    field_simp [hm] at h_ratio
    linarith only [h_ratio]
  · rintro ⟨n, hn⟩
    have h_sub : (b : ℝ) - (a : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast hn
    have h_ratio : (a : ℝ) / m = (b : ℝ) / m + ((-n : ℤ) : ℝ) := by
      push_cast
      field_simp [hm]
      linarith only [h_sub]
    exact ⟨-n, by rw [h_ratio]; ring⟩

private theorem circle_power_fibre_point_surjective (m : ℕ) [NeZero m] :
    Function.Surjective (circle_power_fibre_point m) := by
  intro z
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h_period : Circle.exp ((m : ℝ) * Complex.arg (z : Circle)) = 1 := by
    rw [Circle.exp_natCast_mul, Circle.exp_arg]
    exact z.property
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.mp h_period
  have h_arg : (2 * Real.pi) * ((j : ℝ) / m) = Complex.arg (z : Circle) := by
    field_simp [hm]
    linarith only [hj]
  refine ⟨j, Subtype.ext ?_⟩
  change Circle.exp ((2 * Real.pi) * ((j : ℝ) / m)) = z
  rw [h_arg, Circle.exp_arg]

/-- The fibre above the identity of the power cover is labelled by `ℤ/m`. -/
def circle_power_fibre_equiv (m : ℕ) [NeZero m] : ZMod m ≃ {z : Circle // z ^ m = 1} :=
  Equiv.ofBijective (fun a => circle_power_fibre_point m (a.val : ℤ)) (by
    constructor
    · intro a b hab
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        (circle_power_fibre_point_eq_iff m (a.val : ℤ) (b.val : ℤ)).mp hab
    · intro z
      obtain ⟨j, rfl⟩ := circle_power_fibre_point_surjective m z
      refine ⟨(j : ZMod m), (circle_power_fibre_point_eq_iff m _ _).mpr ?_⟩
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val])

theorem circle_power_fibre_equiv_intCast (m : ℕ) [NeZero m] (j : ℤ) :
    circle_power_fibre_equiv m (j : ZMod m) = circle_power_fibre_point m j := by
  apply (circle_power_fibre_point_eq_iff m _ _).mpr
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

private def standard_angle (k : ℤ) : C(I, ℝ) :=
  ⟨fun t => (2 * Real.pi) * ((k : ℝ) * (t : ℝ)), by fun_prop⟩

/-- The standard loop of counterclockwise degree `k`. -/
def circle_standard_loop (k : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp (standard_angle k t)
  continuous_toFun := Circle.exp.continuous.comp (standard_angle k).continuous
  source' := by
    change Circle.exp ((2 * Real.pi) * ((k : ℝ) * 0)) = 1
    simp
  target' := by
    change Circle.exp ((2 * Real.pi) * ((k : ℝ) * 1)) = 1
    exact Circle.exp_eq_one.mpr ⟨k, by ring⟩

theorem circle_standard_loop_apply (k : ℤ) (t : I) :
    circle_standard_loop k t = Circle.exp ((2 * Real.pi) * ((k : ℝ) * (t : ℝ))) := rfl

/-- Chapter 3 takes positive degree to be counterclockwise around the unit circle. -/
def circle_counterclockwise_degree (p : Path (1 : Circle) 1) : ℤ :=
  -(circle_fundamental_group (based_loop_class p)).toAdd

theorem circle_standard_loop_degree (k : ℤ) :
    circle_counterclockwise_degree (circle_standard_loop k) = k := by
  have h_lift : standard_angle k = Circle.isCoveringMap_exp.liftPath
      (circle_standard_loop k).toContinuousMap 0
      ((circle_standard_loop k).source.trans Circle.exp_zero.symm) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    refine ⟨rfl, ?_⟩
    change (2 * Real.pi) * ((k : ℝ) * 0) = 0
    ring
  have h_endpoint := circle_fundamental_group_lift_endpoint (circle_standard_loop k)
  rw [← h_lift] at h_endpoint
  unfold circle_counterclockwise_degree
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_neg]
  apply mul_right_cancel₀ full_turn_ne_zero
  calc
    _ = ((circle_fundamental_group (based_loop_class (circle_standard_loop k))).toAdd : ℝ) *
        (-(2 * Real.pi)) := by ring
    _ = standard_angle k 1 := h_endpoint.symm
    _ = (k : ℝ) * (2 * Real.pi) := by
      change (2 * Real.pi) * ((k : ℝ) * 1) = _
      ring

/-- The lift of the standard loop under the power cover has the angle in the textbook solution. -/
theorem circle_power_lift_standard (m : ℕ) [NeZero m] (j k : ℤ) (t : I) :
    (circle_power_cover m).liftPath (circle_standard_loop k).toContinuousMap
      (circle_power_fibre_equiv m (j : ZMod m))
      ((circle_standard_loop k).source.trans (circle_power_fibre_equiv m (j : ZMod m)).property.symm)
      t = Circle.exp ((2 * Real.pi) * (((j : ℝ) + (k : ℝ) * (t : ℝ)) / m)) := by
  let L : C(I, Circle) :=
    ⟨fun s => Circle.exp ((2 * Real.pi) * (((j : ℝ) + (k : ℝ) * (s : ℝ)) / m)), by fun_prop⟩
  have h_lift : L = (circle_power_cover m).liftPath (circle_standard_loop k).toContinuousMap
      (circle_power_fibre_equiv m (j : ZMod m))
      ((circle_standard_loop k).source.trans (circle_power_fibre_equiv m (j : ZMod m)).property.symm) := by
    apply ((circle_power_cover m).eq_liftPath_iff' _).mpr
    constructor
    · funext s
      have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
      change Circle.exp ((2 * Real.pi) * (((j : ℝ) + (k : ℝ) * (s : ℝ)) / m)) ^ m =
        Circle.exp ((2 * Real.pi) * ((k : ℝ) * (s : ℝ)))
      rw [← Circle.exp_natCast_mul]
      have h_angle : (m : ℝ) * ((2 * Real.pi) * (((j : ℝ) + (k : ℝ) * (s : ℝ)) / m)) =
          (j : ℝ) * (2 * Real.pi) + (2 * Real.pi) * ((k : ℝ) * (s : ℝ)) := by
        field_simp [hm]
      rw [h_angle, Circle.exp_add, Circle.exp_eq_one.mpr ⟨j, rfl⟩, one_mul]
    · change L 0 = (circle_power_fibre_equiv m (j : ZMod m) : Circle)
      rw [circle_power_fibre_equiv_intCast]
      change Circle.exp ((2 * Real.pi) * (((j : ℝ) + (k : ℝ) * 0) / m)) =
        Circle.exp ((2 * Real.pi) * ((j : ℝ) / m))
      simp only [mul_zero, add_zero]
  exact (DFunLike.congr_fun h_lift t).symm

/-- Math Workspace anchor: h-bcd5c4c564cd870e. The monodromy of a loop adds its
counterclockwise degree modulo `m`. -/
theorem circle_power_monodromy (m : ℕ) [NeZero m] (j : ZMod m) (p : Path (1 : Circle) 1) :
    (circle_power_cover m).monodromy (.mk p) (circle_power_fibre_equiv m j) =
      circle_power_fibre_equiv m (j + (circle_counterclockwise_degree p : ZMod m)) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
  let k := circle_counterclockwise_degree p
  have h_degree : circle_counterclockwise_degree p = circle_counterclockwise_degree
      (circle_standard_loop k) := (circle_standard_loop_degree k).symm
  have h_winding : circle_fundamental_group (based_loop_class p) =
      circle_fundamental_group (based_loop_class (circle_standard_loop k)) :=
    congrArg (Multiplicative.ofAdd : ℤ → Multiplicative ℤ) (neg_injective h_degree)
  have h_class : Path.Homotopic.Quotient.mk p = .mk (circle_standard_loop k) :=
    congrArg (fun a => FundamentalGroup.toPath a.unop) (circle_fundamental_group.injective h_winding)
  change (circle_power_cover m).monodromy (.mk p) (circle_power_fibre_equiv m (j : ZMod m)) =
    circle_power_fibre_equiv m ((j : ZMod m) + (k : ZMod m))
  rw [h_class]
  apply Subtype.ext
  change (circle_power_cover m).liftPath (circle_standard_loop k).toContinuousMap
    (circle_power_fibre_equiv m (j : ZMod m))
    ((circle_standard_loop k).source.trans (circle_power_fibre_equiv m (j : ZMod m)).property.symm)
    1 = _
  rw [circle_power_lift_standard, ← Int.cast_add, circle_power_fibre_equiv_intCast]
  change Circle.exp ((2 * Real.pi) * (((j : ℝ) + (k : ℝ) * 1) / m)) =
    Circle.exp ((2 * Real.pi) * (((j + k : ℤ) : ℝ) / m))
  simp only [mul_one, Int.cast_add]

end

end MathLibrary.AlgebraicTopology
