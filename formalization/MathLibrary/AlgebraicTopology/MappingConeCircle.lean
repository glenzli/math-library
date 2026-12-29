import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

namespace MathLibrary.AlgebraicTopology

open Topology unitInterval

noncomputable section

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

/-- The bottom of the cylinder is attached along `f` and its top is attached to an apex. -/
inductive MappingConeGlue (f : C(X, Y)) :
    (X × I ⊕ Y ⊕ PUnit.{1}) → (X × I ⊕ Y ⊕ PUnit.{1}) → Prop
  | bottom (x : X) : MappingConeGlue f (.inl (x, 0)) (.inr (.inl (f x)))
  | top (x : X) : MappingConeGlue f (.inl (x, 1)) (.inr (.inr PUnit.unit))

/-- The mapping cone with the quotient topology of the three summands. -/
abbrev MappingCone (f : C(X, Y)) := Quot (MappingConeGlue f)

namespace MappingCone

variable (f : C(X, Y))

def quotient_map : C(X × I ⊕ Y ⊕ PUnit.{1}, MappingCone f) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem quotient_map_isQuotientMap : IsQuotientMap (quotient_map f) :=
  isQuotientMap_quot_mk

def line : C(X × I, MappingCone f) :=
  (quotient_map f).comp ⟨Sum.inl, continuous_inl⟩

def base : C(Y, MappingCone f) :=
  (quotient_map f).comp ⟨Sum.inr ∘ Sum.inl, continuous_inr.comp continuous_inl⟩

def apex : MappingCone f := quotient_map f (.inr (.inr PUnit.unit))

@[simp] theorem line_zero (x : X) : line f (x, 0) = base f (f x) :=
  Quot.sound (MappingConeGlue.bottom x)

@[simp] theorem line_one (x : X) : line f (x, 1) = apex f :=
  Quot.sound (MappingConeGlue.top x)

/-- A compatible map on the base and nullhomotopy descend to the cone. -/
def lift (h : C(Y, T)) (b : T) (H : (h.comp f).Homotopy (ContinuousMap.const X b)) :
    C(MappingCone f, T) := by
  let branch : X × I ⊕ Y ⊕ PUnit.{1} → T :=
    Sum.elim (fun p => H (p.2, p.1)) (Sum.elim h (fun _ => b))
  let respects : ∀ a c, MappingConeGlue f a c → branch a = branch c := by
    intro a c glued
    cases glued with
    | bottom x => exact H.map_zero_left x
    | top x => exact H.map_one_left x
  have continuous_branch : Continuous branch :=
    continuous_sum_dom.mpr ⟨H.toContinuousMap.continuous.comp continuous_swap,
      continuous_sum_dom.mpr ⟨h.continuous, continuous_const⟩⟩
  exact ⟨Quot.lift branch respects, continuous_quot_lift respects continuous_branch⟩

/-- Restrict a map from the cone to its cylinder summand. -/
def induced_homotopy (g : C(MappingCone f, T)) :
    ((g.comp (base f)).comp f).Homotopy (ContinuousMap.const X (g (apex f))) where
  toFun p := g (line f (p.2, p.1))
  continuous_toFun := g.continuous.comp ((line f).continuous.comp continuous_swap)
  map_zero_left x := congrArg g (line_zero f x)
  map_one_left x := congrArg g (line_one f x)

/-- Math Workspace anchor: h-2c5f3ee2311d7895. The base map, apex value, and compatible
homotopy determine a unique continuous map on the mapping cone. -/
theorem existsUnique_lift (h : C(Y, T)) (b : T)
    (H : (h.comp f).Homotopy (ContinuousMap.const X b)) :
    ∃! g : C(MappingCone f, T),
      (∀ y, g (base f y) = h y) ∧ g (apex f) = b ∧ ∀ x t, g (line f (x, t)) = H (t, x) := by
  refine ⟨lift f h b H, ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩, ?_⟩
  intro g hg
  apply ContinuousMap.ext
  intro p
  refine Quot.inductionOn p ?_
  rintro (⟨x, t⟩ | y | u)
  · exact hg.2.2 x t
  · exact hg.1 y
  · cases u
    exact hg.2.1

/-- With empty source, the cone is the disjoint union of the target and the apex. -/
def empty_source_homeomorph [IsEmpty X] : MappingCone f ≃ₜ Y ⊕ PUnit.{1} := by
  let h : C(Y, Y ⊕ PUnit.{1}) := ⟨Sum.inl, continuous_inl⟩
  let H : (h.comp f).Homotopy (ContinuousMap.const X (.inr PUnit.unit)) :=
    { toFun := fun _ => .inr PUnit.unit
      continuous_toFun := continuous_const
      map_zero_left := fun x => isEmptyElim x
      map_one_left := fun _ => rfl }
  let collapse := lift f h (.inr PUnit.unit) H
  let introduce : C(Y ⊕ PUnit.{1}, MappingCone f) :=
    ⟨Sum.elim (base f) (fun _ => apex f),
      continuous_sum_dom.mpr ⟨(base f).continuous, continuous_const⟩⟩
  refine
    { toFun := collapse
      invFun := introduce
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := collapse.continuous
      continuous_invFun := introduce.continuous }
  · intro z
    refine Quot.inductionOn z ?_
    rintro (⟨x, _⟩ | y | u)
    · exact isEmptyElim x
    · rfl
    · cases u
      rfl
  · rintro (y | u)
    · rfl
    · cases u
      rfl

namespace TwoPoints

/-- The constant map from two discrete points to a singleton. -/
def attaching_map : C(Bool, PUnit.{1}) := ContinuousMap.const Bool PUnit.unit

private def direction (side : Bool) : ℝ := if side then 1 else -1

/-- The upper semicircle for `true` and the lower semicircle for `false`. -/
def half_circle (t : I) (side : Bool) : Circle :=
  Circle.exp (direction side * (Real.pi * (t : ℝ)))

theorem half_circle_re (t : I) (side : Bool) :
    (half_circle t side : ℂ).re = Real.cos (Real.pi * (t : ℝ)) := by
  rw [half_circle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  cases side <;> simp [direction]

theorem half_circle_im (t : I) (side : Bool) :
    (half_circle t side : ℂ).im =
      if side then Real.sin (Real.pi * (t : ℝ)) else -Real.sin (Real.pi * (t : ℝ)) := by
  rw [half_circle, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  cases side <;> simp [direction]

private theorem continuous_half_circle : Continuous (fun p : I × Bool => half_circle p.1 p.2) := by
  have continuous_direction : Continuous direction := continuous_of_discreteTopology
  exact Circle.exp.continuous.comp ((continuous_direction.comp continuous_snd).mul
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))

private def west : Circle := Circle.exp Real.pi

private theorem west_coe : (west : ℂ) = -1 := Complex.exp_pi_mul_I

private theorem half_circle_zero (side : Bool) : half_circle 0 side = 1 := by
  simp [half_circle]

private theorem half_circle_one (side : Bool) : half_circle 1 side = west := by
  apply Circle.ext
  apply Complex.ext
  · rw [half_circle_re, west_coe]
    simp
  · rw [half_circle_im, west_coe]
    cases side <;> simp

private def semicircle_homotopy :
    ((ContinuousMap.const PUnit.{1} (1 : Circle)).comp attaching_map).Homotopy
      (ContinuousMap.const Bool west) where
  toFun p := half_circle p.1 p.2
  continuous_toFun := continuous_half_circle
  map_zero_left := half_circle_zero
  map_one_left := half_circle_one

/-- The two semicircle formulas descend to the quotient. -/
def circle_map : C(MappingCone attaching_map, Circle) :=
  lift attaching_map (ContinuousMap.const PUnit.{1} 1) west semicircle_homotopy

@[simp] theorem circle_map_line (side : Bool) (t : I) :
    circle_map (line attaching_map (side, t)) = half_circle t side := rfl

@[simp] theorem circle_map_base (y : PUnit.{1}) : circle_map (base attaching_map y) = 1 := rfl

@[simp] theorem circle_map_apex : (circle_map (apex attaching_map) : ℂ) = -1 := west_coe

private theorem line_surjective : Function.Surjective (line attaching_map) := by
  intro z
  refine Quot.inductionOn z ?_
  rintro (p | y | u)
  · exact ⟨p, rfl⟩
  · cases y
    exact ⟨(true, 0), line_zero attaching_map true⟩
  · cases u
    exact ⟨(true, 1), line_one attaching_map true⟩

theorem circle_map_surjective : Function.Surjective circle_map := by
  intro z
  let θ := Complex.arg (z : ℂ)
  let t : I := ⟨|θ| / Real.pi,
    unitInterval.div_mem (abs_nonneg θ) Real.pi_pos.le (Complex.abs_arg_le_pi z)⟩
  have scaled : Real.pi * (t : ℝ) = |θ| := by
    change Real.pi * (|θ| / Real.pi) = |θ|
    rw [mul_comm, div_mul_cancel₀ _ Real.pi_pos.ne']
  by_cases hθ : 0 ≤ θ
  · refine ⟨line attaching_map (true, t), ?_⟩
    simp [half_circle, direction, scaled, abs_of_nonneg hθ, θ]
  · refine ⟨line attaching_map (false, t), ?_⟩
    simp [half_circle, direction, scaled, abs_of_neg (lt_of_not_ge hθ), θ]

private theorem angle_mem (t : I) : Real.pi * (t : ℝ) ∈ Set.Icc 0 Real.pi :=
  ⟨mul_nonneg Real.pi_pos.le t.property.1,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le⟩

theorem circle_map_injective : Function.Injective circle_map := by
  intro x y h
  obtain ⟨⟨a, s⟩, rfl⟩ := line_surjective x
  obtain ⟨⟨b, t⟩, rfl⟩ := line_surjective y
  change half_circle s a = half_circle t b at h
  have same_cos : (half_circle s a : ℂ).re = (half_circle t b : ℂ).re :=
    congrArg (fun z : Circle => (z : ℂ).re) h
  rw [half_circle_re, half_circle_re] at same_cos
  have same_angle := Real.strictAntiOn_cos.injOn (angle_mem s) (angle_mem t) same_cos
  have same_time : s = t := Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' same_angle)
  subst t
  by_cases hs_zero : s = 0
  · subst s
    rw [line_zero, line_zero]
  by_cases hs_one : s = 1
  · subst s
    rw [line_one, line_one]
  have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1
    (fun h => hs_zero (Subtype.ext h.symm))
  have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2
    (fun h => hs_one (Subtype.ext h))
  have sine_pos : 0 < Real.sin (Real.pi * (s : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs_pos)
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hs_lt Real.pi_pos)
  have same_im : (half_circle s a : ℂ).im = (half_circle s b : ℂ).im :=
    congrArg (fun z : Circle => (z : ℂ).im) h
  have same_side : a = b := by
    cases a <;> cases b
    all_goals
      first
      | rfl
      | simp [half_circle_im] at same_im
        linarith
  subst b
  rfl

/-- Math Workspace anchor: h-4b7d64dd079d4b32. The cone of the constant map from two discrete
points is homeomorphic to the unit circle by the upper and lower semicircle formulas. -/
def cone_homeomorph : MappingCone attaching_map ≃ₜ Circle :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective circle_map
    ⟨circle_map_injective, circle_map_surjective⟩) circle_map.continuous

theorem cone_homeomorph_apply (z : MappingCone attaching_map) :
    cone_homeomorph z = circle_map z := rfl

end TwoPoints

end MappingCone

end

end MathLibrary.AlgebraicTopology
