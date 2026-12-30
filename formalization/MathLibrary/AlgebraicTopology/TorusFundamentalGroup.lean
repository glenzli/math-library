import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product
import MathLibrary.AlgebraicTopology.BasepointChange

namespace MathLibrary.AlgebraicTopology

open Set unitInterval

noncomputable section

/-- A covering projection takes a path upstairs to a path whose monodromy has the given endpoint. -/
private theorem monodromy_map_cast {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {q : E → B} (cover : IsCoveringMap q) {e₀ e₁ : E} {b₀ b₁ : B}
    (h₀ : q e₀ = b₀) (h₁ : q e₁ = b₁) (p : Path e₀ e₁) :
    cover.monodromy (.mk ((p.map cover.continuous).cast h₀.symm h₁.symm)) ⟨e₀, h₀⟩ =
      ⟨e₁, h₁⟩ := by
  subst b₀
  subst b₁
  exact cover.monodromy_map (.mk p)

/-- On a simply connected covering space, a loop class is determined by its lifted endpoint. -/
private theorem monodromy_from_basepoint_bijective {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [SimplyConnectedSpace E]
    {q : E → B} (cover : IsCoveringMap q) {e : E} {b : B} (he : q e = b) :
    Function.Bijective (fun p : Path.Homotopic.Quotient b b => cover.monodromy p ⟨e, he⟩) := by
  constructor
  · intro a c endpoint_eq
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    let firstLift := cover.liftPath p.toContinuousMap e (p.source.trans he.symm)
    let secondLift := cover.liftPath r.toContinuousMap e (r.source.trans he.symm)
    have same_endpoint : firstLift 1 = secondLift 1 := congrArg Subtype.val endpoint_eq
    let firstPath : Path e (firstLift 1) := ⟨firstLift, cover.liftPath_zero .., rfl⟩
    let secondPath : Path e (firstLift 1) := ⟨secondLift, cover.liftPath_zero .., same_endpoint.symm⟩
    have lifted_homotopy := SimplyConnectedSpace.paths_homotopic firstPath secondPath
    have target_eq : b = q (firstLift 1) :=
      ((congrFun (cover.liftPath_lifts p.toContinuousMap e (p.source.trans he.symm)) 1).trans
        p.target).symm
    have projected_first : (firstPath.map cover.continuous).cast he.symm target_eq = p := by
      ext t
      exact congrFun (cover.liftPath_lifts p.toContinuousMap e (p.source.trans he.symm)) t
    have projected_second : (secondPath.map cover.continuous).cast he.symm target_eq = r := by
      ext t
      exact congrFun (cover.liftPath_lifts r.toContinuousMap e (r.source.trans he.symm)) t
    apply Path.Homotopic.Quotient.eq.mpr
    simpa only [projected_first, projected_second] using
      (lifted_homotopy.map ⟨q, cover.continuous⟩).pathCast he.symm target_eq
  · rintro ⟨e', he'⟩
    let p := PathConnectedSpace.somePath e e'
    exact ⟨.mk ((p.map cover.continuous).cast he.symm he'.symm), monodromy_map_cast cover he he' p⟩

/-- Both projections induce a product isomorphism on the fundamental groups. -/
def fundamental_group_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : (FundamentalGroup (X × Y) (x, y))ᵐᵒᵖ ≃*
      (FundamentalGroup X x)ᵐᵒᵖ × (FundamentalGroup Y y)ᵐᵒᵖ where
  toFun a :=
    (MulOpposite.op (FundamentalGroup.map ContinuousMap.fst (x, y) a.unop),
      MulOpposite.op (FundamentalGroup.map ContinuousMap.snd (x, y) a.unop))
  invFun a := MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.prod (FundamentalGroup.toPath a.1.unop) (FundamentalGroup.toPath a.2.unop)))
  left_inv a := congrArg (fun p => MulOpposite.op (FundamentalGroup.fromPath p))
    (Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath a.unop))
  right_inv a := by
    apply Prod.ext
    · exact congrArg (fun p => MulOpposite.op (FundamentalGroup.fromPath p))
        (Path.Homotopic.projLeft_prod (FundamentalGroup.toPath a.1.unop)
          (FundamentalGroup.toPath a.2.unop))
    · exact congrArg (fun p => MulOpposite.op (FundamentalGroup.fromPath p))
        (Path.Homotopic.projRight_prod (FundamentalGroup.toPath a.1.unop)
          (FundamentalGroup.toPath a.2.unop))
  map_mul' a b := by
    apply Prod.ext <;> apply MulOpposite.unop_injective <;>
      exact (FundamentalGroup.map _ _).map_mul _ _

theorem fundamental_group_product_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (a : (FundamentalGroup (X × Y) (x, y))ᵐᵒᵖ) :
    fundamental_group_product x y a =
      (MulOpposite.op (FundamentalGroup.map ContinuousMap.fst (x, y) a.unop),
        MulOpposite.op (FundamentalGroup.map ContinuousMap.snd (x, y) a.unop)) := rfl

theorem fundamental_group_product_symm_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (p : Path x x) (q : Path y y) :
    (fundamental_group_product x y).symm (based_loop_class p, based_loop_class q) =
      based_loop_class (p.prod q) := rfl

private abbrev CircleFibre := ↥(Circle.exp ⁻¹' ({(1 : Circle)} : Set Circle))

private def lift_origin : CircleFibre := ⟨0, Circle.exp_zero⟩

private def circle_endpoint (p : Path.Homotopic.Quotient (1 : Circle) 1) : CircleFibre :=
  Circle.isCoveringMap_exp.monodromy p lift_origin

private theorem circle_monodromy_translate (p : Path.Homotopic.Quotient (1 : Circle) 1)
    (r : CircleFibre) : (Circle.isCoveringMap_exp.monodromy p r : ℝ) =
      (r : ℝ) + (circle_endpoint p : ℝ) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  let lifted := Circle.isCoveringMap_exp.liftPath γ.toContinuousMap 0
    (γ.source.trans Circle.exp_zero.symm)
  let shifted : C(I, ℝ) := ⟨fun t => (r : ℝ) + lifted t, continuous_const.add lifted.continuous⟩
  have hshift : shifted = Circle.isCoveringMap_exp.liftPath γ.toContinuousMap r
      (γ.source.trans r.property.symm) := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩
    · funext s
      change Circle.exp ((r : ℝ) + lifted s) = γ s
      have hr : Circle.exp (r : ℝ) = 1 := r.property
      rw [Circle.exp_add, hr, one_mul]
      exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts ..) s
    · change (r : ℝ) + lifted 0 = r
      have hz : lifted 0 = 0 := Circle.isCoveringMap_exp.liftPath_zero ..
      rw [hz, add_zero]
  exact (DFunLike.congr_fun hshift 1).symm

private theorem circle_endpoint_trans (p q : Path.Homotopic.Quotient (1 : Circle) 1) :
    (circle_endpoint (p.trans q) : ℝ) = (circle_endpoint p : ℝ) + (circle_endpoint q : ℝ) := by
  unfold circle_endpoint
  rw [Circle.isCoveringMap_exp.monodromy_trans_apply]
  exact circle_monodromy_translate q (circle_endpoint p)

private def clockwise_period : ℝ := -(2 * Real.pi)

private theorem clockwise_period_ne_zero : clockwise_period ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private theorem exp_eq_one_iff_clockwise {r : ℝ} :
    Circle.exp r = 1 ↔ ∃ n : ℤ, r = (n : ℝ) * clockwise_period := by
  rw [Circle.exp_eq_one]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨-n, by simpa [clockwise_period] using hn⟩

private def period_index (r : CircleFibre) : ℤ := (exp_eq_one_iff_clockwise.mp r.property).choose

private theorem period_index_spec (r : CircleFibre) :
    (r : ℝ) = (period_index r : ℝ) * clockwise_period :=
  (exp_eq_one_iff_clockwise.mp r.property).choose_spec

private def period_point (n : ℤ) : CircleFibre :=
  ⟨(n : ℝ) * clockwise_period, exp_eq_one_iff_clockwise.mpr ⟨n, rfl⟩⟩

private def fibre_integer_equiv : CircleFibre ≃ ℤ where
  toFun := period_index
  invFun := period_point
  left_inv r := Subtype.ext (period_index_spec r).symm
  right_inv n := Int.cast_injective (α := ℝ)
    (mul_right_cancel₀ clockwise_period_ne_zero (period_index_spec (period_point n)).symm)

/-- The integer determined by the endpoint of the lift beginning at zero, with clockwise
traversal giving positive winding. -/
def circle_winding_hom : (FundamentalGroup Circle (1 : Circle))ᵐᵒᵖ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (period_index (circle_endpoint (FundamentalGroup.toPath a.unop)))
  map_one' := by
    change period_index (circle_endpoint (.refl 1)) = 0
    have endpoint_zero : (circle_endpoint (.refl 1) : ℝ) = 0 := by
      unfold circle_endpoint
      rw [Circle.isCoveringMap_exp.monodromy_refl]
      rfl
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ clockwise_period_ne_zero
    rw [← period_index_spec, endpoint_zero, Int.cast_zero, zero_mul]
  map_mul' a b := by
    let p := FundamentalGroup.toPath a.unop
    let q := FundamentalGroup.toPath b.unop
    change period_index (circle_endpoint (p.trans q)) =
      period_index (circle_endpoint p) + period_index (circle_endpoint q)
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ clockwise_period_ne_zero
    rw [Int.cast_add, add_mul, ← period_index_spec, ← period_index_spec, ← period_index_spec]
    exact circle_endpoint_trans p q

/-- The winding number isomorphism, computed from the simply connected real covering. -/
def circle_fundamental_group : (FundamentalGroup Circle (1 : Circle))ᵐᵒᵖ ≃* Multiplicative ℤ :=
  MulEquiv.ofBijective circle_winding_hom
    (Multiplicative.ofAdd.bijective.comp (fibre_integer_equiv.bijective.comp
      ((monodromy_from_basepoint_bijective Circle.isCoveringMap_exp Circle.exp_zero).comp
        MulOpposite.unop_bijective)))

/-- The endpoint of the real lift is the winding number times the clockwise period. -/
theorem circle_fundamental_group_lift_endpoint (p : Path (1 : Circle) 1) :
    Circle.isCoveringMap_exp.liftPath p.toContinuousMap 0 (p.source.trans Circle.exp_zero.symm) 1 =
      ((circle_fundamental_group (based_loop_class p)).toAdd : ℝ) * (-(2 * Real.pi)) :=
  period_index_spec (circle_endpoint (.mk p))

/-- The clockwise generating loop goes from angle zero to angle `-2π`. -/
def clockwise_generator : Path (1 : Circle) 1 :=
  ((Path.segment 0 (period_point 1 : ℝ)).map Circle.exp.continuous).cast
    Circle.exp_zero.symm (period_point 1).property.symm

theorem clockwise_generator_apply (t : I) :
    clockwise_generator t = Circle.exp (-(2 * Real.pi) * (t : ℝ)) := by
  change Circle.exp (AffineMap.lineMap 0 (period_point 1 : ℝ) (t : ℝ)) = _
  simp [AffineMap.lineMap_apply_ring, period_point, clockwise_period, mul_comm]

theorem circle_fundamental_group_generator :
    circle_fundamental_group (based_loop_class clockwise_generator) = Multiplicative.ofAdd 1 := by
  have endpoint : circle_endpoint (.mk clockwise_generator) = period_point 1 :=
    monodromy_map_cast Circle.isCoveringMap_exp Circle.exp_zero (period_point 1).property
      (Path.segment 0 (period_point 1 : ℝ))
  change Multiplicative.ofAdd (period_index (circle_endpoint (.mk clockwise_generator))) = _
  rw [endpoint]
  exact congrArg Multiplicative.ofAdd (fibre_integer_equiv.apply_symm_apply 1)

/-- The inverse of the winding isomorphism sends an integer to that power of the loop. -/
theorem circle_fundamental_group_symm_zpow (n : ℤ) :
    circle_fundamental_group.symm (Multiplicative.ofAdd n) =
      based_loop_class clockwise_generator ^ n := by
  apply circle_fundamental_group.injective
  rw [MulEquiv.apply_symm_apply, map_zpow, circle_fundamental_group_generator]
  simpa only [zsmul_eq_mul, mul_one] using ofAdd_zsmul n (1 : ℤ)

/-- Math Workspace anchor: h-eb6376dc4dd9cc71. Project a loop on the torus to its two circle
loops, then take their winding numbers to identify the fundamental group with two integers. -/
def torus_fundamental_group : (FundamentalGroup (Circle × Circle) ((1 : Circle), 1))ᵐᵒᵖ ≃*
    Multiplicative ℤ × Multiplicative ℤ :=
  (fundamental_group_product (1 : Circle) (1 : Circle)).trans
    (MulEquiv.prodCongr circle_fundamental_group circle_fundamental_group)

theorem torus_fundamental_group_apply
    (a : (FundamentalGroup (Circle × Circle) ((1 : Circle), 1))ᵐᵒᵖ) :
    torus_fundamental_group a =
      (circle_fundamental_group (MulOpposite.op
          (FundamentalGroup.map ContinuousMap.fst (1, 1) a.unop)),
        circle_fundamental_group (MulOpposite.op
          (FundamentalGroup.map ContinuousMap.snd (1, 1) a.unop))) := rfl

theorem torus_fundamental_group_symm_zpow (m n : ℤ) :
    torus_fundamental_group.symm (Multiplicative.ofAdd m, Multiplicative.ofAdd n) =
      (fundamental_group_product (1 : Circle) (1 : Circle)).symm
        (based_loop_class clockwise_generator ^ m, based_loop_class clockwise_generator ^ n) := by
  change (fundamental_group_product (1 : Circle) (1 : Circle)).symm
    (circle_fundamental_group.symm (Multiplicative.ofAdd m),
      circle_fundamental_group.symm (Multiplicative.ofAdd n)) = _
  rw [circle_fundamental_group_symm_zpow, circle_fundamental_group_symm_zpow]

end

end MathLibrary.AlgebraicTopology
