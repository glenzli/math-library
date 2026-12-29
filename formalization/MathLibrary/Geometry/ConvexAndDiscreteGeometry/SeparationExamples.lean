import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingSeparation
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

/--
The open interval from zero to one is convex. Its distance from minus one is one,
and the distance is not attained.
Math Workspace anchor: h-d9fd6ff846cc7dd8
-/
theorem nearestPoint_open_interval_from_neg_one :
    Convex ℝ (Ioo (0 : ℝ) 1) ∧ ¬ IsClosed (Ioo (0 : ℝ) 1) ∧
      Metric.infDist (-1 : ℝ) (Ioo 0 1) = 1 ∧
      ¬ ∃ p : ℝ, IsNearestPoint (Ioo 0 1) (-1) p := by
  let C := Ioo (0 : ℝ) 1
  have hclosure : closure C = Icc 0 1 := closure_Ioo (by norm_num)
  have hzero : (0 : ℝ) ∈ closure C := by
    rw [hclosure]
    norm_num
  have hnear : IsNearestPoint (Icc 0 1) (-1 : ℝ) 0 := by
    refine isNearestPoint_iff_norm_le.mpr ⟨by norm_num, ?_⟩
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by norm_num : (-1 : ℝ) - 0 ≤ 0),
      abs_of_nonpos (by linarith : (-1 : ℝ) - x ≤ 0)]
    linarith
  have hdist : Metric.infDist (-1 : ℝ) C = 1 := calc
    _ = Metric.infDist (-1 : ℝ) (Icc 0 1) := by rw [← Metric.infDist_closure, hclosure]
    _ = ‖(-1 : ℝ) - 0‖ := hnear.2.symm
    _ = 1 := by norm_num [Real.norm_eq_abs]
  refine ⟨convex_Ioo _ _, fun hc => ?_, hdist, ?_⟩
  · change IsClosed C at hc
    rw [hc.closure_eq] at hzero
    simp [C] at hzero
  · rintro ⟨p, hp, hvalue⟩
    have hp0 : 0 < p := hp.1
    rw [hdist, Real.norm_eq_abs, abs_of_nonpos (by linarith : (-1 : ℝ) - p ≤ 0)] at hvalue
    linarith

/--
The wedge is the intersection of the two oriented halfplanes through the origin.
Math Workspace anchor: h-d61aebf830b29d7b
-/
def planeWedge : Set (EuclideanSpace ℝ (Fin 2)) :=
  innerHalfspace (planePoint 1 (-1)) 0 ∩ innerHalfspace (planePoint (-1) (-1)) 0

/--
Every plane point is recovered from its two coordinates.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem planePoint_eta (x : EuclideanSpace ℝ (Fin 2)) : planePoint (x 0) (x 1) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/--
The inner product with a coordinate vector is the corresponding linear combination.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem inner_plane_coordinates (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪planePoint a b, x⟫ = a * x 0 + b * x 1 := calc
  ⟪planePoint a b, x⟫ = ⟪planePoint a b, planePoint (x 0) (x 1)⟫ := by rw [planePoint_eta]
  _ = _ := inner_planePoint a b (x 0) (x 1)

/--
Membership in the wedge means that the second coordinate bounds the absolute first coordinate.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem mem_planeWedge {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planeWedge ↔ |x 0| ≤ x 1 := by
  change (⟪planePoint 1 (-1), x⟫ ≤ 0 ∧ ⟪planePoint (-1) (-1), x⟫ ≤ 0) ↔ |x 0| ≤ x 1
  simp only [inner_plane_coordinates, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/--
The wedge is closed.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem isClosed_planeWedge : IsClosed planeWedge :=
  (isClosed_innerHalfspace _ _).inter (isClosed_innerHalfspace _ _)

/--
The wedge is convex.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem convex_planeWedge : Convex ℝ planeWedge :=
  (convex_innerHalfspace _ _).inter (convex_innerHalfspace _ _)

/--
The wedge contains the origin.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem zero_mem_planeWedge : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planeWedge := by
  change ⟪planePoint 1 (-1), (0 : EuclideanSpace ℝ (Fin 2))⟫ ≤ 0 ∧
    ⟪planePoint (-1) (-1), (0 : EuclideanSpace ℝ (Fin 2))⟫ ≤ 0
  simp

/--
The wedge is nonempty.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem planeWedge_nonempty : planeWedge.Nonempty := ⟨0, zero_mem_planeWedge⟩

/--
The squared distance on the right boundary has the indicated completed square.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem planeWedge_right_boundary_sqDistance (r : ℝ) :
    ‖planePoint 3 1 - planePoint r r‖ ^ 2 = 2 * (r - 2) ^ 2 + 2 := by
  rw [planePoint_sub, planePoint_norm_sq]
  ring

/--
The point (3,1) projects to (2,2) at distance √2, and the line s - t = 1
strictly separates it from the wedge.
Math Workspace anchor: h-d61aebf830b29d7b
-/
theorem planeWedge_projection_example :
    let z := planePoint 3 1
    let p := planePoint 2 2
    let u := planePoint 1 (-1)
    convexProjection planeWedge_nonempty isClosed_planeWedge convex_planeWedge z = p ∧
      Metric.infDist z planeWedge = Real.sqrt 2 ∧
      innerSupportValue planeWedge u = (0 : EReal) ∧ ⟪u, z⟫ = 2 ∧
      PointwiseStrictlySeparatesPoint planeWedge z u 1 ∧
      ∀ s t : ℝ, planePoint s t ∈ normalHyperplane u 1 ↔ s - t = 1 := by
  let z := planePoint 3 1
  let p := planePoint 2 2
  let u := planePoint 1 (-1)
  have hnormal : z - p = u := by norm_num [z, p, u, planePoint_sub]
  have hp : p ∈ planeWedge := by
    rw [mem_planeWedge]
    change |(2 : ℝ)| ≤ 2
    norm_num
  have h0 : ⟪u, p⟫ = 0 := by norm_num [u, p, inner_planePoint]
  have hu : u ≠ 0 := planePoint_ne_zero (by norm_num)
  have hside (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ planeWedge) : ⟪u, x⟫ ≤ 0 := hx.1
  have hs : SupportsAt planeWedge p u 0 := ⟨hp, hu, h0, hside⟩
  have hproj : convexProjection planeWedge_nonempty isClosed_planeWedge convex_planeWedge z = p := by
    apply (convexProjection_eq_iff_inner_nonpos planeWedge_nonempty isClosed_planeWedge
      convex_planeWedge).mpr
    refine ⟨hp, ?_⟩
    intro x hx
    rw [hnormal, inner_sub_right, h0, sub_zero]
    exact hside x hx
  have hd : Metric.infDist z planeWedge = Real.sqrt 2 := by
    rw [← (convexProjection_isNearest planeWedge_nonempty isClosed_planeWedge
      convex_planeWedge z).2, hproj, hnormal]
    norm_num [u, planePoint_norm]
  have hz : ⟪u, z⟫ = 2 := by norm_num [u, z, inner_planePoint]
  have hlevel : 1 < ⟪u, z⟫ := hz.symm ▸ one_lt_two
  refine ⟨hproj, hd, hs.supportValue_eq, hz,
    ⟨hu, fun x hx => (hside x hx).trans_lt zero_lt_one, hlevel⟩, ?_⟩
  intro s t
  rw [mem_normalHyperplane, inner_planePoint]
  ring_nf

/--
The two boundary lines of the wedge are distinct supporting hyperplanes at the origin.
Math Workspace anchor: h-3ba7a8a01ca26126
-/
theorem planeWedge_distinct_supports :
    let u := planePoint 1 (-1)
    let v := planePoint (-1) (-1)
    SupportsAt planeWedge 0 u 0 ∧ SupportsAt planeWedge 0 v 0 ∧
      normalHyperplane u 0 ≠ normalHyperplane v 0 ∧
      ∀ s t : ℝ, (planePoint s t ∈ normalHyperplane u 0 ↔ t = s) ∧
        (planePoint s t ∈ normalHyperplane v 0 ↔ t = -s) := by
  let u := planePoint 1 (-1)
  let v := planePoint (-1) (-1)
  have hu : u ≠ 0 := planePoint_ne_zero (by norm_num)
  have hv : v ≠ 0 := planePoint_ne_zero (by norm_num)
  have hline (s t : ℝ) : (planePoint s t ∈ normalHyperplane u 0 ↔ t = s) ∧
      (planePoint s t ∈ normalHyperplane v 0 ↔ t = -s) := by
    simp only [u, v, mem_normalHyperplane, inner_planePoint]
    constructor <;> constructor <;> intro h <;> linarith
  refine ⟨⟨zero_mem_planeWedge, hu, inner_zero_right _, fun _ hx => hx.1⟩,
    ⟨zero_mem_planeWedge, hv, inner_zero_right _, fun _ hx => hx.2⟩, ?_, hline⟩
  intro heq
  have hx := (hline 1 1).1.mpr rfl
  rw [heq] at hx
  have hfalse := (hline 1 1).2.mp hx
  norm_num at hfalse

private theorem planeWedge_exterior_ray {u : EuclideanSpace ℝ (Fin 2)}
    (hu : SupportsAt planeWedge 0 u 0) (hnorm : ‖u‖ = Real.sqrt 2) (r : ℝ) (hr : 0 < r) :
    let z := r • u
    let p := convexProjection planeWedge_nonempty isClosed_planeWedge convex_planeWedge z
    z ∉ planeWedge ∧ p = 0 ∧ ‖z - p‖⁻¹ • (z - p) = (Real.sqrt 2)⁻¹ • u := by
  let z := r • u
  let p := convexProjection planeWedge_nonempty isClosed_planeWedge convex_planeWedge z
  have hnonzero : 0 < ‖u‖ := norm_pos_iff.mpr hu.2.1
  have hz : z ∉ planeWedge := by
    intro hz
    have h := hu.2.2.2 z hz
    change ⟪u, r • u⟫ ≤ 0 at h
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact (mul_pos hr (pow_pos hnonzero 2)).not_ge h
  have hp : p = 0 := by
    apply (convexProjection_eq_iff_inner_nonpos planeWedge_nonempty isClosed_planeWedge
      convex_planeWedge).mpr
    refine ⟨hu.1, ?_⟩
    intro x hx
    simp only [sub_zero, z, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hu.2.2.2 x hx)
  refine ⟨hz, hp, ?_⟩
  change ‖z - p‖⁻¹ • (z - p) = (Real.sqrt 2)⁻¹ • u
  rw [hp, sub_zero, show z = r • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    hnorm, smul_smul]
  congr 1
  field_simp

/--
The two specified exterior sequences approach the origin with a common projection and two
distinct constant normalized normals. The index is shifted so each denominator is positive.
Math Workspace anchor: h-3ba7a8a01ca26126
-/
theorem planeWedge_exterior_sequences :
    let P := convexProjection planeWedge_nonempty isClosed_planeWedge convex_planeWedge
    let u := planePoint 1 (-1)
    let v := planePoint (-1) (-1)
    let r (n : ℕ) := 1 / ((n : ℝ) + 1)
    let z₁ (n : ℕ) := r n • u
    let z₂ (n : ℕ) := r n • v
    let N (z : EuclideanSpace ℝ (Fin 2)) := ‖z - P z‖⁻¹ • (z - P z)
    Tendsto z₁ atTop (𝓝 0) ∧ Tendsto z₂ atTop (𝓝 0) ∧
      (∀ n, z₁ n ∉ planeWedge ∧ P (z₁ n) = 0 ∧ N (z₁ n) = (Real.sqrt 2)⁻¹ • u) ∧
      (∀ n, z₂ n ∉ planeWedge ∧ P (z₂ n) = 0 ∧ N (z₂ n) = (Real.sqrt 2)⁻¹ • v) ∧
      Tendsto (N ∘ z₁) atTop (𝓝 ((Real.sqrt 2)⁻¹ • u)) ∧
      Tendsto (N ∘ z₂) atTop (𝓝 ((Real.sqrt 2)⁻¹ • v)) ∧
      ‖(Real.sqrt 2)⁻¹ • u‖ = 1 ∧ ‖(Real.sqrt 2)⁻¹ • v‖ = 1 ∧
      normalHyperplane ((Real.sqrt 2)⁻¹ • u) 0 = normalHyperplane u 0 ∧
      normalHyperplane ((Real.sqrt 2)⁻¹ • v) 0 = normalHyperplane v 0 ∧
      (Real.sqrt 2)⁻¹ • u ≠ (Real.sqrt 2)⁻¹ • v := by
  let P := convexProjection planeWedge_nonempty isClosed_planeWedge convex_planeWedge
  let u := planePoint 1 (-1)
  let v := planePoint (-1) (-1)
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let z₁ (n : ℕ) := r n • u
  let z₂ (n : ℕ) := r n • v
  let N (z : EuclideanSpace ℝ (Fin 2)) := ‖z - P z‖⁻¹ • (z - P z)
  have hr (n : ℕ) : 0 < r n := by
    dsimp only [r]
    positivity
  have hzlim (w : EuclideanSpace ℝ (Fin 2)) : Tendsto (fun n => r n • w) atTop (𝓝 0) := by
    have hrlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_smul] using hrlim.smul (tendsto_const_nhds (x := w))
  have h₁ (n : ℕ) : z₁ n ∉ planeWedge ∧ P (z₁ n) = 0 ∧ N (z₁ n) = (Real.sqrt 2)⁻¹ • u :=
    planeWedge_exterior_ray planeWedge_distinct_supports.1 (by norm_num [u, planePoint_norm]) _ (hr n)
  have h₂ (n : ℕ) : z₂ n ∉ planeWedge ∧ P (z₂ n) = 0 ∧ N (z₂ n) = (Real.sqrt 2)⁻¹ • v :=
    planeWedge_exterior_ray planeWedge_distinct_supports.2.1 (by norm_num [v, planePoint_norm]) _ (hr n)
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hunit (w : EuclideanSpace ℝ (Fin 2)) (hw : ‖w‖ = Real.sqrt 2) :
      ‖(Real.sqrt 2)⁻¹ • w‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hsqrt.le), hw, inv_mul_cancel₀ hsqrt.ne']
  have hlevel (w : EuclideanSpace ℝ (Fin 2)) :
      normalHyperplane ((Real.sqrt 2)⁻¹ • w) 0 = normalHyperplane w 0 := by
    ext x
    simp only [mem_normalHyperplane, real_inner_smul_left, mul_eq_zero,
      inv_ne_zero hsqrt.ne', false_or]
  refine ⟨hzlim u, hzlim v, h₁, h₂, ?_, ?_, hunit u (by norm_num [u, planePoint_norm]),
    hunit v (by norm_num [v, planePoint_norm]), hlevel u, hlevel v, ?_⟩
  · have heq : N ∘ z₁ = fun _ => (Real.sqrt 2)⁻¹ • u := funext fun n => (h₁ n).2.2
    rw [heq]
    exact tendsto_const_nhds
  · have heq : N ∘ z₂ = fun _ => (Real.sqrt 2)⁻¹ • v := funext fun n => (h₂ n).2.2
    rw [heq]
    exact tendsto_const_nhds
  · intro heq
    have hcoord : (Real.sqrt 2)⁻¹ * 1 = (Real.sqrt 2)⁻¹ * (-1) := by
      simpa only [u, v, planePoint_smul] using
        congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq
    linarith [inv_pos.mpr hsqrt]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
