import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SeparationExamples

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/--
The three halfplanes defining the unit coordinate triangle.
Math Workspace anchor: h-5c462734baf42642
-/
def unitTriangle : Set Plane :=
  (innerHalfspace (planePoint (-1) 0) 0 ∩ innerHalfspace (planePoint 0 (-1)) 0) ∩
    innerHalfspace (planePoint 1 1) 1

/--
The coordinates of a triangle point are nonnegative and sum to at most one.
Math Workspace anchor: h-5c462734baf42642
-/
theorem mem_unitTriangle {x : Plane} : x ∈ unitTriangle ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  change ((⟪planePoint (-1) 0, x⟫ ≤ 0 ∧ ⟪planePoint 0 (-1), x⟫ ≤ 0) ∧
    ⟪planePoint 1 1, x⟫ ≤ 1) ↔ _
  simp only [inner_plane_coordinates, neg_one_mul, one_mul, zero_mul, add_zero, zero_add,
    neg_nonpos, and_assoc]

/--
The unit triangle is closed.
Math Workspace anchor: h-5c462734baf42642
-/
theorem isClosed_unitTriangle : IsClosed unitTriangle :=
  ((isClosed_innerHalfspace _ _).inter (isClosed_innerHalfspace _ _)).inter (isClosed_innerHalfspace _ _)

/--
The unit triangle is convex.
Math Workspace anchor: h-5c462734baf42642
-/
theorem convex_unitTriangle : Convex ℝ unitTriangle :=
  ((convex_innerHalfspace _ _).inter (convex_innerHalfspace _ _)).inter (convex_innerHalfspace _ _)

/--
The origin belongs to the unit triangle.
Math Workspace anchor: h-5c462734baf42642
-/
theorem unitTriangle_nonempty : unitTriangle.Nonempty :=
  ⟨planePoint 0 0, mem_unitTriangle.mpr (by change 0 ≤ (0 : ℝ) ∧ 0 ≤ 0 ∧ 0 + 0 ≤ 1; norm_num)⟩

/--
The line with coordinate sum one cuts out the entire sloping edge of the unit triangle.
Math Workspace anchor: h-5c462734baf42642
-/
theorem unitTriangle_hypotenuse :
    supportFace unitTriangle (planePoint 1 1) 1 = (fun s => planePoint s (1 - s)) '' Icc (0 : ℝ) 1 := by
  ext x
  rw [mem_supportFace, mem_unitTriangle, inner_plane_coordinates, one_mul, one_mul]
  constructor
  · rintro ⟨⟨hx, hy, _⟩, hsum⟩
    refine ⟨x 0, ⟨hx, by linarith⟩, ?_⟩
    have hcoord : 1 - x 0 = x 1 := by linarith
    change planePoint (x 0) (1 - x 0) = x
    rw [hcoord, planePoint_eta]
  · rintro ⟨s, hs, rfl⟩
    change (0 ≤ s ∧ 0 ≤ 1 - s ∧ s + (1 - s) ≤ 1) ∧ s + (1 - s) = 1
    refine ⟨⟨hs.1, sub_nonneg.mpr hs.2, by linarith⟩, by ring⟩

/--
The line where the first coordinate minus the second is one touches only the vertex (1,0).
Math Workspace anchor: h-5c462734baf42642
-/
theorem unitTriangle_vertex_face : supportFace unitTriangle (planePoint 1 (-1)) 1 = {planePoint 1 0} := by
  ext x
  rw [mem_supportFace, mem_unitTriangle, inner_plane_coordinates, one_mul, neg_one_mul, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hy, hsum⟩, hlevel⟩
    have hzero : x 1 = 0 := by linarith
    have hone : x 0 = 1 := by linarith
    calc
      x = planePoint (x 0) (x 1) := (planePoint_eta x).symm
      _ = _ := by rw [hone, hzero]
  · rintro rfl
    change (0 ≤ (1 : ℝ) ∧ 0 ≤ 0 ∧ 1 + 0 ≤ 1) ∧ 1 + -0 = 1
    norm_num

/--
The projection of (1,1) is the midpoint of the sloping edge, and the line with
coordinate sum three halves strictly separates the point and the triangle.
Math Workspace anchor: h-5c462734baf42642
-/
theorem unitTriangle_first_projection :
    let z := planePoint 1 1
    let p := planePoint (1 / 2) (1 / 2)
    let u := planePoint 1 1
    convexProjection unitTriangle_nonempty isClosed_unitTriangle convex_unitTriangle z = p ∧
      Metric.infDist z unitTriangle = 1 / Real.sqrt 2 ∧ z - p = (1 / 2 : ℝ) • u ∧
      SupportsAt unitTriangle p u 1 ∧ PointwiseStrictlySeparatesPoint unitTriangle z u (3 / 2) ∧
      normalHyperplane (z - p) ⟪z - p, p⟫ = normalHyperplane u 1 ∧
      ∀ s t : ℝ, (planePoint s t ∈ normalHyperplane u 1 ↔ s + t = 1) ∧
        (planePoint s t ∈ normalHyperplane u (3 / 2) ↔ s + t = 3 / 2) := by
  let z := planePoint 1 1
  let p := planePoint (1 / 2) (1 / 2)
  let u := planePoint 1 1
  have hp : p ∈ unitTriangle := by
    rw [mem_unitTriangle]
    change 0 ≤ (1 / 2 : ℝ) ∧ 0 ≤ 1 / 2 ∧ 1 / 2 + 1 / 2 ≤ 1
    norm_num
  have hnormal : z - p = (1 / 2 : ℝ) • u := by norm_num [z, p, u, planePoint_sub, planePoint_smul]
  have hu : u ≠ 0 := planePoint_ne_zero (by norm_num)
  have hpval : ⟪u, p⟫ = 1 := by norm_num [u, p, inner_planePoint]
  have hzval : ⟪u, z⟫ = 2 := by
    change ⟪planePoint 1 1, planePoint 1 1⟫ = 2
    rw [inner_planePoint]
    norm_num
  have hside (x : Plane) (hx : x ∈ unitTriangle) : ⟪u, x⟫ ≤ 1 := by
    simpa only [u, inner_plane_coordinates, one_mul] using (mem_unitTriangle.mp hx).2.2
  have hproj : convexProjection unitTriangle_nonempty isClosed_unitTriangle convex_unitTriangle z = p := by
    apply (convexProjection_eq_iff_inner_nonpos unitTriangle_nonempty isClosed_unitTriangle
      convex_unitTriangle).mpr
    refine ⟨hp, ?_⟩
    intro x hx
    rw [hnormal, real_inner_smul_left, inner_sub_right, hpval]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hside x hx))
  have hd : Metric.infDist z unitTriangle = 1 / Real.sqrt 2 := by
    have huNorm : ‖u‖ = Real.sqrt 2 := by norm_num [u, planePoint_norm]
    have hsqrt : 0 < Real.sqrt 2 := by positivity
    rw [← (convexProjection_isNearest unitTriangle_nonempty isClosed_unitTriangle
      convex_unitTriangle z).2, hproj, hnormal, norm_smul_of_nonneg (by norm_num), huNorm,
      eq_div_iff hsqrt.ne']
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hline : normalHyperplane (z - p) ⟪z - p, p⟫ = normalHyperplane u 1 := by
    rw [hnormal, real_inner_smul_left, hpval]
    ext x
    rw [mem_normalHyperplane, mem_normalHyperplane, real_inner_smul_left]
    exact ⟨mul_left_cancel₀ (by norm_num), congrArg (fun y : ℝ => (1 / 2) * y)⟩
  refine ⟨hproj, hd, hnormal, ⟨hp, hu, hpval, hside⟩, ⟨hu, ?_, ?_⟩, hline, ?_⟩
  · exact fun x hx => (hside x hx).trans_lt (by norm_num)
  · rw [hzval]
    norm_num
  · intro s t
    simp [mem_normalHyperplane, inner_planePoint]

/--
The projection of (2,-1) is the vertex (1,0), and the line where the first
coordinate minus the second is two strictly separates the point and the triangle.
Math Workspace anchor: h-5c462734baf42642
-/
theorem unitTriangle_second_projection :
    let z := planePoint 2 (-1)
    let p := planePoint 1 0
    let u := planePoint 1 (-1)
    convexProjection unitTriangle_nonempty isClosed_unitTriangle convex_unitTriangle z = p ∧
      Metric.infDist z unitTriangle = Real.sqrt 2 ∧ z - p = u ∧
      SupportsAt unitTriangle p u 1 ∧ PointwiseStrictlySeparatesPoint unitTriangle z u 2 ∧
      ∀ s t : ℝ, (planePoint s t ∈ normalHyperplane u 1 ↔ s - t = 1) ∧
        (planePoint s t ∈ normalHyperplane u 2 ↔ s - t = 2) := by
  let z := planePoint 2 (-1)
  let p := planePoint 1 0
  let u := planePoint 1 (-1)
  have hp : p ∈ unitTriangle := by
    rw [mem_unitTriangle]
    change 0 ≤ (1 : ℝ) ∧ 0 ≤ 0 ∧ 1 + 0 ≤ 1
    norm_num
  have hnormal : z - p = u := by norm_num [z, p, u, planePoint_sub]
  have hu : u ≠ 0 := planePoint_ne_zero (by norm_num)
  have hpval : ⟪u, p⟫ = 1 := by norm_num [u, p, inner_planePoint]
  have hzval : ⟪u, z⟫ = 3 := by norm_num [u, z, inner_planePoint]
  have hside (x : Plane) (hx : x ∈ unitTriangle) : ⟪u, x⟫ ≤ 1 := by
    obtain ⟨_, hx₂, hsum⟩ := mem_unitTriangle.mp hx
    rw [show u = planePoint 1 (-1) from rfl, inner_plane_coordinates]
    linarith
  have hproj : convexProjection unitTriangle_nonempty isClosed_unitTriangle convex_unitTriangle z = p := by
    apply (convexProjection_eq_iff_inner_nonpos unitTriangle_nonempty isClosed_unitTriangle
      convex_unitTriangle).mpr
    refine ⟨hp, ?_⟩
    intro x hx
    rw [hnormal, inner_sub_right, hpval]
    exact sub_nonpos.mpr (hside x hx)
  have hd : Metric.infDist z unitTriangle = Real.sqrt 2 := by
    rw [← (convexProjection_isNearest unitTriangle_nonempty isClosed_unitTriangle
      convex_unitTriangle z).2, hproj, hnormal]
    norm_num [u, planePoint_norm]
  refine ⟨hproj, hd, hnormal, ⟨hp, hu, hpval, hside⟩, ⟨hu, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (hside x hx).trans_lt (by norm_num)
  · rw [hzval]
    norm_num
  · intro s t
    simp [mem_normalHyperplane, inner_planePoint, sub_eq_add_neg]

/--
The set on or above the parabola in the real Euclidean plane.
Math Workspace anchor: h-740ad884c14a252e
-/
def parabolaEpigraph : Set Plane := {x | (x 0) ^ 2 ≤ x 1}

/--
The line t = 2as - a² supports the parabolic epigraph at (a,a²).
Math Workspace anchor: h-740ad884c14a252e
-/
theorem parabola_supportsAt (a : ℝ) :
    SupportsAt parabolaEpigraph (planePoint a (a ^ 2)) (planePoint (2 * a) (-1)) (a ^ 2) := by
  have hp : planePoint a (a ^ 2) ∈ parabolaEpigraph := by
    change a ^ 2 ≤ a ^ 2
    rfl
  refine ⟨hp, planePoint_ne_zero (by nlinarith [sq_nonneg (2 * a)]), ?_, ?_⟩
  · rw [inner_planePoint]
    ring
  · intro x hx
    rw [inner_plane_coordinates]
    have hx' : (x 0) ^ 2 ≤ x 1 := hx
    nlinarith [sq_nonneg (x 0 - a)]

/--
Every support normal at (a,a²) is a positive multiple of (2a,-1),
and its level is scaled by the same factor.
Math Workspace anchor: h-740ad884c14a252e
-/
theorem parabola_supporting_normal {a : ℝ} {u : Plane} {b : ℝ}
    (h : SupportsAt parabolaEpigraph (planePoint a (a ^ 2)) u b) :
    ∃ c > 0, u = c • planePoint (2 * a) (-1) ∧ b = c * a ^ 2 := by
  have hside (s t : ℝ) (hst : s ^ 2 ≤ t) :
      s * u 0 + t * u 1 ≤ a * u 0 + a ^ 2 * u 1 := by
    have hineq := h.2.2.2 (planePoint s t) hst
    rw [← h.2.2.1, real_inner_comm (planePoint s t) u,
      real_inner_comm (planePoint a (a ^ 2)) u, inner_plane_coordinates, inner_plane_coordinates] at hineq
    exact hineq
  have hu₂ : u 1 ≤ 0 := by
    nlinarith only [hside a (a ^ 2 + 1) (by linarith)]
  have hpoly (d : ℝ) : (u 0 + 2 * a * u 1) * d + u 1 * d ^ 2 ≤ 0 := by
    nlinarith only [hside (a + d) ((a + d) ^ 2) le_rfl]
  let L := u 0 + 2 * a * u 1
  let d := L / (1 - u 1)
  have hden : 0 < 1 - u 1 := by linarith
  have hmul : (1 - u 1) * d = L := by
    change (1 - u 1) * (L / (1 - u 1)) = L
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  have hineq : L * d + u 1 * d ^ 2 ≤ 0 := hpoly d
  rw [← hmul] at hineq
  have hsq : d ^ 2 ≤ 0 := by nlinarith only [hineq]
  have hd : d = 0 := eq_zero_of_pow_eq_zero (le_antisymm hsq (sq_nonneg _))
  have hcoeff : u 0 + 2 * a * u 1 = 0 := by
    change L = 0
    rw [← hmul, hd, mul_zero]
  have hu₂neg : u 1 < 0 := by
    refine lt_of_le_of_ne hu₂ ?_
    intro hzero
    have hu₁ : u 0 = 0 := by rw [hzero, mul_zero, add_zero] at hcoeff; exact hcoeff
    apply h.2.1
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hu₁
    · exact hzero
  let c := -(u 1)
  have hc : 0 < c := neg_pos.mpr hu₂neg
  have hvector : u = c • planePoint (2 * a) (-1) := by
    rw [planePoint_smul]
    apply PiLp.ext
    intro i
    fin_cases i
    · change u 0 = -(u 1) * (2 * a)
      nlinarith only [hcoeff]
    · change u 1 = -(u 1) * (-1)
      ring
  refine ⟨c, hc, hvector, ?_⟩
  calc
    b = ⟪u, planePoint a (a ^ 2)⟫ := h.2.2.1.symm
    _ = c * a ^ 2 := by rw [hvector, real_inner_smul_left, inner_planePoint]; ring

/--
The parabolic epigraph has a unique supporting affine line at (a,a²).
Math Workspace anchor: h-740ad884c14a252e
-/
theorem parabola_existsUnique_supporting_line (a : ℝ) :
    ∃! H : AffineSubspace ℝ Plane, ∃ u b,
      SupportsAt parabolaEpigraph (planePoint a (a ^ 2)) u b ∧ H = normalHyperplane u b := by
  refine ⟨normalHyperplane (planePoint (2 * a) (-1)) (a ^ 2),
    ⟨planePoint (2 * a) (-1), a ^ 2, parabola_supportsAt a, rfl⟩, ?_⟩
  rintro H ⟨u, b, hs, rfl⟩
  obtain ⟨c, hc, rfl, rfl⟩ := parabola_supporting_normal hs
  ext x
  rw [mem_normalHyperplane, mem_normalHyperplane, real_inner_smul_left]
  exact ⟨mul_left_cancel₀ hc.ne', congrArg (fun y : ℝ => c * y)⟩

/--
The supporting affine line at (a,a²) has the printed coordinate equation.
Math Workspace anchor: h-740ad884c14a252e
-/
theorem mem_parabola_supporting_line (a s t : ℝ) :
    planePoint s t ∈ normalHyperplane (planePoint (2 * a) (-1)) (a ^ 2) ↔ t = 2 * a * s - a ^ 2 := by
  rw [mem_normalHyperplane, inner_planePoint]
  constructor <;> intro h <;> linarith

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
