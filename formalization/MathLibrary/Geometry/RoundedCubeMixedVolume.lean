import MathLibrary.Geometry.CubicMixedVolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# The volume of a rounded cube

Coordinatewise projection identifies the nearest point. The cell volume is a unit
cube factor times one orthant of a ball, whose other orthants have equal measures.
Applying this to all cells gives the volume and the two normalized mixed coefficients.
-/

namespace MathLibrary.Geometry

open scoped BigOperators Pointwise

noncomputable section

private abbrev CubeIndex := Fin 3
private abbrev CubeEuclidean := EuclideanSpace ℝ CubeIndex

def roundCube : Set CubeEuclidean := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The closest point in the unit interval. -/
def clampUnit (z : ℝ) : ℝ := max 0 (min z 1)

theorem clamp_unit_mem (z : ℝ) : clampUnit z ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clamp_unit_sq_lt {z y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hne : y ≠ clampUnit z) : (z - clampUnit z) ^ 2 < (z - y) ^ 2 := by
  by_cases hz : z < 0
  · have hc : clampUnit z = 0 := by
      rw [clampUnit, min_eq_left (hz.le.trans zero_le_one), max_eq_left hz.le]
    rw [hc] at hne ⊢
    have hypos : 0 < y := lt_of_le_of_ne hy.1 hne.symm
    nlinarith [mul_neg_of_neg_of_pos hz hypos, sq_nonneg y]
  · have h0 : 0 ≤ z := le_of_not_gt hz
    by_cases h1 : z ≤ 1
    · have hc : clampUnit z = z := by rw [clampUnit, min_eq_left h1, max_eq_right h0]
      rw [hc, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun heq => hne (heq.symm.trans hc.symm)))
    · have hc : clampUnit z = 1 := by rw [clampUnit, min_eq_right (le_of_not_ge h1), max_eq_right zero_le_one]
      rw [hc] at hne ⊢
      have hylt : y < 1 := lt_of_le_of_ne hy.2 hne
      have hzgt : 1 < z := lt_of_not_ge h1
      have hprod : 0 < (1 - y) * (2 * z - y - 1) :=
        mul_pos (sub_pos.mpr hylt) (by linarith only [hylt, hzgt])
      nlinarith only [hprod]

private theorem clamp_unit_sq_le {z y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (z - clampUnit z) ^ 2 ≤ (z - y) ^ 2 := by
  by_cases h : y = clampUnit z
  · rw [h]
  · exact (clamp_unit_sq_lt hy h).le

/-- Euclidean projection to the cube is the coordinatewise clamp. -/
def roundCubeProjection (x : CubeEuclidean) : CubeEuclidean := WithLp.toLp 2 (fun i => clampUnit (x i))

theorem round_cube_projection_apply (x : CubeEuclidean) (i : Fin 3) :
    roundCubeProjection x i = clampUnit (x i) := rfl

theorem round_cube_projection_mem (x : CubeEuclidean) : roundCubeProjection x ∈ roundCube :=
  fun i => clamp_unit_mem (x i)

theorem round_cube_projection_dist_le (x : CubeEuclidean) {y : CubeEuclidean} (hy : y ∈ roundCube) :
    dist x (roundCubeProjection x) ≤ dist x y := by
  have hsq : dist x (roundCubeProjection x) ^ 2 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, sq_abs, round_cube_projection_apply]
    exact Finset.sum_le_sum (fun i _ => clamp_unit_sq_le (hy i))
  nlinarith [dist_nonneg (x := x) (y := roundCubeProjection x), dist_nonneg (x := x) (y := y)]

theorem round_cube_projection_unique (x : CubeEuclidean) {y : CubeEuclidean} (hy : y ∈ roundCube)
    (hne : y ≠ roundCubeProjection x) : dist x (roundCubeProjection x) < dist x y := by
  have differing : ∃ i, y i ≠ clampUnit (x i) := by
    by_contra! same
    apply hne
    ext i
    exact same i
  obtain ⟨i, hi⟩ := differing
  have hsq : dist x (roundCubeProjection x) ^ 2 < dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, sq_abs, round_cube_projection_apply]
    exact Finset.sum_lt_sum (fun j _ => clamp_unit_sq_le (hy j))
      ⟨i, Finset.mem_univ i, clamp_unit_sq_lt (hy i) hi⟩
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- The rounded cube consists precisely of points whose distance to the
clamped point is at most the radius. -/
theorem round_cube_minkowski_description (t : ℝ) :
    roundCube + Metric.closedBall (0 : CubeEuclidean) t =
      {x | dist x (roundCubeProjection x) ≤ t} := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, z, hz, rfl⟩ := Set.mem_add.mp hx
    apply (round_cube_projection_dist_le (u + z) hu).trans
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using Metric.mem_closedBall.mp hz
  · intro hx
    let u := roundCubeProjection x
    have hz : x - u ∈ Metric.closedBall (0 : CubeEuclidean) t := by
      apply Metric.mem_closedBall.mpr
      simpa only [dist_eq_norm, sub_zero] using hx
    exact Set.mem_add.mpr ⟨u, round_cube_projection_mem x, x - u, hz, by abel⟩

/-- The nonnegative excess of one coordinate beyond the unit interval. -/
def cubeCoordinateExcess (z : ℝ) : ℝ := if z < 0 then -z else if 1 < z then z - 1 else 0

theorem clamp_unit_sq_eq_excess_sq (z : ℝ) : (z - clampUnit z) ^ 2 = cubeCoordinateExcess z ^ 2 := by
  by_cases h0 : z < 0
  · rw [cubeCoordinateExcess, if_pos h0, clampUnit, min_eq_left (h0.le.trans zero_le_one),
      max_eq_left h0.le, sub_zero, neg_sq]
  · by_cases h1 : 1 < z
    · rw [cubeCoordinateExcess, if_neg h0, if_pos h1, clampUnit, min_eq_right h1.le, max_eq_right zero_le_one]
    · rw [cubeCoordinateExcess, if_neg h0, if_neg h1, clampUnit, min_eq_left (le_of_not_gt h1),
      max_eq_right (le_of_not_gt h0), sub_self]

theorem round_cube_squared_excess (x : CubeEuclidean) :
    dist x (roundCubeProjection x) ^ 2 = ∑ i, cubeCoordinateExcess (x i) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs, round_cube_projection_apply, clamp_unit_sq_eq_excess_sq]

end
end MathLibrary.Geometry

namespace MathLibrary.Geometry

open scoped BigOperators ENNReal
open Function MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The Euclidean ball written in the Lebesgue coordinate product. -/
def coordinateSquaredBall (t : ℝ) : Set (ι → ℝ) := {x | (∑ i, x i ^ 2) ≤ t ^ 2}

def openOrthantBall (sign : ι → Bool) (t : ℝ) : Set (ι → ℝ) :=
  {x | x ∈ coordinateSquaredBall t ∧ ∀ i, if sign i then 0 < x i else x i < 0}

def coordinateOrthantReflection (sign : ι → Bool) (x : ι → ℝ) : ι → ℝ :=
  fun i => if sign i then x i else -x i

theorem coordinate_squared_ball_measurable (t : ℝ) : MeasurableSet (coordinateSquaredBall (ι := ι) t) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem open_orthant_ball_measurable (sign : ι → Bool) (t : ℝ) : MeasurableSet (openOrthantBall sign t) := by
  have eq : openOrthantBall sign t = coordinateSquaredBall t ∩
      ⋂ i, {x : ι → ℝ | if sign i then 0 < x i else x i < 0} := by
    ext x
    simp [openOrthantBall]
  rw [eq]
  refine (coordinate_squared_ball_measurable t).inter (MeasurableSet.iInter (fun i => ?_))
  cases h : sign i
  · simpa [h] using (isOpen_lt (continuous_apply i) continuous_const).measurableSet
  · simpa [h] using (isOpen_lt continuous_const (continuous_apply i)).measurableSet

theorem coordinate_orthant_reflection_measurePreserving (sign : ι → Bool) :
    MeasurePreserving (coordinateOrthantReflection sign) := by
  let f (i : ι) : ℝ → ℝ := if sign i then id else Neg.neg
  have hf (i : ι) : MeasurePreserving (f i) := by
    cases h : sign i
    · simpa [f, h] using (Measure.measurePreserving_neg (volume : Measure ℝ))
    · simpa [f, h] using (MeasurePreserving.id (volume : Measure ℝ))
  have heq : coordinateOrthantReflection sign = fun (x : ι → ℝ) (i : ι) => f i (x i) := by
    funext x i
    cases h : sign i <;> simp [coordinateOrthantReflection, f, h]
  rw [heq]
  exact volume_preserving_pi hf

theorem open_orthant_ball_reflection_preimage (sign : ι → Bool) (t : ℝ) :
    coordinateOrthantReflection sign ⁻¹' openOrthantBall (fun _ : ι => true) t = openOrthantBall sign t := by
  ext x
  have eq (i : ι) : (coordinateOrthantReflection sign x i) ^ 2 = (x i) ^ 2 := by
    cases h : sign i <;> simp [coordinateOrthantReflection, h]
  have order (i : ι) : 0 < coordinateOrthantReflection sign x i ↔ if sign i then 0 < x i else x i < 0 := by
    cases h : sign i <;> simp [coordinateOrthantReflection, h]
  simp only [Set.mem_preimage, openOrthantBall, Set.mem_setOf_eq, coordinateSquaredBall,
    if_true, eq, order]

theorem open_orthant_ball_volume_uniform (sign : ι → Bool) (t : ℝ) :
    volume (openOrthantBall sign t) = volume (openOrthantBall (fun _ : ι => true) t) := by
  rw [← open_orthant_ball_reflection_preimage sign t]
  exact (coordinate_orthant_reflection_measurePreserving sign).measure_preimage
    (open_orthant_ball_measurable _ t).nullMeasurableSet

/-- Fixing any one real coordinate gives a Lebesgue-null hyperplane. -/
theorem coordinate_plane_volume (i : ι) (b : ℝ) : volume ({x : ι → ℝ | x i = b}) = 0 := by
  classical
  have eq : ({x : ι → ℝ | x i = b}) = Set.univ.pi (fun j => if j = i then ({b} : Set ℝ) else Set.univ) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = i
      · simp [hj, h]
      · simp [hj]
    · intro h
      simpa only [if_true, Set.mem_singleton_iff] using h i
  rw [eq, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem open_orthant_ball_disjoint (t : ℝ) : Pairwise (Disjoint on fun sign : ι → Bool =>
    openOrthantBall sign t) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro x hax hbx
  have diff : ∃ i, a i ≠ b i := by
    by_contra! same
    exact hab (funext same)
  obtain ⟨i, hi⟩ := diff
  have ha := hax.2 i
  have hb := hbx.2 i
  cases hai : a i <;> cases hbi : b i <;> simp_all <;> linarith

/-- Coordinate zero planes have zero volume, so all `2^d` equal open-orthant
pieces of the Euclidean ball account for its full volume. -/
theorem coordinate_squared_ball_volume_orthants (t : ℝ) :
    volume (coordinateSquaredBall (ι := ι) t) =
      (2 : ℝ≥0∞) ^ Fintype.card ι * volume (openOrthantBall (fun _ : ι => true) t) := by
  classical
  let ball := coordinateSquaredBall (ι := ι) t
  let covered := ⋃ (sign : ι → Bool), openOrthantBall sign t
  have hsubset : covered ⊆ ball := by
    intro x hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    exact hs.1
  have hnull : volume (ball \ covered) = 0 := by
    apply measure_mono_null (t := ⋃ i : ι, {x : ι → ℝ | x i = 0})
    · rintro x ⟨hx, hn⟩
      by_contra! no
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at no
      apply hn
      refine Set.mem_iUnion.mpr ⟨fun i => decide (0 < x i), hx, ?_⟩
      intro i
      by_cases h : 0 < x i
      · simp [h]
      · have hlt := lt_of_le_of_ne (le_of_not_gt h) (no i)
        simp [h, hlt]
    · exact measure_iUnion_null (fun i => coordinate_plane_volume i 0)
  have hm : MeasurableSet covered := MeasurableSet.iUnion (fun s => open_orthant_ball_measurable s t)
  have hvol : volume ball = volume covered := by
    rw [← measure_inter_add_diff ball hm, Set.inter_eq_right.mpr hsubset, hnull, add_zero]
  rw [hvol]
  change volume (⋃ s : ι → Bool, openOrthantBall s t) = _
  rw [measure_iUnion (open_orthant_ball_disjoint t) (fun s => open_orthant_ball_measurable s t)]
  simp [open_orthant_ball_volume_uniform, tsum_fintype, nsmul_eq_mul, Nat.cast_pow]

end
end MathLibrary.Geometry

namespace MathLibrary.Geometry

open Function MeasureTheory
open scoped BigOperators ENNReal Pointwise

noncomputable section

private abbrev CubeCoordinates := CubeIndex → ℝ
private abbrev CubeState := CubeIndex → Fin 3

private def cubeCoordinateState (z : ℝ) : Fin 3 :=
  if z < 0 then 0 else if 1 < z then 2 else 1

private def cubeCoordinateStateSet (k : Fin 3) : Set ℝ :=
  if k = 0 then Set.Iio 0 else if k = 1 then Set.Icc 0 1 else Set.Ioi 1

private theorem cube_coordinate_state_iff (k : Fin 3) (z : ℝ) :
    z ∈ cubeCoordinateStateSet k ↔ cubeCoordinateState z = k := by
  have incompatible (h0 : z < 0) (h1 : 1 < z) : False := by linarith
  fin_cases k <;> by_cases h0 : z < 0 <;> by_cases h1 : 1 < z
  all_goals first
    | exact (incompatible h0 h1).elim
    | simp [cubeCoordinateState, cubeCoordinateStateSet, h0, h1, not_lt.mp]

private def normalizeCubeCoordinate (k : Fin 3) (z : ℝ) : ℝ :=
  if k = 0 then -z else if k = 1 then z else z - 1

private theorem cube_coordinate_normalization_measurePreserving (k : Fin 3) :
    MeasurePreserving (normalizeCubeCoordinate k) := by
  classical
  fin_cases k
  · simpa [normalizeCubeCoordinate] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · simpa [normalizeCubeCoordinate] using MeasurePreserving.id (volume : Measure ℝ)
  · simpa [normalizeCubeCoordinate, sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure ℝ) (-1)

private theorem cube_coordinate_state_normalized (k : Fin 3) (z : ℝ) :
    z ∈ cubeCoordinateStateSet k ↔
      if k = 1 then normalizeCubeCoordinate k z ∈ Set.Icc (0 : ℝ) 1
      else 0 < normalizeCubeCoordinate k z := by
  fin_cases k <;> simp [cubeCoordinateStateSet, normalizeCubeCoordinate, sub_pos]

private theorem cube_coordinate_state_excess (k : Fin 3) (z : ℝ)
    (hz : z ∈ cubeCoordinateStateSet k) :
    cubeCoordinateExcess z = if k = 1 then 0 else normalizeCubeCoordinate k z := by
  fin_cases k
  · have hn : z < 0 := by simpa [cubeCoordinateStateSet] using hz
    simp [normalizeCubeCoordinate, cubeCoordinateExcess, hn]
  · have hi : 0 ≤ z ∧ z ≤ 1 := by simpa [cubeCoordinateStateSet] using hz
    simp [cubeCoordinateExcess, not_lt.mpr hi.1, not_lt.mpr hi.2]
  · have hp : 1 < z := by simpa [cubeCoordinateStateSet] using hz
    simp [normalizeCubeCoordinate, cubeCoordinateExcess, not_lt.mpr (zero_le_one.trans hp.le), hp]

private def normalizedCubeCoordinates (s : CubeState) (x : CubeCoordinates) : CubeCoordinates :=
  fun i => normalizeCubeCoordinate (s i) (x i)

private theorem normalized_cube_coordinates_measurePreserving (s : CubeState) :
    MeasurePreserving (normalizedCubeCoordinates s) :=
  volume_preserving_pi (fun (i : CubeIndex) => cube_coordinate_normalization_measurePreserving (s i))

private def cubeExterior (s : CubeState) : CubeIndex → Prop := fun i => s i ≠ 1

local instance cubeExteriorDecidable (s : CubeState) : DecidablePred (cubeExterior s) :=
  fun i => inferInstanceAs (Decidable (s i ≠ 1))

local instance cubeExteriorFintype (s : CubeState) : Fintype (Subtype (cubeExterior s)) :=
  Subtype.fintype (cubeExterior s)

private def cubeActiveDimensions (s : CubeState) : ℕ :=
  (Finset.univ.filter (fun i => s i ≠ 1)).card

private theorem cube_exterior_card (s : CubeState) : Fintype.card (Subtype (cubeExterior s)) =
    cubeActiveDimensions s := by
  exact Fintype.card_of_subtype (Finset.univ.filter (fun i => s i ≠ 1)) (by simp [cubeExterior])

/-- A region with its nearest-point type fixed in each of the three coordinates. -/
private def cubeRegion (s : CubeState) (t : ℝ) : Set CubeCoordinates :=
  {x | (∀ i, x i ∈ cubeCoordinateStateSet (s i)) ∧ (∑ i, cubeCoordinateExcess (x i) ^ 2) ≤ t ^ 2}

private theorem cube_projection_boundary_volume :
    volume {x : CubeCoordinates | ∃ i, x i = 0 ∨ x i = 1} = 0 := by
  have h : {x : CubeCoordinates | ∃ i, x i = 0 ∨ x i = 1} =
      ⋃ i : CubeIndex, {x | x i = 0} ∪ {x | x i = 1} := by
    ext x
    simp
  rw [h]
  exact measure_iUnion_null (fun i => measure_union_null (coordinate_plane_volume i 0)
    (coordinate_plane_volume i 1))

private theorem cube_clamp_position (k : Fin 3) (z : ℝ)
    (hz : z ∈ cubeCoordinateStateSet k) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    if k = 0 then clampUnit z = 0 else if k = 1 then clampUnit z ∈ Set.Ioo (0 : ℝ) 1
      else clampUnit z = 1 := by
  fin_cases k
  · have hn : z < 0 := by simpa [cubeCoordinateStateSet] using hz
    simp [clampUnit, min_eq_left (hn.le.trans zero_le_one), max_eq_left hn.le]
  · have hi : 0 ≤ z ∧ z ≤ 1 := by simpa [cubeCoordinateStateSet] using hz
    have hlo : 0 < z := lt_of_le_of_ne hi.1 h0.symm
    have hhi : z < 1 := lt_of_le_of_ne hi.2 h1
    simp [clampUnit, min_eq_left hi.2, max_eq_right hi.1, hlo, hhi]
  · have hp : 1 < z := by simpa [cubeCoordinateStateSet] using hz
    simp [clampUnit, min_eq_right hp.le]

/-- Up to coordinate hyperplanes of volume zero, the cell type identifies which
face contains the unique nearest point, with one fixed coordinate per exterior direction. -/
private theorem cube_region_projection_position_ae (t : ℝ) :
    ∀ᵐ x : CubeCoordinates ∂volume, ∀ s : CubeState, x ∈ cubeRegion s t → ∀ i : CubeIndex,
      if s i = 0 then roundCubeProjection (WithLp.toLp 2 x) i = 0
      else if s i = 1 then roundCubeProjection (WithLp.toLp 2 x) i ∈ Set.Ioo (0 : ℝ) 1
      else roundCubeProjection (WithLp.toLp 2 x) i = 1 := by
  have hr : ∀ᵐ x : CubeCoordinates ∂volume, ∀ i, x i ≠ 0 ∧ x i ≠ 1 := by
    have hn : {x : CubeCoordinates | ¬ ∀ i, x i ≠ 0 ∧ x i ≠ 1} =
        {x | ∃ i, x i = 0 ∨ x i = 1} := by
      ext x
      change (¬ ∀ i, x i ≠ 0 ∧ x i ≠ 1) ↔ ∃ i, x i = 0 ∨ x i = 1
      classical
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := not_forall.mp hx
        by_cases h0 : x i = 0
        · exact ⟨i, Or.inl h0⟩
        · exact ⟨i, Or.inr (by_contra fun h1 => hi ⟨h0, h1⟩)⟩
      · rintro ⟨i, hi⟩ hs
        exact hi.elim (hs i).1 (hs i).2
    rw [ae_iff, hn]
    exact cube_projection_boundary_volume
  filter_upwards [hr] with x h s hx i
  simpa only [round_cube_projection_apply] using cube_clamp_position (s i) (x i) (hx.1 i)
    (h i).1 (h i).2

private theorem cube_region_partition (t : ℝ) :
    (⋃ s : CubeState, cubeRegion s t) = {x : CubeCoordinates | (∑ i, cubeCoordinateExcess (x i) ^ 2) ≤ t ^ 2} := by
  ext x
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
    exact hs.2
  · intro h
    refine Set.mem_iUnion.mpr ⟨fun i => cubeCoordinateState (x i), ⟨?_, h⟩⟩
    intro i
    exact (cube_coordinate_state_iff _ _).2 rfl

private theorem cube_regions_disjoint (t : ℝ) : Pairwise (Disjoint on fun s : CubeState => cubeRegion s t) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x ha hb
  apply hab
  funext i
  exact ((cube_coordinate_state_iff _ _).1 (ha.1 i)).symm.trans
    ((cube_coordinate_state_iff _ _).1 (hb.1 i))

private def unitCoordinateCube (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc 0 1)

private theorem unit_coordinate_cube_measurable (ι : Type*) [Fintype ι] :
    MeasurableSet (unitCoordinateCube ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private theorem unit_coordinate_cube_volume (ι : Type*) [Fintype ι] :
    volume (unitCoordinateCube ι) = 1 := by
  rw [unitCoordinateCube, volume_pi_pi]
  simp [Real.volume_Icc]

private def cubeSplit (s : CubeState) : CubeCoordinates ≃ᵐ
    ((Subtype (cubeExterior s)) → ℝ) × (({i // ¬ cubeExterior s i}) → ℝ) := by
  classical
  exact MeasurableEquiv.piEquivPiSubtypeProd (fun _ : CubeIndex => ℝ) (cubeExterior s)

private theorem cube_split_measurePreserving (s : CubeState) : MeasurePreserving (cubeSplit s) := by
  classical
  exact volume_preserving_piEquivPiSubtypeProd (fun _ : CubeIndex => ℝ) (cubeExterior s)

private theorem cube_coord_condition (s : CubeState) (x : CubeCoordinates) :
    ((∀ i : Subtype (cubeExterior s), 0 < normalizeCubeCoordinate (s i) (x i)) ∧
      (∀ i : {i // ¬ cubeExterior s i}, normalizeCubeCoordinate (s i) (x i) ∈ Set.Icc (0 : ℝ) 1))
      ↔ ∀ i, x i ∈ cubeCoordinateStateSet (s i) := by
  constructor
  · rintro ⟨he, hi⟩ i
    apply (cube_coordinate_state_normalized _ _).2
    by_cases h : s i = 1
    · rw [if_pos h]
      exact hi ⟨i, by simpa [cubeExterior] using h⟩
    · rw [if_neg h]
      exact he ⟨i, h⟩
  · intro h
    exact ⟨fun i => by
      have hi := (cube_coordinate_state_normalized (s i) (x i)).1 (h i)
      rwa [if_neg i.2] at hi,
      fun i => by
        have hi := (cube_coordinate_state_normalized (s i) (x i)).1 (h i)
        have h1 : s i = 1 := by simpa [cubeExterior] using i.2
        rwa [if_pos h1] at hi⟩

private theorem cube_exterior_sum_eq (s : CubeState) (x : CubeCoordinates)
    (h : ∀ i, x i ∈ cubeCoordinateStateSet (s i)) :
    (∑ i : Subtype (cubeExterior s), normalizeCubeCoordinate (s i) (x i) ^ 2) =
      ∑ i, cubeCoordinateExcess (x i) ^ 2 := by
  have hs := Finset.sum_subtype (p := cubeExterior s) (F := cubeExteriorFintype s)
    (Finset.univ.filter (cubeExterior s)) (by simp)
    (fun (i : CubeIndex) => normalizeCubeCoordinate (s i) (x i) ^ 2)
  rw [← hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [cube_coordinate_state_excess (s i) (x i) (h i)]
  by_cases hi : s i = 1 <;> simp [cubeExterior, hi]

private theorem cube_region_preimage (s : CubeState) (t : ℝ) :
    (cubeSplit s ∘ normalizedCubeCoordinates s) ⁻¹'
      (openOrthantBall (fun _ : Subtype (cubeExterior s) => true) t ×ˢ
        unitCoordinateCube {i // ¬ cubeExterior s i}) = cubeRegion s t := by
  ext x
  simp only [Set.mem_preimage, Set.mem_prod, unitCoordinateCube, Set.mem_univ_pi]
  change ((∑ i : Subtype (cubeExterior s), normalizeCubeCoordinate (s i) (x i) ^ 2) ≤ t ^ 2 ∧
      (∀ i : Subtype (cubeExterior s), 0 < normalizeCubeCoordinate (s i) (x i))) ∧
      (∀ i : {i // ¬ cubeExterior s i}, normalizeCubeCoordinate (s i) (x i) ∈ Set.Icc (0 : ℝ) 1) ↔
      (∀ i, x i ∈ cubeCoordinateStateSet (s i)) ∧ (∑ i, cubeCoordinateExcess (x i) ^ 2) ≤ t ^ 2
  constructor
  · rintro ⟨⟨hbound, he⟩, hi⟩
    have hraw := (cube_coord_condition s x).1 ⟨he, hi⟩
    exact ⟨hraw, cube_exterior_sum_eq s x hraw ▸ hbound⟩
  · rintro ⟨hraw, hbound⟩
    obtain ⟨he, hi⟩ := (cube_coord_condition s x).2 hraw
    exact ⟨⟨(cube_exterior_sum_eq s x hraw).symm ▸ hbound, he⟩, hi⟩

private theorem cube_region_measurable (s : CubeState) (t : ℝ) : MeasurableSet (cubeRegion s t) := by
  rw [← cube_region_preimage]
  exact ((open_orthant_ball_measurable _ t).prod (unit_coordinate_cube_measurable _)).preimage
    ((cube_split_measurePreserving s).comp (normalized_cube_coordinates_measurePreserving s)).measurable

private theorem cube_region_volume (s : CubeState) (t : ℝ) :
    volume (cubeRegion s t) = volume (openOrthantBall (fun _ : Subtype (cubeExterior s) => true) t) := by
  rw [← cube_region_preimage, ((cube_split_measurePreserving s).comp
    (normalized_cube_coordinates_measurePreserving s)).measure_preimage
      (((open_orthant_ball_measurable _ t).prod (unit_coordinate_cube_measurable _)).nullMeasurableSet)]
  change (volume.prod volume) (openOrthantBall (fun _ : Subtype (cubeExterior s) => true) t ×ˢ
    unitCoordinateCube {i // ¬ cubeExterior s i}) = _
  rw [Measure.prod_prod, unit_coordinate_cube_volume, mul_one]

private theorem coordinate_ball_is_preimage (ι : Type*) [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ ι) t =
      coordinateSquaredBall (ι := ι) t := by
  ext x
  change dist (WithLp.toLp 2 x) (0 : EuclideanSpace ℝ ι) ≤ t ↔ (∑ i, x i ^ 2) ≤ t ^ 2
  rw [← sq_le_sq₀ dist_nonneg ht, EuclideanSpace.dist_sq_eq]
  simp [sq_abs]

private theorem coordinate_orthant_equiv_volume {ι : Type*} [Fintype ι] (t : ℝ) :
    volume (openOrthantBall (fun _ : ι => true) t) =
      volume (openOrthantBall (fun _ : Fin (Fintype.card ι) => true) t) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let f := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hf : MeasurePreserving f := volume_measurePreserving_piCongrLeft _ e
  have hcoord (x : Fin (Fintype.card ι) → ℝ) (i : ι) : f x i = x (e.symm i) := by
    simpa [f] using MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : ι => ℝ) x (e.symm i)
  have hpre : f ⁻¹' openOrthantBall (fun _ : ι => true) t =
      openOrthantBall (fun _ : Fin (Fintype.card ι) => true) t := by
    ext x
    simp only [Set.mem_preimage, openOrthantBall, coordinateSquaredBall, Set.mem_setOf_eq,
      if_true, hcoord, e.symm.sum_comp (fun i => x i ^ 2)]
    exact and_congr_right' (e.symm.forall_congr (fun _ => Iff.rfl))
  rw [← hpre]
  exact (hf.measure_preimage (open_orthant_ball_measurable _ t).nullMeasurableSet).symm

private def closedBallSize (k : ℕ) (t : ℝ) : ℝ := match k with
  | 0 => 1
  | 1 => 2 * t
  | 2 => Real.pi * t ^ 2
  | 3 => 4 * Real.pi * t ^ 3 / 3
  | _ => 0

private theorem fin_coordinate_ball_volume {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 3) :
    volume (coordinateSquaredBall (ι := Fin k) t) = ENNReal.ofReal (closedBallSize k t) := by
  interval_cases k
  · have e : coordinateSquaredBall (ι := Fin 0) t = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by
      ext x
      simp [coordinateSquaredBall, sq_nonneg]
    rw [e, volume_pi_pi]
    simp [closedBallSize]
  · let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
    have hpre : e ⁻¹' Metric.closedBall (0 : ℝ) t = coordinateSquaredBall (ι := Fin 1) t := by
      ext x
      change dist (x 0) (0 : ℝ) ≤ t ↔ (∑ i : Fin 1, x i ^ 2) ≤ t ^ 2
      rw [Fin.sum_univ_one, Real.dist_eq, sub_zero, ← sq_le_sq₀ (abs_nonneg _) ht, sq_abs]
    rw [← hpre, (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, Real.volume_closedBall]
    rfl
  · rw [← coordinate_ball_is_preimage (Fin 2) ht,
      (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
      EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow ht,
      ← ENNReal.ofReal_mul (sq_nonneg t)]
    congr 1
    simp [closedBallSize, mul_comm]
  · rw [← coordinate_ball_is_preimage (Fin 3) ht,
      (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
      EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow ht,
      ← ENNReal.ofReal_mul (pow_nonneg ht _)]
    congr 1
    simp [closedBallSize]
    ring

private def sectorSize (k : ℕ) (t : ℝ) : ℝ := closedBallSize k t / 2 ^ k

private theorem fin_orthant_volume {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 3) :
    volume (openOrthantBall (fun _ : Fin k => true) t) = ENNReal.ofReal (sectorSize k t) := by
  have hbase : (0 : ℝ) < 2 := by norm_num
  have h2 : (0 : ℝ) < 2 ^ k := pow_pos hbase _
  rw [sectorSize, ENNReal.ofReal_div_of_pos h2, ENNReal.ofReal_pow hbase.le]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [ENNReal.eq_div_iff (by simp) (by simp)]
  calc
    _ = volume (coordinateSquaredBall (ι := Fin k) t) := by
      simpa only [Fintype.card_fin] using (coordinate_squared_ball_volume_orthants (ι := Fin k) t).symm
    _ = _ := fin_coordinate_ball_volume ht hk

private theorem active_dimensions_le (s : CubeState) : cubeActiveDimensions s ≤ 3 := by
  rw [← cube_exterior_card]
  exact Fintype.card_subtype_le (cubeExterior s)

private theorem cube_region_volume_formula (s : CubeState) {t : ℝ} (ht : 0 ≤ t) :
    volume (cubeRegion s t) = ENNReal.ofReal (sectorSize (cubeActiveDimensions s) t) := by
  rw [cube_region_volume, coordinate_orthant_equiv_volume]
  have hb : Fintype.card (Subtype (cubeExterior s)) ≤ 3 := by
    rw [cube_exterior_card]
    exact active_dimensions_le s
  simpa only [cube_exterior_card] using fin_orthant_volume ht hb

private theorem sector_size_nonnegative {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 3) :
    0 ≤ sectorSize k t := by
  apply div_nonneg _ (by positivity)
  interval_cases k <;> simp [closedBallSize] <;> positivity

private def cubeRegionCount (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : CubeState => cubeActiveDimensions s = k)).card

private theorem cube_region_counts :
    cubeRegionCount 0 = 1 ∧ cubeRegionCount 1 = 6 ∧
      cubeRegionCount 2 = 12 ∧ cubeRegionCount 3 = 8 := by decide

private theorem cube_region_weight_sum (t : ℝ) :
    (∑ s : CubeState, sectorSize (cubeActiveDimensions s) t) =
      1 + 6 * t + 3 * Real.pi * t ^ 2 + 4 * Real.pi * t ^ 3 / 3 := by
  have hmap (s : CubeState) (_ : s ∈ Finset.univ) : cubeActiveDimensions s ∈ Finset.range 4 :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (active_dimensions_le s))
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun s => sectorSize (cubeActiveDimensions s) t)]
  calc
    _ = ∑ k ∈ Finset.range 4, (cubeRegionCount k : ℝ) * sectorSize k t := by
      apply Finset.sum_congr rfl
      intro k _
      have hc : (∑ s ∈ Finset.univ.filter (fun s : CubeState => cubeActiveDimensions s = k),
          sectorSize (cubeActiveDimensions s) t) =
          ∑ _s ∈ Finset.univ.filter (fun s : CubeState => cubeActiveDimensions s = k), sectorSize k t := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_filter.mp hs).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by
      obtain ⟨h0, h1, h2, h3⟩ := cube_region_counts
      simp [Finset.sum_range_succ, sectorSize, closedBallSize, h0, h1, h2, h3]
      ring

private theorem round_cube_compact : IsCompact roundCube := by
  have h : roundCube = (WithLp.toLp 2) '' unitCoordinateCube CubeIndex := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, Set.mem_univ_pi.mpr hx, WithLp.toLp_ofLp _ _⟩
    · rintro ⟨y, hy, rfl⟩
      exact Set.mem_univ_pi.mp hy
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private theorem cube_partition_sweeps_parallel_body {t : ℝ} (ht : 0 ≤ t) :
    (⋃ s : CubeState, cubeRegion s t) =
      (WithLp.toLp 2) ⁻¹' (roundCube + Metric.closedBall (0 : CubeEuclidean) t) := by
  rw [cube_region_partition, round_cube_minkowski_description]
  ext x
  change (∑ i, cubeCoordinateExcess (x i) ^ 2) ≤ t ^ 2 ↔
    dist (WithLp.toLp 2 x) (roundCubeProjection (WithLp.toLp 2 x)) ≤ t
  rw [← sq_le_sq₀ dist_nonneg ht, round_cube_squared_excess]

/-- The exact volume obtained by rounding the unit cube with the radius-`t` ball. -/
theorem round_cube_parallel_volume {t : ℝ} (ht : 0 ≤ t) :
    (volume (roundCube + Metric.closedBall (0 : CubeEuclidean) t)).toReal =
      1 + 6 * t + 3 * Real.pi * t ^ 2 + 4 * Real.pi * t ^ 3 / 3 := by
  have hm : MeasurableSet (roundCube + Metric.closedBall (0 : CubeEuclidean) t) :=
    (round_cube_compact.add (isCompact_closedBall _ _)).measurableSet
  rw [← (PiLp.volume_preserving_toLp CubeIndex).measure_preimage hm.nullMeasurableSet,
    ← cube_partition_sweeps_parallel_body ht,
    measure_iUnion (cube_regions_disjoint t) (fun s => cube_region_measurable s t), tsum_fintype]
  rw [ENNReal.toReal_sum (fun s _ => cube_region_volume_formula s ht ▸ ENNReal.ofReal_ne_top)]
  simp only [cube_region_volume_formula _ ht, ENNReal.toReal_ofReal (sector_size_nonnegative ht
    (active_dimensions_le _))]
  exact cube_region_weight_sum t

private theorem round_cube_convex : Convex ℝ roundCube := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- The closed Euclidean unit ball in dimension three. -/
def roundCubeUnitBall : Set CubeEuclidean := Metric.closedBall 0 1

private theorem round_cube_nonempty : roundCube.Nonempty := by
  refine ⟨0, fun i => ?_⟩
  change (0 : ℝ) ∈ Set.Icc 0 1
  exact ⟨le_rfl, zero_le_one⟩

/-- Scaling both bodies gives the homogeneous two-variable volume polynomial,
including a zero scale on either body. -/
theorem round_cube_two_scale_volume {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (volume (s • roundCube + t • roundCubeUnitBall)).toReal =
      s ^ 3 + 6 * s ^ 2 * t + 3 * Real.pi * s * t ^ 2 + 4 * Real.pi * t ^ 3 / 3 := by
  have hball : t • roundCubeUnitBall = Metric.closedBall (0 : CubeEuclidean) t := by
    simpa [roundCubeUnitBall, Real.norm_eq_abs, abs_of_nonneg ht] using
      (smul_unitClosedBall t : t • Metric.closedBall (0 : CubeEuclidean) 1 = _)
  rw [hball]
  rcases eq_or_lt_of_le hs with hz | hp
  · subst s
    rw [Set.zero_smul_set round_cube_nonempty, zero_add, EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  · have hr : 0 ≤ t / s := div_nonneg ht hp.le
    have hscale : s • (roundCube + Metric.closedBall (0 : CubeEuclidean) (t / s)) =
        s • roundCube + Metric.closedBall (0 : CubeEuclidean) t := by
      rw [smul_add, _root_.smul_closedBall s (0 : CubeEuclidean) hr, smul_zero,
        Real.norm_eq_abs, abs_of_nonneg hp.le, mul_div_cancel₀ _ hp.ne']
    rw [← hscale, Measure.addHaar_smul, ENNReal.toReal_mul, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_nonneg (pow_nonneg hp.le _), ENNReal.toReal_ofReal (pow_nonneg hp.le _),
      round_cube_parallel_volume hr]
    field_simp

private abbrev RoundedVolumePolynomial := MvPolynomial (Fin 3) ℝ

private def roundedVolume (s t : RoundedVolumePolynomial) : RoundedVolumePolynomial :=
  s ^ 3 + MvPolynomial.C 6 * s ^ 2 * t + MvPolynomial.C (3 * Real.pi) * s * t ^ 2 +
    MvPolynomial.C (4 * Real.pi / 3) * t ^ 3

private theorem rounded_volume_homogeneous {s t : RoundedVolumePolynomial}
    (hs : s.IsHomogeneous 1) (ht : t.IsHomogeneous 1) : (roundedVolume s t).IsHomogeneous 3 := by
  have hc (a : ℝ) := MvPolynomial.isHomogeneous_C (Fin 3) a
  exact (((hs.pow 3).add (((hc 6).mul (hs.pow 2)).mul ht)).add
    (((hc (3 * Real.pi)).mul hs).mul (ht.pow 2))).add ((hc (4 * Real.pi / 3)).mul (ht.pow 3))

/-- The genuine volume polynomial with separate parameters for the two copies of the cube. -/
def roundCubeCubeBallPolynomial : RoundedVolumePolynomial :=
  roundedVolume (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 2)

/-- The genuine volume polynomial with separate parameters for the two copies of the ball. -/
def roundCubeBallBallPolynomial : RoundedVolumePolynomial :=
  roundedVolume (MvPolynomial.X 0) (MvPolynomial.X 1 + MvPolynomial.X 2)

private theorem round_cube_cube_ball_homogeneous : roundCubeCubeBallPolynomial.IsHomogeneous 3 :=
  rounded_volume_homogeneous ((MvPolynomial.isHomogeneous_X ℝ 0).add
    (MvPolynomial.isHomogeneous_X ℝ 1)) (MvPolynomial.isHomogeneous_X ℝ 2)

private theorem round_cube_ball_ball_homogeneous : roundCubeBallBallPolynomial.IsHomogeneous 3 :=
  rounded_volume_homogeneous (MvPolynomial.isHomogeneous_X ℝ 0)
    ((MvPolynomial.isHomogeneous_X ℝ 1).add (MvPolynomial.isHomogeneous_X ℝ 2))

private theorem round_cube_cube_ball_eval (a b c : ℝ) :
    roundCubeCubeBallPolynomial.eval ![a, b, c] =
      (a + b) ^ 3 + 6 * (a + b) ^ 2 * c + 3 * Real.pi * (a + b) * c ^ 2 + 4 * Real.pi * c ^ 3 / 3 := by
  simp [roundCubeCubeBallPolynomial, roundedVolume]
  ring

private theorem round_cube_ball_ball_eval (a b c : ℝ) :
    roundCubeBallBallPolynomial.eval ![a, b, c] =
      a ^ 3 + 6 * a ^ 2 * (b + c) + 3 * Real.pi * a * (b + c) ^ 2 + 4 * Real.pi * (b + c) ^ 3 / 3 := by
  simp [roundCubeBallBallPolynomial, roundedVolume]
  ring

theorem round_cube_cube_ball_volume {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (volume (a • roundCube + b • roundCube + c • roundCubeUnitBall)).toReal =
      roundCubeCubeBallPolynomial.eval ![a, b, c] := by
  rw [← round_cube_convex.add_smul ha hb, round_cube_two_scale_volume (add_nonneg ha hb) hc,
    round_cube_cube_ball_eval]

theorem round_cube_ball_ball_volume {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (volume (a • roundCube + b • roundCubeUnitBall + c • roundCubeUnitBall)).toReal =
      roundCubeBallBallPolynomial.eval ![a, b, c] := by
  have hBall : Convex ℝ roundCubeUnitBall := convex_closedBall _ _
  rw [add_assoc, ← hBall.add_smul hb hc, round_cube_two_scale_volume ha (add_nonneg hb hc),
    round_cube_ball_ball_eval]

/-- Mixed volume of two unit cubes and one Euclidean unit ball. -/
theorem round_cube_cube_ball_mixed_volume : cubicMixedVolume roundCubeCubeBallPolynomial = 2 := by
  rw [cubicMixedVolume, ← cubic_cube_difference_eq_trilinear_coeff _ round_cube_cube_ball_homogeneous,
    cubicCubeDifference, round_cube_cube_ball_eval 1 1 1, round_cube_cube_ball_eval 1 1 0,
    round_cube_cube_ball_eval 1 0 1, round_cube_cube_ball_eval 0 1 1, round_cube_cube_ball_eval 1 0 0,
    round_cube_cube_ball_eval 0 1 0, round_cube_cube_ball_eval 0 0 1, round_cube_cube_ball_eval 0 0 0]
  ring

/-- Mixed volume of one unit cube and two Euclidean unit balls. -/
theorem round_cube_ball_ball_mixed_volume : cubicMixedVolume roundCubeBallBallPolynomial = Real.pi := by
  rw [cubicMixedVolume, ← cubic_cube_difference_eq_trilinear_coeff _ round_cube_ball_ball_homogeneous,
    cubicCubeDifference, round_cube_ball_ball_eval 1 1 1, round_cube_ball_ball_eval 1 1 0,
    round_cube_ball_ball_eval 1 0 1, round_cube_ball_ball_eval 0 1 1, round_cube_ball_ball_eval 1 0 0,
    round_cube_ball_ball_eval 0 1 0, round_cube_ball_ball_eval 0 0 1, round_cube_ball_ball_eval 0 0 0]
  ring

end

end MathLibrary.Geometry
