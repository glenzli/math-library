import MathLibrary.AffineProjectiveGeometry.ProjectiveInfinity

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateExercises

open AffineLinesAndPlanes (Space3)
open AffineCombinationFibers (Plane)
open ProjectiveIncidence ProjectiveLineEquations ProjectiveAffineChart ProjectiveExtensions ProjectiveInfinity

noncomputable section

private theorem ne_zero_of_first {w : Space3} (hx : w.1 ≠ 0) : w ≠ 0 :=
  fun h => hx (congrArg (fun v : Space3 => v.1) h)

private theorem ne_zero_of_second {w : Space3} (hy : w.2.1 ≠ 0) : w ≠ 0 :=
  fun h => hy (congrArg (fun v : Space3 => v.2.1) h)

section ExerciseTwo

private theorem directionTwo_ne_zero : ((2, -1) : Plane) ≠ 0 := by
  intro h
  have hx := congrArg Prod.fst h
  norm_num at hx

/-- The point `[2:-1:0]` in exercise 2.2. -/
def exerciseTwoD : Point := directionPoint directionTwo_ne_zero

/-- The line with equation `x + 2y - 5z = 0`. -/
def exerciseTwoLine : Line := equationLine (1, 2, -5) (ne_zero_of_first (by norm_num))

/-- The line with equation `x = 0`. -/
def exerciseTwoCross : Line := equationLine (1, 0, 0) (ne_zero_of_first (by norm_num))

/-- The finite point and the point at infinity are distinct. -/
theorem exerciseTwo_points_ne : chartPoint 1 2 ≠ exerciseTwoD := by
  intro h
  have hp : chartPoint 1 2 ∈ affineChart := ⟨(1, 2), rfl⟩
  exact (on_infinityLine_iff exerciseTwoD).mp (directionPoint_on_infinityLine directionTwo_ne_zero) (h ▸ hp)

private theorem on_exerciseTwoLine : OnLine (chartPoint 1 2) exerciseTwoLine ∧ OnLine exerciseTwoD exerciseTwoLine := by
  constructor
  · have h := chartPoint_on_equationLine_iff (ne_zero_of_first (w := (1, 2, -5)) (by norm_num)) (1, 2)
    exact h.mpr (by norm_num)
  · rw [exerciseTwoD, directionPoint, exerciseTwoLine, on_equationLine_iff]
    norm_num

/-- Math Workspace anchor: h-ae1de970b57fae3c. The join has equation `x + 2y - 5z = 0`. -/
theorem exerciseTwo_join : join (chartPoint 1 2) exerciseTwoD exerciseTwo_points_ne = exerciseTwoLine :=
  (unique_join exerciseTwo_points_ne).unique ⟨le_sup_left, le_sup_right⟩ on_exerciseTwoLine

/-- The two lines used for the intersection in exercise 2.2 are distinct. -/
theorem exerciseTwo_lines_ne : exerciseTwoLine ≠ exerciseTwoCross := by
  intro h
  unfold exerciseTwoLine exerciseTwoCross at h
  obtain ⟨k, _, hk⟩ := (equationLine_eq_iff _ _).mp h
  have hy := congrArg (fun w : Space3 => w.2.1) hk
  change (2 : ℝ) = k * 0 at hy
  norm_num at hy

private theorem exerciseTwoPoint_ne_zero : ((0, 5, 2) : Space3) ≠ 0 := ne_zero_of_second (by norm_num)

/-- The intersection with `x = 0` is the point `[0:5:2]`. -/
theorem exerciseTwo_meet : meet exerciseTwoLine exerciseTwoCross exerciseTwo_lines_ne =
    Projectivization.mk ℝ (0, 5, 2) exerciseTwoPoint_ne_zero := by
  apply (unique_meet exerciseTwo_lines_ne).unique (meet_on_both exerciseTwo_lines_ne)
  constructor
  · rw [exerciseTwoLine, on_equationLine_iff]
    norm_num
  · rw [exerciseTwoCross, on_equationLine_iff]
    norm_num

/-- The intersection has affine coordinates `(0,5/2)`. -/
theorem exerciseTwo_meet_coordinates :
    ∃ h : meet exerciseTwoLine exerciseTwoCross exerciseTwo_lines_ne ∈ affineChart,
      affineChartEquiv.symm ⟨meet exerciseTwoLine exerciseTwoCross exerciseTwo_lines_ne, h⟩ = (0, 5 / 2) := by
  rw [exerciseTwo_meet]
  have hz : ((0, 5, 2) : Space3).2.2 ≠ 0 := by norm_num
  exact ⟨(mk_mem_affineChart_iff exerciseTwoPoint_ne_zero).mpr hz, by
    rw [affineChartEquiv_symm_mk exerciseTwoPoint_ne_zero hz]
    norm_num⟩

/-- The computed line has affine base `(1,2)` and direction subspace `ℝ(2,-1)`. -/
theorem exerciseTwo_direction (v : Plane) : OnLine (chartPoint v.1 v.2) exerciseTwoLine ↔
    v ∈ AffineSubspace.mk' (1, 2) (ℝ ∙ ((2, -1) : Plane)) := by
  have hbase : ((1, 2) : Plane) ∈ AffineSubspace.mk' (1, 2) (ℝ ∙ ((2, -1) : Plane)) :=
    AffineSubspace.self_mem_mk' _ _
  have hExtP : OnLine (chartPoint 1 2) (extensionThrough (1, 2) directionTwo_ne_zero) :=
    (extensionThrough_trace (1, 2) directionTwo_ne_zero (1, 2)).mpr hbase
  have he := (unique_join exerciseTwo_points_ne).unique on_exerciseTwoLine
    ⟨hExtP, directionPoint_on_extensionThrough (1, 2) directionTwo_ne_zero⟩
  rw [he, extensionThrough_trace]

end ExerciseTwo

section ExerciseThree

/-- The fixed line with equation `x - y + z = 0`. -/
def exerciseThreeL : Line := equationLine (1, -1, 1) (ne_zero_of_first (by norm_num))

/-- The parameterized line with equation `s x - 2 y + t z = 0`. -/
def exerciseThreeM (s t : ℝ) : Line := equationLine (s, -2, t) (ne_zero_of_second (by norm_num))

/-- The two lines coincide exactly at the parameter pair `(2,2)`. -/
theorem exerciseThree_coincident_iff (s t : ℝ) : exerciseThreeM s t = exerciseThreeL ↔ (s, t) = (2, 2) := by
  unfold exerciseThreeM exerciseThreeL
  rw [equationLine_eq_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    have hx := congrArg (fun w : Space3 => w.1) hk
    have hy := congrArg (fun w : Space3 => w.2.1) hk
    have hz := congrArg (fun w : Space3 => w.2.2) hk
    change s = k * 1 at hx
    change (-2 : ℝ) = k * (-1) at hy
    change t = k * 1 at hz
    exact Prod.ext (by linarith) (by linarith)
  · rintro h
    obtain ⟨hs, ht⟩ := Prod.mk.inj h
    subst s
    subst t
    refine ⟨2, by norm_num, ?_⟩
    ext <;> norm_num [smul_eq_mul]

/-- The lines are distinct at every other parameter pair. -/
theorem exerciseThree_distinct {s t : ℝ} (h : (s, t) ≠ (2, 2)) : exerciseThreeL ≠ exerciseThreeM s t :=
  fun he => h ((exerciseThree_coincident_iff s t).mp he.symm)

private theorem exerciseThreeRep_ne_zero {s t : ℝ} (h : (s, t) ≠ (2, 2)) :
    ((2 - t, s - t, s - 2) : Space3) ≠ 0 := by
  intro hz
  have hx := congrArg (fun w : Space3 => w.1) hz
  have hthird := congrArg (fun w : Space3 => w.2.2) hz
  change 2 - t = 0 at hx
  change s - 2 = 0 at hthird
  exact h (Prod.ext (by linarith) (by linarith))

/-- Math Workspace anchor: h-966e03cee9920435. For distinct lines the meet is `[2-t:s-t:s-2]`. -/
theorem exerciseThree_meet {s t : ℝ} (h : (s, t) ≠ (2, 2)) :
    meet exerciseThreeL (exerciseThreeM s t) (exerciseThree_distinct h) =
      Projectivization.mk ℝ (2 - t, s - t, s - 2) (exerciseThreeRep_ne_zero h) := by
  apply (unique_meet (exerciseThree_distinct h)).unique (meet_on_both _)
  constructor
  · rw [exerciseThreeL, on_equationLine_iff]
    simp only [normalForm_apply]
    ring
  · rw [exerciseThreeM, on_equationLine_iff]
    simp only [normalForm_apply]
    ring

/-- For distinct lines, the common point is at infinity precisely when `s = 2`. -/
theorem exerciseThree_meet_at_infinity_iff {s t : ℝ} (h : (s, t) ≠ (2, 2)) :
    OnLine (meet exerciseThreeL (exerciseThreeM s t) (exerciseThree_distinct h)) infinityLine ↔ s = 2 := by
  rw [exerciseThree_meet h, mk_on_infinityLine_iff]
  exact sub_eq_zero

/-- At `s = 2` the common point is the fixed point `[1:1:0]`. -/
theorem exerciseThree_meet_at_s_two {t : ℝ} (h : ((2 : ℝ), t) ≠ (2, 2)) :
    meet exerciseThreeL (exerciseThreeM 2 t) (exerciseThree_distinct h) =
      Projectivization.mk ℝ (1, 1, 0) (ne_zero_of_first (by norm_num)) := by
  rw [exerciseThree_meet h]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨2 - t, ?_⟩
  ext <;> simp [smul_eq_mul]

/-- For `s ≠ 2` the meet has the two affine coordinates from the solution. -/
theorem exerciseThree_meet_coordinates {s t : ℝ} (h : (s, t) ≠ (2, 2)) (hs : s ≠ 2) :
    ∃ hz : meet exerciseThreeL (exerciseThreeM s t) (exerciseThree_distinct h) ∈ affineChart,
      affineChartEquiv.symm ⟨meet exerciseThreeL (exerciseThreeM s t) (exerciseThree_distinct h), hz⟩ =
        ((2 - t) / (s - 2), (s - t) / (s - 2)) := by
  rw [exerciseThree_meet h]
  have hz := sub_ne_zero.mpr hs
  exact ⟨(mk_mem_affineChart_iff (exerciseThreeRep_ne_zero h)).mpr hz,
    affineChartEquiv_symm_mk (exerciseThreeRep_ne_zero h) hz⟩

end ExerciseThree

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateExercises
