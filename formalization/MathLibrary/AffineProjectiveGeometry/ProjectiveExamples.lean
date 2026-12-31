import MathLibrary.AffineProjectiveGeometry.ProjectiveInfinity

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveExamples

open AffineLinesAndPlanes (Space3)
open AffineCombinationFibers (Plane)
open ProjectiveIncidence ProjectiveLineEquations ProjectiveAffineChart ProjectiveExtensions ProjectiveInfinity

noncomputable section

private theorem first_nonzero {w : Space3} (h : w.1 ≠ 0) : w ≠ 0 :=
  fun hz => h (congrArg (fun v : Space3 => v.1) hz)

private theorem second_nonzero {w : Space3} (h : w.2.1 ≠ 0) : w ≠ 0 :=
  fun hz => h (congrArg (fun v : Space3 => v.2.1) hz)

section JoinAndMeet

/-- The two given points of example 2.7 are distinct. -/
theorem examplePoints_ne : chartPoint 1 0 ≠ chartPoint 0 2 := by
  rw [ne_eq, chartPoint_eq_iff]
  norm_num

/-- The line with equation `2x + y - 2z = 0`. -/
def exampleJoinLine : Line := equationLine (2, 1, -2) (first_nonzero (by norm_num))

/-- The line with equation `x - y = 0`. -/
def exampleCrossLine : Line := equationLine (1, -1, 0) (first_nonzero (by norm_num))

/-- Math Workspace anchor: h-1ec0a16e90bc0122. The join has equation `2x + y - 2z = 0`. -/
theorem example_join : join (chartPoint 1 0) (chartPoint 0 2) examplePoints_ne = exampleJoinLine := by
  apply (unique_join examplePoints_ne).unique ⟨le_sup_left, le_sup_right⟩
  constructor
  · exact (chartPoint_on_equationLine_iff (first_nonzero (w := (2, 1, -2)) (by norm_num)) (1, 0)).mpr (by norm_num)
  · exact (chartPoint_on_equationLine_iff (first_nonzero (w := (2, 1, -2)) (by norm_num)) (0, 2)).mpr (by norm_num)

/-- The two lines of the example are distinct. -/
theorem exampleLines_ne : exampleJoinLine ≠ exampleCrossLine := by
  intro h
  unfold exampleJoinLine exampleCrossLine at h
  obtain ⟨k, _, hk⟩ := (equationLine_eq_iff _ _).mp h
  have hz := congrArg (fun w : Space3 => w.2.2) hk
  change (-2 : ℝ) = k * 0 at hz
  norm_num at hz

/-- The meet of the computed line and `x-y=0` is the point `[2:2:3]`. -/
theorem example_meet : meet exampleJoinLine exampleCrossLine exampleLines_ne =
    Projectivization.mk ℝ (2, 2, 3) (first_nonzero (by norm_num)) := by
  apply (unique_meet exampleLines_ne).unique (meet_on_both exampleLines_ne)
  constructor
  · rw [exampleJoinLine, on_equationLine_iff]
    norm_num
  · rw [exampleCrossLine, on_equationLine_iff]
    norm_num

end JoinAndMeet

section Repetitions

/-- The line with equation `y = 0`. -/
def axisLine : Line := equationLine (0, 1, 0) (second_nonzero (by norm_num))

/-- The point `[1:0:0]`. -/
def firstAxisPoint : Point := Projectivization.mk ℝ (1, 0, 0) (first_nonzero (by norm_num))

/-- The point `[0:1:0]`. -/
def secondAxisPoint : Point := Projectivization.mk ℝ (0, 1, 0) (second_nonzero (by norm_num))

/-- Math Workspace anchor: h-0653466883289d9a. Repeating `[1:0:0]` gives two common lines. -/
theorem repeated_point_has_distinct_lines :
    axisLine ≠ infinityLine ∧ OnLine firstAxisPoint axisLine ∧ OnLine firstAxisPoint infinityLine := by
  refine ⟨(equationLine_ne_infinity_iff (second_nonzero (w := (0, 1, 0)) (by norm_num))).mpr ?_, ?_, ?_⟩
  · intro h
    have hy := congrArg Prod.snd h
    norm_num at hy
  · rw [firstAxisPoint, axisLine, on_equationLine_iff]
    norm_num
  · rw [firstAxisPoint, mk_on_infinityLine_iff]

/-- Repeating `z = 0` gives at least two common points, `[1:0:0]` and `[0:1:0]`. -/
theorem repeated_line_has_distinct_points :
    firstAxisPoint ≠ secondAxisPoint ∧ OnLine firstAxisPoint infinityLine ∧ OnLine secondAxisPoint infinityLine := by
  refine ⟨?_, repeated_point_has_distinct_lines.2.2, ?_⟩
  · intro h
    unfold firstAxisPoint secondAxisPoint at h
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
    have hx := congrArg (fun w : Space3 => w.1) hk
    change k * 0 = 1 at hx
    norm_num at hx
  · rw [secondAxisPoint, mk_on_infinityLine_iff]

end Repetitions

section VariableSlope

/-- The projective line with equation `y-mx-z=0`. -/
def slopeLine (m : ℝ) : Line := equationLine (-m, 1, -1) (second_nonzero (by norm_num))

/-- The affine trace of the horizontal axis is `v = 0`. -/
theorem axisLine_trace (q : Plane) : OnLine (chartPoint q.1 q.2) axisLine ↔ q.2 = 0 := by
  rw [axisLine, chartPoint_on_equationLine_iff]
  simp

/-- The affine trace of the moving line is `v = mu+1`. -/
theorem slopeLine_trace (m : ℝ) (q : Plane) : OnLine (chartPoint q.1 q.2) (slopeLine m) ↔ q.2 = m * q.1 + 1 := by
  rw [slopeLine, chartPoint_on_equationLine_iff]
  simp only [neg_mul, one_mul]
  constructor <;> intro h <;> linarith only [h]

/-- The two lines are distinct for every real slope. -/
theorem axis_ne_slope (m : ℝ) : axisLine ≠ slopeLine m := by
  intro h
  unfold axisLine slopeLine at h
  obtain ⟨k, _, hk⟩ := (equationLine_eq_iff _ _).mp h
  have hy := congrArg (fun w : Space3 => w.2.1) hk
  have hz := congrArg (fun w : Space3 => w.2.2) hk
  change (1 : ℝ) = k * 1 at hy
  change (0 : ℝ) = k * (-1) at hz
  linarith only [hy, hz]

/-- Math Workspace anchor: h-c0061b7aec6e6e5f. The unique intersection is `[-1:0:m]`. -/
theorem slope_meet (m : ℝ) : meet axisLine (slopeLine m) (axis_ne_slope m) =
    Projectivization.mk ℝ (-1, 0, m) (first_nonzero (by norm_num)) := by
  apply (unique_meet (axis_ne_slope m)).unique (meet_on_both (axis_ne_slope m))
  constructor
  · rw [axisLine, on_equationLine_iff]
    norm_num
  · rw [slopeLine, on_equationLine_iff]
    simp only [normalForm_apply]
    ring

/-- The nonzero-slope intersection is finite with coordinates `(-1/m,0)`. -/
theorem slope_meet_coordinates (m : ℝ) (hm : m ≠ 0) :
    ∃ h : meet axisLine (slopeLine m) (axis_ne_slope m) ∈ affineChart,
      affineChartEquiv.symm ⟨meet axisLine (slopeLine m) (axis_ne_slope m), h⟩ = (-1 / m, 0) := by
  rw [slope_meet]
  have hrep := first_nonzero (w := (-1, 0, m)) (by norm_num)
  exact ⟨(mk_mem_affineChart_iff hrep).mpr hm, by rw [affineChartEquiv_symm_mk hrep hm]; simp⟩

/-- At slope zero the meet is the same point at infinity as `[1:0:0]`. -/
theorem slope_zero_meet : meet axisLine (slopeLine 0) (axis_ne_slope 0) = firstAxisPoint := by
  rw [slope_meet, firstAxisPoint]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨-1, ?_⟩
  ext <;> norm_num [smul_eq_mul]

/-- At slope zero the two original affine lines have no common affine point. -/
theorem slope_zero_affine_disjoint (q : Plane) :
    ¬ (OnLine (chartPoint q.1 q.2) axisLine ∧ OnLine (chartPoint q.1 q.2) (slopeLine 0)) := by
  rw [axisLine_trace, slopeLine_trace]
  simp only [zero_mul, zero_add]
  rintro ⟨h₁, h₂⟩
  linarith only [h₁, h₂]

end VariableSlope

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveExamples
