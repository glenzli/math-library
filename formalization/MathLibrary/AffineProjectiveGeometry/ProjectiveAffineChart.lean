import MathLibrary.AffineProjectiveGeometry.ProjectiveLineEquations

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveAffineChart

open AffineLinesAndPlanes (Space3)
open ProjectiveIncidence ProjectiveLineEquations

noncomputable section

/-- Representatives with third coordinate one agree as points exactly when their affine coordinates agree. -/
theorem chartPoint_eq_iff {x y u v : ℝ} : chartPoint x y = chartPoint u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
    have hz := congrArg (fun w : Space3 => w.2.2) hk
    change k * 1 = 1 at hz
    rw [mul_one] at hz
    have hx := congrArg (fun w : Space3 => w.1) hk
    have hy := congrArg (fun w : Space3 => w.2.1) hk
    change k * u = x at hx
    change k * v = y at hy
    subst k
    simpa only [one_mul] using And.intro hx.symm hy.symm
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Math Workspace anchor: h-e48aba42a0217c61. The affine chart is the image of normalized points. -/
def affineChart : Set Point := Set.range (fun v : ℝ × ℝ => chartPoint v.1 v.2)

/-- A nonzero representative is in the affine chart exactly when its third coordinate is nonzero. -/
theorem mk_mem_affineChart_iff {w : Space3} (hw : w ≠ 0) :
    Projectivization.mk ℝ w hw ∈ affineChart ↔ w.2.2 ≠ 0 := by
  rw [← can_normalize_iff hw]
  exact ⟨fun ⟨v, hv⟩ => ⟨v.1, v.2, hv.symm⟩, fun ⟨x, y, h⟩ => ⟨(x, y), h.symm⟩⟩

/-- Normalized representatives identify the affine chart with the real plane. -/
def affineChartEquiv : (ℝ × ℝ) ≃ {p : Point // p ∈ affineChart} := by
  refine Equiv.ofBijective (fun v => ⟨chartPoint v.1 v.2, ⟨v, rfl⟩⟩) ⟨?_, ?_⟩
  · intro u v h
    obtain ⟨h₁, h₂⟩ := chartPoint_eq_iff.mp (congrArg Subtype.val h)
    exact Prod.ext h₁ h₂
  · rintro ⟨p, v, rfl⟩
    exact ⟨v, rfl⟩

@[simp] theorem affineChartEquiv_val (v : ℝ × ℝ) :
    (affineChartEquiv v).val = chartPoint v.1 v.2 := rfl

/-- The inverse affine coordinates are computed by dividing by the third coordinate of any representative. -/
theorem affineChartEquiv_symm_mk {w : Space3} (hw : w ≠ 0) (hz : w.2.2 ≠ 0) :
    affineChartEquiv.symm ⟨Projectivization.mk ℝ w hw, (mk_mem_affineChart_iff hw).mpr hz⟩ =
      (w.1 / w.2.2, w.2.1 / w.2.2) := by
  let p : {p : Point // p ∈ affineChart} := ⟨Projectivization.mk ℝ w hw, (mk_mem_affineChart_iff hw).mpr hz⟩
  let v := affineChartEquiv.symm p
  have he : Projectivization.mk ℝ w hw = chartPoint v.1 v.2 :=
    (congrArg Subtype.val (affineChartEquiv.apply_symm_apply p)).symm
  obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp he
  have hthird := congrArg (fun u : Space3 => u.2.2) hk
  change k * 1 = w.2.2 at hthird
  rw [mul_one] at hthird
  change v = (w.1 / w.2.2, w.2.1 / w.2.2)
  apply Prod.ext
  · have hx := congrArg (fun u : Space3 => u.1) hk
    change k * v.1 = w.1 at hx
    exact (eq_div_iff hz).2 (by simpa [hthird, mul_comm] using hx)
  · have hy := congrArg (fun u : Space3 => u.2.1) hk
    change k * v.2 = w.2.1 at hy
    exact (eq_div_iff hz).2 (by simpa [hthird, mul_comm] using hy)

private theorem infinity_coefficients_ne_zero : ((0, 0, 1) : Space3) ≠ 0 := by
  intro h
  have hz := congrArg (fun w : Space3 => w.2.2) h
  norm_num at hz

/-- The line at infinity is the line with homogeneous equation `z = 0`. -/
def infinityLine : Line := equationLine (0, 0, 1) infinity_coefficients_ne_zero

/-- A nonzero representative belongs to the line at infinity exactly when its third coordinate is zero. -/
theorem mk_on_infinityLine_iff {w : Space3} (hw : w ≠ 0) :
    OnLine (Projectivization.mk ℝ w hw) infinityLine ↔ w.2.2 = 0 := by
  rw [infinityLine, on_equationLine_iff]
  simp

/-- The points of the line at infinity are precisely the points outside the affine chart. -/
theorem on_infinityLine_iff (p : Point) : OnLine p infinityLine ↔ p ∉ affineChart := by
  induction p using Projectivization.ind with
  | h w hw => simp [mk_on_infinityLine_iff hw, mk_mem_affineChart_iff hw]

section ExerciseOne

private theorem exerciseP_ne_zero (t : ℝ) : ((2, t, 4) : Space3) ≠ 0 := by
  intro h
  have hx := congrArg (fun w : Space3 => w.1) h
  norm_num at hx

private theorem exerciseQ_ne_zero : ((-1, 3, -2) : Space3) ≠ 0 := by
  intro h
  have hx := congrArg (fun w : Space3 => w.1) h
  norm_num at hx

private theorem exerciseL_ne_zero : ((1, 2, -1) : Space3) ≠ 0 := by
  intro h
  have hx := congrArg (fun w : Space3 => w.1) h
  norm_num at hx

/-- The representative `(2,t,4)` in exercise 2.1. -/
def exerciseP (t : ℝ) : Point := Projectivization.mk ℝ (2, t, 4) (exerciseP_ne_zero t)

/-- The representative `(-1,3,-2)` in exercise 2.1. -/
def exerciseQ : Point := Projectivization.mk ℝ (-1, 3, -2) exerciseQ_ne_zero

/-- The line with coefficients `(1,2,-1)` in exercise 2.1. -/
def exerciseL : Line := equationLine (1, 2, -1) exerciseL_ne_zero

/-- Math Workspace anchor: h-9354c64f5c2f2e76. The two points agree precisely for `t = -6`. -/
theorem exerciseP_eq_Q_iff (t : ℝ) : exerciseP t = exerciseQ ↔ t = -6 := by
  unfold exerciseP exerciseQ
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
    have hx := congrArg (fun w : Space3 => w.1) hk
    have hy := congrArg (fun w : Space3 => w.2.1) hk
    change k * (-1) = 2 at hx
    change k * 3 = t at hy
    linarith
  · rintro rfl
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    refine ⟨-2, ?_⟩
    ext <;> norm_num [smul_eq_mul]

/-- The variable point of the exercise is on the given line precisely for `t = 1`. -/
theorem exerciseP_on_L_iff (t : ℝ) : OnLine (exerciseP t) exerciseL ↔ t = 1 := by
  rw [exerciseP, exerciseL, on_equationLine_iff]
  change (1 : ℝ) * 2 + 2 * t + (-1) * 4 = 0 ↔ t = 1
  constructor <;> intro h <;> linarith

/-- The fixed point of the exercise has affine coordinates `(1/2,-3/2)`. -/
theorem exerciseQ_coordinates (h : exerciseQ ∈ affineChart) :
    affineChartEquiv.symm ⟨exerciseQ, h⟩ = (1 / 2, -3 / 2) := by
  change affineChartEquiv.symm ⟨Projectivization.mk ℝ (-1, 3, -2) exerciseQ_ne_zero, h⟩ = _
  rw [affineChartEquiv_symm_mk exerciseQ_ne_zero (by norm_num)]
  norm_num

/-- The fixed point really lies in the domain of the affine chart. -/
theorem exerciseQ_mem_affineChart : exerciseQ ∈ affineChart := by
  rw [exerciseQ, mk_mem_affineChart_iff]
  norm_num

end ExerciseOne

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveAffineChart
