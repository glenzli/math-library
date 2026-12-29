import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MathLibrary.GeometricMeasureTheory

/-- An actual axis-aligned open rectangle in Cartesian coordinates. -/
def planar_open_box (a b c d : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d

private theorem real_Ioo_add_Ioo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Ioo a b + Ioo c d = Ioo (a + c) (b + d) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨add_lt_add hx.1 hy.1, add_lt_add hx.2 hy.2⟩
  · intro hz
    let L := (b - a) + (d - c)
    let u := (z - (a + c)) / L
    have hL : 0 < L := by dsimp [L]; linarith
    have hu0 : 0 < u := div_pos (sub_pos.mpr hz.1) hL
    have hu1 : u < 1 := (div_lt_one hL).2 (by dsimp [L]; linarith [hz.2])
    have hMass : u * L = z - (a + c) := div_mul_cancel₀ _ hL.ne'
    refine ⟨a + u * (b - a), ⟨?_, ?_⟩, c + u * (d - c), ⟨?_, ?_⟩, ?_⟩
    · linarith [mul_pos hu0 (sub_pos.mpr hab)]
    · nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hab)]
    · linarith [mul_pos hu0 (sub_pos.mpr hcd)]
    · nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hcd)]
    · dsimp only [L] at hMass
      linarith

theorem planar_open_box_add {a b c d p q r s : ℝ}
    (hab : a < b) (hcd : c < d) (hpq : p < q) (hrs : r < s) :
    planar_open_box a b c d + planar_open_box p q r s =
      planar_open_box (a + p) (b + q) (c + r) (d + s) := by
  simp only [planar_open_box, prod_add_prod_comm, real_Ioo_add_Ioo hab hpq, real_Ioo_add_Ioo hcd hrs]

theorem planar_open_box_smul {k : ℝ} (hk : 0 < k) (a b c d : ℝ) :
    k • planar_open_box a b c d = planar_open_box (k * a) (k * b) (k * c) (k * d) := by
  simp only [planar_open_box, smul_set_prod, LinearOrderedField.smul_Ioo hk]

theorem planar_open_box_measure (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ)) (planar_open_box a b c d) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo a b ×ˢ Ioo c d) = _
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

theorem planar_open_box_translate (p : ℝ × ℝ) (a b c d : ℝ) :
    p +ᵥ planar_open_box a b c d =
      planar_open_box (p.1 + a) (p.1 + b) (p.2 + c) (p.2 + d) := by
  change (fun x : ℝ × ℝ => p + x) '' planar_open_box a b c d = _
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨⟨hy0, hy1⟩, ⟨hy2, hy3⟩⟩
    change (p.1 + y.1 ∈ Ioo (p.1 + a) (p.1 + b)) ∧ (p.2 + y.2 ∈ Ioo (p.2 + c) (p.2 + d))
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hx
    rcases hx with ⟨⟨hx0, hx1⟩, ⟨hx2, hx3⟩⟩
    refine ⟨(x.1 - p.1, x.2 - p.2), ?_, ?_⟩
    · exact ⟨⟨lt_sub_iff_add_lt.mpr (by linarith), sub_lt_iff_lt_add.mpr (by linarith)⟩,
        ⟨lt_sub_iff_add_lt.mpr (by linarith), sub_lt_iff_lt_add.mpr (by linarith)⟩⟩
    · ext <;> change _ + (_ - _) = _ <;> ring

def disconnected_unit_square_region : Set (ℝ × ℝ) :=
  planar_open_box 0 1 0 1 ∪ (((3, 0) : ℝ × ℝ) +ᵥ planar_open_box 0 1 0 1)

private theorem planar_open_box_measurable (a b c d : ℝ) : MeasurableSet (planar_open_box a b c d) :=
  measurableSet_Ioo.prod measurableSet_Ioo

private theorem planar_open_box_disjoint_x {a b c d p q r s : ℝ} (h : b ≤ p) :
    Disjoint (planar_open_box a b c d) (planar_open_box p q r s) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  exact (not_lt_of_ge h) (hy.1.1.trans hx.1.2)

/-- The true Minkowski sum still has the horizontal gap from 2 to 3.

Math Workspace anchor: h-be545114d117c7c8
-/
theorem disconnected_unit_squares_sum :
    disconnected_unit_square_region + planar_open_box 0 1 0 1 =
      planar_open_box 0 2 0 2 ∪ planar_open_box 3 5 0 2 := by
  norm_num [disconnected_unit_square_region, planar_open_box_translate, Set.union_add, planar_open_box_add]

theorem disconnected_unit_squares_sum_gap {p : ℝ × ℝ}
    (hp : p ∈ disconnected_unit_square_region + planar_open_box 0 1 0 1) :
    p.1 ∉ Icc 2 3 := by
  rw [disconnected_unit_squares_sum] at hp
  rintro ⟨hp2, hp3⟩
  rcases hp with hp | hp
  · exact (not_lt_of_ge hp2) hp.1.2
  · exact (not_lt_of_ge hp3) hp.1.1

local notation "Area" => (volume : Measure (ℝ × ℝ))

theorem disconnected_unit_squares_volume : (Area).real disconnected_unit_square_region = 2 := by
  have hD : Disjoint (planar_open_box 0 1 0 1) (planar_open_box 3 4 0 1) :=
    planar_open_box_disjoint_x (by norm_num)
  have hShape : disconnected_unit_square_region = planar_open_box 0 1 0 1 ∪ planar_open_box 3 4 0 1 := by
    norm_num [disconnected_unit_square_region, planar_open_box_translate]
  rw [hShape, measureReal_def, measure_union hD (planar_open_box_measurable 3 4 0 1),
    planar_open_box_measure, planar_open_box_measure]
  norm_num

/-- The true area of the two expanded squares, with their gap intact.

Math Workspace anchor: h-cfd9300dbcc7e4f7
-/
theorem disconnected_unit_squares_sum_volume :
    (Area).real (disconnected_unit_square_region + planar_open_box 0 1 0 1) = 8 := by
  have hD : Disjoint (planar_open_box 0 2 0 2) (planar_open_box 3 5 0 2) :=
    planar_open_box_disjoint_x (by norm_num)
  rw [disconnected_unit_squares_sum, measureReal_def,
    measure_union hD (planar_open_box_measurable 3 5 0 2),
    planar_open_box_measure, planar_open_box_measure]
  norm_num

theorem disconnected_unit_squares_brunn_minkowski_strict :
    (Real.sqrt ((Area).real disconnected_unit_square_region) +
      Real.sqrt ((Area).real (planar_open_box 0 1 0 1))) ^ 2 <
      (Area).real (disconnected_unit_square_region + planar_open_box 0 1 0 1) := by
  have hSquare : (Area).real (planar_open_box 0 1 0 1) = 1 := by
    rw [measureReal_def, planar_open_box_measure]
    norm_num
  rw [disconnected_unit_squares_volume, hSquare, Real.sqrt_one, disconnected_unit_squares_sum_volume]
  have hs : Real.sqrt 2 ≤ 2 := by
    calc
      Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  nlinarith only [hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end MathLibrary.GeometricMeasureTheory
