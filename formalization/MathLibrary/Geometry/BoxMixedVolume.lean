import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace MathLibrary.Geometry

open scoped Pointwise BigOperators Polynomial Matrix
open MeasureTheory

noncomputable section

/-- The coordinate box from zero to the vector of side lengths. -/
def coordinateBox {ι : Type*} (length : ι → ℝ) : Set (ι → ℝ) := Set.Icc 0 length

/-- Coordinate boxes add by adding side lengths, including zero-length sides. -/
theorem coordinate_box_add {ι : Type*} {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coordinateBox a + coordinateBox b = coordinateBox (a + b) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
    exact ⟨add_nonneg hu.1 hv.1, add_le_add hu.2 hv.2⟩
  · intro hx
    let u : ι → ℝ := fun i => min (x i) (a i)
    let v : ι → ℝ := x - u
    apply Set.mem_add.mpr
    refine ⟨u, ⟨?_, ?_⟩, v, ⟨?_, ?_⟩, ?_⟩
    · exact fun i => le_min (hx.1 i) (ha i)
    · exact fun i => min_le_right (x i) (a i)
    · exact fun i => sub_nonneg.mpr (min_le_left (x i) (a i))
    · intro i
      change x i - min (x i) (a i) ≤ b i
      by_cases hi : x i ≤ a i
      · simpa [min_eq_left hi] using hb i
      · rw [min_eq_right (le_of_not_ge hi), sub_le_iff_le_add]
        simpa [add_comm] using hx.2 i
    · change u + (x - u) = x
      abel

/-- A nonnegative scalar multiplies the side lengths of a coordinate box. -/
theorem coordinate_box_smul {ι : Type*} (t : ℝ) (ht : 0 ≤ t) {a : ι → ℝ} (ha : 0 ≤ a) :
    t • coordinateBox a = coordinateBox (t • a) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    exact ⟨smul_nonneg ht hy.1, smul_le_smul_of_nonneg_left hy.2 ht⟩
  · intro hx
    apply Set.mem_smul_set.mpr
    rcases eq_or_lt_of_le ht with hzero | hpos
    · subst t
      have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
      exact ⟨0, ⟨le_rfl, ha⟩, by simp [hx0]⟩
    · let y : ι → ℝ := t⁻¹ • x
      refine ⟨y, ⟨smul_nonneg (inv_nonneg.mpr ht) hx.1, ?_⟩, ?_⟩
      · change t⁻¹ • x ≤ a
        simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using
          smul_le_smul_of_nonneg_left hx.2 (inv_nonneg.mpr ht)
      · rw [show y = t⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Length triples for the three-coordinate boxes in the mixed-volume exercise. -/
def boxLengths (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

private theorem box_lengths_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ boxLengths a b c := by
  intro i
  fin_cases i <;> assumption

/-- Actual Lebesgue volume of the sum of the dilated cube and rectangular box. -/
theorem sum_cube_box_volume (s t a b c : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (volume (s • coordinateBox (boxLengths 1 1 1) +
      t • coordinateBox (boxLengths a b c))).toReal =
      s ^ 3 + (a + b + c) * s ^ 2 * t + (a * b + a * c + b * c) * s * t ^ 2 +
      (a * b * c) * t ^ 3 := by
  have cube : 0 ≤ boxLengths 1 1 1 := box_lengths_nonneg 1 1 1 zero_le_one zero_le_one zero_le_one
  have rectangle := box_lengths_nonneg a b c ha hb hc
  rw [coordinate_box_smul s hs cube, coordinate_box_smul t ht rectangle,
    coordinate_box_add (smul_nonneg hs cube) (smul_nonneg ht rectangle)]
  unfold coordinateBox
  rw [Real.volume_Icc_pi_toReal (add_nonneg (smul_nonneg hs cube) (smul_nonneg ht rectangle))]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, sub_zero]
  change (s * 1 + t * a) * ((s * 1 + t * b) * ((s * 1 + t * c) * 1)) = _
  ring

/-- The volume polynomial after the homogeneous expression is restricted to `s = 1`. -/
def cubeBoxPolynomial (a b c : ℝ) : ℝ[X] :=
  (1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X) *
    (1 + Polynomial.C c * Polynomial.X)

private theorem cube_box_polynomial_expansion (a b c : ℝ) : cubeBoxPolynomial a b c =
    1 + Polynomial.C (a + b + c) * Polynomial.X +
      Polynomial.C (a * b + a * c + b * c) * Polynomial.X ^ 2 +
      Polynomial.C (a * b * c) * Polynomial.X ^ 3 := by
  unfold cubeBoxPolynomial
  simp only [map_add, map_mul]
  ring

/-- The two mixed coefficients, with the multiplicity-three normalization for a cube and a box. -/
theorem cube_box_mixed_coefficients (a b c : ℝ) :
    (cubeBoxPolynomial a b c).coeff 1 / 3 = (a + b + c) / 3 ∧
    (cubeBoxPolynomial a b c).coeff 2 / 3 = (a * b + a * c + b * c) / 3 := by
  rw [cube_box_polynomial_expansion]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_one]
  norm_num

/-- The normalized polynomial evaluates to the actual volume of the cube plus the dilated box. -/
theorem cube_box_polynomial_volume (t a b c : ℝ) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (cubeBoxPolynomial a b c).eval t =
      (volume (coordinateBox (boxLengths 1 1 1) + t • coordinateBox (boxLengths a b c))).toReal := by
  have h := sum_cube_box_volume 1 t a b c zero_le_one ht ha hb hc
  rw [one_smul] at h
  rw [h]
  simp [cubeBoxPolynomial]
  ring

/-- The witness and the cube have the mixed-volume values stated in the solution. -/
theorem cube_box_witness_coefficients :
    (cubeBoxPolynomial 2 1 (1 / 2)).coeff 1 / 3 = 7 / 6 ∧
      (cubeBoxPolynomial 1 1 1).coeff 1 / 3 = 1 := by
  rw [(cube_box_mixed_coefficients 2 1 (1 / 2)).1, (cube_box_mixed_coefficients 1 1 1).1]
  norm_num

/-- Side lengths `(2,1,1/2)` give a volume-preserving box with strictly larger first mixed volume. -/
theorem cube_box_equal_volume_strict_mixed :
    (volume (coordinateBox (boxLengths 2 1 (1 / 2)))).toReal =
        (volume (coordinateBox (boxLengths 1 1 1))).toReal ∧
      (cubeBoxPolynomial 1 1 1).coeff 1 / 3 < (cubeBoxPolynomial 2 1 (1 / 2)).coeff 1 / 3 := by
  constructor
  · have rectangle : 0 ≤ boxLengths 2 1 (1 / 2) :=
      box_lengths_nonneg 2 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have cube : 0 ≤ boxLengths 1 1 1 := box_lengths_nonneg 1 1 1 zero_le_one zero_le_one zero_le_one
    unfold coordinateBox
    rw [Real.volume_Icc_pi_toReal rectangle, Real.volume_Icc_pi_toReal cube]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Pi.zero_apply, sub_zero]
    change (2 : ℝ) * (1 * ((1 / 2) * 1)) = 1 * (1 * (1 * 1))
    norm_num
  · rw [cube_box_witness_coefficients.2, cube_box_witness_coefficients.1]
    norm_num

/-- The same box-volume expression with separate formal dilation variables. -/
def boxVolumePolynomial (a b c : ℝ) (s t : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  (s + MvPolynomial.C a * t) * (s + MvPolynomial.C b * t) *
    (s + MvPolynomial.C c * t)

/-- The exponent of the product of the three independent dilation variables. -/
def boxTrilinearDegree : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

private theorem coordinate_box_dilations_add {ι : Type*} {lengths : ι → ℝ}
    (hl : 0 ≤ lengths) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r • coordinateBox lengths + s • coordinateBox lengths = (r + s) • coordinateBox lengths := by
  rw [coordinate_box_smul r hr hl, coordinate_box_smul s hs hl,
    coordinate_box_smul (r + s) (add_nonneg hr hs) hl, add_smul,
    coordinate_box_add (smul_nonneg hr hl) (smul_nonneg hs hl)]

/-- With three independent dilations, the volume polynomial for two cubes
and one box uses the first two variables for the two cubes. -/
theorem two_cubes_box_polynomial_volume (r s t a b c : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    MvPolynomial.eval ![r, s, t]
      (boxVolumePolynomial a b c (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 2)) =
      (volume (r • coordinateBox (boxLengths 1 1 1) +
        s • coordinateBox (boxLengths 1 1 1) +
        t • coordinateBox (boxLengths a b c))).toReal := by
  have cube : 0 ≤ boxLengths 1 1 1 := box_lengths_nonneg 1 1 1 zero_le_one zero_le_one zero_le_one
  rw [coordinate_box_dilations_add cube r s hr hs,
    sum_cube_box_volume (r + s) t a b c (add_nonneg hr hs) ht ha hb hc]
  simp [boxVolumePolynomial]
  ring

/-- With one cube and two box slots, the second and third dilation variables
belong to the two copies of the box. -/
theorem cube_two_boxes_polynomial_volume (r s t a b c : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    MvPolynomial.eval ![r, s, t]
      (boxVolumePolynomial a b c (MvPolynomial.X 0) (MvPolynomial.X 1 + MvPolynomial.X 2)) =
      (volume (r • coordinateBox (boxLengths 1 1 1) +
        s • coordinateBox (boxLengths a b c) +
        t • coordinateBox (boxLengths a b c))).toReal := by
  have boxNonneg := box_lengths_nonneg a b c ha hb hc
  rw [add_assoc, coordinate_box_dilations_add boxNonneg s t hs ht,
    sum_cube_box_volume r (s + t) a b c hr (add_nonneg hs ht) ha hb hc]
  simp [boxVolumePolynomial]
  ring

set_option maxRecDepth 4096 in
/-- The all-variables coefficient, divided by `3!`, recovers both grouped
coefficients divided by three. -/
theorem box_trilinear_mixed_coefficients (a b c : ℝ) :
    (boxVolumePolynomial a b c (MvPolynomial.X 0 + MvPolynomial.X 1)
        (MvPolynomial.X 2)).coeff boxTrilinearDegree / 6 = (a + b + c) / 3 ∧
    (boxVolumePolynomial a b c (MvPolynomial.X 0)
        (MvPolynomial.X 1 + MvPolynomial.X 2)).coeff boxTrilinearDegree / 6 =
      (a * b + a * c + b * c) / 3 := by
  constructor <;>
    simp only [boxVolumePolynomial, MvPolynomial.X, ← MvPolynomial.monomial_zero',
      mul_add, add_mul, MvPolynomial.monomial_mul, zero_add, mul_one, one_mul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_monomial] <;>
    norm_num [boxTrilinearDegree, Finsupp.ext_iff, Finsupp.add_apply, Finsupp.single_apply,
      Fin.forall_fin_succ] <;> norm_num [Fin.ext_iff, Fin.val_succ] <;> ring

/-- The equal-volume counterexample expressed directly with the coefficient
of the product of all three independent dilation variables. -/
theorem box_trilinear_equal_volume_counterexample :
    (volume (coordinateBox (boxLengths 2 1 (1 / 2)))).toReal =
      (volume (coordinateBox (boxLengths 1 1 1))).toReal ∧
    let r := boxVolumePolynomial 2 1 (1 / 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 2)
    let c := boxVolumePolynomial 1 1 1 (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 2)
    r.coeff boxTrilinearDegree / 6 = 7 / 6 ∧ c.coeff boxTrilinearDegree / 6 = 1 ∧
      c.coeff boxTrilinearDegree / 6 < r.coeff boxTrilinearDegree / 6 := by
  refine ⟨cube_box_equal_volume_strict_mixed.1, ?_⟩
  dsimp only
  rw [(box_trilinear_mixed_coefficients 2 1 (1 / 2)).1, (box_trilinear_mixed_coefficients 1 1 1).1]
  norm_num

end
end MathLibrary.Geometry
