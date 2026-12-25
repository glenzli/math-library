import MathLibrary.Geometry.BoxMixedVolume
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Convex.Body
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace MathLibrary.Geometry

open scoped Pointwise BigOperators NNReal
open MeasureTheory

noncomputable section

private abbrev CubicPolynomial := MvPolynomial (Fin 3) ℝ

private theorem trilinear_exponent_apply (i : Fin 3) : boxTrilinearDegree i = 1 := by
  fin_cases i <;> norm_num [boxTrilinearDegree, Finsupp.single_apply, Fin.ext_iff]

/-- The alternating third difference at the corners of the unit parameter cube. -/
def cubicCubeDifference (P : CubicPolynomial) : ℝ :=
  P.eval ![1, 1, 1] - P.eval ![1, 1, 0] - P.eval ![1, 0, 1] - P.eval ![0, 1, 1] +
    P.eval ![1, 0, 0] + P.eval ![0, 1, 0] + P.eval ![0, 0, 1] - P.eval ![0, 0, 0]

private theorem cubic_difference_monomial (m : Fin 3 →₀ ℕ) (a : ℝ) :
    cubicCubeDifference (MvPolynomial.monomial m a) =
      a * (1 - 0 ^ m 0) * (1 - 0 ^ m 1) * (1 - 0 ^ m 2) := by
  simp only [cubicCubeDifference, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Matrix.cons_val_succ, one_pow, one_mul, mul_one]
  ring

private theorem homogeneous_cubic_difference_monomial (m : Fin 3 →₀ ℕ) (a : ℝ)
    (hd : m.degree = 3) :
    cubicCubeDifference (MvPolynomial.monomial m a) = if m = boxTrilinearDegree then a else 0 := by
  rw [cubic_difference_monomial]
  by_cases h : m = boxTrilinearDegree
  · simp [h, trilinear_exponent_apply]
  · rw [if_neg h]
    have hzero : ∃ i, m i = 0 := by
      by_contra! hp
      have h3 : m 0 + m 1 + m 2 = 3 := by
        simpa only [Finsupp.degree_eq_sum, Fin.sum_univ_three] using hd
      have h0 : m 0 = 1 := by have := hp 0; have := hp 1; have := hp 2; omega
      have h1 : m 1 = 1 := by have := hp 0; have := hp 1; have := hp 2; omega
      have h2 : m 2 = 1 := by have := hp 0; have := hp 1; have := hp 2; omega
      apply h
      ext i
      fin_cases i <;> simp only [trilinear_exponent_apply] <;> assumption
    obtain ⟨i, hi⟩ := hzero
    fin_cases i
    · simp [show m 0 = 0 from hi]
    · simp [show m 1 = 0 from hi]
    · simp [show m 2 = 0 from hi]

/-- On a homogeneous cubic the third difference reads precisely the
coefficient of `t₁ t₂ t₃`. -/
theorem cubic_cube_difference_eq_trilinear_coeff (P : CubicPolynomial) (hP : P.IsHomogeneous 3) :
    cubicCubeDifference P = MvPolynomial.coeff boxTrilinearDegree P := by
  classical
  calc
    _ = cubicCubeDifference (∑ m ∈ P.support, MvPolynomial.monomial m (MvPolynomial.coeff m P)) :=
      congrArg cubicCubeDifference P.as_sum
    _ = ∑ m ∈ P.support, cubicCubeDifference (MvPolynomial.monomial m (MvPolynomial.coeff m P)) := by
      simp only [cubicCubeDifference, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ m ∈ P.support, if m = boxTrilinearDegree then MvPolynomial.coeff m P else 0 := by
      exact Finset.sum_congr rfl (fun m hm =>
        homogeneous_cubic_difference_monomial m (MvPolynomial.coeff m P)
          (by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
            hP (MvPolynomial.mem_support_iff.mp hm)))
    _ = _ := by
      by_cases h : boxTrilinearDegree ∈ P.support
      · simp [h]
      · simp [h, MvPolynomial.notMem_support_iff.mp h]

private abbrev CubicBody := ConvexBody (Fin 3 → ℝ)

/-- Three-dimensional Lebesgue volume of a nonempty compact convex subset. -/
def cubicBodyVolume (K : CubicBody) : ℝ := (volume (K : Set (Fin 3 → ℝ))).toReal

/-- The coefficient normalization used for the three-body mixed volume. -/
def cubicMixedVolume (P : CubicPolynomial) : ℝ := MvPolynomial.coeff boxTrilinearDegree P / 6

private theorem cubic_zero_smul (K : CubicBody) : (0 : ℝ) • K = 0 := by
  apply ConvexBody.ext
  rw [ConvexBody.coe_smul, ConvexBody.coe_zero, Set.zero_smul_set K.nonempty]

/-- For a homogeneous cubic representing the actual Minkowski volumes, its
normalized trilinear coefficient is determined by the seven nonzero cube vertices. -/
theorem cubic_mixed_volume_from_seven_volumes (K L M : CubicBody)
    (P : CubicPolynomial) (hP : P.IsHomogeneous 3)
    (hVolume : ∀ t : Fin 3 → ℝ≥0, P.eval (fun i => (t i : ℝ)) =
      cubicBodyVolume ((t 0 : ℝ) • K + (t 1 : ℝ) • L + (t 2 : ℝ) • M)) :
    6 * cubicMixedVolume P = cubicBodyVolume (K + L + M) - cubicBodyVolume (K + L) -
      cubicBodyVolume (K + M) - cubicBodyVolume (L + M) +
        cubicBodyVolume K + cubicBodyVolume L + cubicBodyVolume M := by
  have eval (a b c : ℝ≥0) : P.eval ![(a : ℝ), (b : ℝ), (c : ℝ)] =
      cubicBodyVolume ((a : ℝ) • K + (b : ℝ) • L + (c : ℝ) • M) := by
    let t : Fin 3 → ℝ≥0 := ![a, b, c]
    have ht : (fun i => (t i : ℝ)) = ![(a : ℝ), (b : ℝ), (c : ℝ)] := by
      funext i
      fin_cases i <;> rfl
    rw [← ht]
    exact hVolume t
  have p111 := eval 1 1 1
  have p110 := eval 1 1 0
  have p101 := eval 1 0 1
  have p011 := eval 0 1 1
  have p100 := eval 1 0 0
  have p010 := eval 0 1 0
  have p001 := eval 0 0 1
  have p000 := eval 0 0 0
  simp only [NNReal.coe_zero, NNReal.coe_one, cubic_zero_smul, one_smul, zero_add, add_zero]
    at p111 p110 p101 p011 p100 p010 p001 p000
  have hzero : cubicBodyVolume 0 = 0 := by
    change (volume ({0} : Set (Fin 3 → ℝ))).toReal = 0
    rw [measure_singleton, ENNReal.toReal_zero]
  calc
    _ = MvPolynomial.coeff boxTrilinearDegree P := by unfold cubicMixedVolume; ring
    _ = cubicCubeDifference P := (cubic_cube_difference_eq_trilinear_coeff P hP).symm
    _ = _ := by
      rw [cubicCubeDifference, p111, p110, p101, p011, p100, p010, p001, p000, hzero, sub_zero]

def cubicSingletonBody (p : Fin 3 → ℝ) : CubicBody :=
  ⟨{p}, convex_singleton p, isCompact_singleton, Set.singleton_nonempty p⟩

theorem cubic_singleton_volume (p : Fin 3 → ℝ) : cubicBodyVolume (cubicSingletonBody p) = 0 := by
  change (volume ({p} : Set (Fin 3 → ℝ))).toReal = 0
  rw [measure_singleton, ENNReal.toReal_zero]

theorem cubic_volume_singleton_add (p : Fin 3 → ℝ) (K : CubicBody) :
    cubicBodyVolume (cubicSingletonBody p + K) = cubicBodyVolume K := by
  change (volume ({p} + (K : Set (Fin 3 → ℝ)))).toReal = (volume (K : Set (Fin 3 → ℝ))).toReal
  rw [Set.singleton_add]
  exact congrArg ENNReal.toReal (measure_vadd volume p (K : Set (Fin 3 → ℝ)))

theorem cubic_volume_add_singleton (K : CubicBody) (p : Fin 3 → ℝ) :
    cubicBodyVolume (K + cubicSingletonBody p) = cubicBodyVolume K := by
  rw [add_comm, cubic_volume_singleton_add]

/-- With any singleton input, translation invariance pairs off the relevant
volumes, and the normalized coefficient vanishes. -/
theorem cubic_mixed_volume_zero_with_singleton (K L M : CubicBody)
    (P : CubicPolynomial) (hP : P.IsHomogeneous 3)
    (hVolume : ∀ t : Fin 3 → ℝ≥0, P.eval (fun i => (t i : ℝ)) =
      cubicBodyVolume ((t 0 : ℝ) • K + (t 1 : ℝ) • L + (t 2 : ℝ) • M))
    (p : Fin 3 → ℝ) (h : K = cubicSingletonBody p ∨ L = cubicSingletonBody p ∨ M = cubicSingletonBody p) :
    cubicMixedVolume P = 0 := by
  have formula := cubic_mixed_volume_from_seven_volumes K L M P hP hVolume
  rcases h with rfl | rfl | rfl
  · simp only [add_assoc, cubic_volume_singleton_add, cubic_singleton_volume] at formula
    linarith only [formula]
  · rw [add_right_comm K (cubicSingletonBody p) M] at formula
    simp only [cubic_volume_add_singleton, cubic_volume_singleton_add, cubic_singleton_volume] at formula
    linarith only [formula]
  · simp only [cubic_volume_add_singleton, cubic_singleton_volume] at formula
    linarith only [formula]

end
end MathLibrary.Geometry
