import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint concavity of the complex weighted harmonic mean

The minimizing split is obtained from the two weighted inverses applied to a
common vector. Hermiticity cancels the cross terms when the split is perturbed,
and the two remaining energies are nonnegative.
-/

open Matrix Set
open scoped ComplexOrder MatrixOrder

namespace MathLibrary.LinearAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The weighted harmonic mean in the original complex matrix coordinates.

Math Workspace anchor: h-78eef01043191425
-/
noncomputable def complexWeightedHarmonicMean (A B : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  ((1 - t) • A⁻¹ + t • B⁻¹)⁻¹

/-- The real quadratic energy of a vector for a complex matrix.

Math Workspace anchor: h-78eef01043191425
-/
noncomputable def complexMatrixEnergy (A : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

/-- The energy of a prescribed split for the weighted harmonic mean.

Math Workspace anchor: h-78eef01043191425
-/
noncomputable def complexHarmonicSplitEnergy (A B : Matrix n n ℂ) (t : ℝ)
    (y z : n → ℂ) : ℝ :=
  (1 - t)⁻¹ * complexMatrixEnergy A y + t⁻¹ * complexMatrixEnergy B z

omit [Fintype n] [DecidableEq n] in
private theorem harmonic_realCast_smul (r : ℝ) (A : Matrix n n ℂ) :
    (r : ℂ) • A = r • A := by
  ext i j
  simp [Matrix.smul_apply, Algebra.smul_def]

omit [Fintype n] [DecidableEq n] in
private theorem harmonic_convexCombination_posDef {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (θ • A + (1 - θ) • B).PosDef := by
  rw [← harmonic_realCast_smul, ← harmonic_realCast_smul]
  rcases eq_or_lt_of_le hθ.1 with h0 | hpos
  · subst θ
    simpa only [sub_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_smul ℂ, one_smul ℂ,
      zero_add] using hB
  · have hθC : 0 < algebraMap ℝ ℂ θ := Complex.zero_lt_real.mpr hpos
    have hComplC : 0 ≤ algebraMap ℝ ℂ (1 - θ) :=
      Complex.zero_le_real.mpr (sub_nonneg.mpr hθ.2)
    exact (hA.smul hθC).add_posSemidef (hB.posSemidef.smul hComplC)

private theorem harmonic_inverseCombination_posDef {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A⁻¹ + t • B⁻¹).PosDef := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  simpa only [sub_sub_cancel] using harmonic_convexCombination_posDef hA.inv hB.inv ht'

/-- For closed-interval weights the weighted harmonic mean of positive-definite
complex matrices is positive definite.

Math Workspace anchor: h-0f7af1e8217a63e4
-/
theorem complexWeightedHarmonicMean_posDef {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (complexWeightedHarmonicMean A B t).PosDef :=
  (harmonic_inverseCombination_posDef hA hB ht).inv

/-- At weight zero the harmonic mean is the first matrix.

Math Workspace anchor: h-0f7af1e8217a63e4
-/
theorem complexWeightedHarmonicMean_zero {A B : Matrix n n ℂ} (hA : A.PosDef) :
    complexWeightedHarmonicMean A B 0 = A := by
  rw [complexWeightedHarmonicMean, ← harmonic_realCast_smul, ← harmonic_realCast_smul,
    sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul ℂ, zero_smul ℂ, add_zero]
  exact A.nonsing_inv_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit)

/-- At weight one the harmonic mean is the second matrix.

Math Workspace anchor: h-0f7af1e8217a63e4
-/
theorem complexWeightedHarmonicMean_one {A B : Matrix n n ℂ} (hB : B.PosDef) :
    complexWeightedHarmonicMean A B 1 = B := by
  rw [complexWeightedHarmonicMean, ← harmonic_realCast_smul, ← harmonic_realCast_smul,
    sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_smul ℂ, one_smul ℂ, zero_add]
  exact B.nonsing_inv_nonsing_inv (B.isUnit_iff_isUnit_det.mp hB.isUnit)

omit [DecidableEq n] in
private theorem harmonic_energy_add (A B : Matrix n n ℂ) (x : n → ℂ) :
    complexMatrixEnergy (A + B) x = complexMatrixEnergy A x + complexMatrixEnergy B x := by
  simp only [complexMatrixEnergy, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

omit [DecidableEq n] in
private theorem harmonic_energy_sub (A B : Matrix n n ℂ) (x : n → ℂ) :
    complexMatrixEnergy (A - B) x = complexMatrixEnergy A x - complexMatrixEnergy B x := by
  simp only [complexMatrixEnergy, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

omit [DecidableEq n] in
private theorem harmonic_energy_smul (r : ℝ) (A : Matrix n n ℂ) (x : n → ℂ) :
    complexMatrixEnergy (r • A) x = r * complexMatrixEnergy A x := by
  rw [← harmonic_realCast_smul]
  simp only [complexMatrixEnergy, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

omit [DecidableEq n] in
private theorem harmonic_form_conj_swap {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (x y : n → ℂ) :
    star (star x ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (A *ᵥ x) := by
  rw [← star_dotProduct (A *ᵥ y) x, star_mulVec, hA.eq, ← dotProduct_mulVec]

omit [DecidableEq n] in
private theorem harmonic_energy_form {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    (complexMatrixEnergy A x : ℂ) = star x ⬝ᵥ (A *ᵥ x) := by
  have him := congrArg Complex.im (harmonic_form_conj_swap hA x x)
  simp only [Complex.star_def, Complex.conj_im] at him
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

omit [DecidableEq n] in
private theorem harmonic_energy_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (x : n → ℂ) :
    0 ≤ complexMatrixEnergy A x :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

omit [DecidableEq n] in
private theorem harmonic_energy_expand {A : Matrix n n ℂ} (hA : A.IsHermitian) (x d : n → ℂ) :
    complexMatrixEnergy A (x + d) =
      complexMatrixEnergy A x + complexMatrixEnergy A d + 2 * (star d ⬝ᵥ (A *ᵥ x)).re := by
  have hcross := congrArg Complex.re (harmonic_form_conj_swap hA x d)
  simp only [Complex.star_def, Complex.conj_re] at hcross
  simp only [complexMatrixEnergy, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    Complex.add_re]
  linarith

/-- The interior weighted harmonic energy is the attained minimum over all
splits of the input into two complex vectors.

Math Workspace anchor: h-78eef01043191425
-/
theorem complexWeightedHarmonicMean_split_isLeast {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : n → ℂ) :
    IsLeast {e | ∃ y z : n → ℂ, y + z = x ∧ e = complexHarmonicSplitEnergy A B t y z}
      (complexMatrixEnergy (complexWeightedHarmonicMean A B t) x) := by
  let K := (1 - t) • A⁻¹ + t • B⁻¹
  let g := complexWeightedHarmonicMean A B t *ᵥ x
  let P := (1 - t)⁻¹ • A
  let Q := t⁻¹ • B
  let y := ((1 - t : ℝ) : ℂ) • (A⁻¹ *ᵥ g)
  let z := (t : ℂ) • (B⁻¹ *ᵥ g)
  have hK : K.PosDef := harmonic_inverseCombination_posDef hA hB ⟨ht.1.le, ht.2.le⟩
  have hOneSub : 0 < 1 - t := sub_pos.mpr ht.2
  have hP : P.PosSemidef := by
    have h : 0 ≤ algebraMap ℝ ℂ ((1 - t)⁻¹) :=
      Complex.zero_le_real.mpr (inv_nonneg.mpr hOneSub.le)
    simpa only [P, algebraMap_smul] using hA.posSemidef.smul h
  have hQ : Q.PosSemidef := by
    have h : 0 ≤ algebraMap ℝ ℂ (t⁻¹) := Complex.zero_le_real.mpr (inv_nonneg.mpr ht.1.le)
    simpa only [Q, algebraMap_smul] using hB.posSemidef.smul h
  have hsplit : y + z = x := by
    change ((1 - t : ℝ) : ℂ) • (A⁻¹ *ᵥ g) + (t : ℂ) • (B⁻¹ *ᵥ g) = x
    rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← Matrix.add_mulVec,
      harmonic_realCast_smul, harmonic_realCast_smul]
    change K *ᵥ (K⁻¹ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, K.mul_nonsing_inv (K.isUnit_iff_isUnit_det.mp hK.isUnit), Matrix.one_mulVec]
  have hy : P *ᵥ y = g := by
    dsimp only [P, y]
    rw [← harmonic_realCast_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.one_mulVec, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hOneSub.ne', Complex.ofReal_one, one_smul]
  have hz : Q *ᵥ z = g := by
    dsimp only [Q, z]
    rw [← harmonic_realCast_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hB.isUnit), Matrix.one_mulVec, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ ht.1.ne', Complex.ofReal_one, one_smul]
  have hvalue : complexMatrixEnergy P y + complexMatrixEnergy Q z =
      complexMatrixEnergy (complexWeightedHarmonicMean A B t) x := by
    change (star y ⬝ᵥ (P *ᵥ y)).re + (star z ⬝ᵥ (Q *ᵥ z)).re = (star x ⬝ᵥ g).re
    rw [hy, hz, ← Complex.add_re, ← add_dotProduct, ← star_add, hsplit]
  have hscaled (u v : n → ℂ) :
      complexMatrixEnergy P u + complexMatrixEnergy Q v = complexHarmonicSplitEnergy A B t u v := by
    simp only [P, Q, complexHarmonicSplitEnergy, harmonic_energy_smul]
  constructor
  · exact ⟨y, z, hsplit, hvalue.symm.trans (hscaled y z)⟩
  · rintro e ⟨u, v, huv, rfl⟩
    let du := u - y
    let dv := v - z
    have hu : y + du = u := by
      dsimp only [du]
      abel
    have hv : z + dv = v := by
      dsimp only [dv]
      abel
    have hdelta : du + dv = 0 := by
      calc
        du + dv = (u + v) - (y + z) := by
          dsimp only [du, dv]
          abel
        _ = 0 := by rw [huv, hsplit, sub_self]
    have hcross : (star du ⬝ᵥ g).re + (star dv ⬝ᵥ g).re = 0 := by
      rw [← Complex.add_re, ← add_dotProduct, ← star_add, hdelta, star_zero, zero_dotProduct,
        Complex.zero_re]
    have huEnergy := harmonic_energy_expand hP.isHermitian y du
    have hvEnergy := harmonic_energy_expand hQ.isHermitian z dv
    rw [hu, hy] at huEnergy
    rw [hv, hz] at hvEnergy
    change complexMatrixEnergy (complexWeightedHarmonicMean A B t) x ≤
      complexHarmonicSplitEnergy A B t u v
    rw [← hscaled u v, ← hvalue]
    linarith only [huEnergy, hvEnergy, hcross, harmonic_energy_nonneg hP du,
      harmonic_energy_nonneg hQ dv]

/-- Joint Löwner concavity of the complex weighted harmonic mean for all
weights and mixing coefficients in the closed unit interval.

Math Workspace anchor: h-0f7af1e8217a63e4
-/
theorem complexWeightedHarmonicMean_joint_concave {A₁ A₂ B₁ B₂ : Matrix n n ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t θ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    θ • complexWeightedHarmonicMean A₁ B₁ t + (1 - θ) • complexWeightedHarmonicMean A₂ B₂ t ≤
      complexWeightedHarmonicMean (θ • A₁ + (1 - θ) • A₂) (θ • B₁ + (1 - θ) • B₂) t := by
  let A := θ • A₁ + (1 - θ) • A₂
  let B := θ • B₁ + (1 - θ) • B₂
  change θ • complexWeightedHarmonicMean A₁ B₁ t + (1 - θ) • complexWeightedHarmonicMean A₂ B₂ t ≤
    complexWeightedHarmonicMean A B t
  have hA : A.PosDef := harmonic_convexCombination_posDef hA₁ hA₂ hθ
  have hB : B.PosDef := harmonic_convexCombination_posDef hB₁ hB₂ hθ
  rcases eq_or_lt_of_le ht.1 with h0 | ht0
  · subst t
    rw [complexWeightedHarmonicMean_zero hA₁, complexWeightedHarmonicMean_zero hA₂,
      complexWeightedHarmonicMean_zero hA]
  rcases eq_or_lt_of_le ht.2 with h1 | ht1
  · subst t
    rw [complexWeightedHarmonicMean_one hB₁, complexWeightedHarmonicMean_one hB₂,
      complexWeightedHarmonicMean_one hB]
  let M := θ • complexWeightedHarmonicMean A₁ B₁ t +
    (1 - θ) • complexWeightedHarmonicMean A₂ B₂ t
  have hM : M.PosDef := harmonic_convexCombination_posDef
    (complexWeightedHarmonicMean_posDef hA₁ hB₁ ht)
    (complexWeightedHarmonicMean_posDef hA₂ hB₂ ht) hθ
  have hDiff : (complexWeightedHarmonicMean A B t - M).IsHermitian :=
    (complexWeightedHarmonicMean_posDef hA hB ht).isHermitian.sub hM.isHermitian
  change M ≤ complexWeightedHarmonicMean A B t
  apply Matrix.le_iff.mpr
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hDiff fun x => ?_
  rw [← harmonic_energy_form hDiff x]
  apply Complex.zero_le_real.mpr
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  obtain ⟨y, z, hsplit, hvalue⟩ := (complexWeightedHarmonicMean_split_isLeast hA hB ht' x).1
  have hmin₁ := (complexWeightedHarmonicMean_split_isLeast hA₁ hB₁ ht' x).2
    ⟨y, z, hsplit, rfl⟩
  have hmin₂ := (complexWeightedHarmonicMean_split_isLeast hA₂ hB₂ ht' x).2
    ⟨y, z, hsplit, rfl⟩
  have hfixed : complexHarmonicSplitEnergy A B t y z =
      θ * complexHarmonicSplitEnergy A₁ B₁ t y z +
        (1 - θ) * complexHarmonicSplitEnergy A₂ B₂ t y z := by
    simp only [A, B, complexHarmonicSplitEnergy, harmonic_energy_add, harmonic_energy_smul]
    ring
  rw [harmonic_energy_sub, hvalue, hfixed]
  simp only [M, harmonic_energy_add, harmonic_energy_smul]
  exact sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left hmin₁ hθ.1)
    (mul_le_mul_of_nonneg_left hmin₂ (sub_nonneg.mpr hθ.2)))

end MathLibrary.LinearAlgebra
