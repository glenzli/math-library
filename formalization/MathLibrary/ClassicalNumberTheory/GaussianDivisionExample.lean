import MathLibrary.ClassicalNumberTheory.GaussianHalfDivision

namespace MathLibrary.ClassicalNumberTheory

/-- The actual complex quotient, with both coordinates equal to the source answer.
Math Workspace anchor: h-935c0306b71828e1 -/
theorem gaussian_example_complex_quotient :
    ((⟨8,5⟩:GaussianInt):ℂ)/((⟨3,1⟩:GaussianInt):ℂ)=
      (29:ℂ)/10+(7:ℂ)/10*Complex.I := by
  rw [GaussianInt.toComplex_def₂,GaussianInt.toComplex_def₂]
  apply Complex.ext
  · norm_num [Complex.div_re,Complex.normSq_apply]
  · norm_num [Complex.div_im,Complex.normSq_apply]

/-- Actual nearest-lattice-point Gaussian quotient, remainder, and norms.
Math Workspace anchor: h-935c0306b71828e1 -/
theorem gaussian_example_actual_division :
    let a : GaussianInt := ⟨8,5⟩
    let b : GaussianInt := ⟨3,1⟩
    a/b=⟨3,1⟩ ∧ a%b=⟨0,-1⟩ ∧ a=(a/b)*b+a%b ∧
      (a%b).norm=1 ∧ b.norm=10 ∧ (a%b).norm<b.norm := by
  dsimp only
  have hq : (⟨8,5⟩:GaussianInt)/⟨3,1⟩=⟨3,1⟩ := by
    rw [GaussianInt.div_def]
    congr 1
    · change round ((29:ℚ)/10) = 3
      norm_num [round_eq_iff]
    · change round ((7:ℚ)/10) = 1
      norm_num [round_eq_iff]
  have hr : (⟨8,5⟩:GaussianInt)%⟨3,1⟩=⟨0,-1⟩ := by
    rw [GaussianInt.mod_def,hq]
    decide
  rw [hq,hr]
  decide

/-- Actual Bézout identity, gcd representative one and actual Mathlib gcd
associated to one, all for the two literal Gaussian integers.
Math Workspace anchor: h-935c0306b71828e1 -/
theorem gaussian_example_bezout_gcd :
    let a : GaussianInt := ⟨8,5⟩
    let b : GaussianInt := ⟨3,1⟩
    (1:GaussianInt)=⟨0,1⟩*a+⟨1,-3⟩*b ∧
      (1:GaussianInt)∣a ∧ (1:GaussianInt)∣b ∧
      (∀ c : GaussianInt, c∣a → c∣b → c∣(1:GaussianInt)) ∧
      Associated (EuclideanDomain.gcd a b) 1 := by
  dsimp only
  have hb : (1:GaussianInt)=⟨0,1⟩*(⟨8,5⟩:GaussianInt)+⟨1,-3⟩*(⟨3,1⟩:GaussianInt) := by decide
  have hcommon : ∀ c : GaussianInt, c∣(⟨8,5⟩:GaussianInt) → c∣(⟨3,1⟩:GaussianInt) → c∣(1:GaussianInt) := by
    intro c ha hb'
    rw [hb]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb' _)
  refine ⟨hb,one_dvd _,one_dvd _,hcommon,?_⟩
  apply associated_of_dvd_dvd
  · exact hcommon _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  · exact one_dvd _

end MathLibrary.ClassicalNumberTheory
