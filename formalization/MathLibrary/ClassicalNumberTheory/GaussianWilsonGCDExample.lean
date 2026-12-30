import MathLibrary.ClassicalNumberTheory.GaussianNormUnits
import Mathlib.NumberTheory.Wilson

namespace MathLibrary.ClassicalNumberTheory

/-- Wilson's exact congruence, half factorial relation, and the least
nonnegative square root of minus one for the exercise's modulus.
Math Workspace anchor: h-68bf4129f55f0c17 -/
theorem gaussian_wilson_example_root :
    (Nat.factorial 12 : ZMod 13)=-1 ∧
    (Nat.factorial 6 : ZMod 13)^2=-1 ∧
    Nat.factorial 6=720 ∧ (720:ZMod 13)=5 ∧
    (5:ZMod 13)^2=-1 ∧
    (∀ m : ZMod 13, m^2=-1 → m=5 ∨ m=8) := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hw : (Nat.factorial 12 : ZMod 13) = -1 := by
    simpa only [show (13:ℕ)-1=12 by decide] using ZMod.wilsons_lemma 13
  have hhalf : (Nat.factorial 6 : ZMod 13)^2=(Nat.factorial 12 : ZMod 13) := by decide
  exact ⟨hw,hhalf.trans hw,by decide,by decide,by decide,by decide⟩

/-- Exact complex quotient values and an admissible nearest-grid choice.
Both coordinates are half integers in the first quotient; the source chooses
2 and 0, which need not equal the fixed tie convention of Mathlib division.
Math Workspace anchor: h-68bf4129f55f0c17 -/
theorem gaussian_wilson_example_quotient :
    ((⟨13,0⟩:GaussianInt):ℂ)/((⟨5,1⟩:GaussianInt):ℂ) =
      ((5:ℂ)-Complex.I)/2 ∧
    ((⟨5,1⟩:GaussianInt):ℂ)/((⟨3,-2⟩:GaussianInt):ℂ)=1+Complex.I ∧
    (⟨13,0⟩:GaussianInt)=2*⟨5,1⟩+⟨3,-2⟩ ∧
    (⟨5,1⟩:GaussianInt)=⟨1,1⟩*⟨3,-2⟩ ∧
    (⟨3,-2⟩:GaussianInt).norm=13 ∧
    2*(⟨3,-2⟩:GaussianInt).norm=(⟨5,1⟩:GaussianInt).norm := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide⟩
  · rw [GaussianInt.toComplex_def₂,GaussianInt.toComplex_def₂]
    apply Complex.ext
    · norm_num [Complex.div_re,Complex.normSq_apply]
    · norm_num [Complex.div_im,Complex.normSq_apply]
  · rw [GaussianInt.toComplex_def₂,GaussianInt.toComplex_def₂]
    apply Complex.ext
    · norm_num [Complex.div_re,Complex.normSq_apply]
    · norm_num [Complex.div_im,Complex.normSq_apply]

/-- True Gaussian gcd association and its invariant norm, and the conjugate
factor in the actual Gaussian ring.
Math Workspace anchor: h-68bf4129f55f0c17 -/
theorem gaussian_wilson_example_gcd :
    let a : GaussianInt := ⟨13,0⟩
    let b : GaussianInt := ⟨5,1⟩
    let d : GaussianInt := ⟨3,-2⟩
    Associated (EuclideanDomain.gcd a b) d ∧
    (EuclideanDomain.gcd a b).norm=13 ∧
    star d=⟨3,2⟩ ∧ a=d*star d := by
  dsimp only
  have hda : (⟨3,-2⟩:GaussianInt)∣⟨13,0⟩ := ⟨⟨3,2⟩,by decide⟩
  have hdb : (⟨3,-2⟩:GaussianInt)∣⟨5,1⟩ := ⟨⟨1,1⟩,by decide⟩
  have hsub : (⟨13,0⟩:GaussianInt)-2*⟨5,1⟩=⟨3,-2⟩ := by decide
  have hg : Associated (EuclideanDomain.gcd (⟨13,0⟩:GaussianInt) ⟨5,1⟩) ⟨3,-2⟩ := by
    apply associated_of_dvd_dvd
    · rw [← hsub]
      exact dvd_sub (EuclideanDomain.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
    · exact EuclideanDomain.dvd_gcd hda hdb
  refine ⟨hg,?_,by decide,by decide⟩
  rw [Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ)≤0) hg]
  decide

end MathLibrary.ClassicalNumberTheory
