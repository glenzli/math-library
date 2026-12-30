import MathLibrary.ClassicalNumberTheory.LogLinearForm

namespace MathLibrary.ClassicalNumberTheory

open Filter
open scoped Topology

/-- The actual integer pair from the source's linear-form construction:
A_n=D_n C_n>0 and B_n=-D_n R_n, with actual exact error I_n/C_n.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearForm_actual_integer_pair (a b n : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ A B : ℤ, 0<A ∧
      (A:ℝ)=(commonDenominator n:ℝ)*logLinearCoefficient a b n ∧
      (B:ℝ)=-(commonDenominator n:ℝ)*
        (logSmallIntegral a b n-logLinearCoefficient a b n*Real.log ((b:ℝ)/a)) ∧
      Real.log ((b:ℝ)/a)-(B:ℝ)/(A:ℝ)=
        logSmallIntegral a b n/logLinearCoefficient a b n := by
  obtain ⟨C,hCp,hC,R,hR,z,hz⟩ := logLinearForm_exact a b n ha hab
  let A : ℤ := (commonDenominator n:ℤ)*C
  let B : ℤ := -z
  have hD : (0:ℤ)<commonDenominator n := by exact_mod_cast commonDenominator_pos n
  have hA : 0<A := mul_pos hD hCp
  have hAr : (A:ℝ)=(commonDenominator n:ℝ)*logLinearCoefficient a b n := by
    dsimp [A]
    push_cast
    rw [hC]
  have hz' : (commonDenominator n:ℝ)*(R:ℝ)=(z:ℝ) := by exact_mod_cast hz
  have hB : (B:ℝ)=-(commonDenominator n:ℝ)*
      (logSmallIntegral a b n-logLinearCoefficient a b n*Real.log ((b:ℝ)/a)) := by
    dsimp [B]
    push_cast
    rw [hR,←hC]
    rw [←hz']
    ring
  refine ⟨A,B,hA,hAr,hB,?_⟩
  have hA0 : (A:ℝ)≠0 := by exact_mod_cast hA.ne'
  have hD0 : (commonDenominator n:ℝ)≠0 := by exact_mod_cast hD.ne'
  have hC0 : logLinearCoefficient a b n≠0 := by
    rw [←hC]
    exact_mod_cast hCp.ne'
  rw [hAr,hB]
  field_simp
  ring

/-- Actual lower rational approximation sequences exist without assuming the
linear-form identity; their error and its exact nth-root limit close Exercise 18.5.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearRational_actual_root (a b : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ A B : ℕ → ℤ,
      (∀ n, 0<A n ∧
        (A n:ℝ)=(commonDenominator n:ℝ)*logLinearCoefficient a b n ∧
        (B n:ℝ)=-(commonDenominator n:ℝ)*
          (logSmallIntegral a b n-logLinearCoefficient a b n*Real.log ((b:ℝ)/a)) ∧
        Real.log ((b:ℝ)/a)-(B n:ℝ)/(A n:ℝ)=
          logSmallIntegral a b n/logLinearCoefficient a b n) ∧
      (∀ n, (B n:ℝ)/(A n:ℝ)<Real.log ((b:ℝ)/a)) ∧
      Tendsto (fun n : ℕ => (Real.log ((b:ℝ)/a)-(B n:ℝ)/(A n:ℝ))^((n:ℝ)⁻¹)) atTop
        (𝓝 (((Real.sqrt b-Real.sqrt a)/(Real.sqrt b+Real.sqrt a))^2)) := by
  choose A B hpos hA hB h using fun n => logLinearForm_actual_integer_pair a b n ha hab
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hab' : (a:ℝ)<b := by exact_mod_cast hab
  obtain ⟨hl,hlim⟩ := logLinearRational_error_root a b ha' hab' A B h
  exact ⟨A,B,fun n => ⟨hpos n,hA n,hB n,h n⟩,hl,hlim⟩

end MathLibrary.ClassicalNumberTheory
