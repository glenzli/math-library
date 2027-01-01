import MathLibrary.AnalyticCombinatorics.EwensThreeLaw
import MathLibrary.AnalyticCombinatorics.SuccessiveCycleDeletion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- At parameter one the true normalization is precisely the number of permutations.
Math Workspace anchor: h-f16bfd4e5f28a5ca -/
theorem ewensWeight_one_factorial (n : ℕ) : ewensTotalWeight n 1 = n.factorial := by
  unfold ewensTotalWeight
  simp [Fintype.card_perm]

/-- Actual native Ewens probability of the orbit of a distinguished real label having size l.
Math Workspace anchor: h-f16bfd4e5f28a5ca -/
def ewensFirstCircleMass (n : ℕ) (θ : ℝ) (hθ : 0<θ) (a : Fin n) (l : ℕ) : ℝ :=
  ∑ σ : ReadCycleFiber a l, (ewensPermutationPMF n θ hθ σ.val).toReal

/-- The true weighted event for θ=1 is the actual first-cycle formula's factorial expression.
Math Workspace anchor: h-f16bfd4e5f28a5ca -/
theorem ewensFirstCircleMass_one_formula (n : ℕ) (a : Fin n) (l : ℕ)
    (hl : 0<l) (_hln : l≤n) :
    ewensFirstCircleMass n 1 (by norm_num) a l =
      ((n-1).choose (l-1):ℝ)*((l-1).factorial:ℝ)*((n-l).factorial:ℝ)/(n.factorial:ℝ) := by
  unfold ewensFirstCircleMass
  simp_rw [ewensPermutationPMF_real,one_pow,ewensWeight_one_factorial]
  rw [sum_const,nsmul_eq_mul]
  have hcard := Fintype.card_congr (readCycleFiberEquiv a l)
  rw [readCycleData_card a l hl,Fintype.card_fin] at hcard
  change (Fintype.card (ReadCycleFiber a l):ℝ) * (1/(n.factorial:ℝ)) = _
  rw [←hcard]
  push_cast
  ring

/-- The elementary factorial cancellation appearing in the original answer.
Math Workspace anchor: h-f16bfd4e5f28a5ca -/
theorem ewensFirstCircleMass_one_value (n : ℕ) (a : Fin n) (l : ℕ)
    (hl : 0<l) (hln : l≤n) :
    ewensFirstCircleMass n 1 (by norm_num) a l=1/(n:ℝ) := by
  rw [ewensFirstCircleMass_one_formula n a l hl hln]
  have h := Nat.choose_mul_factorial_mul_factorial (show l-1≤n-1 by omega)
  rw [show n-1-(l-1)=n-l by omega] at h
  have hc : ((n-1).choose (l-1):ℝ)*((l-1).factorial:ℝ)*((n-l).factorial:ℝ)=
      ((n-1).factorial:ℝ) := by exact_mod_cast h
  rw [hc,←Nat.mul_factorial_pred (show n≠0 by omega)]
  push_cast
  field_simp

/-- The exact genuine real interval integral of the binomial kernel under uniform Beta(1,1).
Math Workspace anchor: h-f16bfd4e5f28a5ca -/
theorem ewensUniformBeta_kernel (a b : ℕ) :
    (∫ x : ℝ in 0..1, x^a*(1-x)^b) =
      (a.factorial:ℝ)*(b.factorial:ℝ)/((a+b+1).factorial:ℝ) := by
  have hBeta : Complex.betaIntegral ((a:ℂ)+1) ((b:ℂ)+1) =
      Complex.ofReal (∫ x : ℝ in 0..1, x^a*(1-x)^b) := by
    rw [Complex.betaIntegral,←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x _hx
    change (↑x : ℂ) ^ (((a : ℂ) + 1) - 1) * (1 - (↑x : ℂ)) ^ (((b : ℂ) + 1) - 1) =
      Complex.ofReal (x ^ a * (1 - x) ^ b)
    rw [add_sub_cancel_right,add_sub_cancel_right,Complex.cpow_natCast,Complex.cpow_natCast]
    push_cast
    rfl
  have hp : 0<((a:ℂ)+1).re := by simp; positivity
  have hq : 0<((b:ℂ)+1).re := by simp; positivity
  have hc : ((a:ℂ)+1)+((b:ℂ)+1)=((a+b+1:ℕ):ℂ)+1 := by push_cast; ring
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hq,Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial,hc,Complex.Gamma_nat_eq_factorial] at hBeta
  apply Complex.ofReal_injective
  push_cast
  exact hBeta.symm

/-- The actual binomial mixture mass, at every support value, is the same uniform mass.
Math Workspace anchor: h-f16bfd4e5f28a5ca -/
theorem ewensUniformBeta_mixture (n l : ℕ) (hl : 0<l) (hln : l≤n) :
    ((n-1).choose (l-1):ℝ)*(∫ x : ℝ in 0..1, x^(l-1)*(1-x)^(n-l)) =
      1/(n:ℝ) := by
  rw [ewensUniformBeta_kernel,show l-1+(n-l)+1=n by omega]
  have h := Nat.choose_mul_factorial_mul_factorial (show l-1≤n-1 by omega)
  rw [show n-1-(l-1)=n-l by omega] at h
  have hc : ((n-1).choose (l-1):ℝ)*((l-1).factorial:ℝ)*((n-l).factorial:ℝ)=
      ((n-1).factorial:ℝ) := by exact_mod_cast h
  rw [←mul_div_assoc,←mul_assoc,hc,←Nat.mul_factorial_pred (show n≠0 by omega)]
  push_cast
  field_simp

/-- Both actual constructions agree for every legal length with the explicit mass.
Math Workspace anchor: h-f16bfd4e5f28a5ca -/
theorem ewensUniformBeta_exercise (n : ℕ) (a : Fin n) (l : ℕ) (hl : 0<l) (hln : l≤n) :
    ewensFirstCircleMass n 1 (by norm_num) a l =
      ((n-1).choose (l-1):ℝ)*(∫ x : ℝ in 0..1, x^(l-1)*(1-x)^(n-l)) ∧
    ewensFirstCircleMass n 1 (by norm_num) a l=1/(n:ℝ) := by
  exact ⟨(ewensFirstCircleMass_one_value n a l hl hln).trans
    (ewensUniformBeta_mixture n l hl hln).symm,ewensFirstCircleMass_one_value n a l hl hln⟩

end
end MathLibrary.AnalyticCombinatorics
