import MathLibrary.AnalyticCombinatorics.EwensThreeLaw
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Cast

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv Polynomial
open scoped Classical Polynomial
noncomputable section

/-- The genuine weighted normalization, for the actual permutation space.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensTotalWeight_rising (n : ℕ) (θ : ℝ) :
    ewensTotalWeight n θ=∏ j∈range n, (θ+(j:ℝ)) := by
  have h := mappingPermutationPGF_rising n θ
  rw [mappingPermutationPGF,prod_div_distrib] at h
  have hc : (∏ j∈range n, ((j:ℝ)+1))=(n.factorial:ℝ) := by
    clear h
    induction n with
    | zero => norm_num
    | succ n ih => rw [prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; ring
  rw [hc] at h
  have hn : (n.factorial:ℝ)≠0 := by positivity
  unfold ewensTotalWeight
  simp_rw [permutationComponentCount_total]
  exact (div_left_inj' hn).mp h

/-- Actual factorial-moment generating polynomial, using native PMF masses.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
def ewensShiftedPGF (n : ℕ) (θ : ℝ) (hθ : 0<θ) : ℝ[X] :=
  ∑ σ : Equiv.Perm (Fin n), C ((ewensPermutationPMF n θ hθ σ).toReal) *
    (1+X)^(permutationComponentCount n σ)

/-- The actual centered PGF is exactly the product of the Bernoulli
generating factors, not just a moment assumption.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensShiftedPGF_product (n : ℕ) (θ : ℝ) (hθ : 0<θ) :
    ewensShiftedPGF n θ hθ = ∏ j∈range n, (1+C (θ/(θ+(j:ℝ)))*X) := by
  apply Polynomial.funext
  intro z
  unfold ewensShiftedPGF
  simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,eval_prod,
    ewensPermutationPMF_real]
  have h : (∑ σ : Equiv.Perm (Fin n), θ^(permutationComponentCount n σ)/ewensTotalWeight n θ *
      (1+z)^(permutationComponentCount n σ))=ewensTotalWeight n (θ*(1+z))/ewensTotalWeight n θ := by
    change _ = (∑ σ : Equiv.Perm (Fin n), (θ*(1+z))^(permutationComponentCount n σ))/ewensTotalWeight n θ
    rw [sum_div]
    apply sum_congr rfl
    intro σ _
    rw [mul_pow]
    ring
  rw [h,ewensTotalWeight_rising,ewensTotalWeight_rising,←prod_div_distrib]
  apply prod_congr rfl
  intro j _
  have hpos : 0<θ+(j:ℝ) := by positivity
  field_simp
  ring

/-- Low coefficients of the genuine Bernoulli product; the quadratic
coefficient expresses pairwise independent cross terms.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensProduct_lowCoeffs (p : ℕ → ℝ) (n : ℕ) :
    let P : ℝ[X] := ∏ j∈range n, (1+C (p j)*X)
    P.coeff 0=1 ∧ P.coeff 1=∑ j∈range n,p j ∧
      2*P.coeff 2=(∑ j∈range n,p j)^2-∑ j∈range n,(p j)^2 := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [prod_range_succ]
    let P : ℝ[X] := ∏ j∈range n, (1+C (p j)*X)
    change (P*(1+C (p n)*X)).coeff 0=1 ∧
      (P*(1+C (p n)*X)).coeff 1=∑ j∈range (n+1),p j ∧
      2*(P*(1+C (p n)*X)).coeff 2=(∑ j∈range (n+1),p j)^2-∑ j∈range (n+1),(p j)^2
    change P.coeff 0=1 ∧ P.coeff 1=∑ j∈range n,p j ∧
      2*P.coeff 2=(∑ j∈range n,p j)^2-∑ j∈range n,(p j)^2 at ih
    rw [mul_add,mul_one,←mul_assoc,coeff_add,coeff_add,coeff_add]
    rw [coeff_mul_X_zero,coeff_mul_X _ 0,coeff_mul_X _ 1]
    simp only [coeff_mul_C,sum_range_succ]
    rw [ih.1,ih.2.1]
    refine ⟨by ring,by ring,?_⟩
    nlinarith [ih.2.2, show (∑ j∈range n,p j + p n)^2 =
      (∑ j∈range n,p j)^2+2*(∑ j∈range n,p j)*p n+(p n)^2 by ring]

/-- Actual weight-based mean of the original cycle statistic.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
def ewensActualMean (n : ℕ) (θ : ℝ) (hθ : 0<θ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal * (permutationComponentCount n σ:ℝ)

/-- Actual finite PMF variance of the original cycle statistic.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
def ewensActualVariance (n : ℕ) (θ : ℝ) (hθ : 0<θ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal * (permutationComponentCount n σ:ℝ)^2) -
    (ewensActualMean n θ hθ)^2

/-- The linear shifted coefficient is exactly the actual mean.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensShiftedPGF_coeff_one (n : ℕ) (θ : ℝ) (hθ : 0<θ) :
    (ewensShiftedPGF n θ hθ).coeff 1=ewensActualMean n θ hθ := by
  unfold ewensShiftedPGF ewensActualMean
  rw [finset_sum_coeff]
  simp_rw [coeff_C_mul,coeff_one_add_X_pow,Nat.choose_one_right]

/-- Twice the quadratic shifted coefficient is the actual second falling
factorial moment, expressed through the genuine variance and mean.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensShiftedPGF_coeff_two (n : ℕ) (θ : ℝ) (hθ : 0<θ) :
    2*(ewensShiftedPGF n θ hθ).coeff 2=
      ewensActualVariance n θ hθ+(ewensActualMean n θ hθ)^2-ewensActualMean n θ hθ := by
  unfold ewensShiftedPGF ewensActualVariance ewensActualMean
  rw [finset_sum_coeff,mul_sum]
  simp_rw [coeff_C_mul,coeff_one_add_X_pow,Nat.cast_choose_two]
  have h : (∑ σ : Equiv.Perm (Fin n), 2*((ewensPermutationPMF n θ hθ σ).toReal*
      ((permutationComponentCount n σ:ℝ)*((permutationComponentCount n σ:ℝ)-1)/2))) =
      (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*(permutationComponentCount n σ:ℝ)^2)-
      (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*(permutationComponentCount n σ:ℝ)) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro σ _
    ring
  linarith

/-- Exact actual first and second moments for all positive θ, derived
from the actual product law without assuming independent cycles.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensActualMoments (n : ℕ) (θ : ℝ) (hθ : 0<θ) :
    ewensActualMean n θ hθ=∑ j∈range n, θ/(θ+(j:ℝ)) ∧
    ewensActualVariance n θ hθ=(∑ j∈range n, θ/(θ+(j:ℝ)))-
      ∑ j∈range n, (θ/(θ+(j:ℝ)))^2 := by
  have h := ewensProduct_lowCoeffs (fun j => θ/(θ+(j:ℝ))) n
  dsimp only at h
  rw [←ewensShiftedPGF_product n θ hθ,ewensShiftedPGF_coeff_one,ewensShiftedPGF_coeff_two] at h
  refine ⟨h.2.1,?_⟩
  have hv := h.2.2
  rw [h.2.1] at hv
  linarith

/-- Exact shifted harmonic sum for θ=2.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensTwo_harmonic (n : ℕ) :
    (∑ j∈range n, (2:ℝ)/(2+(j:ℝ)))=2*((cycleHarmonic (n+1):ℝ)-1) := by
  have hh := cycleHarmonic_shift (n+1) (fun j : ℕ => (j:ℚ)⁻¹)
  rw [←cycleHarmonic] at hh
  have h := congrArg (fun q : ℚ => (q:ℝ)) hh
  push_cast at h
  rw [sum_range_succ'] at h
  norm_num at h
  rw [←h,add_sub_cancel_right,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Exact shifted harmonic-square sum for θ=2.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensTwo_harmonicSquare (n : ℕ) :
    (∑ j∈range n, ((2:ℝ)/(2+(j:ℝ)))^2)=4*((cycleHarmonicSquare (n+1):ℝ)-1) := by
  have hh := cycleHarmonic_shift (n+1) (fun j : ℕ => ((j:ℚ)⁻¹)^2)
  rw [←cycleHarmonicSquare] at hh
  have h := congrArg (fun q : ℚ => (q:ℝ)) hh
  push_cast at h
  rw [sum_range_succ'] at h
  norm_num at h
  rw [←h,add_sub_cancel_right,mul_sum]
  apply sum_congr rfl
  intro j _
  have h1 : (2:ℝ)+(j:ℝ) ≠ 0 := by positivity
  have h2 : (j:ℝ)+1+1 ≠ 0 := by positivity
  field_simp
  ring

/-- Both exact harmonic identities of the paired answer, including n=0.
Math Workspace anchor: h-bc33ec57d46b51d0 -/
theorem ewensTwo_exactMoments (n : ℕ) :
    ewensActualMean n 2 (by norm_num)=2*((cycleHarmonic (n+1):ℝ)-1) ∧
    ewensActualVariance n 2 (by norm_num)=
      2*((cycleHarmonic (n+1):ℝ)-1)-4*((cycleHarmonicSquare (n+1):ℝ)-1) := by
  have h := ewensActualMoments n 2 (by norm_num)
  rw [ewensTwo_harmonic,ewensTwo_harmonicSquare] at h
  exact h
end
end MathLibrary.AnalyticCombinatorics
