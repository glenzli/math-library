import MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic

/-! # Actual Yoneda powers of a polynomial multiple of η
Exercise 21.5, using actual Ext.comp and its true cyclic coefficient
modules, plus the polynomial valuation of the genuine coefficient. -/
namespace MathLibrary.HomologicalAlgebra.YonedaCoefficientPowerCriterion

open CategoryTheory CategoryTheory.Limits
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
open MathLibrary.HomologicalAlgebra.TruncatedYonedaBases

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "R" => Trunc k m
local notation "Xbar" => x k m

def gap (a b : ℕ) : ℕ := a-b+(b-a)

/-- The polynomial multiple of the genuine degree-one Ext class. -/
def xi (a b : ℕ) (hab : a+b=m) (p : Polynomial k) : E k m a a 1 :=
  red k m p • eta k m a b hab

/-- Actual powers via actual Yoneda composition, from the degree-zero unit. -/
def xiPower (a b : ℕ) (hab : a+b=m) (p : Polynomial k) : (n : ℕ) → E k m a a n
  | 0 => Abelian.Ext.mk₀ (𝟙 (M k m a))
  | n+1 => (xiPower a b hab p n).comp (xi k m a b hab p) rfl

theorem xiPower_one (a b : ℕ) (hab : a+b=m) (p : Polynomial k) :
    xiPower k m a b hab p 1 = xi k m a b hab p := by
  change (Abelian.Ext.mk₀ (𝟙 (M k m a))).comp (xi k m a b hab p) rfl = _
  exact Abelian.Ext.mk₀_id_comp _

theorem xiPower_comp (a b : ℕ) (hab : a+b=m) (p : Polynomial k) (i j n : ℕ) (h : i+j=n) :
    (xiPower k m a b hab p i).comp (xiPower k m a b hab p j) h = xiPower k m a b hab p n := by
  subst n
  induction j with
  | zero => exact Abelian.Ext.comp_mk₀_id _
  | succ j ih =>
    change (xiPower k m a b hab p i).comp
      ((xiPower k m a b hab p j).comp (xi k m a b hab p) rfl) rfl =
      (xiPower k m a b hab p (i+j)).comp (xi k m a b hab p) rfl
    rw [← Abelian.Ext.comp_assoc _ _ _ rfl rfl rfl,ih]

theorem xiPower_two (a b : ℕ) (hab : a+b=m) (p : Polynomial k) :
    xiPower k m a b hab p 2 = ((red k m p)^2 * Xbar^(gap a b)) • zeta k m a b hab := by
  change (xiPower k m a b hab p 1).comp (xi k m a b hab p) rfl = _
  rw [xiPower_one,xi,Abelian.Ext.smul_comp,Abelian.Ext.comp_smul,
    smul_smul,eta_square_smul,smul_smul,pow_two]
  rfl

/-- The exact coefficient update under two powers. -/
theorem scalarStep (c t : R) (d j g : ℕ) :
    (c^2*t^g) * (c^d*t^(j*g)) = c^(d+2)*t^((j+1)*g) := by
  rw [Nat.add_mul,one_mul,pow_add c,pow_add t]
  ring

/-- Odd powers have exactly the genuine iterated η-generator and the
claimed scalar coefficient. -/
theorem xiPower_odd (a b : ℕ) (hab : a+b=m) (p : Polynomial k) (j : ℕ) :
    xiPower k m a b hab p (degree 1 j) =
      ((red k m p)^(degree 1 j) * Xbar^(j*gap a b)) •
        zetaIterate k m a b 1 hab (eta k m a b hab) j := by
  induction j with
  | zero =>
    change xiPower k m a b hab p 1 = ((red k m p)^1*Xbar^(0*gap a b)) • eta k m a b hab
    rw [xiPower_one,xi,pow_one,Nat.zero_mul,pow_zero,mul_one]
  | succ j ih =>
    change xiPower k m a b hab p (degree 1 j+2) =
      ((red k m p)^(degree 1 j+2) * Xbar^((j+1)*gap a b)) •
        (zeta k m a b hab).comp (zetaIterate k m a b 1 hab (eta k m a b hab) j) (by omega)
    rw [← xiPower_comp k m a b hab p 2 (degree 1 j) (degree 1 j+2) (by omega)]
    rw [xiPower_two,ih,Abelian.Ext.smul_comp,Abelian.Ext.comp_smul,smul_smul]
    rw [scalarStep]

/-- Even powers have the genuine iterated ζ-generator, with one extra
square factor relative to the zero-based recurrence. -/
theorem xiPower_even (a b : ℕ) (hab : a+b=m) (p : Polynomial k) (j : ℕ) :
    xiPower k m a b hab p (degree 2 j) =
      ((red k m p)^(degree 2 j) * Xbar^((j+1)*gap a b)) •
        zetaIterate k m a b 2 hab (zeta k m a b hab) j := by
  induction j with
  | zero =>
    change xiPower k m a b hab p 2 = ((red k m p)^2*Xbar^(1*gap a b)) • zeta k m a b hab
    rw [Nat.one_mul,xiPower_two]
  | succ j ih =>
    change xiPower k m a b hab p (degree 2 j+2) =
      ((red k m p)^(degree 2 j+2)*Xbar^((j+1+1)*gap a b)) •
        (zeta k m a b hab).comp (zetaIterate k m a b 2 hab (zeta k m a b hab) j) (by omega)
    rw [← xiPower_comp k m a b hab p 2 (degree 2 j) (degree 2 j+2) (by omega)]
    rw [xiPower_two,ih,Abelian.Ext.smul_comp,Abelian.Ext.comp_smul,smul_smul]
    rw [scalarStep]

/-- In each actual odd group the scalar coefficient kills the true
generator exactly when that coefficient vanishes in the length-ℓ block. -/
theorem oddGenerator_nonzero_iff (a b : ℕ) (hab : a+b=m) (j : ℕ) (r : R) :
    r • zetaIterate k m a b 1 hab (eta k m a b hab) j ≠ 0 ↔ q k m (min a b) r ≠ 0 := by
  let e := oddIterEquiv k m a b hab j
  have h : e (q k m (min a b) r) =
      r • zetaIterate k m a b 1 hab (eta k m a b hab) j := by
    change oddIterEquiv k m a b hab j (q k m (min a b) r) = _
    rw [block_q_eq_smul_gen,map_smul,oddIter_gen]
  rw [← h]
  exact LinearEquiv.map_ne_zero_iff e

theorem evenGenerator_nonzero_iff (a b : ℕ) (hab : a+b=m) (j : ℕ) (r : R) :
    r • zetaIterate k m a b 2 hab (zeta k m a b hab) j ≠ 0 ↔ q k m (min a b) r ≠ 0 := by
  let e := evenIterEquiv k m a b hab j
  have h : e (q k m (min a b) r) =
      r • zetaIterate k m a b 2 hab (zeta k m a b hab) j := by
    change evenIterEquiv k m a b hab j (q k m (min a b) r) = _
    rw [block_q_eq_smul_gen,map_smul,evenIter_gen]
  rw [← h]
  exact LinearEquiv.map_ne_zero_iff e

/-- Divisibility by X^N is precisely the lower bound on the actual
trailing exponent of a nonzero polynomial. -/
theorem X_pow_dvd_iff_trailing (p : Polynomial k) (hp : p≠0) (N : ℕ) :
    (Polynomial.X : Polynomial k)^N ∣ p ↔ N≤p.natTrailingDegree := by
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · exact Polynomial.le_natTrailingDegree hp
  · intro h d hd
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd h)

theorem trailing_pow (p : Polynomial k) (hp : p≠0) (n : ℕ) :
    (p^n).natTrailingDegree = n*p.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Polynomial.natTrailingDegree_mul (pow_ne_zero n hp) hp,ih,Nat.succ_mul]

/-- The actual truncated scalar coefficient is nonzero exactly when
the polynomial trailing exponent remains below the block length. -/
theorem coefficient_nonzero_iff (l : ℕ) (hl : l≤m) (p : Polynomial k) (hp : p≠0)
    (n e : ℕ) :
    q k m l ((red k m p)^n*Xbar^e) ≠ 0 ↔ n*p.natTrailingDegree+e<l := by
  have heq : q k m l ((red k m p)^n*Xbar^e) =
      blockProj k m l (p^n*(Polynomial.X : Polynomial k)^e) := by
    change blockRed k m l ((red k m p)^n*Xbar^e) =
      blockRed k m l (red k m (p^n*(Polynomial.X : Polynomial k)^e))
    rw [map_mul,map_pow,map_pow]
    rfl
  rw [heq,ne_eq,block_proj_zero k m l hl,
    X_pow_dvd_iff_trailing k _ (mul_ne_zero (pow_ne_zero n hp) (pow_ne_zero e Polynomial.X_ne_zero)),
    Polynomial.natTrailingDegree_mul_X_pow (pow_ne_zero n hp),trailing_pow k p hp]
  omega

/-- General exact criterion for all positive powers, with v the actual
trailing exponent of the polynomial (equivalently its truncated value
whenever ξ is nonzero). -/
theorem power_nonzero_criterion (a b : ℕ) (hab : a+b=m) (p : Polynomial k) (hp : p≠0)
    (n : ℕ) (hn : 0<n) :
    xiPower k m a b hab p n ≠ 0 ↔
      n*p.natTrailingDegree+(n/2)*gap a b < min a b := by
  by_cases ho : n%2=1
  · obtain ⟨j,hj⟩ : ∃ j, n=degree 1 j := ⟨n/2,by rw [degree_formula]; omega⟩
    subst n
    rw [xiPower_odd,oddGenerator_nonzero_iff,
      coefficient_nonzero_iff k m (min a b) (by omega) p hp]
    have hhalf : degree 1 j/2=j := by rw [degree_formula]; omega
    rw [hhalf]
  · obtain ⟨j,hj⟩ : ∃ j, n=degree 2 j := ⟨n/2-1,by rw [degree_formula]; omega⟩
    subst n
    rw [xiPower_even,evenGenerator_nonzero_iff,
      coefficient_nonzero_iff k m (min a b) (by omega) p hp]
    have hhalf : degree 2 j/2=j+1 := by rw [degree_formula]; omega
    rw [hhalf]

theorem xi_polynomial_nonzero (a b : ℕ) (hab : a+b=m) (p : Polynomial k)
    (hxi : xi k m a b hab p ≠ 0) : p ≠ 0 := by
  intro hp
  apply hxi
  rw [xi,hp,map_zero]
  exact zero_smul R (eta k m a b hab)

theorem xi_trailing_below_length (a b : ℕ) (hab : a+b=m) (p : Polynomial k)
    (hxi : xi k m a b hab p ≠ 0) : p.natTrailingDegree < min a b := by
  have h := (power_nonzero_criterion k m a b hab p
    (xi_polynomial_nonzero k m a b hab p hxi) 1 (by decide)).mp
      ((xiPower_one k m a b hab p).symm ▸ hxi)
  simpa only [Nat.one_mul,Nat.reduceDiv,Nat.zero_mul,Nat.add_zero] using h

/-- Under the exercise hypothesis, the trailing exponent really survives
the reduction modulo x^ℓ: its coefficient is nonzero, and every smaller
coefficient is zero. -/
theorem xi_lowest_truncated_coefficient (a b : ℕ) (hab : a+b=m) (p : Polynomial k)
    (hxi : xi k m a b hab p ≠ 0) :
    p.natTrailingDegree < min a b ∧ p.coeff p.natTrailingDegree ≠ 0 ∧
      ∀ d : ℕ, d<p.natTrailingDegree → p.coeff d=0 := by
  refine ⟨xi_trailing_below_length k m a b hab p hxi,?_,?_⟩
  · change p.trailingCoeff ≠ 0
    intro h
    exact xi_polynomial_nonzero k m a b hab p hxi (Polynomial.trailingCoeff_eq_zero.mp h)
  · intro d hd
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd

/-- Criterion in exactly the exercise's hypothesis ξ≠0. -/
theorem nonzero_power_iff (a b : ℕ) (hab : a+b=m) (p : Polynomial k)
    (hxi : xi k m a b hab p ≠ 0) (n : ℕ) (hn : 0<n) :
    xiPower k m a b hab p n ≠ 0 ↔
      n*p.natTrailingDegree+(n/2)*gap a b < min a b :=
  power_nonzero_criterion k m a b hab p (xi_polynomial_nonzero k m a b hab p hxi) n hn


/-- The source's concrete polynomial, with coefficients in an arbitrary
field (so characteristic two is included). -/
def examplePolynomial : Polynomial k :=
  Polynomial.X + Polynomial.C (2 : k) * Polynomial.X^2

theorem examplePolynomial_coeff0 : (examplePolynomial k).coeff 0 = 0 := by
  simp [examplePolynomial]

theorem examplePolynomial_coeff1 : (examplePolynomial k).coeff 1 = 1 := by
  simp [examplePolynomial, Polynomial.coeff_mul_X_pow']

theorem examplePolynomial_nonzero : examplePolynomial k ≠ 0 := by
  intro h
  have hc := examplePolynomial_coeff1 k
  rw [h,Polynomial.coeff_zero] at hc
  exact zero_ne_one hc

theorem examplePolynomial_trailing : (examplePolynomial k).natTrailingDegree = 1 := by
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    rw [examplePolynomial_coeff1]
    exact one_ne_zero
  · apply Polynomial.le_natTrailingDegree (examplePolynomial_nonzero k)
    intro d hd
    have : d=0 := by omega
    rw [this,examplePolynomial_coeff0]

theorem example_nonzero_criterion (n : ℕ) (hn : 0<n) :
    xiPower k 11 5 6 (by decide) (examplePolynomial k) n ≠ 0 ↔ n+n/2<5 := by
  rw [power_nonzero_criterion k 11 5 6 (by decide) (examplePolynomial k)
    (examplePolynomial_nonzero k) n hn,examplePolynomial_trailing]
  simp [gap]

/-- This explicitly reproduces the four numerical exponents in the
paired answer, valid in any characteristic. -/
theorem example_exponents :
    1 * (examplePolynomial k).natTrailingDegree + (1/2)*gap 5 6 = 1 ∧
    2 * (examplePolynomial k).natTrailingDegree + (2/2)*gap 5 6 = 3 ∧
    3 * (examplePolynomial k).natTrailingDegree + (3/2)*gap 5 6 = 4 ∧
    4 * (examplePolynomial k).natTrailingDegree + (4/2)*gap 5 6 = 6 := by
  rw [examplePolynomial_trailing]
  decide

/-- All the first three genuine powers are nonzero. -/
theorem example_first_three_nonzero :
    xiPower k 11 5 6 (by decide) (examplePolynomial k) 1 ≠ 0 ∧
    xiPower k 11 5 6 (by decide) (examplePolynomial k) 2 ≠ 0 ∧
    xiPower k 11 5 6 (by decide) (examplePolynomial k) 3 ≠ 0 :=
  ⟨(example_nonzero_criterion k 1 (by decide)).2 (by decide),
   (example_nonzero_criterion k 2 (by decide)).2 (by decide),
   (example_nonzero_criterion k 3 (by decide)).2 (by decide)⟩

/-- Every exponent starting at four gives the actual zero Ext class. -/
theorem example_from_four_zero (n : ℕ) (hn : 4≤n) :
    xiPower k 11 5 6 (by decide) (examplePolynomial k) n = 0 := by
  by_contra h
  have h' := (example_nonzero_criterion k n (by omega)).1 h
  omega

theorem example_first_zero_power :
    xiPower k 11 5 6 (by decide) (examplePolynomial k) 4 = 0 ∧
    ∀ n, 0<n → n<4 → xiPower k 11 5 6 (by decide) (examplePolynomial k) n ≠ 0 := by
  refine ⟨example_from_four_zero k 4 (by decide),?_⟩
  intro n hpos hlt
  exact (example_nonzero_criterion k n hpos).2 (by omega)

end
end MathLibrary.HomologicalAlgebra.YonedaCoefficientPowerCriterion
