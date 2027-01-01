import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Algebraic.Integral

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- Actual positive-index digits of the regular continued fraction of x
are 1,2,3,...; the optional denominator at zero-based index n is a_(n+1).
Math Workspace anchor: h-6dc19fd8da2a4631 -/
def ascendingCFDigits (x : ℝ) : Prop :=
  ∀ n : ℕ, (GenContFract.of x).partDens.get? n = some (((n+1 : ℕ) : ℝ))

/-- Actual eventual repetition of the positive-index continued fraction
digits, with positive period and arbitrary finite prefix.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
def classicalCFEventuallyPeriodic (x : ℝ) : Prop :=
  ∃ N k : ℕ, 0<k ∧ ∀ n≥N,
    (GenContFract.of x).partDens.get? (n+k) =
      (GenContFract.of x).partDens.get? n

/-- The source's infinite expansion really cannot terminate.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
theorem ascending_cf_infinite {x : ℝ} (h : ascendingCFDigits x) :
    ¬ (GenContFract.of x).Terminates := by
  rintro ⟨n,hn⟩
  have hz := terminatedAt_iff_partDen_none.mp hn
  rw [h n] at hz
  cases hz

/-- Mathlib's actual rational termination theorem yields irrationality,
without first assuming it.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
theorem ascending_cf_irrational {x : ℝ} (h : ascendingCFDigits x) :
    Irrational x := by
  rintro ⟨q,hq⟩
  exact ascending_cf_infinite h
    ((terminates_iff_rat x).2 ⟨q,hq.symm⟩)

/-- The actual positive-index partial quotients are unbounded.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
theorem ascending_cf_unbounded {x : ℝ} (h : ascendingCFDigits x) :
    ∀ M : ℕ, ∃ n : ℕ, ∃ v : ℝ,
      (GenContFract.of x).partDens.get? n = some v ∧ (M:ℝ)<v := by
  intro M
  refine ⟨M,((M+1 : ℕ):ℝ),h M,?_⟩
  exact_mod_cast Nat.lt_succ_self M

/-- Any proposed positive period would equate N+k+1 and N+1;
even deleting an arbitrarily long prefix does not change the conclusion.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
theorem ascending_cf_not_eventually_periodic {x : ℝ} (h : ascendingCFDigits x) :
    ¬ classicalCFEventuallyPeriodic x := by
  rintro ⟨N,k,hk,hp⟩
  have he := hp N (le_refl N)
  rw [h (N+k),h N] at he
  have hr := Option.some.inj he
  have hn : N+k+1=N+1 := by exact_mod_cast hr
  omega

/-- The textbook's preceding general Lagrange implication (quadratic
irrational => eventually periodic) is an explicit premise, not a new
claim that this exercise has established that upstream theorem.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
theorem ascending_cf_not_quadratic {x : ℝ} (h : ascendingCFDigits x)
    (hLagrange : ∀ y : ℝ, Irrational y → (minpoly ℚ y).natDegree=2 →
      classicalCFEventuallyPeriodic y) :
    (minpoly ℚ x).natDegree≠2 := by
  intro hd
  exact ascending_cf_not_eventually_periodic h
    (hLagrange x (ascending_cf_irrational h) hd)

/-- Degree one is excluded unconditionally by the actual rational
minimal polynomial criterion.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
theorem ascending_cf_not_degree_one {x : ℝ} (h : ascendingCFDigits x) :
    (minpoly ℚ x).natDegree≠1 := by
  intro hd
  obtain ⟨q,hq⟩ := minpoly.natDegree_eq_one_iff.mp hd
  exact (ascending_cf_irrational h).ne_rat q (by simpa using hq.symm)

/-- Exact logical boundary of the source argument: if the given number
is algebraic, its actual rational minimal degree must be at least 3.
No transcendence or algebraicity conclusion is asserted here.
Math Workspace anchor: h-6dc19fd8da2a4631 -/
theorem ascending_cf_algebraic_degree_bound {x : ℝ} (h : ascendingCFDigits x)
    (hLagrange : ∀ y : ℝ, Irrational y → (minpoly ℚ y).natDegree=2 →
      classicalCFEventuallyPeriodic y)
    (hAlg : IsAlgebraic ℚ x) :
    3≤(minpoly ℚ x).natDegree := by
  have hpos := minpoly.natDegree_pos hAlg.isIntegral
  have hn1 := ascending_cf_not_degree_one h
  have hn2 := ascending_cf_not_quadratic h hLagrange
  omega

#check ascendingCFDigits
#print axioms ascendingCFDigits
#check classicalCFEventuallyPeriodic
#print axioms classicalCFEventuallyPeriodic
#check ascending_cf_infinite
#print axioms ascending_cf_infinite
#check ascending_cf_irrational
#print axioms ascending_cf_irrational
#check ascending_cf_unbounded
#print axioms ascending_cf_unbounded
#check ascending_cf_not_eventually_periodic
#print axioms ascending_cf_not_eventually_periodic
#check ascending_cf_not_quadratic
#print axioms ascending_cf_not_quadratic
#check ascending_cf_not_degree_one
#print axioms ascending_cf_not_degree_one
#check ascending_cf_algebraic_degree_bound
#print axioms ascending_cf_algebraic_degree_bound

end MathLibrary.ClassicalNumberTheory
