import MathLibrary.MathematicalComputerScience.CNFDegreeTreeDecomposition
import Mathlib.RingTheory.PowerSeries.Basic

/-! Formal series for actual ordered CNF trees and uniqueness by degree. -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PowerSeries

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

theorem coeff_mul_positive_cuts {R : Type*} [Semiring R] (f h : PowerSeries R) (fZero : coeff 0 f = 0) (hZero : coeff 0 h = 0)
    (n : ℕ) : coeff n (f*h) = ∑ cut ∈ cykCutSet n, coeff cut f * coeff (n-cut) h := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have cutSet : cykCutSet n = (Finset.range (n+1)).filter (fun cut => 0 < cut ∧ cut < n) := by
    ext cut
    rw [mem_cykCutSet,Finset.mem_filter,Finset.mem_range]
    omega
  rw [cutSet,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro cut inRange
  rw [Finset.mem_range] at inRange
  by_cases valid : 0 < cut ∧ cut < n
  · simp [valid]
  · rw [if_neg valid]
    have boundary : cut = 0 ∨ cut = n := by omega
    rcases boundary with rfl | rfl
    · simp [fZero]
    · simp [hZero]

noncomputable def cnfParseSeries (g : ContextFreeGrammar T) (a : g.NT) : PowerSeries ℕ :=
  PowerSeries.mk (degreeParseCount g a)

def emptyRuleCount (g : ContextFreeGrammar T) [DecidableEq g.NT] [DecidableEq T] (a : g.NT) : ℕ :=
  if emptyProduction g a ∈ g.rules then 1 else 0

@[simp] theorem coeff_cnfParseSeries (a : g.NT) (n : ℕ) :
    coeff n (cnfParseSeries g a) = degreeParseCount g a n := coeff_mk n _

variable [Fintype T] [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]

noncomputable def cnfRootSeries (g : ContextFreeGrammar T) [Fintype T] [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]
    (series : g.NT → PowerSeries ℕ) (a : g.NT) : PowerSeries ℕ :=
  C (emptyRuleCount g a) + C (lexicalChoices g a).card * X +
    ∑ pair ∈ binaryChoices g a, series pair.1 * series pair.2

omit [Fintype T] [Fintype g.NT] in
theorem cnfParseSeries_constant (normal : InChomskyNormalForm g) (a : g.NT) :
    coeff 0 (cnfParseSeries g a) = emptyRuleCount g a :=
  (coeff_cnfParseSeries a 0).trans (degree_parse_count_zero normal a)

omit [Fintype T] in
theorem binary_child_empty_rule_counts (normal : InChomskyNormalForm g) (a : g.NT) (pair : g.NT × g.NT)
    (present : pair ∈ binaryChoices g a) : emptyRuleCount g pair.1 = 0 ∧ emptyRuleCount g pair.2 = 0 := by
  obtain ⟨b,c⟩ := pair
  have rule := (mem_binaryChoices a b c).mp present
  have fresh := normal.fresh _ rule
  have bNot : b ≠ g.initial := by
    intro atStart
    apply fresh
    simp [atStart]
  have cNot : c ≠ g.initial := by
    intro atStart
    apply fresh
    simp [atStart]
  have noEmpty (x : g.NT) (different : x ≠ g.initial) : emptyRuleCount g x = 0 := by
    apply if_neg
    intro rule
    exact different (normal.onlyInitialEmpty _ rule rfl)
  exact ⟨noEmpty b bNot,noEmpty c cNot⟩

theorem coeff_cnfRootSeries (normal : InChomskyNormalForm g) (series : g.NT → PowerSeries ℕ)
    (constant : ∀ b, coeff 0 (series b) = emptyRuleCount g b) (a : g.NT) (n : ℕ) :
    coeff n (cnfRootSeries g series a) =
      (if n = 0 then emptyRuleCount g a else 0) + (if n = 1 then (lexicalChoices g a).card else 0) +
        ∑ pair ∈ binaryChoices g a, ∑ cut ∈ cykCutSet n,
          coeff cut (series pair.1) * coeff (n-cut) (series pair.2) := by
  simp only [cnfRootSeries,map_add,map_sum,coeff_C,coeff_C_mul,coeff_X,mul_ite,mul_one,mul_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro pair present
  have noEmpty := binary_child_empty_rule_counts normal a pair present
  exact coeff_mul_positive_cuts _ _ ((constant _).trans noEmpty.1) ((constant _).trans noEmpty.2) n

/-- Math Workspace anchor: h-cc66b7e530f7c4e5 (cnf_parse_series_root_equations). -/
theorem cnf_parse_series_root_equations (normal : InChomskyNormalForm g) (a : g.NT) :
    cnfParseSeries g a = cnfRootSeries g (cnfParseSeries g) a := by
  apply PowerSeries.ext
  intro n
  rw [coeff_cnfRootSeries normal _ (cnfParseSeries_constant normal)]
  simp only [coeff_cnfParseSeries]
  cases n with
  | zero => simp [cykCutSet,cutOffsets,degree_parse_count_zero normal,emptyRuleCount]
  | succ n =>
    cases n with
    | zero => simp [cykCutSet,cutOffsets,degree_parse_count_one normal]
    | succ n =>
      simpa using degree_parse_count_split normal a (n+2) (by omega)

/-- Math Workspace anchor: h-cc66b7e530f7c4e5 (cnf_parse_series_unique). -/
theorem cnf_parse_series_unique (normal : InChomskyNormalForm g) (candidate : g.NT → PowerSeries ℕ)
    (constant : ∀ a, coeff 0 (candidate a) = emptyRuleCount g a)
    (equations : ∀ a, candidate a = cnfRootSeries g candidate a) :
    candidate = cnfParseSeries g := by
  have same (n : ℕ) : ∀ a, coeff n (candidate a) = coeff n (cnfParseSeries g a) := by
    induction n using Nat.strong_induction_on with
    | h n induction =>
      intro a
      have candidateCoeff := (congrArg (coeff n) (equations a)).trans
        (coeff_cnfRootSeries normal candidate constant a n)
      have countCoeff := (congrArg (coeff n) (cnf_parse_series_root_equations normal a)).trans
        (coeff_cnfRootSeries normal (cnfParseSeries g) (cnfParseSeries_constant normal) a n)
      rw [candidateCoeff,countCoeff]
      congr 1
      apply Finset.sum_congr rfl
      intro pair _
      apply Finset.sum_congr rfl
      intro cut fits
      obtain ⟨positive,less⟩ := mem_cykCutSet.mp fits
      rw [induction cut less pair.1,induction (n-cut) (by omega) pair.2]
  funext a
  exact PowerSeries.ext (fun n => same n a)

end MathLibrary.MathematicalComputerScience.ContextFree
