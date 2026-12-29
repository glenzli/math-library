import MathLibrary.MathematicalComputerScience.CNFParseGeneratingSeries
import MathLibrary.MathematicalComputerScience.NonsingularQuadraticSystem
import Mathlib.RingTheory.LaurentSeries

/-! The actual ordered-tree generating series of a CNF grammar is algebraic over ℚ(X). -/

set_option autoImplicit false

open scoped BigOperators LaurentSeries RatFunc

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PowerSeries

variable {T : Type*} {g : ContextFreeGrammar T}
variable [Fintype T] [DecidableEq T] [Fintype g.NT] [DecidableEq g.NT]

/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnfRationalParseSeries). -/
noncomputable def cnfRationalParseSeries (g : ContextFreeGrammar T) (a : g.NT) : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) (cnfParseSeries g a)

omit [Fintype T] [Fintype g.NT] in
/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnf_rational_series_constant). -/
theorem cnf_rational_series_constant (normal : InChomskyNormalForm g) (a : g.NT) :
    constantCoeff (cnfRationalParseSeries g a) = (emptyRuleCount g a : ℚ) := by
  rw [← coeff_zero_eq_constantCoeff,cnfRationalParseSeries,coeff_map,cnfParseSeries_constant normal]
  rfl

/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnf_rational_series_equations). -/
theorem cnf_rational_series_equations (normal : InChomskyNormalForm g) (a : g.NT) :
    cnfRationalParseSeries g a = (emptyRuleCount g a : PowerSeries ℚ) +
      ((lexicalChoices g a).card : PowerSeries ℚ) * X +
      ∑ pair ∈ binaryChoices g a, cnfRationalParseSeries g pair.1 * cnfRationalParseSeries g pair.2 := by
  have root := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) (cnf_parse_series_root_equations normal a)
  simpa [cnfRootSeries,cnfRationalParseSeries,map_sum,map_X] using root

omit [Fintype T] in
/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnf_series_jacobian_reduction). -/
theorem cnf_series_jacobian_reduction (normal : InChomskyNormalForm g) :
    (quadraticJacobian (binaryChoices g) (cnfRationalParseSeries g)).map
      (constantCoeff (R := ℚ)) = 1 := by
  rw [quadraticJacobian_map]
  ext i j
  simp only [quadraticJacobian]
  rw [Finset.sum_eq_zero]
  · exact sub_zero _
  · intro pair present
    have zero := binary_child_empty_rule_counts normal i pair present
    simp [cnf_rational_series_constant normal,zero.1,zero.2]

omit [Fintype T] in
/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnf_series_jacobian_det_constant). -/
theorem cnf_series_jacobian_det_constant (normal : InChomskyNormalForm g) :
    constantCoeff (quadraticJacobian (binaryChoices g) (cnfRationalParseSeries g)).det = 1 := by
  rw [RingHom.map_det]
  change ((quadraticJacobian (binaryChoices g) (cnfRationalParseSeries g)).map constantCoeff).det = 1
  rw [cnf_series_jacobian_reduction normal,Matrix.det_one]

/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnf_parse_series_algebraic). -/
theorem cnf_parse_series_algebraic (normal : InChomskyNormalForm g) (a : g.NT) :
    IsAlgebraic (RatFunc ℚ) (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ) (cnfRationalParseSeries g a)) := by
  let lift := algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)
  let point : g.NT → LaurentSeries ℚ := fun b => lift (cnfRationalParseSeries g b)
  let constant (b : g.NT) : RatFunc ℚ :=
    (emptyRuleCount g b : RatFunc ℚ) + ((lexicalChoices g b).card : RatFunc ℚ) * RatFunc.X
  have independent : lift (X : PowerSeries ℚ) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X :=
    (PowerSeries.coe_X (R := ℚ)).trans (RatFunc.coe_X (F := ℚ)).symm
  have balance (b : g.NT) : point b = algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (constant b) +
      ∑ pair ∈ binaryChoices g b, point pair.1 * point pair.2 := by
    have root := congrArg lift (cnf_rational_series_equations normal b)
    simpa only [point,constant,map_add,map_mul,map_natCast,map_sum,independent] using root
  have determinant : (quadraticJacobian (binaryChoices g) point).det ≠ 0 := by
    rw [← quadraticJacobian_map lift]
    change (lift.mapMatrix (quadraticJacobian (binaryChoices g) (cnfRationalParseSeries g))).det ≠ 0
    rw [← lift.map_det]
    intro zero
    have injective : Function.Injective lift := by
      rw [show ⇑lift = HahnSeries.ofPowerSeries ℤ ℚ from LaurentSeries.coe_algebraMap]
      exact HahnSeries.ofPowerSeries_injective
    have detZero := injective (zero.trans (map_zero lift).symm)
    have leading := cnf_series_jacobian_det_constant normal
    rw [detZero,map_zero] at leading
    exact zero_ne_one leading
  exact nonsingular_quadratic_system_algebraic (binaryChoices g) point constant balance determinant a

/-- Math Workspace anchor: h-9fa2abc567f220f5 (languageWordSeries). -/
noncomputable def languageWordSeries (language : Language T) : PowerSeries ℕ :=
  PowerSeries.mk fun degree => Nat.card {word : List T // word ∈ language ∧ word.length = degree}

omit [Fintype T] [DecidableEq T] [Fintype g.NT] [DecidableEq g.NT] in
/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnf_start_series_of_unambiguous). -/
theorem cnf_start_series_of_unambiguous (unambiguous : Unambiguous g) :
    cnfParseSeries g g.initial = languageWordSeries g.language := by
  apply PowerSeries.ext
  intro degree
  rw [coeff_cnfParseSeries,degreeParseCount,languageWordSeries,coeff_mk]
  let parseYield (tree : DegreeParses g g.initial degree) :
      {word : List T // word ∈ g.language ∧ word.length = degree} :=
    ⟨tree.val.yield,(language_iff_parse_tree _).mpr ⟨tree.val,rfl⟩,tree.property⟩
  refine Nat.card_congr (Equiv.ofBijective parseYield ⟨?_,?_⟩)
  · intro first second same
    exact Subtype.ext (unambiguous _ _ (congrArg Subtype.val same))
  · rintro ⟨word,inLanguage,length⟩
    obtain ⟨tree,yieldEq⟩ := (language_iff_parse_tree _).mp inLanguage
    exact ⟨⟨tree,by simpa only [yieldEq] using length⟩,Subtype.ext yieldEq⟩

/-- Math Workspace anchor: h-9fa2abc567f220f5 (cnf_unambiguous_word_series_algebraic). -/
theorem cnf_unambiguous_word_series_algebraic (normal : InChomskyNormalForm g) (unambiguous : Unambiguous g) :
    IsAlgebraic (RatFunc ℚ) (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)
      (PowerSeries.map (Nat.castRingHom ℚ) (languageWordSeries g.language))) := by
  rw [← cnf_start_series_of_unambiguous unambiguous]
  exact cnf_parse_series_algebraic normal g.initial

end MathLibrary.MathematicalComputerScience.ContextFree
