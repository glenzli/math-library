import MathLibrary.MathematicalComputerScience.ContextFreeCatalanTrees
import MathLibrary.MathematicalComputerScience.ContextFreeDyckGrammars

/-!
The standard Catalan series counts distinct uncolored Dyck words by pairs.
The unary grammar series counts actual ordered parse trees by yield length.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

noncomputable def distinctDyckWordSeries : PowerSeries ℕ :=
  PowerSeries.mk fun n => Nat.card {d : DyckWord // d.semilength = n}

theorem distinct_dyck_series_eq_catalan : distinctDyckWordSeries = PowerSeries.catalanSeries := by
  ext n
  rw [distinctDyckWordSeries,PowerSeries.coeff_mk,PowerSeries.catalanSeries_coeff,
    Nat.card_eq_fintype_card,DyckWord.card_dyckWord_semilength_eq_catalan]

/-- Math Workspace anchor: h-cc6c67f135a79f30 (distinct_dyck_series_recurrence). -/
theorem distinct_dyck_series_recurrence :
    distinctDyckWordSeries = 1 + PowerSeries.X * distinctDyckWordSeries ^ 2 := by
  rw [distinct_dyck_series_eq_catalan]
  simpa only [add_comm,mul_comm] using PowerSeries.catalanSeries_sq_mul_X_add_one.symm

/-- Math Workspace anchor: h-cc6c67f135a79f30 (unary_tree_series_dyck_shift). -/
theorem unary_tree_series_dyck_shift (a : Bool) :
    unaryTreeSeries a = PowerSeries.X * distinctDyckWordSeries := by
  rw [distinct_dyck_series_eq_catalan,unary_tree_series_eq_shifted_catalan,mul_comm]

theorem distinct_dyck_series_first_five :
    (List.range 5).map (fun k => PowerSeries.coeff k distinctDyckWordSeries) = [1,1,2,5,14] := by
  simpa only [distinct_dyck_series_eq_catalan,unary_tree_series_eq_shifted_catalan,
    PowerSeries.coeff_succ_mul_X] using unary_tree_series_coefficients false

end MathLibrary.MathematicalComputerScience.ContextFree
