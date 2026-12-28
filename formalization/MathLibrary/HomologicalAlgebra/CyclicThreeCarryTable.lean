import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.CyclicThreeCarryTable

open CategoryTheory groupCohomology
abbrev k := ZMod 3
abbrev G := Multiplicative k
abbrev coeff := Rep.trivial k G k

def g0 : G := Multiplicative.ofAdd 0
def g1 : G := Multiplicative.ofAdd 1
def g2 : G := Multiplicative.ofAdd 2

theorem g_cases (g : G) : g = g0 ∨ g = g1 ∨ g = g2 := by
  have h := ZMod.val_lt g.toAdd
  have he := ZMod.natCast_zmod_val g.toAdd
  have hh : g.toAdd.val = 0 ∨ g.toAdd.val = 1 ∨ g.toAdd.val = 2 := by omega
  rcases hh with hv|hv|hv
  · left
    change g.toAdd = _
    rw [hv] at he
    exact he.symm
  · right; left
    change g.toAdd = _
    rw [hv] at he
    exact he.symm
  · right; right
    change g.toAdd = _
    rw [hv] at he
    exact he.symm

/-- The integer carry, reduced in the trivial coefficient module F3. -/
def xi (gh : G × G) : k := ((gh.1.toAdd.val + gh.2.toAdd.val) / 3 : ℕ)

theorem xi_table :
    xi (g0,g0) = 0 ∧ xi (g0,g1) = 0 ∧ xi (g0,g2) = 0 ∧
    xi (g1,g0) = 0 ∧ xi (g1,g1) = 0 ∧ xi (g1,g2) = 1 ∧
    xi (g2,g0) = 0 ∧ xi (g2,g1) = 1 ∧ xi (g2,g2) = 1 := by
  decide

theorem xi_cocycle : xi ∈ cocycles₂ coeff := by
  rw [mem_cocycles₂_def]
  intro g h j
  change xi (h,j) - xi (g*h,j) + xi (g,h*j) - xi (g,h) = 0
  rcases g_cases g with rfl|rfl|rfl <;>
    rcases g_cases h with rfl|rfl|rfl <;>
    rcases g_cases j with rfl|rfl|rfl <;> decide

/-- The sum down the column with second argument 1. -/
def column (f : G × G → k) : k := f (g0,g1) + f (g1,g1) + f (g2,g1)

theorem boundary_apply (u : G → coeff) (g h : G) :
    (d₁₂ coeff u) (g,h) = u h - u (g*h) + u g := rfl

theorem g0g1 : g0*g1 = g1 := by decide
theorem g1g1 : g1*g1 = g2 := by decide
theorem g2g1 : g2*g1 = g0 := by decide

theorem boundary_column (u : G → coeff) : column (d₁₂ coeff u) = 0 := by
  unfold column
  rw [boundary_apply, boundary_apply, boundary_apply, g0g1, g1g1, g2g1]
  change (u g1 - u g1 + u g0 : k) + (u g1 - u g2 + u g1) +
    (u g1 - u g0 + u g2) = 0
  calc
    _ = (3 : k) * u g1 := by ring
    _ = 0 := by have h : (3 : k) = 0 := by decide
                rw [h, zero_mul]

theorem xi_column : column xi = 1 := by decide

theorem not_coboundary : xi ∉ coboundaries₂ coeff := by
  intro h
  rcases h with ⟨u, hu⟩
  have he : column (d₁₂ coeff u) = column xi := congrArg column hu
  rw [boundary_column, xi_column] at he
  exact zero_ne_one he

noncomputable def xiClass : H2 coeff := H2π coeff ⟨xi, xi_cocycle⟩

set_option maxHeartbeats 1000000 in
theorem xiClass_ne_zero : xiClass ≠ 0 := by
  intro h
  have hc : H2π coeff (⟨xi, xi_cocycle⟩ : cocycles₂ coeff) = 0 := h
  have hh := (H2π_eq_zero_iff (⟨xi, xi_cocycle⟩ : cocycles₂ coeff)).mp hc
  exact not_coboundary hh

end MathLibrary.HomologicalAlgebra.CyclicThreeCarryTable
