import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Error.Remainder

/-! # The mathematical source assumptions and the exact supremum factor -/

open Set Filter MeasureTheory
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The empty subset of the coordinate directions. -/
def noDirections (d : ℕ) : Fin d → Bool := fun _ => false

private theorem cons_false (d : ℕ) :
    (Fin.cons false (noDirections d) : Fin (d + 1) → Bool) = noDirections (d + 1) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- A family indexed by subsets, with the actual second coordinate derivatives.

In each slice the new selected derivative is taken on the current first axis;
keeping or selecting that axis gives the two induced families in all remaining axes. -/
def MixedFamilyRegular : {d : ℕ} → ((Fin d → Bool) → (Fin d → ℝ) → ℝ) → Prop
  | 0, _ => True
  | d + 1, family =>
      (∀ selected, ContinuousOn (family selected) (unitCube (d + 1))) ∧
      (∀ z ∈ unitCube d, ∃ first,
        C2OnInterval (fun x => family (noDirections (d + 1)) (Fin.cons x z))
          first (fun x => family (Fin.cons true (noDirections d)) (Fin.cons x z)) 0 1) ∧
      ∀ (chosen : Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
        MixedFamilyRegular (fun (selected : Fin d → Bool) (z : Fin d → ℝ) =>
          family (Fin.cons chosen selected) (Fin.cons x z))

/-- The maximum of the absolute sup norms over all selected coordinate derivatives. -/
def mixedMaximum {d : ℕ} (family : (Fin d → Bool) → (Fin d → ℝ) → ℝ) : ℝ :=
  sSup (Set.range (fun selected => sSup ((fun x => |family selected x|) '' unitCube d)))

private theorem MixedFamilyRegular.continuousOn {d : ℕ} {family : (Fin d → Bool) → (Fin d → ℝ) → ℝ}
    (regular : MixedFamilyRegular family) (selected : Fin d → Bool) :
    ContinuousOn (family selected) (unitCube d) := by
  cases d with
  | zero => exact continuous_of_discreteTopology.continuousOn
  | succ d => exact regular.1 selected

/-- Math Workspace anchor: h-3ced95fe45ef36b9
Every ordered mixed partial is bounded by the maximum of their actual supremum norms. -/
theorem mixedMaximum_bound {d : ℕ} {family : (Fin d → Bool) → (Fin d → ℝ) → ℝ}
    (regular : MixedFamilyRegular family) (selected : Fin d → Bool) (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) : |family selected x| ≤ mixedMaximum family := by
  have compact : IsCompact ((fun y => |family selected y|) '' unitCube d) :=
    isCompact_Icc.image_of_continuousOn (regular.continuousOn selected).abs
  have upper := le_csSup compact.bddAbove (mem_image_of_mem (fun y => |family selected y|) hx)
  exact upper.trans (le_csSup (Set.finite_range _).bddAbove (mem_range_self selected))

theorem MixedFamilyRegular.to_regular {d : ℕ} {M : ℝ} {family : (Fin d → Bool) → (Fin d → ℝ) → ℝ}
    (regular : MixedFamilyRegular family)
    (bound : ∀ selected x, x ∈ unitCube d → |family selected x| ≤ M) :
    MixedRegular M (family (noDirections d)) := by
  induction d with
  | zero => exact bound _
  | succ d ih =>
    obtain ⟨continuity, current, next⟩ := regular
    refine ⟨continuity _, ?_, family (Fin.cons true (noDirections d)), continuity _, current, ?_⟩
    · intro x hx
      have h := ih (next false x hx)
        (fun s z hz => bound (Fin.cons false s) (Fin.cons x z) (cons_in_cube hx hz))
      simpa only [cons_false] using h
    · intro x hx
      exact ih (next true x hx)
        (fun s z hz => bound (Fin.cons true s) (Fin.cons x z) (cons_in_cube hx hz))

/-- Math Workspace anchor: h-3ced95fe45ef36b9
Theorem 17.1 with the exact maximum of the mixed derivative sup norms. -/
theorem smolyak_total_level_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (family : (Fin (d + 1) → Bool) → (Fin (d + 1) → ℝ) → ℝ),
        MixedFamilyRegular family → ∀ L : ℕ,
          |(∫ x in unitCube (d + 1), family (noDirections (d + 1)) x ∂volume) -
            smolyakRule L (family (noDirections (d + 1)))| ≤
              C * mixedMaximum family * (1 / 4 : ℝ) ^ L * ((L : ℝ) + 1) ^ d := by
  obtain ⟨C, pos, result⟩ := smolyak_mixed_error d
  refine ⟨C, pos, fun family regular L => ?_⟩
  have bound := mixedMaximum_bound regular
  have positive : 0 ≤ mixedMaximum family :=
    (abs_nonneg _).trans (bound (noDirections (d + 1)) 0
      ⟨fun _ => le_rfl, fun _ => zero_le_one⟩)
  rw [← cubeIntegral_as_setIntegral]
  exact result positive (regular.to_regular bound) L

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
