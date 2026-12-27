import MathLibrary.Analysis.SharpC11.SharpWhitneyAdjacentConstant
import MathLibrary.Analysis.SharpC11.SharpWhitneyAdjacentGluing
import MathLibrary.Analysis.SharpC11.SharpWhitneyOptimalExtension

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set
open scoped NNReal ENNReal ContDiff

/-- For a finite strictly increasing list the true supremum over all two-point
constraints is the maximum of the adjacent costs.

Math Workspace anchor: h-1a45f365c5fd66da
-/
theorem sharpJetOptimalConstant_range_eq_adjacent {N : ℕ} {e : Fin (N + 1) → ℝ}
    (he : StrictMono e) (f d : ℝ → ℝ) :
    sharpJetOptimalConstant (range e) f d = adjacentSharpJetConstant e f d := by
  refine le_antisymm ?_ (adjacentSharpJetConstant_le_global he f d)
  let M := (adjacentSharpJetConstant e f d).toNNReal
  have hM : (M : ℝ≥0∞) = adjacentSharpJetConstant e f d :=
    ENNReal.coe_toNNReal (adjacentSharpJetConstant_ne_top e f d)
  have hAdjacent (i : Fin N) :
      ∃ P : ℝ → ℝ, ContDiff ℝ 1 P ∧ LipschitzWith M (deriv P) ∧
        P (e i.castSucc) = f (e i.castSucc) ∧ P (e i.succ) = f (e i.succ) ∧
        deriv P (e i.castSucc) = d (e i.castSucc) ∧ deriv P (e i.succ) = d (e i.succ) := by
    refine exists_global_endpoint_extension_of_sharpJetPairConstant_le
      (f := f) (d := d) (M := M) (p := e i.castSucc) (q := e i.succ)
      (he i.castSucc_lt_succ) ?_
    let w := fun k : Fin N => ENNReal.ofReal (sharpJetPairConstant f d (e k.castSucc) (e k.succ))
    have hLe : w i ≤ (M : ℝ≥0∞) := by
      rw [hM]
      change w i ≤ ⨆ k, w k
      exact le_iSup w i
    exact (ENNReal.ofReal_le_iff_le_toReal (b := (M : ℝ≥0∞)) ENNReal.coe_ne_top).mp hLe
  obtain ⟨F, hF, hLip, hData⟩ :=
    exists_global_c11_of_adjacent_extensions (a := f ∘ e) (d := d ∘ e) he hAdjacent
  have hVal : EqOn F f (range e) := by
    rintro _ ⟨i,rfl⟩
    exact (hData i).1
  have hDeriv : EqOn (deriv F) d (range e) := by
    rintro _ ⟨i,rfl⟩
    exact (hData i).2
  have hCost := (exists_global_c11_iff_sharpJetOptimalConstant_le
    (finite_range e).isCompact (range_nonempty e)).mp ⟨F, hF, hLip, hVal, hDeriv⟩
  exact hCost.trans_eq hM

/-- The adjacent maximum is itself the least feasible global derivative bound.

Math Workspace anchor: h-1a45f365c5fd66da
-/
theorem isLeast_global_c11_adjacentSharpJetConstant {N : ℕ} {e : Fin (N + 1) → ℝ}
    (he : StrictMono e) (f d : ℝ → ℝ) :
    IsLeast {M : ℝ≥0 | ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
        EqOn F f (range e) ∧ EqOn (deriv F) d (range e)}
      (adjacentSharpJetConstant e f d).toNNReal := by
  rw [← sharpJetOptimalConstant_range_eq_adjacent he f d]
  apply isLeast_global_c11_sharpJetOptimalConstant (finite_range e).isCompact (range_nonempty e)
  rw [sharpJetOptimalConstant_range_eq_adjacent he f d]
  exact adjacentSharpJetConstant_ne_top e f d

end MathLibrary.Analysis.WhitneyFiniteOrder
