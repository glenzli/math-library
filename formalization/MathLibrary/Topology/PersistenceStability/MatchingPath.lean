import MathLibrary.Topology.PersistenceStability.PartialMatching
import Mathlib.Algebra.BigOperators.Fin

/-!
# Compose a finite chain of actual barcode matchings
-/

namespace MathLibrary.Topology.PersistenceStability

universe u

/-- Match each interval to itself at zero cost. -/
theorem HasMatching.refl {ι : Type u} (bars : ι → Interval) : HasMatching bars bars 0 := by
  let identity : PartialMatching ι ι :=
    { pairs := Eq
      left_unique := by
        intro _ _ _ first second
        exact first.trans second.symm
      right_unique := by
        intro _ _ _ first second
        exact first.symm.trans second }
  refine ⟨identity, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j paired
    change i = j at paired
    subst j
    cases death : (bars i).death using WithTop.recTopCoe <;> simp [Interval.pairCost, death]
  · intro i unmatched
    exact (unmatched ⟨i, rfl⟩).elim
  · intro i unmatched
    exact (unmatched ⟨i, rfl⟩).elim

/-- Consecutive matchings compose to a matching whose budget is the sum of the budgets.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem hasMatching_fin_path {m : ℕ} {ι : Fin (m + 1) → Type u}
    (bars : ∀ i, ι i → Interval) (budget : Fin m → ℝ)
    (step : ∀ i : Fin m, HasMatching (bars i.castSucc) (bars i.succ) (budget i)) :
    HasMatching (bars 0) (bars (Fin.last m)) (∑ i, budget i) := by
  induction m with
  | zero => simpa using HasMatching.refl (bars 0)
  | succ count earlier =>
    have before := earlier (ι := fun i => ι i.castSucc) (fun i => bars i.castSucc)
      (fun i => budget i.castSucc) (fun i => step i.castSucc)
    rw [Fin.sum_univ_castSucc]
    exact before.trans (step (Fin.last count))

end MathLibrary.Topology.PersistenceStability
