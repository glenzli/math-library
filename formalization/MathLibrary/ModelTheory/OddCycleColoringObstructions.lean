import MathLibrary.ModelTheory.ColoringTheory
import MathLibrary.ModelTheory.OddCycleUltraproduct
import Mathlib.Tactic.Abel

/-!
# No uniform finite test for two-colorability

An odd cycle with isolated points is still not bipartite. Every sufficiently
small induced subgraph omits a cycle vertex. Cutting at that omitted vertex
makes alternating colors well-defined on the sampled cycle points.
-/

set_option autoImplicit false

namespace MathLibrary.ModelTheory

private theorem cycle_step_away_from_wrap {n : ℕ} {x y : Fin (n+2)}
    (step : x-y = 1) (noWrap : y ≠ Fin.last (n+1)) : x.val = y.val+1 := by
  have value := Fin.intCast_val_sub_eq_sub_add_ite x y
  rw [step, Fin.val_one] at value
  have yBound : y.val < n+1 := Fin.lt_last_iff_ne_last.mpr noWrap
  split at value <;> omega

private def rotateToEnd {n : ℕ} (missing x : Fin (n+2)) : Fin (n+2) :=
  x - missing + Fin.last (n+1)

private theorem rotated_distinct_from_last {n : ℕ} {missing x : Fin (n+2)}
    (different : x ≠ missing) : rotateToEnd missing x ≠ Fin.last (n+1) := by
  intro equal
  apply different
  have equalAdd : x - missing + Fin.last (n+1) = 0 + Fin.last (n+1) := by
    simpa only [rotateToEnd, zero_add] using equal
  have shift := add_right_cancel equalAdd
  exact sub_eq_zero.mp shift

private def cycleColorAfterOmission {n : ℕ} (missing x : Fin (n+2)) : Fin 2 :=
  ⟨(rotateToEnd missing x).val % 2, Nat.mod_lt _ (by decide)⟩

private theorem avoids_wrap_cycleColor_proper {n : ℕ} {missing x y : Fin (n+2)}
    (hx : x ≠ missing) (hy : y ≠ missing) (edge : (SimpleGraph.cycleGraph (n+2)).Adj x y) :
    cycleColorAfterOmission missing x ≠ cycleColorAfterOmission missing y := by
  intro equal
  have parity := congrArg Fin.val equal
  change (rotateToEnd missing x).val % 2 = (rotateToEnd missing y).val % 2 at parity
  have shift : rotateToEnd missing x - rotateToEnd missing y = x-y := by
    unfold rotateToEnd
    abel
  rcases SimpleGraph.cycleGraph_adj.mp edge with step | step
  · have rotatedStep := shift.trans step
    have consecutive := cycle_step_away_from_wrap rotatedStep (rotated_distinct_from_last hy)
    omega
  · have swapped : rotateToEnd missing y - rotateToEnd missing x = y-x := by
      unfold rotateToEnd
      abel
    have consecutive := cycle_step_away_from_wrap (swapped.trans step) (rotated_distinct_from_last hx)
    omega

private abbrev ObstructionVertices (m : ℕ) := Fin (2*m+3) ⊕ ℕ

/-- The odd cycle of length 2m+3 together with countably many isolated points. -/
def oddCycleWithIsolatedPoints (m : ℕ) : ObstructionVertices m → ObstructionVertices m → Prop
  | Sum.inl v, Sum.inl w => (SimpleGraph.cycleGraph (2*m+3)).Adj v w
  | _, _ => False

private theorem odd_cycle_obstruction (m cutoff : ℕ) (beyond : cutoff < 2*m+3) :
    Symmetric (oddCycleWithIsolatedPoints m) ∧ (∀ v, ¬ oddCycleWithIsolatedPoints m v v) ∧
      (∀ F : Finset (ObstructionVertices m), F.card ≤ cutoff →
        VertexColorable (fun v w : F => oddCycleWithIsolatedPoints m v.val w.val) 2) ∧
      ¬ VertexColorable (oddCycleWithIsolatedPoints m) 2 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y edge
    cases x <;> cases y
    · exact edge.symm
    · exact edge.elim
    · exact edge.elim
    · exact edge.elim
  · intro x
    cases x with
    | inl x =>
      change ¬ (SimpleGraph.cycleGraph (2*m+3)).Adj x x
      exact fun edge => edge.ne rfl
    | inr _ => exact id
  · intro F small
    have omitted : ∃ v : Fin (2*m+3), Sum.inl v ∉ F := by
      by_contra! all
      let includes (v : Fin (2*m+3)) : F := ⟨Sum.inl v, all v⟩
      have inj : Function.Injective includes := fun _ _ equal =>
        Sum.inl_injective (congrArg Subtype.val equal)
      have larger : 2*m+3 ≤ F.card := by simpa using Fintype.card_le_of_injective includes inj
      omega
    obtain ⟨missing, absent⟩ := omitted
    let c (v : ObstructionVertices m) : Fin 2 := Sum.elim (cycleColorAfterOmission missing) (fun _ => 0) v
    refine ⟨fun v => c v.val, fun {v w} edge => ?_⟩
    cases hv : v.val with
    | inl x =>
      cases hw : w.val with
      | inl y =>
        have hx : x ≠ missing := fun eq => absent ((hv.trans (congrArg Sum.inl eq)) ▸ v.property)
        have hy : y ≠ missing := fun eq => absent ((hw.trans (congrArg Sum.inl eq)) ▸ w.property)
        have adj : (SimpleGraph.cycleGraph (2*m+3)).Adj x y := by
          simpa [hv,hw,oddCycleWithIsolatedPoints] using edge
        simpa [c,hv,hw] using avoids_wrap_cycleColor_proper hx hy adj
      | inr _ => simp [hv,hw,oddCycleWithIsolatedPoints] at edge
    | inr _ =>
      cases hw : w.val <;> simp [hv,hw,oddCycleWithIsolatedPoints] at edge
  · rintro ⟨χ,proper⟩
    apply odd_cycle_factors_not_bipartite m
    exact ⟨SimpleGraph.Coloring.mk (fun x => χ (Sum.inl x)) (fun edge => proper edge)⟩

/-- Math Workspace anchor: h-1fa607be0f623b00 (Odd cycles and finite test sizes).
The odd cycle of length 2m+1 plus isolated points passes all tests of size at most m. -/
theorem two_coloring_has_no_uniform_finite_test {m : ℕ} (hm : 0 < m) :
    let index := m-1
    Countable (ObstructionVertices index) ∧ Infinite (ObstructionVertices index) ∧
      Symmetric (oddCycleWithIsolatedPoints index) ∧
      (∀ v, ¬ oddCycleWithIsolatedPoints index v v) ∧
      (∀ F : Finset (ObstructionVertices index), F.card ≤ m →
        VertexColorable (fun v w : F => oddCycleWithIsolatedPoints index v.val w.val) 2) ∧
      ¬ VertexColorable (oddCycleWithIsolatedPoints index) 2 := by
  refine ⟨inferInstance, Infinite.of_injective (Sum.inr : ℕ → ObstructionVertices (m-1))
    Sum.inr_injective, ?_⟩
  exact odd_cycle_obstruction (m-1) m (by omega)

end MathLibrary.ModelTheory
