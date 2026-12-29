import MathLibrary.NetworkFlow.ResidualCutCondensation
import Mathlib.Tactic.FinCases

/-! # Every minimum cut of a positive-capacity directed chain -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open MathLibrary.NetworkFlow.Network

namespace MathLibrary.NetworkFlow.MinimumCutChain

/-- A directed chain with n internal vertices and n + 1 separately labelled arcs.

Math Workspace anchor: h-07de7f4328293825 -/
def chainNetwork (n : ℕ) : Network (Fin (n + 2)) (Fin (n + 1)) :=
  ⟨Fin.castSucc, Fin.succ⟩

private theorem chain_terminals_distinct (n : ℕ) : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  intro equal
  have values := congrArg Fin.val equal
  simp at values

private theorem chain_outflow (n : ℕ) (c : ℝ) {v : Fin (n + 2)}
    (notLast : v ≠ Fin.last (n + 1)) : (chainNetwork n).outflow (fun _ => c) v = c := by
  obtain ⟨e, rfl⟩ := Fin.eq_castSucc_of_ne_last notLast
  simp only [outflow, chainNetwork]
  rw [Fintype.sum_eq_single e]
  · simp
  · intro other different
    have distinct : other.castSucc ≠ e.castSucc := fun h => different (Fin.castSucc_injective _ h)
    simp [distinct]

private theorem chain_inflow (n : ℕ) (c : ℝ) {v : Fin (n + 2)} (notFirst : v ≠ 0) :
    (chainNetwork n).inflow (fun _ => c) v = c := by
  obtain ⟨e, rfl⟩ := Fin.eq_succ_of_ne_zero notFirst
  simp only [inflow, chainNetwork]
  rw [Fintype.sum_eq_single e]
  · simp
  · intro other different
    have distinct : other.succ ≠ e.succ := fun h => different (Fin.succ_injective _ h)
    simp [distinct]

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_flow_feasible (n : ℕ) {c : ℝ} (nonnegative : 0 ≤ c) :
    (chainNetwork n).FeasibleFlow 0 (Fin.last (n + 1)) (fun _ => c) (fun _ => c) := by
  refine ⟨fun _ => ⟨nonnegative, le_rfl⟩, fun v h₀ hₙ => ?_⟩
  rw [divergence, chain_outflow n c hₙ, chain_inflow n c h₀, sub_self]

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_source_value (n : ℕ) (c : ℝ) :
    (chainNetwork n).flow_value 0 (fun _ => c) = c := by
  rw [flow_value, divergence, chain_outflow n c (chain_terminals_distinct n)]
  simp [inflow, chainNetwork, Fin.succ_ne_zero]

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_source_cut_capacity (n : ℕ) (c : ℝ) :
    (chainNetwork n).cut_capacity (fun _ => c) {0} = c := by
  simp only [cut_capacity, leaving, Finset.sum_filter, Finset.mem_singleton, chainNetwork]
  rw [Fintype.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro e different
    have tailNotZero : e.castSucc ≠ 0 := fun h => different (Fin.castSucc_injective _ h)
    simp [tailNotZero]

/-- Sending the common capacity through the actual chain meets the one-arc cut bound.

Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_flow_maximum (n : ℕ) {c : ℝ} (nonnegative : 0 ≤ c) :
    (chainNetwork n).IsMaximumFlow 0 (Fin.last (n + 1)) (fun _ => c) (fun _ => c) := by
  refine ⟨chain_flow_feasible n nonnegative, fun f feasible => ?_⟩
  have lastOutside : Fin.last (n + 1) ∉ ({0} : Finset (Fin (n + 2))) :=
    by intro h; exact (chain_terminals_distinct n).symm (Finset.mem_singleton.mp h)
  rw [chain_source_value, ← chain_source_cut_capacity n c]
  exact (chainNetwork n).flow_value_le_cut_capacity feasible (by simp) lastOutside

/-- With a saturated positive-capacity chain, the residual steps are exactly the
reversals of its original adjacent arcs.

Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_residual_step_iff (n : ℕ) {c : ℝ} (positive : 0 < c) (u v : Fin (n + 2)) :
    (chainNetwork n).ResidualStep (fun _ => c) (fun _ => c) u v ↔ u.val = v.val + 1 := by
  constructor
  · intro step
    cases step with
    | forward _ room => exact (lt_irrefl c room).elim
    | backward _ _ => rfl
  · intro adjacent
    have smaller : v.val < n + 1 := by omega
    let e : Fin (n + 1) := ⟨v.val, smaller⟩
    have tail : Fin.castSucc e = v := Fin.ext rfl
    have head : Fin.succ e = u := Fin.ext adjacent.symm
    exact head ▸ tail ▸ ((Network.ResidualStep.backward (G := chainNetwork n) e positive) :
      (chainNetwork n).ResidualStep (fun _ => c) (fun _ => c) e.succ e.castSucc)

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_residual_reachable_iff (n : ℕ) {c : ℝ} (positive : 0 < c) (u v : Fin (n + 2)) :
    (chainNetwork n).ResidualReachable (fun _ => c) (fun _ => c) u v ↔ v ≤ u := by
  constructor
  · intro walk
    induction walk with
    | refl => exact le_rfl
    | tail _ step previous =>
        have h := (chain_residual_step_iff n positive _ _).mp step
        exact (Fin.le_iff_val_le_val.mpr (by omega)).trans previous
  · revert v
    induction u using Fin.induction with
    | zero =>
        intro v smallest
        obtain rfl := le_antisymm smallest (Fin.zero_le v)
        exact .refl
    | succ e previous =>
        intro v bound
        by_cases current : v = e.succ
        · subst v
          exact .refl
        · have before : v ≤ e.castSucc := by
            have valueBound : v.val ≤ e.val + 1 := bound
            have notEqual : v.val ≠ e.val + 1 := fun h => current (Fin.ext h)
            exact Fin.le_iff_val_le_val.mpr (by simpa using (show v.val ≤ e.val by omega))
          have down := (chain_residual_step_iff n positive e.succ e.castSucc).mpr rfl
          exact (Relation.ReflTransGen.single down).trans (previous v before)

/-- A source prefix is specified by its last included vertex, which is earlier
than the sink.

Math Workspace anchor: h-07de7f4328293825 -/
def chainPrefix (n : ℕ) (last : Fin (n + 1)) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun v => v.val ≤ last.val

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem mem_chainPrefix {n : ℕ} {last : Fin (n + 1)} {v : Fin (n + 2)} :
    v ∈ chainPrefix n last ↔ v.val ≤ last.val := by
  simp [chainPrefix]

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem chainPrefix_injective (n : ℕ) : Function.Injective (chainPrefix n) := by
  intro a b equal
  have aInside : a.castSucc ∈ chainPrefix n a := mem_chainPrefix.mpr le_rfl
  have bInside : b.castSucc ∈ chainPrefix n b := mem_chainPrefix.mpr le_rfl
  rw [equal] at aInside
  rw [← equal] at bInside
  exact Fin.ext (Nat.le_antisymm (mem_chainPrefix.mp aInside) (mem_chainPrefix.mp bInside))

/-- The exact general classification in exercise 9.1.

Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_minimum_cut_iff_prefix (n : ℕ) {c : ℝ} (positive : 0 < c)
    (S : Finset (Fin (n + 2))) :
    (chainNetwork n).IsMinimumCut 0 (Fin.last (n + 1)) (fun _ => c) S ↔
      ∃ last : Fin (n + 1), S = chainPrefix n last := by
  let G := chainNetwork n
  have maximum := chain_flow_maximum n positive.le
  have distinct := chain_terminals_distinct n
  constructor
  · intro minimal
    have closed := ((G.minimum_cut_source_side_iff distinct maximum S).mp minimal).2.2
    have nonempty : S.Nonempty := ⟨0, minimal.1⟩
    let m := S.max' nonempty
    have hm : m ∈ S := S.max'_mem nonempty
    have notSink : m ≠ Fin.last (n + 1) := fun h => minimal.2.1 (h ▸ hm)
    obtain ⟨last, asCast⟩ := Fin.eq_castSucc_of_ne_last notSink
    refine ⟨last, Finset.ext fun u => ?_⟩
    rw [mem_chainPrefix]
    constructor
    · intro inside
      have bound := S.le_max' u inside
      change u.val ≤ m.val at bound
      rw [← asCast] at bound
      exact bound
    · intro bound
      have before : u ≤ m := by
        change u.val ≤ m.val
        rw [← asCast]
        exact bound
      exact G.residual_reachable_mem_of_closed closed hm ((chain_residual_reachable_iff n positive m u).mpr before)
  · rintro ⟨last, rfl⟩
    have hs : (0 : Fin (n + 2)) ∈ chainPrefix n last := mem_chainPrefix.mpr (Nat.zero_le _)
    have ht : Fin.last (n + 1) ∉ chainPrefix n last :=
      fun inside => (not_le_of_gt last.isLt) (mem_chainPrefix.mp inside)
    have closure : G.ResidualClosed (fun _ => c) (fun _ => c) (chainPrefix n last) := by
      intro v w hv step
      have down := (chain_residual_step_iff n positive v w).mp step
      exact mem_chainPrefix.mpr ((show w.val ≤ v.val by omega).trans (mem_chainPrefix.mp hv))
    have value := (G.flow_value_eq_cut_iff_residual_closed maximum.1 hs ht).mpr closure
    refine ⟨hs, ht, fun U hu hv => ?_⟩
    rw [← value]
    exact G.flow_value_le_cut_capacity maximum.1 hu hv

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_minimum_cut_value (n : ℕ) {c : ℝ} (positive : 0 < c) {S : Finset (Fin (n + 2))}
    (minimal : (chainNetwork n).IsMinimumCut 0 (Fin.last (n + 1)) (fun _ => c) S) :
    (chainNetwork n).cut_capacity (fun _ => c) S = c := by
  have maxFlow := chain_flow_maximum n positive.le
  have lower := (chainNetwork n).flow_value_le_cut_capacity maxFlow.1 minimal.1 minimal.2.1
  have upper := minimal.2.2 {0} (by simp) (by intro h; exact (chain_terminals_distinct n).symm (Finset.mem_singleton.mp h))
  rw [chain_source_value] at lower
  rw [chain_source_cut_capacity] at upper
  exact upper.antisymm lower

/-- Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_minimum_cuts_count (n : ℕ) {c : ℝ} (positive : 0 < c) :
    letI : DecidablePred (fun S : Finset (Fin (n + 2)) =>
      (chainNetwork n).IsMinimumCut 0 (Fin.last (n + 1)) (fun _ => c) S) := Classical.decPred _
    (Finset.univ.filter (fun S => (chainNetwork n).IsMinimumCut 0 (Fin.last (n + 1)) (fun _ => c) S)).card =
      n + 1 := by
  classical
  have same :
      Finset.univ.filter (fun S => (chainNetwork n).IsMinimumCut 0 (Fin.last (n + 1)) (fun _ => c) S) =
        Finset.univ.image (chainPrefix n) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact (chain_minimum_cut_iff_prefix n positive S).trans
      ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  rw [same, Finset.card_image_of_injective _ (chainPrefix_injective n), Finset.card_univ, Fintype.card_fin]

/-- Selecting a later vertex while omitting any earlier one gives an actual
outgoing reverse residual step.

Math Workspace anchor: h-07de7f4328293825 -/
theorem chain_gap_has_residual_escape (n : ℕ) {c : ℝ} (positive : 0 < c)
    {S : Finset (Fin (n + 2))} {u v : Fin (n + 2)}
    (earlier : v ≤ u) (chosen : u ∈ S) (gap : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, (chainNetwork n).ResidualStep (fun _ => c) (fun _ => c) a b := by
  classical
  by_contra absent
  have closure : (chainNetwork n).ResidualClosed (fun _ => c) (fun _ => c) S :=
    fun a b inside step => by
      by_contra outside
      exact absent ⟨a, inside, b, outside, step⟩
  exact gap ((chainNetwork n).residual_reachable_mem_of_closed closure chosen
    ((chain_residual_reachable_iff n positive u v).mpr earlier))

/-- The original four-vertex worked chain has exactly the stated three source sides.

Math Workspace anchor: h-1ec469c5d034ead7 -/
theorem four_vertex_chain_minimum_cuts (S : Finset (Fin 4)) :
    (chainNetwork 2).IsMinimumCut 0 3 (fun _ => 1) S ↔
      S = {0} ∨ S = {0, 1} ∨ S = {0, 1, 2} := by
  have p0 : chainPrefix 2 0 = {0} := by decide
  have p1 : chainPrefix 2 1 = {0, 1} := by decide
  have p2 : chainPrefix 2 2 = {0, 1, 2} := by decide
  change (chainNetwork 2).IsMinimumCut 0 (Fin.last (2 + 1)) (fun _ => 1) S ↔ _
  rw [chain_minimum_cut_iff_prefix 2 (by norm_num)]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact .inl p0
    · exact .inr (.inl p1)
    · exact .inr (.inr p2)
  · rintro (h | h | h)
    · exact ⟨0, h.trans p0.symm⟩
    · exact ⟨1, h.trans p1.symm⟩
    · exact ⟨2, h.trans p2.symm⟩

end MathLibrary.NetworkFlow.MinimumCutChain
