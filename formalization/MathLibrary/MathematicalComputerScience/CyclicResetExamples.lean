import MathLibrary.MathematicalComputerScience.CyclicSynchronizationUpperBound
import MathLibrary.MathematicalComputerScience.SynchronizingPowerGraph

/-!
# Concrete power-graph and reverse-interval traces

The three-state search checks each new breadth-first layer. The five-state
forward trace and the four-state reverse trace verify the actual subsets
at every indicated stage.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

def three_power_graph : DFA Bool {S : Finset (Fin 3) // S.Nonempty} :=
  synchronization_power_dfa (cyclic_sync_dfa 3) ⟨Finset.univ, 0, Finset.mem_univ _⟩

def three_power_new_layer (depth : ℕ) : Finset (Finset (Fin 3)) :=
  (dfa_bfs_ball three_power_graph depth \
    (if depth = 0 then ∅ else dfa_bfs_ball three_power_graph (depth - 1))).image Subtype.val

/-- Math Workspace anchor: h-6e8249cf2678ce2f (The first five exact BFS layers for three cyclic states). -/
theorem three_power_first_layers :
    three_power_new_layer 0 = {Finset.univ} ∧
    three_power_new_layer 1 = {{0, 1}} ∧
    three_power_new_layer 2 = {{1, 2}} ∧
    three_power_new_layer 3 = {{0, 2}} ∧
    three_power_new_layer 4 = {{0}} := by
  decide

/-- Math Workspace anchor: h-6e8249cf2678ce2f (The three-state example resets first at length four). -/
theorem three_power_shortest_sync :
    (cyclic_reset_word 3 = [true, false, false, true]) ∧
      shortest_sync_length (cyclic_sync_dfa 3) Finset.univ = some 4 := by
  refine ⟨rfl, (shortest_sync_length_spec _ _ _).mpr ?_⟩
  refine ⟨cyclic_reset_word 3, rfl, cyclic_reset_word_synchronizes (by decide), ?_⟩
  intro word synchronizes
  exact cyclic_synchronizing_squared_lower (n := 3) (by decide) word synchronizes

/-- Math Workspace anchor: h-37610cb721af4846 (The two specified ranks imply a lower bound of three). -/
theorem six_state_rank_example (M : DFA Bool (Fin 6))
    (aImage : (dfa_state_image M Finset.univ [false]).card = 5)
    (bImage : (dfa_state_image M Finset.univ [true]).card = 4) :
    max_rank_drop M = 2 ∧
      (∀ (S : Finset (Fin 6)) (a : Bool), S.card - (dfa_state_image M S [a]).card ≤ 2) ∧
      ∀ word : List Bool, SynchronizingWord M word → 3 ≤ word.length := by
  have rank : max_rank_drop M = 2 := by
    apply le_antisymm
    · unfold max_rank_drop
      apply Finset.sup_le
      intro a _
      cases a <;> simp [aImage, bImage]
    · have drop := Finset.le_sup (f := fun a => Fintype.card (Fin 6) -
          (dfa_state_image M Finset.univ [a]).card) (Finset.mem_univ true)
      simpa only [max_rank_drop, Fintype.card_fin, bImage] using drop
  refine ⟨rank, ?_, ?_⟩
  · intro S a
    have full := image_loss_le_full_image_loss M S a
    cases a <;> simp only [aImage, bImage, Fintype.card_fin] at full
    · exact full.trans (by decide)
    · exact full
  · intro word sync
    have bound := synchronizing_rank_lower_bound M (by rw [rank]; decide) sync
    simpa only [rank, Finset.card_univ, Fintype.card_fin] using bound

def cyclic_b_stage (n stages : ℕ) : List Bool :=
  true :: word_power (List.replicate (n - 1) false ++ [true]) stages

/-- Math Workspace anchor: h-5263e007372ac73d (The four forward post-collapse subsets and the length-sixteen word). -/
theorem five_cyclic_forward_trace :
    (List.range 4).map (fun i => dfa_state_image (cyclic_sync_dfa 5) Finset.univ (cyclic_b_stage 5 i)) =
      [{0, 1, 2, 3}, {0, 1, 2}, {0, 1}, {0}] ∧
    cyclic_b_stage 5 3 = cyclic_reset_word 5 ∧
    (cyclic_reset_word 5).length = 16 ∧
    (cyclic_reset_word 5).count true = 4 ∧
    (cyclic_reset_word 5).count false = 12 := by
  decide

def four_reverse_trace : List (Finset (Fin 4)) :=
  (List.range 10).map (fun i =>
    ((cyclic_reset_word 4).reverse.take i).foldl
      (fun states letter => dfa_state_preimage (cyclic_sync_dfa 4) states [letter]) {0})

/-- Math Workspace anchor: h-1463b0750aada9cd (The ten concrete reverse subsets and the shrinking preimage). -/
theorem four_cyclic_backward_trace :
    four_reverse_trace =
      [{0}, {3, 0}, {2, 3}, {1, 2}, {0, 1}, {3, 0, 1}, {2, 3, 0}, {1, 2, 3}, {0, 1, 2}, {0, 1, 2, 3}] ∧
    dfa_state_preimage (cyclic_sync_dfa 4) {2, 3} [true] = {2} := by
  decide

/-- Math Workspace anchor: h-1452c7fee6c46de8 (No four-state cyclic reset word has length eight). -/
theorem four_cyclic_no_shorter_reset :
    (∀ word : List Bool, SynchronizingWord (cyclic_sync_dfa 4) word → 9 ≤ word.length) ∧
      ¬ ∃ word : List Bool, word.length = 8 ∧ SynchronizingWord (cyclic_sync_dfa 4) word := by
  have minimum (word : List Bool) (sync : SynchronizingWord (cyclic_sync_dfa 4) word) : 9 ≤ word.length :=
    cyclic_synchronizing_squared_lower (n := 4) (by decide) word sync
  refine ⟨minimum, ?_⟩
  rintro ⟨word, length, sync⟩
  have contradiction := minimum word sync
  omega

end MathLibrary.MathematicalComputerScience
