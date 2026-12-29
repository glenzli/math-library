import MathLibrary.MathematicalComputerScience.CyclicSynchronizationLowerBound
import MathLibrary.MathematicalComputerScience.PumpingLemma

/-!
# The exact cyclic reset word

After the first collapse, the image is an interval beginning at zero.
A full cycle minus one rotation and the next collapse remove precisely
one state. This yields the specified reset word and matches the reverse
interval lower bound.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {n : ℕ} [NeZero n]

theorem cyclic_eval_repeated_a (two : 2 ≤ n) (q : Fin n) (j : ℕ) :
    (cyclic_sync_dfa n).evalFrom q (List.replicate j false) = q + Fin.ofNat n j := by
  induction j generalizing q with
  | zero =>
    change q = q + 0
    rw [add_zero]
  | succ j ih =>
    change (cyclic_sync_dfa n).evalFrom (q + 1) (List.replicate j false) = q + Fin.ofNat n (j + 1)
    rw [ih, add_assoc]
    congr 1
    apply Fin.ext
    rw [Fin.val_add, fin_one_val_of_two two, Fin.val_ofNat, Fin.val_ofNat]
    calc
      _ = (1 % n + j % n) % n := by rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
      _ = (1 + j) % n := (Nat.add_mod 1 j n).symm
      _ = (j + 1) % n := by rw [Nat.add_comm 1]

theorem image_repeated_a_interval (two : 2 ≤ n) (start : Fin n) (length j : ℕ) :
    dfa_state_image (cyclic_sync_dfa n) (cyclic_state_interval start length) (List.replicate j false) =
      cyclic_state_interval (start + Fin.ofNat n j) length := by
  ext q
  rw [dfa_state_image, Finset.mem_image, mem_cyclic_state_interval]
  constructor
  · rintro ⟨origin, inside, rfl⟩
    rw [cyclic_eval_repeated_a two, show origin + Fin.ofNat n j - (start + Fin.ofNat n j) = origin - start by abel]
    exact (mem_cyclic_state_interval _ _ _).mp inside
  · intro inside
    refine ⟨q - Fin.ofNat n j, ?_, ?_⟩
    · rwa [mem_cyclic_state_interval, show q - Fin.ofNat n j - start = q - (start + Fin.ofNat n j) by abel]
    · rw [cyclic_eval_repeated_a two, sub_add_cancel]

theorem image_b_collapses_initial_interval (two : 2 ≤ n) {k : ℕ} (positive : 0 < k) (proper : k < n) :
    dfa_state_image (cyclic_sync_dfa n) (cyclic_state_interval (last_fin_state n) (k + 1)) [true] =
      cyclic_state_interval (0 : Fin n) k := by
  have starts : cyclic_state_interval (last_fin_state n) (k + 1) =
      insert (last_fin_state n) (cyclic_state_interval (0 : Fin n) k) := by
    rw [← zero_sub_one_last_fin_state two, cyclic_interval_insert_predecessor two]
  have lastOutside : last_fin_state n ∉ cyclic_state_interval (0 : Fin n) k := by
    rw [mem_cyclic_state_interval, sub_zero]
    change ¬ n - 1 < k
    omega
  have fixed : (cyclic_state_interval (0 : Fin n) k).image
      (fun q => (cyclic_sync_dfa n).evalFrom q [true]) = cyclic_state_interval (0 : Fin n) k := by
    calc
      _ = (cyclic_state_interval (0 : Fin n) k).image id := by
        apply Finset.image_congr
        intro q inside
        have different : q.val ≠ n - 1 := fun equal => lastOutside ((Fin.ext equal : q = last_fin_state n) ▸ inside)
        change (if q.val = n - 1 then 0 else q) = q
        rw [if_neg different]
      _ = _ := Finset.image_id
  rw [starts, dfa_state_image, Finset.image_insert, fixed]
  have lastGoesToZero : (cyclic_sync_dfa n).evalFrom (last_fin_state n) [true] = 0 := by
    change (if (last_fin_state n).val = n - 1 then 0 else last_fin_state n) = 0
    rw [if_pos (show (last_fin_state n).val = n - 1 from rfl)]
  rw [lastGoesToZero, Finset.insert_eq_of_mem]
  simpa using positive

theorem cyclic_first_b_image (two : 2 ≤ n) :
    dfa_state_image (cyclic_sync_dfa n) Finset.univ [true] = cyclic_state_interval (0 : Fin n) (n - 1) := by
  have top : cyclic_state_interval (last_fin_state n) (n - 1 + 1) = Finset.univ := by
    rw [Nat.sub_add_cancel (by omega), cyclic_state_interval_full]
  rw [← top]
  exact image_b_collapses_initial_interval two (by omega) (by omega)

theorem cyclic_next_shrink_image (two : 2 ≤ n) {k : ℕ} (positive : 0 < k) (proper : k < n) :
    dfa_state_image (cyclic_sync_dfa n) (cyclic_state_interval (0 : Fin n) (k + 1))
        (List.replicate (n - 1) false ++ [true]) = cyclic_state_interval (0 : Fin n) k := by
  have shift : Fin.ofNat n (n - 1) = last_fin_state n := by
    apply Fin.ext
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [dfa_state_image_append, image_repeated_a_interval two, shift, zero_add]
  exact image_b_collapses_initial_interval two positive proper

theorem cyclic_iterated_shrink_image (two : 2 ≤ n) (steps length : ℕ)
    (possible : steps < length) (proper : length < n) :
    dfa_state_image (cyclic_sync_dfa n) (cyclic_state_interval (0 : Fin n) length)
      (word_power (List.replicate (n - 1) false ++ [true]) steps) =
        cyclic_state_interval (0 : Fin n) (length - steps) := by
  induction steps generalizing length with
  | zero => simp
  | succ i ih =>
    have shrinkOne : dfa_state_image (cyclic_sync_dfa n) (cyclic_state_interval (0 : Fin n) length)
        (List.replicate (n - 1) false ++ [true]) = cyclic_state_interval (0 : Fin n) (length - 1) := by
      have exactStart : length - 1 + 1 = length := by omega
      simpa only [exactStart] using cyclic_next_shrink_image two (k := length - 1) (by omega) (by omega)
    rw [word_power_succ_left, dfa_state_image_append, shrinkOne, ih (length - 1) (by omega) (by omega),
      show length - 1 - i = length - (i + 1) by omega]

private theorem word_power_rotate_factor {α : Type*} (u v : List α) (exponent : ℕ) :
    word_power (u ++ v) exponent ++ u = u ++ word_power (v ++ u) exponent := by
  induction exponent with
  | zero => simp
  | succ m ih =>
    rw [word_power_succ_left, List.append_assoc, ih, word_power_succ_left]
    simp only [List.append_assoc]

def cyclic_reset_word (n : ℕ) : List Bool :=
  word_power ([true] ++ List.replicate (n - 1) false) (n - 2) ++ [true]

/-- Math Workspace anchor: h-6255a6b3e9228fa9 (The exact length of the specified cyclic reset word). -/
theorem cyclic_reset_word_length (n : ℕ) (two : 2 ≤ n) :
    (cyclic_reset_word n).length = (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [cyclic_reset_word, List.length_append, length_word_power, List.length_singleton,
    List.length_replicate]
  change m * (1 + (m + 1)) + 1 = (m + 1) ^ 2
  ring

theorem cyclic_reset_word_image (two : 2 ≤ n) :
    dfa_state_image (cyclic_sync_dfa n) Finset.univ (cyclic_reset_word n) = {0} := by
  rw [cyclic_reset_word, word_power_rotate_factor, dfa_state_image_append, cyclic_first_b_image two,
    cyclic_iterated_shrink_image two (n - 2) (n - 1) (by omega) (by omega),
    show n - 1 - (n - 2) = 1 by omega, cyclic_state_interval_one]

/-- Math Workspace anchor: h-6255a6b3e9228fa9 (The specified cyclic word maps the full set to one state). -/
theorem cyclic_reset_word_synchronizes (two : 2 ≤ n) :
    SynchronizingWord (cyclic_sync_dfa n) (cyclic_reset_word n) := by
  change (dfa_state_image (cyclic_sync_dfa n) Finset.univ (cyclic_reset_word n)).card = 1
  rw [cyclic_reset_word_image two, Finset.card_singleton]

/-- Math Workspace anchor: h-4b2ec0e65723ce88 (The cyclic reset family attains the squared lower bound). -/
theorem cyclic_shortest_synchronizing_length (two : 2 ≤ n) :
    IsLeast {size | ∃ word : List Bool, word.length = size ∧ SynchronizingWord (cyclic_sync_dfa n) word}
      ((n - 1) ^ 2) := by
  refine ⟨⟨cyclic_reset_word n, cyclic_reset_word_length n two, cyclic_reset_word_synchronizes two⟩, ?_⟩
  rintro _ ⟨word, rfl, sync⟩
  exact cyclic_synchronizing_squared_lower two word sync

end MathLibrary.MathematicalComputerScience
