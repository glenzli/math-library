import MathLibrary.MathematicalComputerScience.BuchiInfiniteRuns
import Mathlib.Order.Monotone.Basic

/-! The universal machine and the nonperiodic word with increasing a-block lengths. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

/-- Math Workspace anchor: h-cffab06dda932531 (universalBoolMachine). -/
def universalBoolMachine : NFA Bool Unit where
  start := {()}
  accept := {()}
  step _ _ := {()}

/-- Math Workspace anchor: h-7b77d3b3301f2202 (universal_accepts). -/
theorem universal_accepts (word : InfiniteWord Bool) : Accepts universalBoolMachine word := by
  rw [accepts_iff_unbounded_visits]
  exact ⟨fun _ => (), rfl, fun _ => rfl, fun N => ⟨N, Nat.le_refl N, rfl⟩⟩

/-- Math Workspace anchor: h-cffab06dda932531 (increasingBlockB). -/
def increasingBlockB : ℕ → ℕ
  | 0 => 1
  | n + 1 => increasingBlockB n + (n + 3)

/-- Math Workspace anchor: h-7b77d3b3301f2202 (increasing_block_b_strict). -/
theorem increasing_block_b_strict : StrictMono increasingBlockB := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp [increasingBlockB]

/-- Math Workspace anchor: h-7b77d3b3301f2202 (index_le_increasing_block_b). -/
theorem index_le_increasing_block_b (k : ℕ) : k ≤ increasingBlockB k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [increasingBlockB]
    omega

/-- Math Workspace anchor: h-cffab06dda932531 (increasingBlockWord). -/
def increasingBlockWord : InfiniteWord Bool := fun t =>
  !((List.range (t + 1)).any (fun k => increasingBlockB k == t))

/-- Math Workspace anchor: h-7b77d3b3301f2202 (increasing_word_b_iff). -/
theorem increasing_word_b_iff (t : ℕ) :
    increasingBlockWord t = false ↔ ∃ k, increasingBlockB k = t := by
  simp only [increasingBlockWord, Bool.not_eq_false', List.any_eq_true, beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨k, _, atB⟩
    exact ⟨k, atB⟩
  · rintro ⟨k, atB⟩
    have enough := index_le_increasing_block_b k
    exact ⟨k, by omega, atB⟩

/-- Math Workspace anchor: h-7b77d3b3301f2202 (increasing_word_a_between). -/
theorem increasing_word_a_between {t k : ℕ} (after : increasingBlockB k < t)
    (before : t < increasingBlockB (k + 1)) : increasingBlockWord t = true := by
  cases letter : increasingBlockWord t with
  | true => rfl
  | false =>
    obtain ⟨j, atB⟩ := (increasing_word_b_iff t).mp letter
    rcases le_or_gt j k with earlier | later
    · have smaller := increasing_block_b_strict.monotone earlier
      omega
    · have larger : increasingBlockB (k + 1) ≤ increasingBlockB j :=
        increasing_block_b_strict.monotone (Nat.succ_le_of_lt later)
      omega

/-- Math Workspace anchor: h-7b77d3b3301f2202 (ultimately_periodic_repeat). -/
theorem ultimately_periodic_repeat {α : Type*} (stem period : List α) (positive : 0 < period.length)
    {t : ℕ} (after : stem.length ≤ t) :
    ultimatelyPeriodic stem period positive (t + period.length) = ultimatelyPeriodic stem period positive t := by
  have offset : stem.length + (t - stem.length) = t := by omega
  have shifted : stem.length + (t - stem.length + period.length) = t + period.length := by omega
  have atFirst := prepend_after stem (repeatWord period positive) (t - stem.length)
  have atNext := prepend_after stem (repeatWord period positive) (t - stem.length + period.length)
  rw [offset] at atFirst
  rw [shifted] at atNext
  unfold ultimatelyPeriodic
  rw [atFirst, atNext]
  simp [repeatWord]

/-- Math Workspace anchor: h-7b77d3b3301f2202 (increasing_word_not_ultimately_periodic). -/
theorem increasing_word_not_ultimately_periodic (stem period : List Bool) (positive : 0 < period.length) :
    increasingBlockWord ≠ ultimatelyPeriodic stem period positive := by
  intro same
  let k := stem.length + period.length
  have beforeB := index_le_increasing_block_b k
  have afterStem : stem.length ≤ increasingBlockB k := by dsimp [k] at *; omega
  have finalB : increasingBlockWord (increasingBlockB k) = false :=
    (increasing_word_b_iff _).mpr ⟨k, rfl⟩
  have alsoB : increasingBlockWord (increasingBlockB k + period.length) = false := by
    rw [same, ultimately_periodic_repeat stem period positive afterStem, ← same]
    exact finalB
  have noB : increasingBlockWord (increasingBlockB k + period.length) = true := by
    apply increasing_word_a_between (k := k) (by omega)
    rw [increasingBlockB]
    dsimp [k]
    omega
  exact Bool.noConfusion (noB.symm.trans alsoB)

/-- Math Workspace anchor: h-7b77d3b3301f2202 (universal_has_periodic_and_nonperiodic_words). -/
theorem universal_has_periodic_and_nonperiodic_words :
    Accepts universalBoolMachine (ultimatelyPeriodic [] [true] (by decide)) ∧
    ∃ word, Accepts universalBoolMachine word ∧
      ∀ stem period positive, word ≠ ultimatelyPeriodic stem period positive :=
  ⟨universal_accepts _, increasingBlockWord, universal_accepts _, increasing_word_not_ultimately_periodic⟩

end MathLibrary.MathematicalComputerScience.Buchi
