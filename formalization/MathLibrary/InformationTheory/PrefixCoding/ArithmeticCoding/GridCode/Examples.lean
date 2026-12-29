import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.GridCode.Encoder

/-!
# Fair and Markov arithmetic coding examples
-/

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

/-- Math Workspace anchor: #h-eeec985a3cf989c0

For fair binary input, 010 occupies [1/4,3/8), and every word is itself
a shortest grid word for its own interval.
-/
theorem fair_block_shortest :
    fairTable.interval [false, true, false] = ⟨1 / 4, 3 / 8⟩ ∧
      ∀ w : List Bool, wordCell w ⊆ (fairTable.interval w).region ∧
        ∀ bits, wordCell bits ⊆ (fairTable.interval w).region → w.length ≤ bits.length := by
  constructor
  · rw [fair_interval_grid]
    norm_num [gridInterval, binaryValue]
  · intro w
    rw [fair_interval_region]
    exact ⟨fun _ h => h, fun _ h => word_length_le_of_subset h⟩

private def repeatChanceOfZero (w : List Bool) : ℝ :=
  match w.getLast? with
  | none => 1 / 2
  | some false => 3 / 4
  | some true => 1 / 4

/-- The first symbol is fair; each later symbol repeats its predecessor with probability 3/4. -/
def repeatTable : ConditionalTable Bool :=
  binaryTable repeatChanceOfZero (by
    intro w
    cases h : w.getLast? with
    | none => norm_num [repeatChanceOfZero, h]
    | some a => cases a <;> norm_num [repeatChanceOfZero, h]) (by
    intro w
    cases h : w.getLast? with
    | none => norm_num [repeatChanceOfZero, h]
    | some a => cases a <;> norm_num [repeatChanceOfZero, h])

private theorem interval_snoc (Q : ConditionalTable Bool) (w : List Bool) (a : Bool) :
    Q.interval (w ++ [a]) = Q.child w (Q.interval w) a := by
  unfold ConditionalTable.interval
  rw [ConditionalTable.intervalFrom_append]
  rfl

/-- Math Workspace anchor: #h-c1718f7ab287e447

The four intervals in the Markov example for 0011 have the stated endpoints.
The word probability is 9/128, and 0101 is a shortest fitting word.
-/
theorem markov_0011_example :
    repeatTable.interval [false] = ⟨0, 1 / 2⟩ ∧
      repeatTable.interval [false, false] = ⟨0, 3 / 8⟩ ∧
      repeatTable.interval [false, false, true] = ⟨9 / 32, 3 / 8⟩ ∧
      repeatTable.interval [false, false, true, true] = ⟨39 / 128, 48 / 128⟩ ∧
      repeatTable.mass [false, false, true, true] = 9 / 128 ∧
      wordCell [false, true, false, true] ⊆ (repeatTable.interval [false, false, true, true]).region ∧
      (∀ bits, wordCell bits ⊆ (repeatTable.interval [false, false, true, true]).region →
        4 ≤ bits.length) := by
  have h₁ : repeatTable.interval [false] = ⟨0, 1 / 2⟩ := by
    change repeatTable.child [] ArithmeticInterval.unit false = _
    rw [child_false]
    norm_num [repeatTable, binaryTable, repeatChanceOfZero, ArithmeticInterval.unit, ArithmeticInterval.width]
  have h₂ : repeatTable.interval [false, false] = ⟨0, 3 / 8⟩ := by
    change repeatTable.interval ([false] ++ [false]) = _
    rw [interval_snoc, h₁, child_false]
    norm_num [repeatTable, binaryTable, repeatChanceOfZero, ArithmeticInterval.width]
  have h₃ : repeatTable.interval [false, false, true] = ⟨9 / 32, 3 / 8⟩ := by
    change repeatTable.interval ([false, false] ++ [true]) = _
    rw [interval_snoc, h₂, child_true]
    norm_num [repeatTable, binaryTable, repeatChanceOfZero, ArithmeticInterval.width]
  have h₄ : repeatTable.interval [false, false, true, true] = ⟨39 / 128, 48 / 128⟩ := by
    change repeatTable.interval ([false, false, true] ++ [true]) = _
    rw [interval_snoc, h₃, child_true]
    norm_num [repeatTable, binaryTable, repeatChanceOfZero, ArithmeticInterval.width]
  have hmass : repeatTable.mass [false, false, true, true] = 9 / 128 := by
    rw [← repeatTable.interval_width, h₄]
    norm_num [ArithmeticInterval.width]
  refine ⟨h₁, h₂, h₃, h₄, hmass, ?_, ?_⟩
  · rw [h₄]
    change dyadicCell 4 5 ⊆ Set.Ico (39 / 128 : ℝ) (48 / 128)
    exact ((cellFits_iff (39 / 128) (48 / 128) 4 5).mpr (by norm_num)).2
  · intro bits hb
    rw [h₄] at hb
    have hfit : CellFits (39 / 128) (48 / 128) bits.length (binaryValue bits) :=
      ⟨binaryValue_lt_two_pow bits, hb⟩
    obtain ⟨_, hlo, hhi⟩ := (cellFits_iff _ _ _ _).mp hfit
    have hwid : (1 : ℝ) / 2 ^ bits.length ≤ 9 / 128 := by
      calc
        _ = (((binaryValue bits : ℝ) + 1) / 2 ^ bits.length) -
            (binaryValue bits : ℝ) / 2 ^ bits.length := by ring
        _ ≤ (48 / 128 : ℝ) - 39 / 128 := sub_le_sub hhi hlo
        _ = _ := by norm_num
    by_contra! hshort
    have hcases : bits.length = 0 ∨ bits.length = 1 ∨ bits.length = 2 ∨ bits.length = 3 := by omega
    rcases hcases with hh | hh | hh | hh <;> norm_num [hh] at hwid

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
