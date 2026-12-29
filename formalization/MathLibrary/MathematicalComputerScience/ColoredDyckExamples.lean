import MathLibrary.MathematicalComputerScience.ColoredDyckWords

/-! The two finite colored-bracket calculations in Chapter 10. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open DyckStep

universe u
variable {A : Type u}

abbrev ColoredDyckLength (A : Type u) [DecidableEq A] (n : ℕ) :=
  {word : List (ColoredBracket A) // readColored word [] = some [] ∧ word.length = n}

def coloredDyckDegreeLengthEquiv [DecidableEq A] (n : ℕ) :
    ColoredDyckDegree A n ≃ ColoredDyckLength A (2*n) where
  toFun w := ⟨w.val,w.property.1,colored_dyck_total_length w⟩
  invFun w := ⟨w.val,w.property.1,by
    let d := erasedDyckOfColored (n := (w.val.map eraseBracket).count U)
      ⟨w.val,w.property.1,rfl⟩
    have length := d.two_mul_semilength_eq_length
    change 2 * (w.val.map eraseBracket).count U = (w.val.map eraseBracket).length at length
    rw [List.length_map,w.property.2] at length
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-3549be0d51ab5312 (colored_dyck_length_count). -/
theorem colored_dyck_length_count (k n : ℕ) :
    Nat.card (ColoredDyckLength (Fin k) (2*n)) = k ^ n * (2*n).choose n / (n+1) := by
  rw [← Nat.card_congr (coloredDyckDegreeLengthEquiv (A := Fin k) n),colored_dyck_binomial_count]

def firstReturnColoredExample : List (ColoredBracket Bool) :=
  [.opening false,.opening true,.closing true,.closing false,.opening true,.closing true]

theorem firstReturnColoredExample_scan :
    (List.range 7).map (fun i => readColored (firstReturnColoredExample.take i) []) =
      [some [],some [false],some [true,false],some [false],some [],some [true],some []] := by decide

/-- Math Workspace anchor: h-9588022b7e419cd7 (firstReturnColoredExample_split). -/
theorem firstReturnColoredExample_split :
    firstReturnColoredExample =
      [.opening false] ++ [.opening true,.closing true] ++
        [.closing false] ++ [.opening true,.closing true] ∧
    readColored ([.opening true,.closing true] : List (ColoredBracket Bool)) [] = some [] ∧
    (∀ i, 0 < i → i < 4 → readColored (firstReturnColoredExample.take i) [] ≠ some []) ∧
    readColored (firstReturnColoredExample.take 4) [] = some [] := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro i positive before
  have oneTwoThree : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases oneTwoThree with rfl | rfl | rfl <;> decide

def wrongColorPairing : List (ColoredBracket Bool) :=
  [.opening false,.opening true,.closing false,.closing true]

/-- Math Workspace anchor: h-9588022b7e419cd7 (wrongColorPairing_scan). -/
theorem wrongColorPairing_scan :
    (wrongColorPairing.map eraseBracket = [U,U,D,D]) ∧
    readColored (wrongColorPairing.take 2) [] = some [true,false] ∧
    readColored (wrongColorPairing.take 3) [] = none ∧
    readColored wrongColorPairing [] = none := by decide

theorem wrongColorPairing_uncoloredDyck :
    ∃ w : DyckWord, w.toList = wrongColorPairing.map eraseBracket := by
  exact ⟨DyckWord.nest (DyckWord.nest 0),rfl⟩

/-- Math Workspace anchor: h-0f44eb9bbb1ecc44 (two_colors_three_pairs). -/
theorem two_colors_three_pairs :
    (6 : ℕ).choose 3 = 20 ∧ (6 : ℕ).choose 2 = 15 ∧
    Nat.card {w : DyckWord // w.semilength = 3} = 5 ∧
    Nat.card (Fin 3 → Fin 2) = 8 ∧
    Nat.card (ColoredDyckLength (Fin 2) 6) = 40 := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,DyckWord.card_dyckWord_semilength_eq_catalan,catalan_three]
  · rw [Nat.card_eq_fintype_card,Fintype.card_pi]
    simp
  · rw [show (6 : ℕ) = 2*3 from rfl,colored_dyck_length_count]
    decide

end MathLibrary.MathematicalComputerScience.ContextFree
