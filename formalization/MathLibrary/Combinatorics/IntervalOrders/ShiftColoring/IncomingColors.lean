import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Coloring shift graphs by incoming color sets

Each pair gets the set of colors of triples ending in that pair. Each point
gets the set of colors of pairs ending at that point.
-/

namespace MathLibrary.Combinatorics.IntervalOrders

universe u v

/-- A vertex of the two-coordinate shift graph. -/
structure ShiftPair (A : Type u) [LT A] where
  first : A
  last : A
  increasing : first < last

/-- A vertex of the three-coordinate shift graph. -/
structure ShiftTriple (A : Type u) [LT A] where
  first : A
  middle : A
  last : A
  first_lt_middle : first < middle
  middle_lt_last : middle < last

variable {A : Type u} [LinearOrder A] {Color : Type v}

/-- Pair vertices related by one forward shift have different colors. -/
def ProperPairColoring (color : ShiftPair A → Color) : Prop :=
  ∀ (i j k : A) (ij : i < j) (jk : j < k), color ⟨i, j, ij⟩ ≠ color ⟨j, k, jk⟩

/-- Triple vertices related by one forward shift have different colors. -/
def ProperTripleColoring (color : ShiftTriple A → Color) : Prop :=
  ∀ (h i j k : A) (hi : h < i) (ij : i < j) (jk : j < k),
    color ⟨h, i, j, hi, ij⟩ ≠ color ⟨i, j, k, ij, jk⟩

/-- The colors of triples ending at the given pair. -/
noncomputable def incomingTripleColors [Fintype Color]
    (color : ShiftTriple A → Color) (pair : ShiftPair A) : Finset Color := by
  classical
  exact Finset.univ.filter fun c =>
    ∃ (h : A) (hi : h < pair.first), color ⟨h, pair.first, pair.last, hi, pair.increasing⟩ = c

/-- A common shift identifies a color present at the later pair and absent at the earlier pair. -/
theorem incomingTripleColors_proper [Fintype Color]
    {color : ShiftTriple A → Color} (proper : ProperTripleColoring color) :
    ProperPairColoring (incomingTripleColors color) := by
  classical
  intro i j k ij jk equal
  let c := color ⟨i, j, k, ij, jk⟩
  have present : c ∈ incomingTripleColors color ⟨j, k, jk⟩ := by
    simp only [incomingTripleColors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, ij, rfl⟩
  have earlier : c ∈ incomingTripleColors color ⟨i, j, ij⟩ := equal.symm ▸ present
  simp only [incomingTripleColors, Finset.mem_filter, Finset.mem_univ, true_and] at earlier
  obtain ⟨h, hi, color_eq⟩ := earlier
  exact proper h i j k hi ij jk color_eq

/-- A triple coloring by `d` colors produces a pair coloring by at most `2^d` colors. -/
theorem pair_coloring_from_triples [Fintype Color]
    {color : ShiftTriple A → Color} (proper : ProperTripleColoring color) :
    ∃ smaller : ShiftPair A → Fin (2 ^ Fintype.card Color), ProperPairColoring smaller := by
  let number : Finset Color ≃ Fin (2 ^ Fintype.card Color) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin])
  exact ⟨fun p => number (incomingTripleColors color p), fun i j k ij jk h =>
    incomingTripleColors_proper proper i j k ij jk (number.injective h)⟩

/-- The colors of pairs ending at the given point. -/
noncomputable def incomingPairColors [Fintype Color] (color : ShiftPair A → Color)
    (j : A) : Finset Color := by
  classical
  exact Finset.univ.filter fun c => ∃ (i : A) (ij : i < j), color ⟨i, j, ij⟩ = c

/-- Two distinct points have different sets of incoming pair colors. -/
theorem incomingPairColors_injective [Fintype Color] {color : ShiftPair A → Color}
    (proper : ProperPairColoring color) : Function.Injective (incomingPairColors color) := by
  classical
  have distinct {i j : A} (ij : i < j) : incomingPairColors color i ≠ incomingPairColors color j := by
    intro equal
    let c := color ⟨i, j, ij⟩
    have present : c ∈ incomingPairColors color j := by
      simp only [incomingPairColors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, ij, rfl⟩
    have earlier : c ∈ incomingPairColors color i := equal.symm ▸ present
    simp only [incomingPairColors, Finset.mem_filter, Finset.mem_univ, true_and] at earlier
    obtain ⟨h, hi, color_eq⟩ := earlier
    exact proper h i j hi ij color_eq
  intro i j equal
  rcases lt_trichotomy i j with less | same | greater
  · exact (distinct less equal).elim
  · exact same
  · exact (distinct greater equal.symm).elim

/-- A pair coloring by `q` colors bounds the length of its ordered ground set by `2^q`. -/
theorem card_le_power_of_pair_coloring [Fintype A] [Fintype Color]
    {color : ShiftPair A → Color} (proper : ProperPairColoring color) :
    Fintype.card A ≤ 2 ^ Fintype.card Color := by
  rw [← Fintype.card_finset]
  exact Fintype.card_le_of_injective _ (incomingPairColors_injective proper)

end MathLibrary.Combinatorics.IntervalOrders
