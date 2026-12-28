import MathLibrary.UniversalAlgebra.BooleanMajority
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

namespace MathLibrary.UniversalAlgebra.MajorityParity

open FirstOrder

/-- Math Workspace anchor: h-137992e8cc9a42ba BoolTriple. -/
abbrev BoolTriple := Fin 3 → Bool

/-- Math Workspace anchor: h-137992e8cc9a42ba evenFourFinset. -/
def evenFourFinset : Finset BoolTriple :=
  {![false,false,false],![true,true,false],![true,false,true],![false,true,true]}

/-- Math Workspace anchor: h-137992e8cc9a42ba evenFour. -/
def evenFour : Set BoolTriple := ↑evenFourFinset

/-- Math Workspace anchor: h-137992e8cc9a42ba even_four_small_matches_finset. -/
theorem even_four_small_matches_finset :
    ∀ (a : BoolTriple) (D : Finset (Fin 3)), D.card ≤ 2 →
      ∃ r : BoolTriple, r ∈ evenFourFinset ∧ ∀ i ∈ D, r i = a i := by
  decide

/-- Math Workspace anchor: h-137992e8cc9a42ba even_four_small_matches. -/
theorem even_four_small_matches (a : BoolTriple) (D : Finset (Fin 3)) (hD : D.card ≤ 2) :
    HasCoordinateMatch evenFour a D :=
  even_four_small_matches_finset a D hD

/-- Math Workspace anchor: h-137992e8cc9a42ba even_four_projection_full. -/
theorem even_four_projection_full (D : Finset (Fin 3)) (hD : D.card ≤ 2) :
    coordinate_restriction (A:=fun _ : Fin 3 => Bool) D '' evenFour = Set.univ := by
  classical
  ext y
  simp only [Set.mem_image,Set.mem_univ,iff_true]
  let a : BoolTriple := fun i => if h : i ∈ D then y ⟨i,h⟩ else false
  obtain ⟨r,hr,hm⟩ := even_four_small_matches a D hD
  refine ⟨r,hr,?_⟩
  funext i
  change r i.val = y i
  rw [hm i.val i.property]
  simp [a,i.property]

/-- Math Workspace anchor: h-137992e8cc9a42ba coordinateMajority. -/
def coordinateMajority (a b c : BoolTriple) : BoolTriple :=
  fun i => bool_majority ![a i,b i,c i]

/-- Math Workspace anchor: h-137992e8cc9a42ba majority_000_110_101. -/
theorem majority_000_110_101 :
    coordinateMajority ![false,false,false] ![true,true,false] ![true,false,true] =
      ![true,false,false] := by
  decide

/-- Math Workspace anchor: h-137992e8cc9a42ba majority_000_110_011. -/
theorem majority_000_110_011 :
    coordinateMajority ![false,false,false] ![true,true,false] ![false,true,true] =
      ![false,true,false] := by
  decide

/-- Math Workspace anchor: h-137992e8cc9a42ba majority_000_101_011. -/
theorem majority_000_101_011 :
    coordinateMajority ![false,false,false] ![true,false,true] ![false,true,true] =
      ![false,false,true] := by
  decide

/-- Math Workspace anchor: h-137992e8cc9a42ba majority_110_101_011. -/
theorem majority_110_101_011 :
    coordinateMajority ![true,true,false] ![true,false,true] ![false,true,true] =
      ![true,true,true] := by
  decide

/-- Math Workspace anchor: h-137992e8cc9a42ba even_four_not_closed. -/
theorem even_four_not_closed :
    ¬ CoordinateClosed (fun (_ : Fin 3) => bool_majority) evenFour := by
  intro h
  have hinput : ∀ j : Fin 3,
      (![![false,false,false],![true,true,false],![true,false,true] ] : Fin 3 → BoolTriple) j ∈ evenFour := by
    intro j
    fin_cases j <;> change _ ∈ evenFourFinset <;> decide
  have ho := h _ hinput
  change coordinateMajority ![false,false,false] ![true,true,false] ![true,false,true] ∈ evenFour at ho
  rw [majority_000_110_101] at ho
  change (![true,false,false] : BoolTriple) ∈ evenFourFinset at ho
  exact (by decide : (![true,false,false] : BoolTriple) ∉ evenFourFinset) ho

attribute [local instance] boolMajorityStructure coordinate_structure

/-- Math Workspace anchor: h-137992e8cc9a42ba even_four_is_no_substructure. -/
theorem even_four_is_no_substructure :
    ¬ ∃ R : boolMajorityLanguage.Substructure BoolTriple, (R : Set BoolTriple) = evenFour := by
  rintro ⟨R,hR⟩
  apply even_four_not_closed
  rw [← hR]
  exact substructure_coordinate_term_closed (L:=boolMajorityLanguage) (fun _ : Fin 3 => Bool)
    boolMajorityTerm R

/-- Math Workspace anchor: h-137992e8cc9a42ba parityGenerated. -/
noncomputable def parityGenerated : boolMajorityLanguage.Substructure BoolTriple :=
  Language.Substructure.closure boolMajorityLanguage evenFour

/-- Math Workspace anchor: h-137992e8cc9a42ba parity_generated_majority. -/
theorem parity_generated_majority (a b c : BoolTriple)
    (ha : a ∈ parityGenerated) (hb : b ∈ parityGenerated) (hc : c ∈ parityGenerated) :
    coordinateMajority a b c ∈ parityGenerated := by
  have hr : ∀ j : Fin 3, (![a,b,c] : Fin 3 → BoolTriple) j ∈ parityGenerated := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have h := parityGenerated.fun_mem BoolMajoritySymbol.majority _ hr
  exact h

/-- Math Workspace anchor: h-137992e8cc9a42ba parity_generated_contains_even. -/
theorem parity_generated_contains_even (x : BoolTriple) (hx : x ∈ evenFourFinset) :
    x ∈ parityGenerated :=
  Language.Substructure.subset_closure hx

/-- Math Workspace anchor: h-137992e8cc9a42ba parity_generated_contains_odd. -/
theorem parity_generated_contains_odd :
    (![true,false,false] : BoolTriple) ∈ parityGenerated ∧
    (![false,true,false] : BoolTriple) ∈ parityGenerated ∧
    (![false,false,true] : BoolTriple) ∈ parityGenerated ∧
    (![true,true,true] : BoolTriple) ∈ parityGenerated := by
  have h000 := parity_generated_contains_even ![false,false,false] (by decide)
  have h110 := parity_generated_contains_even ![true,true,false] (by decide)
  have h101 := parity_generated_contains_even ![true,false,true] (by decide)
  have h011 := parity_generated_contains_even ![false,true,true] (by decide)
  exact ⟨majority_000_110_101 ▸ parity_generated_majority _ _ _ h000 h110 h101,
    majority_000_110_011 ▸ parity_generated_majority _ _ _ h000 h110 h011,
    majority_000_101_011 ▸ parity_generated_majority _ _ _ h000 h101 h011,
    majority_110_101_011 ▸ parity_generated_majority _ _ _ h110 h101 h011⟩

/-- Math Workspace anchor: h-137992e8cc9a42ba all_bool_triples_enumerated. -/
theorem all_bool_triples_enumerated :
    ∀ x : BoolTriple, x ∈ evenFourFinset ∨
      x = ![true,false,false] ∨ x = ![false,true,false] ∨
      x = ![false,false,true] ∨ x = ![true,true,true] := by
  decide

/-- Math Workspace anchor: h-137992e8cc9a42ba parity_generated_full. -/
theorem parity_generated_full : parityGenerated = ⊤ := by
  apply top_unique
  intro x _
  rcases all_bool_triples_enumerated x with hx|rfl|rfl|rfl|rfl
  · exact parity_generated_contains_even x hx
  · exact parity_generated_contains_odd.1
  · exact parity_generated_contains_odd.2.1
  · exact parity_generated_contains_odd.2.2.1
  · exact parity_generated_contains_odd.2.2.2

end MathLibrary.UniversalAlgebra.MajorityParity
