import MathLibrary.AbstractAlgebra.BurnsideIdempotents
import MathLibrary.AbstractAlgebra.NormalizerMarkExamples
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Fintype.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Units of the Burnside ring of the dihedral group of order eight

We compute the actual subgroup-class mark matrix and derive the seven
integrality congruences in the textbook. On unit marks they reduce to
three product relations with five freely prescribed signs.
-/

open scoped BigOperators Pointwise
open DihedralGroup
open MathLibrary.AbstractAlgebra.BurnsideIdempotents
open MathLibrary.AbstractAlgebra.BurnsideMarkCriterion
open MathLibrary.AbstractAlgebra.NormalizerCosetMarks
open MathLibrary.AbstractAlgebra.NormalizerMarkExamples.DihedralEight (D Z C A B V W)

namespace MathLibrary.AbstractAlgebra.DihedralEightBurnsideUnits

/-- The first eight rows use the order O, Z, C, A, B, V, W, G.
The remaining rows are the other representatives of the two reflection classes. -/
private def members : Fin 10 → Finset D :=
  ![{1}, {1, r 2}, {1, r 1, r 2, r 3}, {1, sr 0}, {1, sr 3},
    {1, r 2, sr 0, sr 2}, {1, r 2, sr 1, sr 3}, Finset.univ, {1, sr 2}, {1, sr 1}]

private theorem members_has_one (i : Fin 10) : (1 : D) ∈ members i := by
  fin_cases i <;> decide

private theorem members_mul_closed (i : Fin 10) :
    ∀ x y : D, x ∈ members i → y ∈ members i → x * y ∈ members i := by
  fin_cases i <;> decide

private theorem members_inv_closed (i : Fin 10) :
    ∀ x : D, x ∈ members i → x⁻¹ ∈ members i := by
  fin_cases i <;> decide

private def tabulated (i : Fin 10) : Subgroup D where
  carrier := members i
  one_mem' := members_has_one i
  mul_mem' := members_mul_closed i _ _
  inv_mem' := members_inv_closed i _

private def mainIndex (i : Fin 8) : Fin 10 := ⟨i, i.isLt.trans (by decide)⟩

def representative (i : Fin 8) : Subgroup D := tabulated (mainIndex i)

private theorem mem_representative (i : Fin 8) (g : D) :
    g ∈ representative i ↔ g ∈ members (mainIndex i) := Iff.rfl

private def probe : Fin 6 → D := ![r 1, r 2, sr 0, sr 1, sr 2, sr 3]

/-- The identity bit and the inverse of r are determined by the six chosen bits. -/
private def bit (flags : Fin 6 → Bool) : D → Bool
  | r i => if i = 0 then true else if i = 2 then flags 1 else flags 0
  | sr i => flags ⟨i.val + 2, by have hi := i.val_lt; omega⟩

private def ofBits (flags : Fin 6 → Bool) : Finset D :=
  Finset.univ.filter fun x => bit flags x = true

private theorem closed_concrete_pattern (a b c d e f : Bool) :
    let flags : Fin 6 → Bool := ![a, b, c, d, e, f]
    (∀ x y : D, bit flags x = true → bit flags y = true → bit flags (x * y) = true) →
      ∃ i : Fin 10, ofBits flags = members i := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem closed_bits_classified (flags : Fin 6 → Bool) :
    (∀ a b : D, bit flags a = true → bit flags b = true → bit flags (a * b) = true) →
      ∃ i : Fin 10, ofBits flags = members i := by
  have h : (![flags 0, flags 1, flags 2, flags 3, flags 4, flags 5] : Fin 6 → Bool) = flags := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact closed_concrete_pattern (flags 0) (flags 1) (flags 2) (flags 3) (flags 4) (flags 5)

private theorem subgroup_tabulated (H : Subgroup D) : ∃ i : Fin 10, tabulated i = H := by
  classical
  let flags : Fin 6 → Bool := fun i => decide (probe i ∈ H)
  have hr : (r 3 : D) ∈ H ↔ r 1 ∈ H := by
    have hi : (r (1 : ZMod 4) : D)⁻¹ = r 3 := by decide
    rw [← hi, H.inv_mem_iff]
  have hs (x : D) : bit flags x = true ↔ x ∈ H := by
    cases x with
    | r i =>
        fin_cases i
        · change true = true ↔ (r (0 : ZMod 4) : D) ∈ H
          rw [r_zero]
          exact ⟨fun _ => H.one_mem, fun _ => rfl⟩
        · exact decide_eq_true_iff
        · exact decide_eq_true_iff
        · change decide ((r 1 : D) ∈ H) = true ↔ (r 3 : D) ∈ H
          exact decide_eq_true_iff.trans hr.symm
    | sr i => fin_cases i <;> exact decide_eq_true_iff
  obtain ⟨i, hi⟩ := closed_bits_classified flags fun a b ha hb =>
    (hs _).mpr (H.mul_mem ((hs _).mp ha) ((hs _).mp hb))
  refine ⟨i, ?_⟩
  ext x
  change x ∈ members i ↔ x ∈ H
  rw [← hi]
  simpa only [ofBits, Finset.mem_filter, Finset.mem_univ, true_and] using hs x

private def conjugateMembers (g : D) (i : Fin 10) : Finset D :=
  (members i).image (fun x => g * x * g⁻¹)

private theorem coe_conjugateMembers (g : D) (i : Fin 10) :
    (conjugateMembers g i : Set D) = ((ConjAct.toConjAct g • tabulated i : Subgroup D) : Set D) := by
  ext x
  rw [Subgroup.coe_pointwise_smul, Set.mem_smul_set]
  change x ∈ conjugateMembers g i ↔ ∃ y ∈ members i, ConjAct.toConjAct g • y = x
  simp only [conjugateMembers, Finset.mem_image, ConjAct.toConjAct_smul]

private def representativeIndex : Fin 10 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 3, 4]

private def conjugatingElement : Fin 10 → D := ![1, 1, 1, 1, 1, 1, 1, 1, r 1, r 1]

private theorem conjugatingElement_works (i : Fin 10) :
    conjugateMembers (conjugatingElement i) (mainIndex (representativeIndex i)) = members i := by
  fin_cases i <;> decide

private theorem distinct_main_classes (i j : Fin 8) :
    ∀ g : D, conjugateMembers g (mainIndex i) = members (mainIndex j) → i = j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The eight labels are exactly the subgroup conjugacy classes of the actual D₈. -/
noncomputable def subgroupClasses : Fin 8 ≃ SubgroupClass D :=
  Equiv.ofBijective (fun i => classOf (representative i)) ⟨by
    intro i j h
    obtain ⟨g, hg⟩ := exists_conj_of_class_eq h
    have hc : conjugateMembers (ConjAct.ofConjAct g) (mainIndex j) = members (mainIndex i) := by
      apply Finset.coe_injective
      rw [coe_conjugateMembers]
      exact congrArg (fun K : Subgroup D => (K : Set D)) hg
    exact (distinct_main_classes j i _ hc).symm,
    by
      intro x
      obtain ⟨i, hi⟩ := subgroup_tabulated x.out
      have hc : (ConjAct.toConjAct (conjugatingElement i) • representative (representativeIndex i)
        : Subgroup D) = tabulated i := by
        apply SetLike.coe_injective
        exact (coe_conjugateMembers _ _).symm.trans
          (congrArg (fun t : Finset D => (t : Set D)) (conjugatingElement_works i))
      refine ⟨representativeIndex i, ?_⟩
      change classOf (representative (representativeIndex i)) = x
      rw [← class_of_conj (ConjAct.toConjAct (conjugatingElement i)), hc, hi, class_of_out]⟩

/-- The labels are the same representatives used in the earlier D₈ mark computation. -/
theorem representative_labels :
    representative 0 = ⊥ ∧ representative 1 = Z ∧ representative 2 = C ∧
    representative 3 = A ∧ representative 4 = B ∧ representative 5 = V ∧
    representative 6 = W ∧ representative 7 = ⊤ := by
  have z2 : orderOf (r (2 : ZMod 4) : D) = 2 := by
    rw [orderOf_r]
    decide
  have hZ : Z = representative 1 := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le_of_mem ((mem_representative 1 _).mpr (by decide))
    · rw [Z, Nat.card_zpowers, z2]
      change Nat.card (↑(members (mainIndex 1)) : Set D) ≤ 2
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
  have hC : C = representative 2 := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le_of_mem ((mem_representative 2 _).mpr (by decide))
    · rw [C, Nat.card_zpowers, orderOf_r_one]
      change Nat.card (↑(members (mainIndex 2)) : Set D) ≤ 4
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
  have hA : A = representative 3 := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le_of_mem ((mem_representative 3 _).mpr (by decide))
    · rw [A, Nat.card_zpowers, orderOf_sr]
      change Nat.card (↑(members (mainIndex 3)) : Set D) ≤ 2
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
  have hB : B = representative 4 := by
    have hb : (r 1 * sr 0 : D) = sr 3 := by decide
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le_of_mem ((mem_representative 4 _).mpr (by decide))
    · rw [B, hb, Nat.card_zpowers, orderOf_sr]
      change Nat.card (↑(members (mainIndex 4)) : Set D) ≤ 2
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
  refine ⟨?_, hZ.symm, hC.symm, hA.symm, hB.symm, ?_, ?_, ?_⟩
  · ext g
    change g ∈ members (mainIndex 0) ↔ g ∈ (⊥ : Subgroup D)
    rw [Subgroup.mem_bot]
    exact Finset.mem_singleton
  · apply le_antisymm
    · intro g hg
      change g ∈ ({1, r 2, sr 0, sr 2} : Finset D) at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact V.one_mem
      · exact (le_sup_left : Z ≤ V) (Subgroup.mem_zpowers _)
      · exact (le_sup_right : A ≤ V) (Subgroup.mem_zpowers _)
      · have h : (sr 0 * r 2 : D) = sr 2 := by decide
        rw [← h]
        exact V.mul_mem ((le_sup_right : A ≤ V) (Subgroup.mem_zpowers _))
          ((le_sup_left : Z ≤ V) (Subgroup.mem_zpowers _))
    · exact sup_le (Subgroup.zpowers_le_of_mem ((mem_representative 5 _).mpr (by decide)))
        (Subgroup.zpowers_le_of_mem ((mem_representative 5 _).mpr (by decide)))
  · apply le_antisymm
    · have hb : (r 1 * sr 0 : D) = sr 3 := by decide
      intro g hg
      change g ∈ ({1, r 2, sr 1, sr 3} : Finset D) at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact W.one_mem
      · exact (le_sup_left : Z ≤ W) (Subgroup.mem_zpowers _)
      · have h : (sr 3 * r 2 : D) = sr 1 := by decide
        rw [← h, ← hb]
        exact W.mul_mem ((le_sup_right : B ≤ W) (Subgroup.mem_zpowers _))
          ((le_sup_left : Z ≤ W) (Subgroup.mem_zpowers _))
      · rw [← hb]
        exact (le_sup_right : B ≤ W) (Subgroup.mem_zpowers _)
    · exact sup_le (Subgroup.zpowers_le_of_mem ((mem_representative 6 _).mpr (by decide)))
        (Subgroup.zpowers_le_of_mem ((mem_representative 6 _).mpr (by decide)))
  · apply top_unique
    intro g _
    change g ∈ (Finset.univ : Finset D)
    exact Finset.mem_univ _

private def fixedRepresentatives (i j : Fin 8) : Finset D :=
  Finset.univ.filter fun g => members (mainIndex i) ⊆ conjugateMembers g (mainIndex j)

def markMatrix : Fin 8 → Fin 8 → ℕ :=
  ![![8,4,2,4,4,2,2,1], ![0,4,2,0,0,2,2,1], ![0,0,2,0,0,0,0,1],
    ![0,0,0,2,0,2,0,1], ![0,0,0,0,2,0,2,1], ![0,0,0,0,0,2,0,1],
    ![0,0,0,0,0,0,2,1], ![0,0,0,0,0,0,0,1]]

private theorem fixed_count_table (i j : Fin 8) :
    (fixedRepresentatives i j).card = markMatrix i j * (members (mainIndex j)).card := by
  fin_cases i <;> fin_cases j <;> decide

private theorem column_subgroup_card (j : Fin 8) :
    Nat.card (representative j) = (members (mainIndex j)).card := by
  change Nat.card (↑(members (mainIndex j)) : Set D) = _
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem fixed_count_of_actual_cosets (i j : Fin 8) :
    (fixedRepresentatives i j).card =
      cosetMark (representative i) (representative j) * Nat.card (representative j) := by
  let Q := D ⧸ representative j
  let P : Set Q := MulAction.fixedPoints (representative i) Q
  let e : D ≃ Q × representative j := Subgroup.groupEquivQuotientProdSubgroup
  have he (g : D) : (e g).1 = (g : Q) := rfl
  have hfix (g : D) : g ∈ fixedRepresentatives i j ↔ (g : Q) ∈ P := by
    simp only [fixedRepresentatives, Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ (g : D ⧸ representative j) ∈ MulAction.fixedPoints (representative i) _
    rw [fixed_coset_iff, ← Finset.coe_subset, coe_conjugateMembers]
    rfl
  let e' : ↥(fixedRepresentatives i j : Set D) ≃ {x : Q × representative j // x.1 ∈ P} :=
    e.subtypeEquiv fun g => by
      change g ∈ fixedRepresentatives i j ↔ (e g).1 ∈ P
      rw [he]
      exact hfix g
  let e'' : {x : Q × representative j // x.1 ∈ P} ≃ ↥P × representative j :=
    { toFun := fun q => (⟨q.val.1, q.property⟩, q.val.2)
      invFun := fun q => ⟨(q.1.val, q.2), q.1.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h := Nat.card_congr (e'.trans e'')
  rw [Nat.card_prod, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  exact h

/-- Every entry is the fixed point count of the actual left-coset action. -/
theorem mark_matrix_of_d8 (i j : Fin 8) :
    cosetMark (representative i) (representative j) = markMatrix i j := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := representative j))
  rw [← fixed_count_of_actual_cosets, fixed_count_table, column_subgroup_card]


private def modelMarks (c : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![8*c 0 + 4*c 1 + 2*c 2 + 4*c 3 + 4*c 4 + 2*c 5 + 2*c 6 + c 7,
    4*c 1 + 2*c 2 + 2*c 5 + 2*c 6 + c 7,
    2*c 2 + c 7, 2*c 3 + 2*c 5 + c 7, 2*c 4 + 2*c 6 + c 7,
    2*c 5 + c 7, 2*c 6 + c 7, c 7]

/-- The seven congruences in (34.5), in their original subgroup coordinates. -/
def Congruences (u : Fin 8 → ℤ) : Prop :=
  (8 : ℤ) ∣ u 0 + u 1 + 2*u 2 + 2*u 3 + 2*u 4 ∧
  (4 : ℤ) ∣ u 1 + u 2 + u 5 + u 6 ∧
  (2 : ℤ) ∣ u 3 + u 5 ∧ (2 : ℤ) ∣ u 4 + u 6 ∧
  (2 : ℤ) ∣ u 2 + u 7 ∧ (2 : ℤ) ∣ u 5 + u 7 ∧ (2 : ℤ) ∣ u 6 + u 7

private theorem model_marks_criterion (u : Fin 8 → ℤ) :
    (∃ c, modelMarks c = u) ↔ Congruences u := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7, ?_⟩,
      ⟨c 1+c 2+c 5+c 6+c 7, ?_⟩,
      ⟨c 3+2*c 5+c 7, ?_⟩, ⟨c 4+2*c 6+c 7, ?_⟩,
      ⟨c 2+c 7, ?_⟩, ⟨c 5+c 7, ?_⟩, ⟨c 6+c 7, ?_⟩⟩ <;>
      dsimp [modelMarks] <;> ring
  · rintro ⟨⟨k₀, h₀⟩, ⟨k₁, h₁⟩, ⟨k₂, h₂⟩, ⟨k₃, h₃⟩,
      ⟨k₄, h₄⟩, ⟨k₅, h₅⟩, ⟨k₆, h₆⟩⟩
    let c₇ := u 7
    let c₂ := k₄ - c₇
    let c₃ := k₂ - u 5
    let c₄ := k₃ - u 6
    let c₅ := k₅ - c₇
    let c₆ := k₆ - c₇
    let c₁ := k₁ - (c₂+c₅+c₆+c₇)
    let c₀ := k₀ - (c₁+c₂+c₃+c₄+c₅+c₆+c₇)
    refine ⟨![c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇], ?_⟩
    funext i
    fin_cases i <;> dsimp [modelMarks, c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇] <;> omega

local instance finiteSubgroups : Finite (Subgroup D) :=
  Finite.of_injective (fun H : Subgroup D => (H : Set D)) SetLike.coe_injective

noncomputable local instance : Fintype (SubgroupClass D) := Fintype.ofFinite _

private theorem mark_of_coefficients (c : VirtualGSet D) (i : Fin 8) :
    mark (ofOrbitCoefficients c) (representative i) =
      modelMarks (fun j => c (subgroupClasses j)) i := by
  have he (j : Fin 8) : subgroupClasses j = classOf (representative j) := rfl
  calc
    _ = ∑ j : Fin 8, c (subgroupClasses j) * (markMatrix i j : ℤ) := by
      change (∑ j : SubgroupClass D, c j * (markEntry (classOf (representative i)) j : ℤ)) = _
      symm
      apply Fintype.sum_equiv subgroupClasses
      intro j
      rw [he j, mark_entry_of_subgroups, mark_matrix_of_d8]
    _ = _ := by
      let a (j : Fin 8) := c (subgroupClasses j)
      change (∑ j : Fin 8, a j * (markMatrix i j : ℤ)) = modelMarks a i
      fin_cases i <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      · change a 0 * 8 + (a 1 * 4 + (a 2 * 2 + (a 3 * 4 +
            (a 4 * 4 + (a 5 * 2 + (a 6 * 2 + (a 7 * 1 + 0))))))) = modelMarks a 0
        dsimp [modelMarks]
        omega
      · change a 0 * 0 + (a 1 * 4 + (a 2 * 2 + (a 3 * 0 +
            (a 4 * 0 + (a 5 * 2 + (a 6 * 2 + (a 7 * 1 + 0))))))) = modelMarks a 1
        dsimp [modelMarks]
        omega
      · change a 0 * 0 + (a 1 * 0 + (a 2 * 2 + (a 3 * 0 +
            (a 4 * 0 + (a 5 * 0 + (a 6 * 0 + (a 7 * 1 + 0))))))) = modelMarks a 2
        dsimp [modelMarks]
        omega
      · change a 0 * 0 + (a 1 * 0 + (a 2 * 0 + (a 3 * 2 +
            (a 4 * 0 + (a 5 * 2 + (a 6 * 0 + (a 7 * 1 + 0))))))) = modelMarks a 3
        dsimp [modelMarks]
        omega
      · change a 0 * 0 + (a 1 * 0 + (a 2 * 0 + (a 3 * 0 +
            (a 4 * 2 + (a 5 * 0 + (a 6 * 2 + (a 7 * 1 + 0))))))) = modelMarks a 4
        dsimp [modelMarks]
        omega
      · change a 0 * 0 + (a 1 * 0 + (a 2 * 0 + (a 3 * 0 +
            (a 4 * 0 + (a 5 * 2 + (a 6 * 0 + (a 7 * 1 + 0))))))) = modelMarks a 5
        dsimp [modelMarks]
        omega
      · change a 0 * 0 + (a 1 * 0 + (a 2 * 0 + (a 3 * 0 +
            (a 4 * 0 + (a 5 * 0 + (a 6 * 2 + (a 7 * 1 + 0))))))) = modelMarks a 6
        dsimp [modelMarks]
        omega
      · change a 0 * 0 + (a 1 * 0 + (a 2 * 0 + (a 3 * 0 +
            (a 4 * 0 + (a 5 * 0 + (a 6 * 0 + (a 7 * 1 + 0))))))) = modelMarks a 7
        dsimp [modelMarks]
        omega

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

Formula (34.5) characterizes the integral marks of the true D₈ orbit ring. -/
theorem integral_mark_congruences_d8 (u : Fin 8 → ℤ) :
    (∃ x : BurnsideRing D, ∀ i, mark x (representative i) = u i) ↔ Congruences u := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := of_orbit_coefficients_bijective.surjective x
    exact (model_marks_criterion u).mp
      ⟨fun i => c (subgroupClasses i), funext fun i => (mark_of_coefficients c i).symm.trans (hx i)⟩
  · intro hu
    obtain ⟨c, hc⟩ := (model_marks_criterion u).mpr hu
    refine ⟨ofOrbitCoefficients (c ∘ subgroupClasses.symm), fun i => ?_⟩
    rw [mark_of_coefficients]
    have h : (fun j => (c ∘ subgroupClasses.symm) (subgroupClasses j)) = c := by
      funext j
      simp
    rw [h, hc]

private theorem ext_representatives {x y : BurnsideRing D}
    (h : ∀ i, mark x (representative i) = mark y (representative i)) : x = y := by
  apply ext_marks
  intro H
  obtain ⟨i, hi⟩ := subgroupClasses.surjective (classOf H)
  change classOf (representative i) = classOf H at hi
  change x.val (classOf H) = y.val (classOf H)
  rw [← hi]
  exact h i

private theorem four_sign_product (a b c d : ℤˣ) :
    (4 : ℤ) ∣ (a : ℤ) + b + c + d ↔ a*b*c*d = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> decide

private theorem two_sign_congruence (a b : ℤˣ) :
    (4 : ℤ) ∣ (a : ℤ) + b - 2 ↔ a*b = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide

private theorem even_sign_sum (a b : ℤˣ) : (2 : ℤ) ∣ (a : ℤ) + b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide

private theorem sign_eq_of_product_one {a b : ℤˣ} (h : a*b = 1) : b = a := by
  calc
    b = a * (a * b) := by rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = a := by rw [h, mul_one]

private theorem first_sign_congruence (a b c d e : ℤˣ) :
    (8 : ℤ) ∣ (a : ℤ) + b + 2*(c : ℤ) + 2*(d : ℤ) + 2*(e : ℤ) ↔
      a*b = 1 ∧ a*c*d*e = 1 := by
  constructor
  · intro h8
    have haux : (4 : ℤ) ∣ 2*(c : ℤ) + 2*(d : ℤ) + 2*(e : ℤ) + 2 := by
      rcases Int.units_eq_one_or c with rfl | rfl <;>
        rcases Int.units_eq_one_or d with rfl | rfl <;>
        rcases Int.units_eq_one_or e with rfl | rfl <;> decide
    have h4 : (4 : ℤ) ∣ (a : ℤ) + b - 2 := by
      have hd := dvd_sub ((by decide : (4 : ℤ) ∣ 8).trans h8) haux
      convert hd using 1
      ring
    have hab := (two_sign_congruence a b).mp h4
    refine ⟨hab, (four_sign_product a c d e).mp ?_⟩
    rw [sign_eq_of_product_one hab] at h8
    obtain ⟨k, hk⟩ := h8
    exact ⟨k, by omega⟩
  · rintro ⟨hab, h⟩
    obtain ⟨k, hk⟩ := (four_sign_product a c d e).mpr h
    rw [sign_eq_of_product_one hab]
    exact ⟨k, by omega⟩

/-- The three independent product equations on the eight sign marks. -/
def Products (u : Fin 8 → ℤˣ) : Prop :=
  u 0 * u 1 = 1 ∧ u 0 * u 2 * u 3 * u 4 = 1 ∧ u 1 * u 2 * u 5 * u 6 = 1

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

On signs, the congruences are exactly the three products. -/
theorem congruences_on_signs (u : Fin 8 → ℤˣ) :
    Congruences (fun i => (u i : ℤ)) ↔ Products u := by
  constructor
  · rintro ⟨h0, h1, _, _, _, _, _⟩
    have hp := (first_sign_congruence (u 0) (u 1) (u 2) (u 3) (u 4)).mp h0
    exact ⟨hp.1, hp.2, (four_sign_product (u 1) (u 2) (u 5) (u 6)).mp h1⟩
  · rintro ⟨h01, h0234, h1256⟩
    exact ⟨(first_sign_congruence (u 0) (u 1) (u 2) (u 3) (u 4)).mpr ⟨h01, h0234⟩,
      (four_sign_product (u 1) (u 2) (u 5) (u 6)).mpr h1256,
      even_sign_sum (u 3) (u 5), even_sign_sum (u 4) (u 6), even_sign_sum (u 2) (u 7),
      even_sign_sum (u 5) (u 7), even_sign_sum (u 6) (u 7)⟩

private def markHom (i : Fin 8) : BurnsideRing D →* ℤ where
  toFun x := mark x (representative i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unit marks, retained as units in the integers. -/
def unitMarks (u : (BurnsideRing D)ˣ) (i : Fin 8) : ℤˣ :=
  Units.map (markHom i) u

private theorem unitMarks_injective : Function.Injective unitMarks := by
  intro x y h
  apply Units.ext
  apply ext_representatives
  intro i
  exact congrArg (fun v : Fin 8 → ℤˣ => ((v i : ℤˣ) : ℤ)) h

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

A family of signs is realized by a unique unit exactly under the three product equations. -/
theorem unit_marks_criterion (u : Fin 8 → ℤˣ) :
    (∃! x : (BurnsideRing D)ˣ, unitMarks x = u) ↔ Products u := by
  constructor
  · rintro ⟨x, rfl, _⟩
    apply (congruences_on_signs (unitMarks x)).mp
    apply (integral_mark_congruences_d8 _).mp
    exact ⟨x, fun _ => rfl⟩
  · intro hu
    obtain ⟨x, hx⟩ := (integral_mark_congruences_d8 _).mpr ((congruences_on_signs u).mpr hu)
    have hsq : x * x = 1 := by
      apply ext_representatives
      intro i
      change mark x (representative i) * mark x (representative i) = 1
      rw [hx i]
      exact congrArg (fun a : ℤˣ => (a : ℤ)) (Int.units_mul_self (u i))
    let xx : (BurnsideRing D)ˣ := ⟨x, x, hsq, hsq⟩
    have hxx : unitMarks xx = u := by
      funext i
      exact Units.ext (hx i)
    exact ⟨xx, hxx, fun y hy => unitMarks_injective (hy.trans hxx.symm)⟩

/-- The free signs are those at O, C, A, V, G in that order. -/
def freeIndex : Fin 5 → Fin 8 := ![0, 2, 3, 5, 7]

/-- Reinsert Z, B, W using the equations in the original solution. -/
def extendSigns (s : Fin 5 → ℤˣ) : Fin 8 → ℤˣ :=
  ![s 0, s 0, s 1, s 2, s 0*s 1*s 2, s 3, s 0*s 1*s 3, s 4]

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

All five free sign choices give a valid pattern. -/
theorem extendSigns_products (s : Fin 5 → ℤˣ) : Products (extendSigns s) := by
  exact ⟨Int.units_mul_self (s 0), Int.units_mul_self (s 0*s 1*s 2),
    Int.units_mul_self (s 0*s 1*s 3)⟩

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

The three constraints uniquely determine the other signs. -/
theorem signs_determined_by_free {u : Fin 8 → ℤˣ} (h : Products u) :
    extendSigns (u ∘ freeIndex) = u := by
  have hz := sign_eq_of_product_one h.1
  have hb := sign_eq_of_product_one h.2.1
  have hw := sign_eq_of_product_one h.2.2
  rw [hz] at hw
  funext i
  fin_cases i
  · rfl
  · exact hz.symm
  · rfl
  · rfl
  · exact hb.symm
  · rfl
  · exact hw.symm
  · rfl

private def freeUnitMarks : (BurnsideRing D)ˣ →* (Fin 5 → ℤˣ) where
  toFun u i := unitMarks u (freeIndex i)
  map_one' := by funext i; exact map_one (Units.map (markHom (freeIndex i)))
  map_mul' a b := by funext i; exact map_mul (Units.map (markHom (freeIndex i))) a b

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

Independently prescribing the five indicated signs gives a multiplicative bijection. -/
noncomputable def unitsEquivFreeSigns : (BurnsideRing D)ˣ ≃* (Fin 5 → ℤˣ) :=
  MulEquiv.ofBijective freeUnitMarks ⟨by
    intro x y h
    have hx := (unit_marks_criterion (unitMarks x)).mp
      ⟨x, rfl, fun _ hz => unitMarks_injective hz⟩
    have hy := (unit_marks_criterion (unitMarks y)).mp
      ⟨y, rfl, fun _ hz => unitMarks_injective hz⟩
    apply unitMarks_injective
    exact (signs_determined_by_free hx).symm.trans
      ((congrArg extendSigns h).trans (signs_determined_by_free hy)),
    by
      intro u
      obtain ⟨x, hx, _⟩ := (unit_marks_criterion (extendSigns u)).mpr (extendSigns_products u)
      refine ⟨x, ?_⟩
      funext i
      change unitMarks x (freeIndex i) = u i
      rw [hx]
      fin_cases i <;> rfl⟩

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

The actual D₈ Burnside ring has thirty-two units. -/
theorem d8_unit_count : Nat.card ((BurnsideRing D)ˣ) = 32 := by
  rw [Nat.card_congr unitsEquivFreeSigns.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin]
  decide

/-- Math Workspace anchor: h-b5c5002d5c2b6f29

The full unit group is the product of five cyclic groups of order two. -/
noncomputable def d8UnitsEquiv :
    (BurnsideRing D)ˣ ≃* (Fin 5 → Multiplicative (ZMod 2)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : ℤˣ ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (p := 2)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int])
      (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  exact unitsEquivFreeSigns.trans (MulEquiv.piCongrRight fun _ => e)

end MathLibrary.AbstractAlgebra.DihedralEightBurnsideUnits
