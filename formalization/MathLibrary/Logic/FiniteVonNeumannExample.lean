import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.NormNum

namespace MathLibrary.Logic.FiniteVonNeumannExample

open ZFSet Ordinal Cardinal
universe u

private theorem subset_empty_iff (x : ZFSet.{u}) : x ⊆ ∅ ↔ x = ∅ := by
  constructor
  · intro h
    exact (eq_empty x).2 fun z hz => notMem_empty z (h hz)
  · rintro rfl
    exact fun _ hz => hz

private theorem subset_singleton_cases (x a : ZFSet.{u}) :
    x ⊆ {a} ↔ x = ∅ ∨ x = {a} := by
  classical
  constructor
  · intro h
    by_cases ha : a ∈ x
    · right
      ext z
      rw [mem_singleton]
      constructor
      · intro hz; exact mem_singleton.mp (h hz)
      · rintro rfl; exact ha
    · left
      apply (eq_empty x).2
      intro z hz
      have : z = a := mem_singleton.mp (h hz)
      exact ha (this ▸ hz)
  · rintro (rfl | rfl)
    · exact empty_subset _
    · exact fun _ hz => hz

private theorem subset_pair_cases (x a b : ZFSet.{u}) :
    x ⊆ {a,b} ↔ x = ∅ ∨ x = {a} ∨ x = {b} ∨ x = {a,b} := by
  classical
  constructor
  · intro h
    have hz : ∀ z ∈ x, z = a ∨ z = b := fun z hz => by
      simpa only [mem_insert_iff,mem_singleton] using h hz
    by_cases ha : a ∈ x <;> by_cases hb : b ∈ x
    · right; right; right
      ext z
      simp only [mem_insert_iff,mem_singleton]
      exact ⟨hz z,fun hz' => hz'.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
    · right; left
      ext z
      rw [mem_singleton]
      exact ⟨fun h' => (hz z h').elim id (fun e => False.elim (hb (e ▸ h'))),
        fun e => e ▸ ha⟩
    · right; right; left
      ext z
      rw [mem_singleton]
      exact ⟨fun h' => (hz z h').elim (fun e => False.elim (ha (e ▸ h'))) id,
        fun e => e ▸ hb⟩
    · left
      apply (eq_empty x).2
      intro z h'
      exact (hz z h').elim (fun e => ha (e ▸ h')) (fun e => hb (e ▸ h'))
  · rintro (rfl | rfl | rfl | rfl)
    · exact empty_subset _
    · intro z hz
      rw [mem_singleton] at hz
      rw [hz]
      exact mem_insert _ _
    · intro z hz
      rw [mem_singleton] at hz
      rw [hz]
      exact mem_insert_of_mem _ (mem_singleton.mpr rfl)
    · exact fun _ hz => hz

private theorem v_one : vonNeumann (1 : Ordinal.{u}) = {∅} := by
  rw [show (1 : Ordinal.{u}) = 0+1 by simp,vonNeumann_add_one,vonNeumann_zero]
  ext x
  rw [mem_powerset,mem_singleton,subset_empty_iff]

private theorem v_two : vonNeumann (2 : Ordinal.{u}) = {∅,{∅}} := by
  rw [show (2 : Ordinal.{u}) = 1+1 by norm_num,vonNeumann_add_one,v_one]
  ext x
  rw [mem_powerset,subset_singleton_cases,mem_insert_iff,mem_singleton]

private theorem v_three :
    vonNeumann (3 : Ordinal.{u}) = {∅,{∅},{{∅}},{∅,{∅}}} := by
  rw [show (3 : Ordinal.{u}) = 2+1 by norm_num,vonNeumann_add_one,v_two]
  ext x
  rw [mem_powerset,subset_pair_cases]
  simp only [mem_insert_iff,mem_singleton]

private theorem second_ordinal :
    (2 : Ordinal.{u}).toZFSet = {∅,{∅}} := by
  rw [show (2 : Ordinal.{u}) = 1+1 by norm_num,toZFSet_add_one,
    show (1 : Ordinal.{u}) = 0+1 by simp,toZFSet_add_one,toZFSet_zero]
  have he : insert (∅ : ZFSet.{u}) (∅ : ZFSet.{u}) = ({∅} : ZFSet.{u}) := by
    ext x
    simp
  rw [he]
  ext x
  simp only [mem_insert_iff,mem_singleton]
  exact or_comm

private theorem v_three_card : (vonNeumann (3 : Ordinal.{u})).card = 4 := by
  rw [card_vonNeumann,
    show (3 : Ordinal.{u}) = ((3 : ℕ) : Ordinal.{u}) by norm_num, Cardinal.preBeth_nat]
  norm_num [Function.iterate_succ_apply']

private theorem v_four_card : (vonNeumann (4 : Ordinal.{u})).card = 16 := by
  rw [card_vonNeumann]
  rw [show (4 : Ordinal.{u}) = ((4 : ℕ) : Ordinal.{u}) by norm_num, Cardinal.preBeth_nat]
  norm_num [Function.iterate_succ_apply']

/-- Math Workspace anchor: h-d49aa396ad9a54a3
The concrete first four actual cumulative layers, finite cardinality and
the earliest appearance of the actual von Neumann ordinal two. -/
theorem finite_von_neumann_example :
    vonNeumann (0 : Ordinal.{u}) = ∅ ∧
    vonNeumann (1 : Ordinal.{u}) = {∅} ∧
    vonNeumann (2 : Ordinal.{u}) = {∅,{∅}} ∧
    vonNeumann (3 : Ordinal.{u}) = {∅,{∅},{{∅}},{∅,{∅}}} ∧
    (vonNeumann (3 : Ordinal.{u})).card = 4 ∧
    (vonNeumann (4 : Ordinal.{u})).card = 16 ∧
    (2 : Ordinal.{u}).toZFSet = {∅,{∅}} ∧
    (2 : Ordinal.{u}).toZFSet ∈ vonNeumann (3 : Ordinal.{u}) ∧
    (∀ β ≤ (2 : Ordinal.{u}), (2 : Ordinal.{u}).toZFSet ∉ vonNeumann β) := by
  refine ⟨vonNeumann_zero,v_one,v_two,v_three,v_three_card,v_four_card,second_ordinal,?_,?_⟩
  · rw [mem_vonNeumann,rank_toZFSet,show (3 : Ordinal.{u}) = 2+1 by norm_num]
    exact lt_add_one _
  · intro β hβ
    rw [mem_vonNeumann,rank_toZFSet]
    exact not_lt_of_ge hβ

end MathLibrary.Logic.FiniteVonNeumannExample
