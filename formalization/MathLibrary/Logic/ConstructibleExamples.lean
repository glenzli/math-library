import MathLibrary.Logic.ConstructibleCardinality
import Mathlib.Tactic.NormNum

namespace MathLibrary.Logic.ConstructibleExamples

open ZFSet Ordinal Order Cardinal
open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
open MathLibrary.Logic.ConstructibleHierarchy
open MathLibrary.Logic.ConstructibleCardinality (constructible_card_eq)
universe u

def falseCode (M : ZFSet.{u}) : DefCode M := ⟨0,.neg (.equal 0 0),Fin.elim0⟩
def trueCode (M : ZFSet.{u}) : DefCode M := ⟨0,.equal 0 0,Fin.elim0⟩
def singletonCode (M : ZFSet.{u}) (a : M) : DefCode M := ⟨1,.equal 0 1,fun _ => a⟩

theorem code_mem_Def (M : ZFSet.{u}) (c : DefCode M) : definedSubset M c ∈ Def M :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset,c,rfl⟩

theorem false_code_value (M : ZFSet.{u}) : definedSubset M (falseCode M) = ∅ := by
  ext z
  rw [definedSubset,ZFSet.mem_sep]
  change (z ∈ M ∧ ¬ (z = z)) ↔ z ∈ (∅ : ZFSet)
  simp

theorem true_code_value (M : ZFSet.{u}) : definedSubset M (trueCode M) = M := by
  ext z
  rw [definedSubset,ZFSet.mem_sep]
  change (z ∈ M ∧ z = z) ↔ z ∈ M
  simp

theorem singleton_code_value (M : ZFSet.{u}) (a : M) :
    definedSubset M (singletonCode M a) = {a.1} := by
  ext z
  rw [definedSubset,ZFSet.mem_sep,ZFSet.mem_singleton]
  change (z ∈ M ∧ z = a.1) ↔ z = a.1
  constructor
  · exact And.right
  · rintro rfl
    exact ⟨a.2,rfl⟩

theorem empty_mem_Def (M : ZFSet.{u}) : (∅ : ZFSet.{u}) ∈ Def M :=
  false_code_value M ▸ code_mem_Def M (falseCode M)
theorem full_mem_Def (M : ZFSet.{u}) : M ∈ Def M :=
  (congrArg (fun x => x ∈ Def M) (true_code_value M)).mp (code_mem_Def M (trueCode M))
theorem singleton_mem_Def (M : ZFSet.{u}) {a : ZFSet.{u}} (ha : a ∈ M) :
    ({a} : ZFSet.{u}) ∈ Def M :=
  singleton_code_value M ⟨a,ha⟩ ▸ code_mem_Def M (singletonCode M ⟨a,ha⟩)

theorem Def_empty : Def (∅ : ZFSet.{u}) = {∅} := by
  ext z
  rw [ZFSet.mem_singleton]
  constructor
  · intro h
    apply ZFSet.ext
    intro y
    have hs := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp h).1
    exact ⟨fun hy => hs hy,fun hy => (ZFSet.notMem_empty y hy).elim⟩
  · rintro rfl
    exact empty_mem_Def _

theorem Def_singleton (a : ZFSet.{u}) : Def ({a} : ZFSet.{u}) = {∅,{a}} := by
  ext z
  rw [ZFSet.mem_pair]
  constructor
  · intro hz
    have hs := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hz).1
    by_cases ha : a ∈ z
    · right
      ext y
      rw [ZFSet.mem_singleton]
      exact ⟨fun hy => ZFSet.mem_singleton.mp (hs hy),fun hy => hy.symm ▸ ha⟩
    · left
      ext y
      simp only [ZFSet.notMem_empty, iff_false]
      intro hy
      exact ha ((ZFSet.mem_singleton.mp (hs hy)) ▸ hy)
  · rintro (rfl|rfl)
    · exact empty_mem_Def _
    · exact full_mem_Def _

theorem Def_pair (a b : ZFSet.{u}) :
    Def ({a,b} : ZFSet.{u}) = {∅,{a},{b},{a,b}} := by
  ext z
  simp only [ZFSet.mem_insert_iff,ZFSet.mem_singleton]
  constructor
  · intro hz
    have hs := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hz).1
    by_cases ha : a ∈ z <;> by_cases hb : b ∈ z
    · right; right; right
      ext y
      rw [ZFSet.mem_pair]
      exact ⟨fun hy => ZFSet.mem_pair.mp (hs hy),fun h => h.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩
    · right; left
      ext y
      rw [ZFSet.mem_singleton]
      constructor
      · intro hy
        rcases ZFSet.mem_pair.mp (hs hy) with h|h
        · exact h
        · exact (hb (h ▸ hy)).elim
      · rintro rfl
        exact ha
    · right; right; left
      ext y
      rw [ZFSet.mem_singleton]
      constructor
      · intro hy
        rcases ZFSet.mem_pair.mp (hs hy) with h|h
        · exact (ha (h ▸ hy)).elim
        · exact h
      · rintro rfl
        exact hb
    · left
      ext y
      simp only [ZFSet.notMem_empty,iff_false]
      intro hy
      exact (ZFSet.mem_pair.mp (hs hy)).elim (fun h => ha (h ▸ hy)) (fun h => hb (h ▸ hy))
  · rintro (rfl|rfl|rfl|rfl)
    · exact empty_mem_Def _
    · exact singleton_mem_Def _ (ZFSet.mem_pair.mpr (Or.inl rfl))
    · exact singleton_mem_Def _ (ZFSet.mem_pair.mpr (Or.inr rfl))
    · exact full_mem_Def _

/-- Math Workspace anchor: h-87855680c922e80e

 Four concrete initial layers, with the actual four syntax codes over L2. -/
theorem first_four_layers :
    let a : ZFSet.{u} := ∅
    let b : ZFSet.{u} := {a}
    let M : ZFSet.{u} := {a,b}
    constructible (0 : Ordinal.{u}) = a ∧
    constructible (1 : Ordinal.{u}) = b ∧
    constructible (2 : Ordinal.{u}) = M ∧
    constructible (3 : Ordinal.{u}) = {a,b,{b},M} ∧
    definedSubset M (falseCode M) = a ∧
    definedSubset M (singletonCode M ⟨a,ZFSet.mem_pair.mpr (Or.inl rfl)⟩) = b ∧
    definedSubset M (singletonCode M ⟨b,ZFSet.mem_pair.mpr (Or.inr rfl)⟩) = {b} ∧
    definedSubset M (trueCode M) = M ∧ ¬ ({b} : ZFSet.{u}).IsOrdinal := by
  dsimp
  have h0 : constructible (0 : Ordinal.{u}) = ∅ := constructible_zero
  have h1 : constructible (1 : Ordinal.{u}) = ({∅} : ZFSet.{u}) := by
    have he : (1 : Ordinal.{u}) = succ 0 := by simp [Order.succ_eq_add_one]
    rw [he,constructible_succ,h0,Def_empty]
  have h2 : constructible (2 : Ordinal.{u}) = ({∅,{∅}} : ZFSet.{u}) := by
    have he : (2 : Ordinal.{u}) = succ 1 := by norm_num [Order.succ_eq_add_one]
    rw [he,constructible_succ,h1,Def_singleton]
  have h3 : constructible (3 : Ordinal.{u}) = ({∅,{∅},{{∅}},{∅,{∅}}} : ZFSet.{u}) := by
    have he : (3 : Ordinal.{u}) = succ 2 := by norm_num [Order.succ_eq_add_one]
    rw [he,constructible_succ,h2,Def_pair]
  refine ⟨h0,h1,h2,h3,false_code_value _,singleton_code_value _ _,singleton_code_value _ _,true_code_value _,?_⟩
  intro h
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  have hz := h.isTransitive.mem_trans hm (ZFSet.mem_singleton.mpr (show ({∅} : ZFSet.{u}) = {∅} from rfl))
  have he := ZFSet.mem_singleton.mp hz
  exact ZFSet.notMem_empty _ (he.symm ▸ hm)

/-- Math Workspace anchor: h-78feffe0fda452c8

 The actual nontransitive singleton counterexample. -/
theorem nontransitive_Def_example :
    let b : ZFSet.{u} := {∅}
    let M : ZFSet.{u} := {b}
    Def M = {∅,M} ∧ b ∈ M ∧ b ∉ Def M ∧ ¬ M ⊆ Def M ∧
      ¬ M.IsTransitive ∧ M.sep (fun z => z ∈ b) = ∅ := by
  dsimp
  have hb : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  have hn : (∅ : ZFSet.{u}) ∉ ({{∅}} : ZFSet.{u}) := by
    rw [ZFSet.mem_singleton]
    intro h
    exact ZFSet.notMem_empty _ (h.symm ▸ hb)
  have hm : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  have hnd : ({∅} : ZFSet.{u}) ∉ Def ({{∅}} : ZFSet.{u}) :=
    fun h => hn (ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp h).1 hb)
  refine ⟨Def_singleton _,hm,hnd,fun h => hnd (h hm),fun h => hn (h.mem_trans hb hm),?_⟩
  ext z
  rw [ZFSet.mem_inter]
  constructor
  · rintro ⟨hz,hb'⟩
    exact (hn ((ZFSet.mem_singleton.mp hb').symm ▸ hz)).elim
  · intro h
    exact (ZFSet.notMem_empty _ h).elim

/-- Math Workspace anchor: h-c2fd7d1fba7f7e14

 Both first-birth statements, the second using only actual whole-domain
syntax and foundation, not the ordinal-part assertion. -/
theorem first_birth_example (α : Ordinal.{u}) :
    α.toZFSet ∈ constructible (succ α) ∧
    (∀ β ≤ α, α.toZFSet ∉ constructible β) ∧
    constructible α ∈ constructible (succ α) ∧
    (∀ β ≤ α, constructible α ∉ constructible β) := by
  have h1 : α.toZFSet ∈ constructible (succ α) :=
    ((constructible_layer_properties.2.2.2 (succ α) α.toZFSet).mpr
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _))).1
  have h2 : α.toZFSet ∉ constructible α := by
    intro h
    exact ZFSet.mem_irrefl _ ((constructible_layer_properties.2.2.2 α α.toZFSet).mp
      ⟨h,ZFSet.isOrdinal_toZFSet _⟩)
  refine ⟨h1,fun β hβ h => h2 (constructible_layer_properties.2.1 β α hβ h),?_,?_⟩
  · rw [constructible_succ]
    exact full_mem_Def _
  · intro β hβ h
    exact ZFSet.mem_irrefl _ (constructible_layer_properties.2.1 β α hβ h)

noncomputable def point (n : ℕ) : ZFSet.{u} :=
  {((n+2 : ℕ) : Ordinal.{u}).toZFSet}

theorem point_injective : Function.Injective (point.{u}) := by
  intro n m h
  have hmem : ((n+2 : ℕ) : Ordinal.{u}).toZFSet ∈ point.{u} m :=
    h ▸ ZFSet.mem_singleton.mpr rfl
  have ho : ((n+2 : ℕ) : Ordinal.{u}) = ((m+2 : ℕ) : Ordinal.{u}) :=
    Ordinal.toZFSet_injective (ZFSet.mem_singleton.mp hmem)
  exact Nat.add_right_cancel (Nat.cast_injective ho)

theorem point_not_ordinal (n : ℕ) : ¬ (point.{u} n).IsOrdinal := by
  intro h
  let o : Ordinal.{u} := ((n+2 : ℕ) : Ordinal.{u})
  have hlt : (0 : Ordinal.{u}) < o := by
    dsimp [o]; exact_mod_cast (show (0 : ℕ) < n+2 by omega)
  have he : (0 : Ordinal.{u}).toZFSet ∈ o.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
  have hz : (0 : Ordinal.{u}).toZFSet ∈ point.{u} n :=
    h.isTransitive.mem_trans he (ZFSet.mem_singleton.mpr rfl)
  exact hlt.ne (Ordinal.toZFSet_injective (ZFSet.mem_singleton.mp hz))

theorem point_in_omega_layer (n : ℕ) : point.{u} n ∈ constructible (ω : Ordinal.{u}) := by
  let o : Ordinal.{u} := ((n+2 : ℕ) : Ordinal.{u})
  have ho := (first_birth_example o).1
  have hmem : point.{u} n ∈ constructible (succ (succ o)) := by
    rw [constructible_succ]
    exact singleton_mem_Def _ ho
  have hlt : succ (succ o) ≤ (ω : Ordinal.{u}) := by
    have he : succ (succ o) = ((n+4 : ℕ) : Ordinal.{u}) := by
      simp [o,Order.succ_eq_add_one,Nat.cast_add,add_assoc]
      norm_num
    rw [he]
    exact (Ordinal.natCast_lt_omega0 _).le
  exact constructible_layer_properties.2.1 _ _ hlt hmem

/-- An actual substructure built from the diagonal set S. -/
noncomputable def diagonalModel (D : ℕ → Def (constructible (ω : Ordinal.{u}))) : ZFSet.{u} :=
  (constructible (ω : Ordinal.{u})).sep (fun x =>
    x ∈ (ω : Ordinal.{u}).toZFSet ∨ ∃ j : ℕ, x = point.{u} j ∧ x ∉ (D j).1)

theorem omega_in_layer {x : ZFSet.{u}} (hx : x ∈ (ω : Ordinal.{u}).toZFSet) :
    x ∈ constructible (ω : Ordinal.{u}) :=
  ((constructible_layer_properties.2.2.2 ω x).mpr hx).1

theorem point_not_in_omega (n : ℕ) : point.{u} n ∉ (ω : Ordinal.{u}).toZFSet :=
  fun h => point_not_ordinal n ((constructible_layer_properties.2.2.2 ω _).mpr h).2

theorem diagonal_member (D : ℕ → Def (constructible (ω : Ordinal.{u}))) (j : ℕ) :
    point.{u} j ∈ diagonalModel D ↔ point.{u} j ∉ (D j).1 := by
  rw [diagonalModel,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,h|⟨k,hk,hn⟩⟩
    · exact (point_not_in_omega j h).elim
    · rwa [← point_injective hk] at hn
  · intro h
    exact ⟨point_in_omega_layer j,Or.inr ⟨j,rfl,h⟩⟩

theorem diagonal_transitive (D : ℕ → Def (constructible (ω : Ordinal.{u}))) :
    (diagonalModel D).IsTransitive := by
  intro x hx y hy
  obtain ⟨_,h|⟨j,rfl,_⟩⟩ := ZFSet.mem_sep.mp hx
  · have hy' := (ZFSet.isOrdinal_toZFSet (ω : Ordinal.{u})).isTransitive.mem_trans hy h
    exact ZFSet.mem_sep.mpr ⟨omega_in_layer hy',Or.inl hy'⟩
  · have hy' : y ∈ (ω : Ordinal.{u}).toZFSet := by
      rw [point,ZFSet.mem_singleton] at hy
      rw [hy]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _)
    exact ZFSet.mem_sep.mpr ⟨omega_in_layer hy',Or.inl hy'⟩

/-- Math Workspace anchor: h-814231a17480c818

 The diagonal proof with an actual countable enumeration of Def(L_omega).
Both structures are transitive, and the whole-domain syntax supplies
the precise counterexample to monotonicity. -/
theorem Def_not_monotone_example :
    ∃ M : ZFSet.{u}, M.IsTransitive ∧ (constructible (ω : Ordinal.{u})).IsTransitive ∧
    M ⊆ constructible (ω : Ordinal.{u}) ∧ M ∈ Def M ∧
    M ∉ Def (constructible (ω : Ordinal.{u})) ∧
    ¬ Def M ⊆ Def (constructible (ω : Ordinal.{u})) := by
  have hcard : (Def (constructible (ω : Ordinal.{u}))).card = (ℵ₀ : Cardinal.{u}) := by
    rw [← constructible_succ,constructible_card_eq _ (le_succ _),Order.succ_eq_add_one,Ordinal.card_add_one,Ordinal.card_omega0]
    simp
  letI : Countable (Def (constructible (ω : Ordinal.{u}))) := by
    rw [← Cardinal.mk_le_aleph0_iff,ZFSet.cardinalMk_coe_sort,hcard,Cardinal.lift_aleph0]
  letI : Nonempty (Def (constructible (ω : Ordinal.{u}))) := ⟨⟨∅,empty_mem_Def _⟩⟩
  obtain ⟨D,hD⟩ := exists_surjective_nat (Def (constructible (ω : Ordinal.{u})))
  let M := diagonalModel D
  have hnot : M ∉ Def (constructible (ω : Ordinal.{u})) := by
    intro h
    obtain ⟨j,hj⟩ := hD ⟨M,h⟩
    have he : (D j).1 = M := congrArg Subtype.val hj
    have hiff := diagonal_member D j
    rw [he] at hiff
    tauto
  exact ⟨M,diagonal_transitive D,constructible_layer_properties.1 _,ZFSet.sep_subset,
    full_mem_Def _,hnot,fun h => hnot (h (full_mem_Def _))⟩

end MathLibrary.Logic.ConstructibleExamples

#print axioms MathLibrary.Logic.ConstructibleExamples.first_four_layers
#print axioms MathLibrary.Logic.ConstructibleExamples.nontransitive_Def_example
#print axioms MathLibrary.Logic.ConstructibleExamples.first_birth_example
#print axioms MathLibrary.Logic.ConstructibleExamples.Def_not_monotone_example
