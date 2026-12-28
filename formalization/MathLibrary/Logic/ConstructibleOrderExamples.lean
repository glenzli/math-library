import MathLibrary.Logic.ConstructibleExamples
import MathLibrary.Logic.ConstructibleCodeWellorder
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

namespace MathLibrary.Logic.ConstructibleOrderExamples

open ZFSet Ordinal Order
open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ConstructibleHierarchy
open MathLibrary.Logic.ConstructibleExamples
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
open MathLibrary.Logic.ConstructibleCodeWellorder (SyntaxCode syntaxNumber syntaxNumber_injective)
universe u

/-- The reverse of the natural order on the actual first n positions. -/
def reverseFinite (n : ℕ) (i j : Fin n) : Prop := j.val < i.val

/-- A finite order extension keeps the old comparisons. -/
def includeFin {n : ℕ} (i : Fin n) : Fin (n+1) := ⟨i.val,by omega⟩

/-- The actual union of reverse finite initial-domain relations on naturals. -/
def reverseUnion (x y : ℕ) : Prop :=
  ∃ n : ℕ, ∃ hx : x < n, ∃ hy : y < n,
    reverseFinite n ⟨x,hx⟩ ⟨y,hy⟩

private theorem reverseFinite_wellorder (n : ℕ) : IsWellOrder (Fin n) (reverseFinite n) := by
  let f (i : Fin n) := n - (i.val+1)
  have hrel (i j : Fin n) : reverseFinite n i j ↔ f i < f j := by
    unfold reverseFinite f
    omega
  letI : IsWellFounded (Fin n) (reverseFinite n) :=
    ⟨(InvImage.wf f Nat.lt_wfRel.wf).mono (fun i j h => (hrel i j).mp h)⟩
  letI : Std.Trichotomous (reverseFinite n) := by
    constructor
    intro i j hij hji
    apply Fin.ext
    change ¬ j.val < i.val at hij
    change ¬ i.val < j.val at hji
    omega
  exact IsWellOrder.mk

/-- Math Workspace anchor: h-ced2d0e0533d1547
Source exercise: finite wellorders need not form a wellordered union if
the old levels are not initial segments. The actual union is reverse ω. -/
theorem reverse_order_union_example :
    (∀ n, IsWellOrder (Fin n) (reverseFinite n)) ∧
    (∀ (n : ℕ) (i j : Fin n),
      reverseFinite (n+1) (includeFin i) (includeFin j) ↔ reverseFinite n i j) ∧
    (∀ (n : ℕ), 0 < n → ∃ old : Fin n, ∃ new : Fin (n+1),
      (∀ i : Fin n, includeFin i ≠ new) ∧
      reverseFinite (n+1) new (includeFin old)) ∧
    (∀ x y, reverseUnion x y ↔ y < x) ∧
    ¬ WellFounded reverseUnion := by
  refine ⟨reverseFinite_wellorder,fun _ _ _ => Iff.rfl,?_,?_,?_⟩
  · intro n hn
    refine ⟨⟨0,hn⟩,⟨n,by omega⟩,?_,hn⟩
    intro i h
    have hi := congrArg Fin.val h
    change i.val = n at hi
    omega
  · intro x y
    constructor
    · rintro ⟨n,hx,hy,h⟩
      exact h
    · intro h
      exact ⟨max x y + 1,by omega,by omega,h⟩
  · intro hwf
    obtain ⟨m,_,hmin⟩ := hwf.has_min (Set.univ : Set ℕ) Set.univ_nonempty
    exact hmin (m+1) (Set.mem_univ _) ⟨m+2,by omega,by omega,by exact Nat.lt_succ_self m⟩


abbrev zeroSet : ZFSet.{u} := ∅
abbrev oneSet : ZFSet.{u} := {zeroSet}
abbrev twoSet : ZFSet.{u} := {zeroSet,oneSet}
abbrev otherNew : ZFSet.{u} := {oneSet}

private theorem zero_in_one : zeroSet.{u} ∈ oneSet := ZFSet.mem_singleton.mpr rfl
private theorem zero_in_two : zeroSet.{u} ∈ twoSet := ZFSet.mem_pair.mpr (Or.inl rfl)
private theorem one_in_two : oneSet.{u} ∈ twoSet := ZFSet.mem_pair.mpr (Or.inr rfl)
private theorem zero_ne_one : zeroSet.{u} ≠ oneSet := by
  intro h
  exact ZFSet.notMem_empty _ (h.symm ▸ zero_in_one)

private theorem c_ne_zero : otherNew.{u} ≠ zeroSet := by
  intro h
  have hm : oneSet.{u} ∈ otherNew := ZFSet.mem_singleton.mpr rfl
  rw [h] at hm
  exact ZFSet.notMem_empty _ hm
private theorem c_ne_one : otherNew.{u} ≠ oneSet := by
  intro h
  have hm : zeroSet.{u} ∈ oneSet := zero_in_one
  rw [←h] at hm
  exact zero_ne_one (ZFSet.mem_singleton.mp hm)
private theorem c_ne_d : otherNew.{u} ≠ twoSet := by
  intro h
  have hm : zeroSet.{u} ∈ twoSet := zero_in_two
  rw [←h] at hm
  exact zero_ne_one (ZFSet.mem_singleton.mp hm)

private theorem c_not_old : otherNew.{u} ∉ twoSet := by
  intro h
  exact (ZFSet.mem_pair.mp h).elim c_ne_zero c_ne_one
private theorem d_not_old : twoSet.{u} ∉ twoSet := ZFSet.mem_irrefl _
private theorem c_mem_Def : otherNew.{u} ∈ Def twoSet :=
  singleton_mem_Def twoSet one_in_two
private theorem d_mem_Def : twoSet.{u} ∈ Def twoSet := full_mem_Def _

private theorem two_and_three_layers :
    constructible (2 : Ordinal.{u}) = twoSet ∧
    constructible (3 : Ordinal.{u}) = {zeroSet,oneSet,otherNew,twoSet} :=
  ⟨first_four_layers.2.2.1,first_four_layers.2.2.2.1⟩

private theorem exactly_new (x : ZFSet.{u}) :
    x ∈ Def twoSet ∧ x ∉ twoSet ↔ x = otherNew ∨ x = twoSet := by
  rw [Def_pair]
  simp only [ZFSet.mem_insert_iff,ZFSet.mem_singleton]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with h|h|h|h
    · exact False.elim (hn (Or.inl h))
    · exact False.elim (hn (Or.inr h))
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl|rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),fun h => c_not_old (ZFSet.mem_pair.mpr h)⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)),fun h => d_not_old (ZFSet.mem_pair.mpr h)⟩

/-- Actual no-parameter code for a nonempty member of L2. -/
def nonemptyCode : DefCode twoSet.{u} := ⟨0,.ex (.member 0 1),Fin.elim0⟩

theorem nonempty_code_value : definedSubset twoSet.{u} nonemptyCode = otherNew := by
  apply ZFSet.ext
  intro x
  rw [definedSubset,ZFSet.mem_sep,ZFSet.mem_singleton]
  change (x ∈ twoSet ∧ ∃ r ∈ twoSet, r ∈ x) ↔ x = oneSet
  constructor
  · rintro ⟨hx,r,_,hr⟩
    rcases ZFSet.mem_pair.mp hx with he|he
    · exact False.elim (ZFSet.notMem_empty _ (he ▸ hr))
    · exact he
  · rintro rfl
    exact ⟨one_in_two,zeroSet,zero_in_two,zero_in_one⟩

/-- Re-number the existing genuine syntax by swapping the chosen number
with zero; this remains an injection of all formula/arity pairs. -/
noncomputable def priorityNumber (first : SyntaxCode) : SyntaxCode → ℕ :=
  fun j => Equiv.swap (syntaxNumber first) 0 (syntaxNumber j)

theorem priorityNumber_injective (first : SyntaxCode) : Function.Injective (priorityNumber first) :=
  (Equiv.swap (syntaxNumber first) 0).injective.comp syntaxNumber_injective

theorem priorityNumber_zero (first : SyntaxCode) : priorityNumber first first = 0 := by
  unfold priorityNumber
  exact Equiv.swap_apply_left _ _

theorem priorityNumber_eq_zero (first j : SyntaxCode) : priorityNumber first j = 0 ↔ j = first := by
  constructor
  · intro h
    exact priorityNumber_injective first (h.trans (priorityNumber_zero first).symm)
  · rintro rfl
    exact priorityNumber_zero _

def syntaxOf (c : DefCode twoSet.{u}) : SyntaxCode := ⟨c.1,c.2.1⟩

private theorem code_eq_no_params (c d : DefCode twoSet.{u}) (hd0 : d.1 = 0)
    (h : syntaxOf c = syntaxOf d) : c = d := by
  obtain ⟨n,f,s⟩ := c
  obtain ⟨m,g,t⟩ := d
  change m = 0 at hd0
  subst m
  have hn : n = 0 := congrArg Sigma.fst h
  subst n
  have hf : f = g := eq_of_heq (Sigma.mk.inj h).2
  subst g
  have hst : s = t := by funext i; exact Fin.elim0 i
  subst t
  rfl

private theorem num_exists (first : SyntaxCode) (x : Def twoSet.{u}) :
    ∃ n : ℕ, ∃ code : DefCode twoSet.{u},
      definedSubset twoSet code = x.val ∧ priorityNumber first (syntaxOf code) = n := by
  obtain ⟨c,hc⟩ := (ZFSet.mem_sep.mp x.2).2
  exact ⟨_,c,hc.symm,rfl⟩

/-- The least formula number among actual defining codes; comparison of
different numbers precedes every parameter comparison in the source rule. -/
noncomputable def leastNumber (first : SyntaxCode) (x : Def twoSet.{u}) : ℕ := by
  classical
  exact Nat.find (num_exists first x)

theorem leastNumber_spec (first : SyntaxCode) (x : Def twoSet.{u}) :
    (∃ code : DefCode twoSet.{u}, definedSubset twoSet code = x.val ∧
      priorityNumber first (syntaxOf code) = leastNumber first x) ∧
    ∀ code : DefCode twoSet.{u}, definedSubset twoSet code = x.val →
      leastNumber first x ≤ priorityNumber first (syntaxOf code) := by
  classical
  refine ⟨Nat.find_spec (num_exists first x),?_⟩
  intro c hc
  exact Nat.find_min' (num_exists first x) ⟨c,hc,rfl⟩

noncomputable def newC : Def twoSet.{u} := ⟨otherNew,c_mem_Def⟩
noncomputable def newD : Def twoSet.{u} := ⟨twoSet,d_mem_Def⟩

private theorem least_of_priority (c : DefCode twoSet.{u}) (x : Def twoSet.{u})
    (hc : definedSubset twoSet c = x.val) : leastNumber (syntaxOf c) x = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (leastNumber_spec _ _).2 c hc |>.trans_eq (priorityNumber_zero _)

private theorem least_positive_of_not (c : DefCode twoSet.{u}) (hc0 : c.1 = 0)
    (x : Def twoSet.{u}) (h : definedSubset twoSet c ≠ x.val) :
    0 < leastNumber (syntaxOf c) x := by
  by_contra hn
  have hz : leastNumber (syntaxOf c) x = 0 := Nat.eq_zero_of_not_pos hn
  obtain ⟨d,hd,hn⟩ := (leastNumber_spec (syntaxOf c) x).1
  have hsyn := (priorityNumber_eq_zero (syntaxOf c) (syntaxOf d)).mp (hn.trans hz)
  have hdc := code_eq_no_params d c hc0 hsyn
  exact h (hdc ▸ hd)

/-- Explicit successor layer key for this concrete L2: the two old
members first, then the least formula number of each new member. -/
noncomputable def exampleKey (priority : SyntaxCode) (x : Def twoSet.{u}) : ℕ := by
  classical
  exact if x.val ∈ twoSet then (if x.val = zeroSet then 0 else 1) else 2 + leastNumber priority x

def exampleOrder (priority : SyntaxCode) (x y : Def twoSet.{u}) : Prop :=
  exampleKey priority x < exampleKey priority y

private theorem old_key (p : SyntaxCode) (x : Def twoSet.{u}) (h : x.val ∈ twoSet) :
    exampleKey p x < 2 := by
  classical
  simp only [exampleKey,if_pos h]
  split <;> omega

private theorem new_key (p : SyntaxCode) (x : Def twoSet.{u}) (h : x.val ∉ twoSet) :
    exampleKey p x = 2 + leastNumber p x := by
  classical
  simp [exampleKey,h]

private theorem key_injective (p : SyntaxCode)
    (hc : leastNumber p newC.{u} ≠ leastNumber p newD.{u}) :
    Function.Injective (exampleKey.{u} p) := by
  classical
  intro x y h
  have old_cases (x : Def twoSet.{u}) (hx : x.val ∈ twoSet) :
      x.val = zeroSet ∨ x.val = oneSet := ZFSet.mem_pair.mp hx
  have new_cases (x : Def twoSet.{u}) (hx : x.val ∉ twoSet) :
      x = newC ∨ x = newD := ((exactly_new x.val).mp ⟨x.2,hx⟩).imp Subtype.ext Subtype.ext
  by_cases hx : x.val ∈ twoSet <;> by_cases hy : y.val ∈ twoSet
  · apply Subtype.ext
    rcases old_cases x hx with h1|h1 <;> rcases old_cases y hy with h2|h2
    · exact h1.trans h2.symm
    · simp [exampleKey,h1,h2,zero_ne_one.symm] at h
    · simp [exampleKey,h1,h2,zero_ne_one.symm] at h
    · exact h1.trans h2.symm
  · have h1 := old_key p x hx
    rw [h,new_key p y hy] at h1
    omega
  · have h1 := old_key p y hy
    rw [←h,new_key p x hx] at h1
    omega
  · rcases new_cases x hx with rfl|rfl <;> rcases new_cases y hy with rfl|rfl
    · rfl
    · rw [new_key p newC.{u} c_not_old,new_key p newD.{u} d_not_old] at h
      exact False.elim (hc (Nat.add_left_cancel h))
    · rw [new_key p newD.{u} d_not_old,new_key p newC.{u} c_not_old] at h
      exact False.elim (hc (Nat.add_left_cancel h.symm))
    · rfl

theorem example_wellorder (p : SyntaxCode) (h : leastNumber p newC.{u} ≠ leastNumber p newD.{u}) :
    IsWellOrder (Def twoSet.{u}) (exampleOrder p) := by
  letI : IsWellFounded (Def twoSet.{u}) (exampleOrder p) :=
    ⟨InvImage.wf _ Nat.lt_wfRel.wf⟩
  letI : Std.Trichotomous (exampleOrder p) := InvImage.trichotomous (key_injective p h)
  exact IsWellOrder.mk

/-- Whenever the actual defining codes have their least formula number,
the two distinct newcomers are compared by this number; the parameter
tuple comparison cannot change a strict comparison between numbers. -/
theorem new_order_by_number (p : SyntaxCode) (x y : Def twoSet.{u})
    (hx : x.val ∉ twoSet) (hy : y.val ∉ twoSet)
    (c d : DefCode twoSet.{u})
    (hc : priorityNumber p (syntaxOf c) = leastNumber p x)
    (hd : priorityNumber p (syntaxOf d) = leastNumber p y) :
    exampleOrder p x y ↔ priorityNumber p (syntaxOf c) < priorityNumber p (syntaxOf d) := by
  unfold exampleOrder
  rw [new_key _ _ hx,new_key _ _ hy,hc,hd,Nat.add_lt_add_iff_left]

/-- Math Workspace anchor: h-143c77b47de3ae59
The two actual newcomers c,d are defined by the literal nonempty and
tautology formulas with no parameters; each can be put first in the global
syntax number scheme while the old layer is kept as an initial segment. -/
theorem syntax_priority_swap_example :
    let p := syntaxOf nonemptyCode.{u}
    let q := syntaxOf (trueCode twoSet.{u})
    (∀ x : ZFSet.{u}, (x ∈ constructible (3 : Ordinal.{u}) ∧ x ∉ constructible 2) ↔
      x = otherNew.{u} ∨ x = twoSet.{u}) ∧ otherNew.{u} ≠ twoSet.{u} ∧
    definedSubset twoSet.{u} nonemptyCode.{u} = otherNew.{u} ∧
    definedSubset twoSet.{u} (trueCode twoSet.{u}) = twoSet.{u} ∧
    Function.Injective (priorityNumber p) ∧ Function.Injective (priorityNumber q) ∧
    priorityNumber p p = 0 ∧ priorityNumber q q = 0 ∧
    leastNumber p newC.{u} = 0 ∧ 0 < leastNumber p newD.{u} ∧
    leastNumber q newD.{u} = 0 ∧ 0 < leastNumber q newC.{u} ∧
    IsWellOrder (Def twoSet.{u}) (exampleOrder p) ∧
    IsWellOrder (Def twoSet.{u}) (exampleOrder q) ∧
    exampleOrder p newC.{u} newD.{u} ∧ exampleOrder q newD.{u} newC.{u} ∧
    (∀ (x y : Def twoSet.{u}), x.val ∈ twoSet.{u} → y.val ∉ twoSet.{u} →
      exampleOrder p x y ∧ exampleOrder q x y) ∧
    (∀ (x y : Def twoSet.{u}), x.val ∈ twoSet.{u} → y.val ∈ twoSet.{u} →
      (exampleOrder p x y ↔ exampleOrder q x y)) := by
  dsimp only
  let p := syntaxOf nonemptyCode.{u}
  let q := syntaxOf (trueCode twoSet.{u})
  have hpc : leastNumber p newC.{u} = 0 := least_of_priority _ _ nonempty_code_value
  have hpd : 0 < leastNumber p newD.{u} := least_positive_of_not nonemptyCode.{u} rfl newD.{u} (by
    change definedSubset twoSet.{u} nonemptyCode.{u} ≠ twoSet.{u}
    rw [nonempty_code_value]
    exact c_ne_d)
  have hqd : leastNumber q newD.{u} = 0 := least_of_priority _ _ (true_code_value _)
  have hqc : 0 < leastNumber q newC.{u} := least_positive_of_not (trueCode _) rfl newC.{u} (by
    change definedSubset twoSet.{u} (trueCode twoSet.{u}) ≠ otherNew.{u}
    rw [true_code_value]
    exact Ne.symm c_ne_d)
  refine ⟨?_,c_ne_d,nonempty_code_value,true_code_value _,
    priorityNumber_injective p,priorityNumber_injective q,priorityNumber_zero p,
    priorityNumber_zero q,hpc,hpd,hqd,hqc,example_wellorder p (by omega),
    example_wellorder q (by omega),?_,?_,?_,?_⟩
  · intro x
    have he : (3 : Ordinal.{u}) = succ 2 := by norm_num [Order.succ_eq_add_one]
    rw [he,constructible_succ,two_and_three_layers.1]
    exact exactly_new _
  · change exampleOrder p newC.{u} newD.{u}
    obtain ⟨c,_,hc⟩ := (leastNumber_spec p newC.{u}).1
    obtain ⟨d,_,hd⟩ := (leastNumber_spec p newD.{u}).1
    apply (new_order_by_number p _ _ c_not_old d_not_old c d hc hd).mpr
    rw [hc,hd,hpc]
    exact hpd
  · change exampleOrder q newD.{u} newC.{u}
    obtain ⟨d,_,hd⟩ := (leastNumber_spec q newD.{u}).1
    obtain ⟨c,_,hc⟩ := (leastNumber_spec q newC.{u}).1
    apply (new_order_by_number q _ _ d_not_old c_not_old d c hd hc).mpr
    rw [hd,hc,hqd]
    exact hqc
  · intro x y hx hy
    constructor
    · change exampleOrder p x y
      unfold exampleOrder
      rw [new_key _ _ hy]
      have h := old_key p x hx
      omega
    · change exampleOrder q x y
      unfold exampleOrder
      rw [new_key _ _ hy]
      have h := old_key q x hx
      omega
  · intro x y hx hy
    classical
    unfold exampleOrder
    simp [exampleKey,hx,hy]


/-- Formula-labelled finite ordered trees, exactly as permitted in the
source exercise (no numerical numbering is needed). -/
inductive FormulaTree where
  | node : Ordinal.{u} → SyntaxCode → List FormulaTree → FormulaTree

/-- A decoding witness assigns the genuine Def code to each node. The
parameter values are exactly its ordered children's decoded values, and
newness ensures the displayed layer is its true first birth predecessor. -/
inductive TreeEvaluates : FormulaTree.{u} → ZFSet.{u} → Prop where
  | node (β : Ordinal.{u}) (c : DefCode (constructible β))
      (children : Fin c.1 → FormulaTree.{u})
      (fresh : definedSubset (constructible β) c ∉ constructible β)
      (readChildren : ∀ i, TreeEvaluates (children i) (c.2.2 i).val) :
      TreeEvaluates (.node β ⟨c.1,c.2.1⟩ (List.ofFn children))
        (definedSubset (constructible β) c)

private theorem invert_tree {t : FormulaTree.{u}} {x : ZFSet.{u}}
    (h : TreeEvaluates t x) :
    ∃ β : Ordinal.{u}, ∃ c : DefCode (constructible β),
      ∃ kids : Fin c.1 → FormulaTree.{u},
      t = .node β ⟨c.1,c.2.1⟩ (List.ofFn kids) ∧
      x = definedSubset (constructible β) c ∧
      ∀ i, TreeEvaluates (kids i) (c.2.2 i).val := by
  cases h with
  | node β c kids fresh readKids =>
    exact ⟨β,c,kids,rfl,rfl,readKids⟩

/-- Reading a legal formula-labelled tree determines its value. -/
theorem tree_read_unique {t : FormulaTree.{u}} {x y : ZFSet.{u}}
    (hx : TreeEvaluates t x) (hy : TreeEvaluates t y) : x = y := by
  induction hx generalizing y with
  | node β c kids fresh readKids ih =>
    obtain ⟨γ,d,other,ht,hy,hr⟩ := invert_tree hy
    obtain ⟨hβ,hsyn,hkids⟩ := FormulaTree.node.inj ht
    subst γ
    obtain ⟨n,f,s⟩ := c
    obtain ⟨m,g,r⟩ := d
    have hn : n = m := congrArg Sigma.fst hsyn
    subst m
    have hf : f = g := eq_of_heq (Sigma.mk.inj hsyn).2
    subst g
    have hk : kids = other := List.ofFn_inj.mp hkids
    subst other
    have he : s = r := by
      funext i
      apply Subtype.ext
      exact ih i (hr i)
    subst r
    exact hy.symm

def leafTrue : FormulaTree.{u} := .node 1 ⟨0,.equal 0 0⟩ []
def singletonTree : FormulaTree.{u} := .node 2 ⟨1,.equal 0 1⟩ [leafTrue]
def fullTree : FormulaTree.{u} := .node 2 ⟨0,.equal 0 0⟩ []

private theorem one_layer : constructible (1 : Ordinal.{u}) = oneSet := first_four_layers.2.1
private theorem two_layer : constructible (2 : Ordinal.{u}) = twoSet := two_and_three_layers.1

private theorem leaf_true_read : TreeEvaluates leafTrue.{u} oneSet := by
  let β : Ordinal.{u} := 1
  let c := trueCode (constructible β)
  have hval : definedSubset (constructible β) c = oneSet :=
    (true_code_value _).trans one_layer
  have hnew : definedSubset (constructible β) c ∉ constructible β :=
    (true_code_value _).symm ▸ ZFSet.mem_irrefl _
  let kids : Fin c.1 → FormulaTree.{u} := Fin.elim0
  have hr : ∀ i, TreeEvaluates (kids i) (c.2.2 i).val := fun i => Fin.elim0 i
  have h := TreeEvaluates.node β c kids hnew hr
  have ht : (FormulaTree.node β ⟨c.1,c.2.1⟩ (List.ofFn kids)) = leafTrue := by
    simp [β,c,kids,trueCode,leafTrue]
  exact ht ▸ hval ▸ h

private theorem singleton_read : TreeEvaluates singletonTree.{u} otherNew := by
  let β : Ordinal.{u} := 2
  let a : constructible β := ⟨oneSet,two_layer.symm ▸ one_in_two⟩
  let c := singletonCode (constructible β) a
  have hval : definedSubset (constructible β) c = otherNew := singleton_code_value _ _
  have hnew : definedSubset (constructible β) c ∉ constructible β := by
    rw [hval,show constructible β = twoSet from two_layer]
    exact c_not_old
  let kids : Fin c.1 → FormulaTree.{u} := fun _ => leafTrue
  have hr : ∀ i, TreeEvaluates (kids i) (c.2.2 i).val := fun _ => leaf_true_read
  have h := TreeEvaluates.node β c kids hnew hr
  have ht : (FormulaTree.node β ⟨c.1,c.2.1⟩ (List.ofFn kids)) = singletonTree := by
    simp [β,c,kids,singletonCode,singletonTree,List.ofFn_succ]
  exact ht ▸ hval ▸ h

private theorem full_read : TreeEvaluates fullTree.{u} twoSet := by
  let β : Ordinal.{u} := 2
  let c := trueCode (constructible β)
  have hval : definedSubset (constructible β) c = twoSet :=
    (true_code_value _).trans two_layer
  have hnew : definedSubset (constructible β) c ∉ constructible β :=
    (true_code_value _).symm ▸ ZFSet.mem_irrefl _
  let kids : Fin c.1 → FormulaTree.{u} := Fin.elim0
  have hr : ∀ i, TreeEvaluates (kids i) (c.2.2 i).val := fun i => Fin.elim0 i
  have h := TreeEvaluates.node β c kids hnew hr
  have ht : (FormulaTree.node β ⟨c.1,c.2.1⟩ (List.ofFn kids)) = fullTree := by
    simp [β,c,kids,trueCode,fullTree]
  exact ht ▸ hval ▸ h

/-- Math Workspace anchor: h-eb48ad7b3b871925
The two formula-labelled trees from the source actually decode to the
stated sets in L3, with the leaf read at L1 and first birth at L3. -/
theorem concrete_definition_trees :
    (∀ x : ZFSet.{u}, TreeEvaluates leafTrue x ↔ x = oneSet) ∧
    (∀ x : ZFSet.{u}, TreeEvaluates singletonTree x ↔ x = otherNew) ∧
    (∀ x : ZFSet.{u}, TreeEvaluates fullTree x ↔ x = twoSet) ∧
    otherNew.{u} ∈ constructible (3 : Ordinal.{u}) ∧
    twoSet.{u} ∈ constructible (3 : Ordinal.{u}) ∧
    otherNew.{u} ∉ constructible (2 : Ordinal.{u}) ∧
    twoSet.{u} ∉ constructible (2 : Ordinal.{u}) := by
  refine ⟨fun _ => ⟨fun h => tree_read_unique h leaf_true_read,fun h => h.symm ▸ leaf_true_read⟩,
    fun _ => ⟨fun h => tree_read_unique h singleton_read,fun h => h.symm ▸ singleton_read⟩,
    fun _ => ⟨fun h => tree_read_unique h full_read,fun h => h.symm ▸ full_read⟩,?_,?_,?_,?_⟩
  · rw [two_and_three_layers.2]
    simp only [ZFSet.mem_insert_iff,ZFSet.mem_singleton]
    exact Or.inr (Or.inr (Or.inl trivial))
  · rw [two_and_three_layers.2]
    simp only [ZFSet.mem_insert_iff,ZFSet.mem_singleton]
    exact Or.inr (Or.inr (Or.inr trivial))
  · rw [two_layer]
    exact c_not_old
  · rw [two_layer]
    exact d_not_old

end MathLibrary.Logic.ConstructibleOrderExamples
