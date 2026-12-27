import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin

/-!
# Partition probes and their semilattice of fibers

The first three partition identities are sufficient to construct the actual
quotient semilattice. The original positive-arity operations and the last two
identities will then recover the semilattice system.
-/
namespace MathLibrary.UniversalAlgebra

/-- P1–P3: an idempotent associative operation with interchangeable tail factors. -/
structure PartitionProbe (A : Type*) where
  mul : A → A → A
  idem : ∀ a, mul a a = a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  tail_comm : ∀ a b c, mul a (mul b c) = mul a (mul c b)

namespace PartitionProbe

variable {A : Type*} (P : PartitionProbe A)

/-- The two absorption conditions defining the fiber relation. -/
def same_fiber (a b : A) : Prop := P.mul a b = a ∧ P.mul b a = b

theorem same_fiber_refl (a : A) : P.same_fiber a a :=
  ⟨P.idem a, P.idem a⟩

theorem same_fiber_symm {a b : A} (h : P.same_fiber a b) :
    P.same_fiber b a := ⟨h.2, h.1⟩

theorem same_fiber_trans {a b c : A} (h : P.same_fiber a b)
    (k : P.same_fiber b c) : P.same_fiber a c := by
  constructor
  · calc
      P.mul a c = P.mul (P.mul a b) c := by rw [h.1]
      _ = P.mul a (P.mul b c) := P.assoc a b c
      _ = a := by rw [k.1, h.1]
  · calc
      P.mul c a = P.mul (P.mul c b) a := by rw [k.2]
      _ = P.mul c (P.mul b a) := P.assoc c b a
      _ = c := by rw [h.2, k.2]

/-- Math Workspace anchor: h-e7784bfca50b1132 同层吸收定义实际等价关系。 -/
def fiber_setoid : Setoid A where
  r := P.same_fiber
  iseqv := ⟨P.same_fiber_refl, (fun h => P.same_fiber_symm h),
    (fun h k => P.same_fiber_trans h k)⟩

private theorem mul_mul_swap (a b c d : A) :
    P.mul (P.mul a b) (P.mul c d) = P.mul (P.mul a c) (P.mul b d) := by
  calc
    P.mul (P.mul a b) (P.mul c d) = P.mul (P.mul (P.mul a b) c) d :=
      (P.assoc (P.mul a b) c d).symm
    _ = P.mul (P.mul a (P.mul b c)) d := by rw [P.assoc a b c]
    _ = P.mul (P.mul a (P.mul c b)) d := by rw [P.tail_comm a b c]
    _ = P.mul (P.mul (P.mul a c) b) d := by rw [P.assoc a c b]
    _ = P.mul (P.mul a c) (P.mul b d) := P.assoc (P.mul a c) b d

/-- Math Workspace anchor: h-e7784bfca50b1132 纤维关系是探针同余。 -/
theorem same_fiber_mul {a a' b b' : A}
    (h : P.same_fiber a a') (k : P.same_fiber b b') :
    P.same_fiber (P.mul a b) (P.mul a' b') := by
  constructor
  · rw [P.mul_mul_swap, h.1, k.1]
  · rw [P.mul_mul_swap, h.2, k.2]

theorem same_fiber_mul_comm (a b : A) :
    P.same_fiber (P.mul a b) (P.mul b a) := by
  have hab : P.mul (P.mul a b) (P.mul b a) = P.mul a b := by
    calc
      P.mul (P.mul a b) (P.mul b a) = P.mul (P.mul a b) (P.mul a b) := by
        rw [P.tail_comm (P.mul a b) b a]
      _ = P.mul a b := P.idem _
  have hba : P.mul (P.mul b a) (P.mul a b) = P.mul b a := by
    calc
      P.mul (P.mul b a) (P.mul a b) = P.mul (P.mul b a) (P.mul b a) := by
        rw [P.tail_comm (P.mul b a) a b]
      _ = P.mul b a := P.idem _
  exact ⟨hab, hba⟩

/-- The index set is the actual quotient of the carrier by the fiber relation. -/
def FiberIndex := Quotient P.fiber_setoid

def class_of (a : A) : P.FiberIndex := Quotient.mk P.fiber_setoid a

theorem class_eq_iff {a b : A} : P.class_of a = P.class_of b ↔ P.same_fiber a b :=
  Quotient.eq

theorem class_surjective : Function.Surjective P.class_of := by
  intro i
  refine Quotient.inductionOn i ?_
  intro a
  exact ⟨a, rfl⟩

def index_join (i j : P.FiberIndex) : P.FiberIndex :=
  Quotient.liftOn₂ i j (fun a b => P.class_of (P.mul a b))
    (fun _ _ _ _ h k => Quotient.sound (P.same_fiber_mul h k))

@[simp] theorem index_join_class (a b : A) :
    P.index_join (P.class_of a) (P.class_of b) = P.class_of (P.mul a b) := rfl

private theorem index_join_comm (i j : P.FiberIndex) :
    P.index_join i j = P.index_join j i := by
  induction i using Quotient.inductionOn with
  | _ a =>
    induction j using Quotient.inductionOn with
    | _ b =>
      exact Quotient.sound (P.same_fiber_mul_comm a b)

private theorem index_join_assoc (i j k : P.FiberIndex) :
    P.index_join (P.index_join i j) k = P.index_join i (P.index_join j k) := by
  induction i using Quotient.inductionOn with
  | _ a =>
    induction j using Quotient.inductionOn with
    | _ b =>
      induction k using Quotient.inductionOn with
      | _ c =>
        exact congrArg P.class_of (P.assoc a b c)

private theorem index_join_idem (i : P.FiberIndex) :
    P.index_join i i = i := by
  induction i using Quotient.inductionOn with
  | _ a =>
    exact congrArg P.class_of (P.idem a)

/-- Math Workspace anchor: h-e7784bfca50b1132 实际商集的并半格实例。 -/
instance fiber_index_semilattice : SemilatticeSup P.FiberIndex :=
  letI : Max P.FiberIndex := ⟨P.index_join⟩
  SemilatticeSup.mk' P.index_join_comm P.index_join_assoc P.index_join_idem

/-- Math Workspace anchor: h-e7784bfca50b1132 商并由探针乘法诱导。 -/
theorem class_mul (a b : A) :
    P.class_of (P.mul a b) = P.class_of a ⊔ P.class_of b := rfl

/-- The product of a nonempty tuple in its given order. -/
def positive_product : (n : Nat) → (Fin (n + 1) → A) → A
  | 0, x => x 0
  | n + 1, x => P.mul (x 0) (positive_product n (fun i => x i.succ))

def tuple_join {n : Nat} (x : Fin (n + 1) → A) : P.FiberIndex :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => P.class_of (x i))

theorem input_le_join {n : Nat} (x : Fin (n + 1) → A) (i : Fin (n + 1)) :
    P.class_of (x i) ≤ P.tuple_join x :=
  Finset.le_sup' (fun i => P.class_of (x i)) (Finset.mem_univ i)

theorem tuple_join_le {n : Nat} (x : Fin (n + 1) → A) (j : P.FiberIndex)
    (h : ∀ i, P.class_of (x i) ≤ j) : P.tuple_join x ≤ j :=
  Finset.sup'_le _ _ (fun i _ => h i)

private theorem product_upper : ∀ (n : Nat) (x : Fin (n + 1) → A) (i : Fin (n + 1)),
    P.class_of (x i) ≤ P.class_of (P.positive_product n x) := by
  intro n
  induction n with
  | zero =>
    intro x i
    have hi : i = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    subst i
    exact le_rfl
  | succ n ih =>
    intro x i
    rw [positive_product, P.class_mul]
    refine Fin.cases ?_ (fun k => ?_) i
    · exact le_sup_left
    · exact (ih (fun l => x l.succ) k).trans le_sup_right

private theorem product_le : ∀ (n : Nat) (x : Fin (n + 1) → A) (j : P.FiberIndex),
    (∀ i, P.class_of (x i) ≤ j) → P.class_of (P.positive_product n x) ≤ j := by
  intro n
  induction n with
  | zero =>
    intro x j h
    exact h 0
  | succ n ih =>
    intro x j h
    rw [positive_product, P.class_mul]
    exact sup_le (h 0) (ih (fun i => x i.succ) j (fun i => h i.succ))

/-- The class of the nonempty product is precisely the join of the input classes. -/
theorem class_positive_product {n : Nat} (x : Fin (n + 1) → A) :
    P.class_of (P.positive_product n x) = P.tuple_join x := by
  exact le_antisymm (P.product_le n x _ (P.input_le_join x))
    (P.tuple_join_le x _ (P.product_upper n x))

/-- The actual fiber over an index. -/
def Fiber (i : P.FiberIndex) := {a : A // P.class_of a = i}

theorem fiber_nonempty (i : P.FiberIndex) : Nonempty (P.Fiber i) := by
  obtain ⟨a, ha⟩ := P.class_surjective i
  exact ⟨⟨a, ha⟩⟩

theorem fiber_absorption {i : P.FiberIndex} (a b : P.Fiber i) :
    P.mul a.val b.val = a.val :=
  (P.class_eq_iff.mp (a.property.trans b.property.symm)).1

theorem same_fiber_right_independent {b b' : A} (h : P.same_fiber b b') (a : A) :
    P.mul a b = P.mul a b' := by
  calc
    P.mul a b = P.mul a (P.mul b b') := by rw [h.1]
    _ = P.mul a (P.mul b' b) := P.tail_comm a b b'
    _ = P.mul a b' := by rw [h.2]

noncomputable def representative (i : P.FiberIndex) : P.Fiber i :=
  Classical.choice (P.fiber_nonempty i)

/-- Math Workspace anchor: h-97fb5a70989c586f 沿并半格偏序进行纤维转运。 -/
noncomputable def transport {i j : P.FiberIndex} (h : i ≤ j)
    (a : P.Fiber i) : P.Fiber j :=
  ⟨P.mul a.val (P.representative j).val, by
    rw [P.class_mul, a.property, (P.representative j).property, sup_eq_right.mpr h]⟩

/-- Math Workspace anchor: h-97fb5a70989c586f 转运结果与目标代表无关。 -/
theorem transport_val {i j : P.FiberIndex} (h : i ≤ j)
    (a : P.Fiber i) (b : P.Fiber j) :
    (P.transport h a).val = P.mul a.val b.val := by
  exact P.same_fiber_right_independent
    (P.class_eq_iff.mp ((P.representative j).property.trans b.property.symm)) a.val

/-- Math Workspace anchor: h-97fb5a70989c586f 同纤维的转运为恒等。 -/
theorem transport_id {i : P.FiberIndex} (a : P.Fiber i) :
    P.transport le_rfl a = a := by
  apply Subtype.ext
  rw [P.transport_val le_rfl a a, P.idem]

/-- Math Workspace anchor: h-97fb5a70989c586f 转运映射满足复合律。 -/
theorem transport_comp {i j k : P.FiberIndex} (h : i ≤ j) (h' : j ≤ k)
    (a : P.Fiber i) :
    P.transport h' (P.transport h a) = P.transport (h.trans h') a := by
  let b := P.representative j
  let c := P.representative k
  let d : P.Fiber k := ⟨P.mul b.val c.val, by
    rw [P.class_mul, b.property, c.property, sup_eq_right.mpr h']⟩
  apply Subtype.ext
  rw [P.transport_val h' _ c, P.transport_val h a b,
    P.transport_val (h.trans h') a d, P.assoc]

/-- Math Workspace anchor: h-97fb5a70989c586f 纤维不交并与原载体的自然双射。 -/
def fiber_sum_equiv : (Σ i : P.FiberIndex, P.Fiber i) ≃ A where
  toFun a := a.2.val
  invFun a := ⟨P.class_of a, ⟨a, rfl⟩⟩
  left_inv a := by
    rcases a with ⟨i, a, ha⟩
    cases ha
    rfl
  right_inv _ := rfl

end PartitionProbe

/-- A positive-arity original signature with P4 and P5.  The arity of symbol
s is arity s + 1; P5 is written with its equal, right-associated product. -/
structure PartitionedOperations {A : Type*} (P : PartitionProbe A)
    (σ : Type*) (arity : σ → Nat) where
  op : (s : σ) → (Fin (arity s + 1) → A) → A
  push_op : ∀ s x b, P.mul (op s x) b = op s (fun i => P.mul (x i) b)
  op_tail : ∀ s x b, P.mul b (op s x) = P.mul b (P.positive_product (arity s) x)

namespace PartitionedOperations

variable {A σ : Type*} {P : PartitionProbe A} {arity : σ → Nat}
  (O : PartitionedOperations P σ arity)

/-- Math Workspace anchor: h-b7c3d9de4b61ce63 原运算结果的指标是输入指标的非空有限并。 -/
theorem op_class (s : σ) (x : Fin (arity s + 1) → A) :
    P.class_of (O.op s x) = P.tuple_join x := by
  rw [← P.class_positive_product x]
  apply P.class_eq_iff.mpr
  constructor
  · rw [← O.op_tail s x (O.op s x), P.idem]
  · rw [O.op_tail, P.idem]

/-- Math Workspace anchor: h-b7c3d9de4b61ce63 每条纤维对原运算封闭。 -/
theorem op_closed (i : P.FiberIndex) (s : σ) (x : Fin (arity s + 1) → P.Fiber i) :
    P.class_of (O.op s (fun a => (x a).val)) = i := by
  rw [O.op_class]
  apply le_antisymm
  · exact P.tuple_join_le _ i (fun a => le_of_eq (x a).property)
  · calc
      i = P.class_of (x 0).val := (x 0).property.symm
      _ ≤ P.tuple_join (fun a => (x a).val) := P.input_le_join _ 0

/-- Restriction of an original operation to one fiber. -/
def fiber_op (i : P.FiberIndex) (s : σ) (x : Fin (arity s + 1) → P.Fiber i) :
    P.Fiber i :=
  ⟨O.op s (fun a => (x a).val), O.op_closed i s x⟩

/-- Math Workspace anchor: h-b7c3d9de4b61ce63 原签名运算保持纤维同余。 -/
theorem op_preserves_fiber {s : σ} {x y : Fin (arity s + 1) → A}
    (h : ∀ a, P.same_fiber (x a) (y a)) : P.same_fiber (O.op s x) (O.op s y) := by
  apply P.class_eq_iff.mp
  rw [O.op_class, O.op_class]
  unfold PartitionProbe.tuple_join
  apply Finset.sup'_congr _ rfl
  intro a _
  exact P.class_eq_iff.mpr (h a)

/-- Math Workspace anchor: h-97fb5a70989c586f 转运保持所有原签名运算。 -/
theorem transport_hom {i j : P.FiberIndex} (h : i ≤ j) (s : σ)
    (x : Fin (arity s + 1) → P.Fiber i) :
    P.transport h (O.fiber_op i s x) = O.fiber_op j s (fun k => P.transport h (x k)) := by
  apply Subtype.ext
  let b := P.representative j
  rw [P.transport_val h _ b]
  change P.mul (O.op s (fun k => (x k).val)) b.val =
    O.op s (fun k => (P.transport h (x k)).val)
  simp_rw [P.transport_val h _ b, O.push_op]

/-- The join of the input indices in the disjoint union. -/
def sum_index (s : σ) (x : Fin (arity s + 1) → Σ i : P.FiberIndex, P.Fiber i) :
    P.FiberIndex :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun k => (x k).1)

theorem input_le_sum_index (s : σ)
    (x : Fin (arity s + 1) → Σ i : P.FiberIndex, P.Fiber i) (k : Fin (arity s + 1)) :
    (x k).1 ≤ sum_index s x :=
  Finset.le_sup' (fun k => (x k).1) (Finset.mem_univ k)

/-- The sum evaluates operations after transporting all input elements from
their given fibers to their common join. -/
noncomputable def sum_op (s : σ) (x : Fin (arity s + 1) → Σ i : P.FiberIndex, P.Fiber i) :
    Σ i : P.FiberIndex, P.Fiber i :=
  ⟨sum_index s x, O.fiber_op (sum_index s x) s
    (fun k => P.transport (input_le_sum_index s x k) (x k).2)⟩

theorem class_tuple_eq_sum_index (s : σ)
    (x : Fin (arity s + 1) → Σ i : P.FiberIndex, P.Fiber i) :
    P.tuple_join (fun k => (x k).2.val) = sum_index s x := by
  unfold PartitionProbe.tuple_join sum_index
  apply Finset.sup'_congr _ rfl
  intro k _
  exact (x k).2.property

/-- Math Workspace anchor: h-97fb5a70989c586f 半格系统的 Płonka 和与原代数同构。 -/
theorem fiber_sum_equiv_hom (s : σ)
    (x : Fin (arity s + 1) → Σ i : P.FiberIndex, P.Fiber i) :
    P.fiber_sum_equiv (O.sum_op s x) =
      O.op s (fun k => P.fiber_sum_equiv (x k)) := by
  let b := P.representative (sum_index s x)
  change O.op s (fun k => (P.transport (input_le_sum_index s x k) (x k).2).val) =
    O.op s (fun k => (x k).2.val)
  simp_rw [P.transport_val _ _ b]
  rw [← O.push_op]
  exact P.fiber_absorption
    ⟨O.op s (fun k => (x k).2.val), (O.op_class s _).trans (class_tuple_eq_sum_index s x)⟩ b

/-- Math Workspace anchor: h-97fb5a70989c586f 教材逐点重构公式。 -/
theorem reconstruct (s : σ) (x : Fin (arity s + 1) → A) :
    (O.fiber_op (P.tuple_join x) s (fun k =>
      P.transport (P.input_le_join x k) ⟨x k, rfl⟩)).val = O.op s x :=
  O.fiber_sum_equiv_hom s (fun k => ⟨P.class_of (x k), ⟨x k, rfl⟩⟩)

end PartitionedOperations
end MathLibrary.UniversalAlgebra
