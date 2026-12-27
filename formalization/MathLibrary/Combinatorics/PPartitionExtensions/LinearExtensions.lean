import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Fin.Basic

namespace MathLibrary.Combinatorics.PPartitionExtensions

variable {P A : Type*} {n : ℕ}

/-- The first component is the batch value. The label breaks ties between values. -/
def sorting_key (label : P ≃ Fin n) (f : P → A) (p : P) : A ×ₗ Fin n :=
  toLex (f p, label p)

/-- The keys are distinct because the labels are distinct. -/
theorem sorting_key_injective (label : P ≃ Fin n) (f : P → A) :
    Function.Injective (sorting_key label f) := by
  intro p q h
  exact label.injective (congrArg (fun k : A ×ₗ Fin n ↦ (ofLex k).2) h)

variable [LinearOrder A]

/-- The adjacent-value condition, with a strict step at each label descent. -/
def SequenceConditions (label : P ≃ Fin n) (w : Fin n ≃ P) (a : Fin n → A) : Prop :=
  ∀ i j, j.val = i.val + 1 → a i ≤ a j ∧ (label (w j) < label (w i) → a i < a j)

/-- For distinct elements, a strict key comparison is equivalent to a weak
value comparison with a strict inequality when the labels descend. -/
theorem sorting_key_lt_iff (label : P ≃ Fin n) (f : P → A) {p q : P} (hpq : p ≠ q) :
    sorting_key label f p < sorting_key label f q ↔
      f p ≤ f q ∧ (label q < label p → f p < f q) := by
  simp only [sorting_key, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (hlt | ⟨heq, hlabel⟩)
    · exact ⟨hlt.le, fun _ ↦ hlt⟩
    · exact ⟨heq.le, fun hdesc ↦ (not_lt_of_ge hlabel.le hdesc).elim⟩
  · rintro ⟨hle, hdesc⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · have hn : ¬ label q < label p := fun h ↦ (ne_of_lt (hdesc h)) heq
      exact Or.inr ⟨heq, lt_of_le_of_ne (le_of_not_gt hn) (fun h ↦ hpq (label.injective h))⟩

/-- Adjacent sequence conditions are exactly strict monotonicity of the keys in
the whole list. The finite-order lemma composes the adjacent comparisons. -/
theorem sequence_conditions_iff_strict_keys (label : P ≃ Fin n) (w : Fin n ≃ P) (f : P → A) :
    SequenceConditions label w (f ∘ w) ↔ StrictMono (fun i ↦ sorting_key label f (w i)) := by
  constructor
  · intro h
    cases n with
    | zero =>
      intro i
      exact Fin.elim0 i
    | succ n =>
      refine Fin.strictMono_iff_lt_succ.mpr (fun i ↦ ?_)
      have hne : w i.castSucc ≠ w i.succ := fun heq ↦
        (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne (w.injective heq)
      exact (sorting_key_lt_iff label f hne).mpr (h i.castSucc i.succ rfl)
  · intro h i j hij
    have hpos : i < j := by
      change i.val < j.val
      omega
    exact (sorting_key_lt_iff label f (fun heq ↦ hpos.ne (w.injective heq))).mp (h hpos)

/-- Use the standard increasing enumeration of the finite ordered set of keys. -/
noncomputable def ordered_keys (label : P ≃ Fin n) (f : P → A) :
    Fin n ≃o Set.range (sorting_key label f) := by
  let e := Equiv.ofInjective _ (sorting_key_injective label f)
  let enumeration := label.symm.trans e
  letI := Fintype.ofEquiv (Fin n) enumeration
  have hcard : Fintype.card (Set.range (sorting_key label f)) = n :=
    (Fintype.card_congr enumeration.symm).trans (Fintype.card_fin n)
  exact Fintype.orderIsoFinOfCardEq _ hcard

/-- The stable ordering of the elements by their value and then by their label. -/
noncomputable def stable_order (label : P ≃ Fin n) (f : P → A) : Fin n ≃ P :=
  (ordered_keys label f).toEquiv.trans (Equiv.ofInjective _ (sorting_key_injective label f)).symm

/-- The keys of the stable ordering increase strictly. -/
theorem stable_order_strict_keys (label : P ≃ Fin n) (f : P → A) :
    StrictMono (fun i ↦ sorting_key label f (stable_order label f i)) := by
  have h (i : Fin n) : sorting_key label f (stable_order label f i) = (ordered_keys label f i).val :=
    congrArg Subtype.val ((Equiv.ofInjective _ (sorting_key_injective label f)).apply_symm_apply _)
  intro i j hij
  change sorting_key label f (stable_order label f i) <
    sorting_key label f (stable_order label f j)
  rw [h, h]
  exact (ordered_keys label f).strictMono hij

/-- Any increasing listing of these keys is the stable ordering. -/
theorem eq_stable_order_of_sequence_conditions (label : P ≃ Fin n) (w : Fin n ≃ P) (f : P → A)
    (h : SequenceConditions label w (f ∘ w)) : w = stable_order label f := by
  let e := OrderEmbedding.ofStrictMono (fun i ↦ sorting_key label f (w i))
    ((sequence_conditions_iff_strict_keys label w f).mp h)
  let g := OrderEmbedding.ofStrictMono (fun i ↦ sorting_key label f (stable_order label f i))
    (stable_order_strict_keys label f)
  have hrange (v : Fin n ≃ P) :
      Set.range (fun i ↦ sorting_key label f (v i)) = Set.range (sorting_key label f) := by
    ext k
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨v.symm p, congrArg (sorting_key label f) (v.apply_symm_apply p)⟩
  have he : e = g := OrderEmbedding.range_eq_iff.mp
    ((hrange w).trans (hrange (stable_order label f)).symm)
  apply Equiv.ext
  intro i
  exact sorting_key_injective label f (DFunLike.congr_fun he i)

variable [PartialOrder P]

/-- Each comparable pair has weakly increasing values, with strictness when the
lower element has the larger label. -/
def IsPPartition (label : P ≃ Fin n) (f : P → A) : Prop :=
  ∀ ⦃p q⦄, p < q → f p ≤ f q ∧ (label q < label p → f p < f q)

/-- Each element appears once, and a smaller element of the poset occurs earlier. -/
def IsExtension (w : Fin n ≃ P) : Prop :=
  ∀ ⦃p q⦄, p < q → w.symm p < w.symm q

/-- The strict key comparison for every comparable pair makes sorting a linear
extension. The sorted keys also satisfy all adjacent conditions. -/
theorem stable_order_extension_and_conditions (label : P ≃ Fin n) {f : P → A}
    (h : IsPPartition label f) :
    IsExtension (stable_order label f) ∧ SequenceConditions label (stable_order label f)
      (f ∘ stable_order label f) := by
  have hs := stable_order_strict_keys label f
  refine ⟨?_, (sequence_conditions_iff_strict_keys label _ f).mpr hs⟩
  intro p q hpq
  apply hs.lt_iff_lt.mp
  simpa only [Equiv.apply_symm_apply] using (sorting_key_lt_iff label f hpq.ne).mpr (h hpq)

/-- Adjacent conditions on an extension imply the required comparison for
every comparable pair, through strict monotonicity of the keys. -/
theorem p_partition_of_extension_conditions (label : P ≃ Fin n) (w : Fin n ≃ P) (f : P → A)
    (hw : IsExtension w) (hf : SequenceConditions label w (f ∘ w)) : IsPPartition label f := by
  intro p q hpq
  apply (sorting_key_lt_iff label f hpq.ne).mp
  have h := (sequence_conditions_iff_strict_keys label w f).mp hf (hw hpq)
  simpa only [Equiv.apply_symm_apply] using h

/-- Each partition belongs to exactly one extension class, and any member of an
extension class is a partition. -/
theorem p_partition_iff_exists_unique_extension (label : P ≃ Fin n) (f : P → A) :
    IsPPartition label f ↔
      ∃! w : Fin n ≃ P, IsExtension w ∧ SequenceConditions label w (f ∘ w) := by
  constructor
  · intro h
    exact ⟨stable_order label f, stable_order_extension_and_conditions label h,
      fun w hw ↦ eq_stable_order_of_sequence_conditions label w f hw.2⟩
  · rintro ⟨w, hw, _⟩
    exact p_partition_of_extension_conditions label w f hw.1 hw.2

/-- The assignments satisfying the poset inequalities. -/
abbrev PPartitions (label : P ≃ Fin n) (B : Type*) [LinearOrder B] :=
  {f : P → B // IsPPartition label f}

/-- The disjoint union of the assignment classes indexed by extensions. -/
abbrev ExtensionAssignments (label : P ≃ Fin n) (B : Type*) [LinearOrder B] :=
  Σ w : {w : Fin n ≃ P // IsExtension w},
    {f : P → B // SequenceConditions label w.val (f ∘ w.val)}

/-- The same classes in the coordinates of their extensions. -/
abbrev ExtensionSequences (label : P ≃ Fin n) (B : Type*) [LinearOrder B] :=
  Σ w : {w : Fin n ≃ P // IsExtension w},
    {a : Fin n → B // SequenceConditions label w.val a}

/-- Stable sorting assembles the assignment classes into a disjoint union.
The inverse simply retains the original assignment. -/
noncomputable def partition_class_equiv (label : P ≃ Fin n) :
    PPartitions label A ≃ ExtensionAssignments label A := by
  let back (x : ExtensionAssignments label A) : PPartitions label A :=
    ⟨x.2.val, p_partition_of_extension_conditions label x.1.val x.2.val
      x.1.property x.2.property⟩
  have hback : Function.Injective back := by
    rintro ⟨w, f⟩ ⟨v, g⟩ h
    have hfg : f.val = g.val := congrArg Subtype.val h
    have hw := eq_stable_order_of_sequence_conditions label w.val f.val f.property
    have hv := eq_stable_order_of_sequence_conditions label v.val g.val g.property
    rw [← hfg] at hv
    have hwv : w = v := Subtype.ext (hw.trans hv.symm)
    subst v
    exact congrArg (Sigma.mk w) (Subtype.ext hfg)
  refine
    { toFun := fun f ↦
        let h := stable_order_extension_and_conditions label f.property
        ⟨⟨stable_order label f.val, h.1⟩, ⟨f.val, h.2⟩⟩
      invFun := back
      left_inv := fun f ↦ Subtype.ext rfl
      right_inv := ?_ }
  intro x
  apply hback
  exact Subtype.ext rfl

/-- Evaluation along a fixed extension and evaluation at the inverse positions
are inverse operations. -/
def assignment_sequence_equiv (label : P ≃ Fin n) (w : Fin n ≃ P) :
    {f : P → A // SequenceConditions label w (f ∘ w)} ≃
      {a : Fin n → A // SequenceConditions label w a} where
  toFun f := ⟨f.val ∘ w, f.property⟩
  invFun a := ⟨a.val ∘ w.symm, by
    have h : (a.val ∘ w.symm) ∘ w = a.val := by
      funext i
      exact congrArg a.val (w.symm_apply_apply i)
    rw [h]
    exact a.property⟩
  left_inv f := Subtype.ext (funext fun p ↦ congrArg f.val (w.apply_symm_apply p))
  right_inv a := Subtype.ext (funext fun i ↦ congrArg a.val (w.symm_apply_apply i))

/-- The sequence form of the decomposition, with a two-sided inverse. -/
noncomputable def partition_extension_equiv (label : P ≃ Fin n) :
    PPartitions label A ≃ ExtensionSequences label A :=
  (partition_class_equiv label).trans
    (Equiv.sigmaCongrRight (fun w ↦ assignment_sequence_equiv label w.val))

/-- The equivalence chooses the stable order and reads values in that order. -/
theorem partition_extension_equiv_apply (label : P ≃ Fin n) (f : PPartitions label A) :
    ((partition_extension_equiv label f).1.val = stable_order label f.val) ∧
      ((partition_extension_equiv label f).2.val = f.val ∘ stable_order label f.val) :=
  ⟨rfl, rfl⟩

/-- An entry of an extension sequence recovers the assignment to the element
at the corresponding position. -/
theorem partition_extension_equiv_symm_apply (label : P ≃ Fin n)
    (x : ExtensionSequences label A) (p : P) :
    ((partition_extension_equiv label).symm x).val p = x.2.val (x.1.val.symm p) :=
  rfl

/-- The set of positive integers, for the unbounded batch convention. -/
abbrev PositiveBatch := {k : ℕ // 1 ≤ k}

/-- The set of admissible batches with a finite upper bound. -/
abbrev BoundedBatch (m : ℕ) := {k : ℕ // 1 ≤ k ∧ k ≤ m}

/-- A nonempty poset has no assignments or extension sequences at bound zero. -/
theorem zero_bound_isEmpty (label : P ≃ Fin n) [Nonempty P] :
    IsEmpty (PPartitions label (BoundedBatch 0)) ∧
      IsEmpty (ExtensionSequences label (BoundedBatch 0)) := by
  have hempty : IsEmpty (PPartitions label (BoundedBatch 0)) := ⟨fun f ↦ by
    have p := Classical.choice (inferInstance : Nonempty P)
    have h := (f.val p).property
    omega⟩
  exact ⟨hempty, ⟨fun x ↦ hempty.false ((partition_extension_equiv label).symm x)⟩⟩

/-- For the empty poset the assignment, extension, and listed sequence are all
unique. This applies with bound zero as well. -/
theorem empty_poset_unique (label : P ≃ Fin n) [IsEmpty P] :
    (∃! f : P → A, IsPPartition label f) ∧ (∃! w : Fin n ≃ P, IsExtension w) ∧
      Nonempty (Unique (ExtensionSequences label A)) := by
  let f : P → A := fun p ↦ isEmptyElim p
  have h : IsPPartition label f := fun {p} ↦ isEmptyElim p
  have huniq (g : P → A) : g = f := funext fun p ↦ isEmptyElim p
  refine ⟨⟨f, h, fun g _ ↦ huniq g⟩,
    ⟨stable_order label f, (stable_order_extension_and_conditions label h).1,
      fun v _ ↦ Equiv.ext (fun i ↦ isEmptyElim (v i))⟩, ?_⟩
  let e : PPartitions label A ≃ ExtensionSequences label A := partition_extension_equiv label
  exact ⟨{
    default := e ⟨f, h⟩
    uniq := fun x ↦ e.symm.injective (Subtype.ext (huniq (e.symm x).val))
  }⟩

end MathLibrary.Combinatorics.PPartitionExtensions
