import MathLibrary.UniversalAlgebra.PlonkaRegularIdentities
import MathLibrary.UniversalAlgebra.PlonkaDecomposition

/-! The converse Płonka construction: the standard probe transports the first
element to the join of the two indices, and satisfies the actual five partition
identities of the earlier decomposition module. -/

namespace MathLibrary.UniversalAlgebra

universe v w z

variable {I : Type w} [SemilatticeSup I] {Ω : Type v} {arity : Ω → ℕ}
variable {A : I → Type z}

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_mul. -/
def standard_probe_mul (P : PlonkaSystem A arity) (a b : Σ i, A i) : Σ i, A i :=
  ⟨a.1 ⊔ b.1, P.transport le_sup_left a.2⟩

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_at. -/
theorem standard_probe_at (P : PlonkaSystem A arity) (a b : Σ i, A i)
    (j : I) (hj : a.1 ⊔ b.1 = j) (ha : a.1 ≤ j) :
    standard_probe_mul P a b = ⟨j, P.transport ha a.2⟩ := by
  subst j
  rfl

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_idem. -/
theorem standard_probe_idem (P : PlonkaSystem A arity) (a : Σ i, A i) :
    standard_probe_mul P a a = a := by
  rw [standard_probe_at P a a a.1 (sup_idem _) le_rfl, P.transport_id]

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_assoc. -/
theorem standard_probe_assoc (P : PlonkaSystem A arity) (a b c : Σ i, A i) :
    standard_probe_mul P (standard_probe_mul P a b) c =
      standard_probe_mul P a (standard_probe_mul P b c) := by
  let j := (a.1 ⊔ b.1) ⊔ c.1
  have ha : a.1 ≤ j := le_sup_left.trans le_sup_left
  have hbc : a.1 ⊔ (standard_probe_mul P b c).1 = j := (sup_assoc _ _ _).symm
  rw [standard_probe_at P (standard_probe_mul P a b) c j rfl le_sup_left,
    standard_probe_at P a (standard_probe_mul P b c) j hbc ha]
  change (⟨j, P.transport _ (P.transport le_sup_left a.2)⟩ : Σ i, A i) = ⟨j,P.transport ha a.2⟩
  rw [P.transport_comp]

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_right_index_congr. -/
theorem standard_probe_right_index_congr (P : PlonkaSystem A arity)
    (a b c : Σ i, A i) (h : b.1 = c.1) :
    standard_probe_mul P a b = standard_probe_mul P a c := by
  rw [standard_probe_at P a b (a.1 ⊔ c.1) (congrArg (fun i => a.1 ⊔ i) h) le_sup_left]
  rfl

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_tail_comm. -/
theorem standard_probe_tail_comm (P : PlonkaSystem A arity) (a b c : Σ i, A i) :
    standard_probe_mul P a (standard_probe_mul P b c) =
      standard_probe_mul P a (standard_probe_mul P c b) := by
  apply standard_probe_right_index_congr
  exact sup_comm _ _

/-- Math Workspace anchor: h-2eff300b96bad740 standard_partition_probe. -/
def standard_partition_probe (P : PlonkaSystem A arity) : PartitionProbe (Σ i, A i) where
  mul := standard_probe_mul P
  idem := standard_probe_idem P
  assoc := standard_probe_assoc P
  tail_comm := standard_probe_tail_comm P

/-- Math Workspace anchor: h-2eff300b96bad740 positive_join_singleton. -/
theorem positive_join_singleton (x : Fin 1 → I) : positive_join x = x 0 := by
  apply le_antisymm
  · apply positive_join_le
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      omega
    rw [hi]
  · exact input_le_positive_join x 0

/-- Math Workspace anchor: h-2eff300b96bad740 positive_join_head_tail. -/
theorem positive_join_head_tail {m : ℕ} (x : Fin (m+2) → I) :
    positive_join x = x 0 ⊔ positive_join (fun r : Fin (m+1) => x r.succ) := by
  apply le_antisymm
  · apply positive_join_le
    refine Fin.cases le_sup_left (fun r => ?_)
    exact (input_le_positive_join (fun r : Fin (m+1) => x r.succ) r).trans le_sup_right
  · apply sup_le
    · exact input_le_positive_join x 0
    · exact positive_join_le _ _ (fun r => input_le_positive_join x r.succ)

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_product_index. -/
theorem standard_probe_product_index (P : PlonkaSystem A arity) (m : ℕ)
    (x : Fin (m+1) → (Σ i,A i)) :
    ((standard_partition_probe P).positive_product m x).1 = positive_join (fun r => (x r).1) := by
  induction m with
  | zero => exact (positive_join_singleton (fun r => (x r).1)).symm
  | succ m ih =>
    change (x 0).1 ⊔ ((standard_partition_probe P).positive_product m (fun r => x r.succ)).1 = _
    rw [ih, positive_join_head_tail]

/-- Math Workspace anchor: h-2eff300b96bad740 positive_join_sup_const. -/
theorem positive_join_sup_const {m : ℕ} (x : Fin (m+1) → I) (b : I) :
    positive_join (fun r => x r ⊔ b) = positive_join x ⊔ b := by
  apply le_antisymm
  · exact positive_join_le _ _ (fun r => sup_le
      ((input_le_positive_join x r).trans le_sup_left) le_sup_right)
  · apply sup_le
    · exact positive_join_le _ _ (fun r => le_sup_left.trans
        (input_le_positive_join (fun r => x r ⊔ b) r))
    · exact le_sup_right.trans (input_le_positive_join (fun r => x r ⊔ b) 0)

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_push_op. -/
theorem standard_probe_push_op (P : PlonkaSystem A arity) (s : Ω)
    (x : Fin (arity s+1) → (Σ i,A i)) (b : Σ i,A i) :
    standard_probe_mul P (plonka_sum_op P s x) b =
      plonka_sum_op P s (fun r => standard_probe_mul P (x r) b) := by
  let k := positive_join (fun r => (x r).1)
  let j := k ⊔ b.1
  have hj : positive_join (fun r => (standard_probe_mul P (x r) b).1) = j :=
    positive_join_sup_const (fun r => (x r).1) b.1
  have hle (r : Fin (arity s+1)) : (standard_probe_mul P (x r) b).1 ≤ j :=
    sup_le_sup_right (input_le_positive_join (fun r => (x r).1) r) b.1
  rw [standard_probe_at P (plonka_sum_op P s x) b j rfl le_sup_left,
    plonka_sum_op_at P s _ j hj hle]
  change (⟨j, P.transport (show k ≤ j from le_sup_left) (P.ops k s (fun r =>
      P.transport (input_le_positive_join (fun r => (x r).1) r) (x r).2))⟩ : Σ i,A i) = _
  rw [P.transport_op]
  congr 1
  congr 1
  funext r
  change P.transport (show k ≤ j from le_sup_left)
    (P.transport (input_le_positive_join (fun r => (x r).1) r) (x r).2) =
      P.transport (hle r) (P.transport le_sup_left (x r).2)
  rw [P.transport_comp, P.transport_comp]

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_op_tail. -/
theorem standard_probe_op_tail (P : PlonkaSystem A arity) (s : Ω)
    (x : Fin (arity s+1) → (Σ i,A i)) (b : Σ i,A i) :
    standard_probe_mul P b (plonka_sum_op P s x) =
      standard_probe_mul P b ((standard_partition_probe P).positive_product (arity s) x) := by
  apply standard_probe_right_index_congr
  exact (standard_probe_product_index P _ x).symm

/-- Math Workspace anchor: h-2eff300b96bad740 standard_partitioned_operations. -/
def standard_partitioned_operations (P : PlonkaSystem A arity) :
    PartitionedOperations (standard_partition_probe P) Ω arity where
  op := plonka_sum_op P
  push_op := standard_probe_push_op P
  op_tail := standard_probe_op_tail P

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_recovers_transport. -/
theorem standard_probe_recovers_transport (P : PlonkaSystem A arity)
    {i j : I} (h : i ≤ j) (a : A i) (b : A j) :
    standard_probe_mul P ⟨i,a⟩ ⟨j,b⟩ = ⟨j, P.transport h a⟩ :=
  standard_probe_at P ⟨i,a⟩ ⟨j,b⟩ j (sup_eq_right.mpr h) h

/-- Math Workspace anchor: h-2eff300b96bad740 standard_probe_same_fiber_iff. -/
theorem standard_probe_same_fiber_iff (P : PlonkaSystem A arity)
    (a b : Σ i,A i) : (standard_partition_probe P).same_fiber a b ↔ a.1 = b.1 := by
  constructor
  · rintro ⟨hab,hba⟩
    have hi : a.1 ⊔ b.1 = a.1 := congrArg Sigma.fst hab
    have hj : b.1 ⊔ a.1 = b.1 := congrArg Sigma.fst hba
    exact le_antisymm (sup_eq_left.mp hj) (sup_eq_left.mp hi)
  · intro he
    rcases a with ⟨i,a⟩; rcases b with ⟨j,b⟩
    change i = j at he
    subst j
    constructor
    · change standard_probe_mul P ⟨i,a⟩ ⟨i,b⟩ = _
      rw [standard_probe_recovers_transport P le_rfl, P.transport_id]
    · change standard_probe_mul P ⟨i,b⟩ ⟨i,a⟩ = _
      rw [standard_probe_recovers_transport P le_rfl, P.transport_id]

/-- Math Workspace anchor: h-2eff300b96bad740 absorbing_two_variable_term_is_standard_probe. -/
theorem absorbing_two_variable_term_is_standard_probe (P : PlonkaSystem A arity)
    (t : PositiveTerm (Fin 2) arity) (hVar : t.varSet = Finset.univ)
    (hAbs : ∀ i (x : Fin 2 → A i), t.eval (P.ops i) x = x 0)
    (a b : Σ i,A i) :
    t.eval (plonka_sum_op P) (Fin.cases a (fun _ => b)) = standard_probe_mul P a b := by
  let x : Fin 2 → (Σ i,A i) := Fin.cases a (fun _ => b)
  let j := a.1 ⊔ b.1
  have hl : ∀ i : Fin 2, (x i).1 ≤ j := by
    refine Fin.cases le_sup_left (fun _ => le_sup_right)
  have hj : term_join t x = j := by
    apply le_antisymm
    · exact term_join_le t x j (fun i _ => hl i)
    · apply sup_le
      · exact variable_le_term_join t x (x := 0) (by rw [hVar]; exact Finset.mem_univ _)
      · exact variable_le_term_join t x (x := 1) (by rw [hVar]; exact Finset.mem_univ _)
  rw [plonka_term_eval_at P t x j hj (fun i _ => hl i)]
  let v : Fin 2 → A j := fun i => P.transport (hl i) (x i).2
  change (⟨j, t.eval (P.ops j) v⟩ : Σ i,A i) = _
  rw [hAbs j v]
  rfl


/-- Math Workspace anchor: h-78a431e14f7edd6a lattice_positive_op. -/
def lattice_positive_op (B : Type z) [Lattice B] (s : Bool) (x : Fin 2 → B) : B :=
  if s then x 0 ⊔ x 1 else x 0 ⊓ x 1

/-- Math Workspace anchor: h-78a431e14f7edd6a lattice_absorption_term. -/
def lattice_absorption_term : PositiveTerm (Fin 2) (fun _ : Bool => 1) :=
  .op false (Fin.cases (.var 0) (fun _ => .op true (Fin.cases (.var 0) (fun _ => .var 1))))

/-- Math Workspace anchor: h-78a431e14f7edd6a lattice_absorption_varSet. -/
theorem lattice_absorption_varSet :
    lattice_absorption_term.varSet = (Finset.univ : Finset (Fin 2)) := by
  decide

/-- Math Workspace anchor: h-78a431e14f7edd6a lattice_absorption_term_eval. -/
theorem lattice_absorption_term_eval (B : Type z) [Lattice B] (x : Fin 2 → B) :
    lattice_absorption_term.eval (lattice_positive_op B) x = x 0 := by
  change x 0 ⊓ (x 0 ⊔ x 1) = x 0
  exact inf_sup_self

/-- Math Workspace anchor: h-78a431e14f7edd6a lattice_absorption_term_is_probe. -/
theorem lattice_absorption_term_is_probe (L : ∀ i, Lattice (A i))
    (P : PlonkaSystem A (fun _ : Bool => 1))
    (hOps : ∀ i s x, P.ops i s x = @lattice_positive_op (A i) (L i) s x)
    (a b : Σ i,A i) :
    lattice_absorption_term.eval (plonka_sum_op P) (Fin.cases a (fun _ => b)) =
      standard_probe_mul P a b := by
  apply absorbing_two_variable_term_is_standard_probe P lattice_absorption_term lattice_absorption_varSet
  intro i x
  have heq : P.ops i = @lattice_positive_op (A i) (L i) := by
    funext s y
    exact hOps i s y
  rw [heq]
  exact @lattice_absorption_term_eval (A i) (L i) x

/-- Math Workspace anchor: h-78a431e14f7edd6a lattice_absorption_has_partition_properties. -/
theorem lattice_absorption_has_partition_properties (L : ∀ i, Lattice (A i))
    (P : PlonkaSystem A (fun _ : Bool => 1))
    (hOps : ∀ i s x, P.ops i s x = @lattice_positive_op (A i) (L i) s x) :
    ∃ probe : PartitionProbe (Σ i,A i),
      ∃ ops : PartitionedOperations probe Bool (fun _ => 1),
        (∀ a b, probe.mul a b = lattice_absorption_term.eval (plonka_sum_op P)
          (Fin.cases a (fun _ => b))) ∧
        ops.op = plonka_sum_op P ∧
        (∀ a b, probe.same_fiber a b ↔ a.1 = b.1) ∧
        ∀ i j (h : i ≤ j) (a : A i) (b : A j), probe.mul ⟨i,a⟩ ⟨j,b⟩ = ⟨j,P.transport h a⟩ := by
  refine ⟨standard_partition_probe P, standard_partitioned_operations P, ?_, rfl, ?_, ?_⟩
  · intro a b
    exact (lattice_absorption_term_is_probe L P hOps a b).symm
  · exact standard_probe_same_fiber_iff P
  · intro i j h a b
    exact standard_probe_recovers_transport P h a b

end MathLibrary.UniversalAlgebra

