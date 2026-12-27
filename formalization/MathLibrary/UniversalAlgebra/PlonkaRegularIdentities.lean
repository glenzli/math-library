import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union

/-! Positive signatures, arbitrary semilattice-indexed systems and actual
Płonka sums. Evaluation is carried to the join of precisely the variables
appearing in a term, not all the input places. No bottom index is required. -/

namespace MathLibrary.UniversalAlgebra

universe u v w z

/-- Math Workspace anchor: h-66adc56ea100de59 Actual positive-term syntax. -/
inductive PositiveTerm (V : Type u) {Ω : Type v} (arity : Ω → ℕ) : Type (max u v)
  | var : V → PositiveTerm V arity
  | op (s : Ω) : (Fin (arity s + 1) → PositiveTerm V arity) → PositiveTerm V arity

namespace PositiveTerm

variable {V : Type u} {Ω : Type v} {arity : Ω → ℕ} [DecidableEq V]

/-- Math Workspace anchor: h-66adc56ea100de59 Actual variable set. -/
def varSet : PositiveTerm V arity → Finset V
  | .var x => {x}
  | .op _ ts => Finset.univ.biUnion (fun i => varSet (ts i))

/-- Math Workspace anchor: h-66adc56ea100de59 Every positive-signature term uses a variable. -/
theorem varSet_nonempty (t : PositiveTerm V arity) : t.varSet.Nonempty := by
  induction t with
  | var x => exact ⟨x, by simp [varSet]⟩
  | op s ts ih =>
    obtain ⟨x, hx⟩ := ih 0
    exact ⟨x, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩⟩

/-- Math Workspace anchor: h-66adc56ea100de59 Child variables occur in the parent. -/
theorem child_variable {s : Ω} (ts : Fin (arity s+1) → PositiveTerm V arity)
    (i : Fin (arity s+1)) {x : V} (hx : x ∈ (ts i).varSet) :
    x ∈ (PositiveTerm.op s ts).varSet :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

/-- Math Workspace anchor: h-66adc56ea100de59 Term evaluation on just its occurring variables. -/
def evalOn {B : Type w} (ops : ∀ s : Ω, (Fin (arity s+1) → B) → B) :
    (t : PositiveTerm V arity) → (∀ x, x ∈ t.varSet → B) → B
  | .var x, a => a x (by simp [varSet])
  | .op s ts, a => ops s (fun i => evalOn ops (ts i) (fun x hx => a x (child_variable ts i hx)))

/-- Math Workspace anchor: h-66adc56ea100de59 Term evaluation for a full assignment. -/
def eval {B : Type w} (ops : ∀ s : Ω, (Fin (arity s+1) → B) → B)
    (t : PositiveTerm V arity) (a : V → B) : B :=
  t.evalOn ops (fun x _ => a x)

/-- Math Workspace anchor: h-66adc56ea100de59 Naturality of term evaluation. -/
theorem evalOn_natural {B : Type w} {C : Type z}
    (opsB : ∀ s : Ω, (Fin (arity s+1) → B) → B)
    (opsC : ∀ s : Ω, (Fin (arity s+1) → C) → C)
    (h : B → C) (hh : ∀ s x, h (opsB s x) = opsC s (fun i => h (x i)))
    (t : PositiveTerm V arity) (a : ∀ x, x ∈ t.varSet → B) :
    h (t.evalOn opsB a) = t.evalOn opsC (fun x hx => h (a x hx)) := by
  induction t with
  | var x => rfl
  | op s ts ih =>
    change h (opsB s _) = opsC s _
    rw [hh]
    congr 1
    funext i
    exact ih i (fun x hx => a x (child_variable ts i hx))

/-- Math Workspace anchor: h-66adc56ea100de59 Naturality for full assignments. -/
theorem eval_natural {B : Type w} {C : Type z}
    (opsB : ∀ s : Ω, (Fin (arity s+1) → B) → B)
    (opsC : ∀ s : Ω, (Fin (arity s+1) → C) → C)
    (h : B → C) (hh : ∀ s x, h (opsB s x) = opsC s (fun i => h (x i)))
    (t : PositiveTerm V arity) (a : V → B) :
    h (t.eval opsB a) = t.eval opsC (fun x => h (a x)) :=
  evalOn_natural opsB opsC h hh t (fun x _ => a x)

end PositiveTerm

variable {I : Type w} [SemilatticeSup I] {Ω : Type v} {arity : Ω → ℕ}
variable {A : I → Type z}

/-- Math Workspace anchor: h-66adc56ea100de59 Actual coherent fiber system. -/
structure PlonkaSystem (A : I → Type z) (arity : Ω → ℕ) where
  ops : ∀ i s, (Fin (arity s+1) → A i) → A i
  transport : ∀ {i j}, i ≤ j → A i → A j
  transport_id : ∀ i (x : A i), transport le_rfl x = x
  transport_comp : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k) (x : A i),
    transport h' (transport h x) = transport (h.trans h') x
  transport_op : ∀ {i j} (h : i ≤ j) s (x : Fin (arity s+1) → A i),
    transport h (ops i s x) = ops j s (fun r => transport h (x r))

/-- Math Workspace anchor: h-66adc56ea100de59 The nonempty finite join. -/
def positive_join {m : ℕ} (x : Fin (m+1) → I) : I :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ x

/-- Math Workspace anchor: h-66adc56ea100de59 Input is below the join. -/
theorem input_le_positive_join {m : ℕ} (x : Fin (m+1) → I) (i : Fin (m+1)) :
    x i ≤ positive_join x := Finset.le_sup' x (Finset.mem_univ i)

/-- Math Workspace anchor: h-66adc56ea100de59 Least upper bound. -/
theorem positive_join_le {m : ℕ} (x : Fin (m+1) → I) (j : I) (h : ∀ i, x i ≤ j) :
    positive_join x ≤ j := Finset.sup'_le _ _ (fun i _ => h i)

/-- Math Workspace anchor: h-66adc56ea100de59 Constant family joins to its value. -/
theorem positive_join_constant {m : ℕ} (i : I) :
    positive_join (fun _ : Fin (m+1) => i) = i :=
  le_antisymm (positive_join_le _ _ (fun _ => le_rfl)) (input_le_positive_join (fun _ : Fin (m+1) => i) 0)

/-- Math Workspace anchor: h-66adc56ea100de59 Genuine Płonka operation on the dependent sum. -/
def plonka_sum_op (P : PlonkaSystem A arity) (s : Ω)
    (x : Fin (arity s+1) → (Σ i, A i)) : (Σ i, A i) :=
  ⟨positive_join (fun r => (x r).1),
    P.ops _ s (fun r => P.transport (input_le_positive_join (fun r => (x r).1) r) (x r).2)⟩

/-- Math Workspace anchor: h-66adc56ea100de59 Explicit evaluation in the identified common fiber. -/
theorem plonka_sum_op_at (P : PlonkaSystem A arity) (s : Ω)
    (x : Fin (arity s+1) → (Σ i, A i)) (j : I)
    (hj : positive_join (fun r => (x r).1) = j) (h : ∀ r, (x r).1 ≤ j) :
    plonka_sum_op P s x = ⟨j, P.ops j s (fun r => P.transport (h r) (x r).2)⟩ := by
  subst j
  rfl

/-- Math Workspace anchor: h-66adc56ea100de59 Actual fiber embeddings are homomorphisms. -/
theorem plonka_sum_embedding (P : PlonkaSystem A arity) (i : I) (s : Ω)
    (x : Fin (arity s+1) → A i) :
    plonka_sum_op P s (fun r => ⟨i,x r⟩) = ⟨i, P.ops i s x⟩ := by
  rw [plonka_sum_op_at P s _ i (positive_join_constant i) (fun _ => le_rfl)]
  congr 1
  congr 1
  funext r
  exact P.transport_id i (x r)

/-- Math Workspace anchor: h-66adc56ea100de59 Transport along equality of indices. -/
theorem transport_sigma_eq (P : PlonkaSystem A arity) {i j : I} (e : i = j) (x : A i) :
    (⟨i,x⟩ : Σ i, A i) = ⟨j,P.transport (le_of_eq e) x⟩ := by
  subst j
  rw [P.transport_id]

variable {V : Type u} [DecidableEq V]

/-- Math Workspace anchor: h-66adc56ea100de59 Join of exactly the levels of occurring variable assignments. -/
def term_join (t : PositiveTerm V arity) (a : V → (Σ i, A i)) : I :=
  t.varSet.sup' t.varSet_nonempty (fun x => (a x).1)

/-- Math Workspace anchor: h-66adc56ea100de59 Occurring variable below the term join. -/
theorem variable_le_term_join (t : PositiveTerm V arity) (a : V → (Σ i, A i))
    {x : V} (hx : x ∈ t.varSet) : (a x).1 ≤ term_join t a := Finset.le_sup' (fun x => (a x).1) hx

/-- Math Workspace anchor: h-66adc56ea100de59 Term join is least upper bound. -/
theorem term_join_le (t : PositiveTerm V arity) (a : V → (Σ i, A i)) (j : I)
    (h : ∀ x ∈ t.varSet, (a x).1 ≤ j) : term_join t a ≤ j :=
  Finset.sup'_le _ _ h

/-- Math Workspace anchor: h-66adc56ea100de59 Variable term lives at its assigned index. -/
theorem term_join_var (a : V → (Σ i, A i)) (x : V) :
    term_join (.var (arity := arity) x) a = (a x).1 :=
  le_antisymm (term_join_le (.var (arity := arity) x) a _ (fun z hz => by
    have heq : z = x := Finset.mem_singleton.mp hz
    subst z
    exact le_rfl))
    (variable_le_term_join (.var (arity := arity) x) a (by simp [PositiveTerm.varSet]))

/-- Math Workspace anchor: h-66adc56ea100de59 Parent term join equals the join of child joins. -/
theorem term_join_op (a : V → (Σ i, A i)) (s : Ω)
    (ts : Fin (arity s+1) → PositiveTerm V arity) :
    term_join (.op s ts) a = positive_join (fun k => term_join (ts k) a) := by
  apply le_antisymm
  · apply term_join_le
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    exact (variable_le_term_join (ts k) a hk).trans (input_le_positive_join (fun k => term_join (ts k) a) k)
  · apply positive_join_le
    intro k
    exact term_join_le (ts k) a _ (fun x hx =>
      variable_le_term_join (.op s ts) a (PositiveTerm.child_variable ts k hx))

/-- Math Workspace anchor: h-66adc56ea100de59 transported_term_eval. -/
def transported_term_eval (P : PlonkaSystem A arity) (t : PositiveTerm V arity)
    (a : V → (Σ i, A i)) (j : I) (h : ∀ x ∈ t.varSet, (a x).1 ≤ j) : A j :=
  t.evalOn (P.ops j) (fun x hx => P.transport (h x hx) (a x).2)

/-- Math Workspace anchor: h-66adc56ea100de59 transport_term_eval. -/
theorem transport_term_eval (P : PlonkaSystem A arity) (t : PositiveTerm V arity)
    (a : V → (Σ i, A i)) {j k : I} (h : ∀ x ∈ t.varSet, (a x).1 ≤ j) (hjk : j ≤ k) :
    P.transport hjk (transported_term_eval P t a j h) =
      transported_term_eval P t a k (fun x hx => (h x hx).trans hjk) := by
  unfold transported_term_eval
  rw [PositiveTerm.evalOn_natural _ _ (P.transport hjk) (P.transport_op hjk)]
  congr 1
  funext x hx
  exact P.transport_comp (h x hx) hjk (a x).2

/-- Math Workspace anchor: h-66adc56ea100de59 plonka_term_evaluation. -/
theorem plonka_term_evaluation (P : PlonkaSystem A arity) (t : PositiveTerm V arity)
    (a : V → (Σ i, A i)) :
    t.eval (plonka_sum_op P) a =
      ⟨term_join t a, transported_term_eval P t a _ (fun _ hx => variable_le_term_join t a hx)⟩ := by
  induction t with
  | var x =>
    change a x = ⟨term_join (.var (arity := arity) x) a, _⟩
    exact transport_sigma_eq P (term_join_var a x).symm (a x).2
  | op s ts ih =>
    change plonka_sum_op P s (fun k => (ts k).eval (plonka_sum_op P) a) = _
    rw [show (fun k => (ts k).eval (plonka_sum_op P) a) =
      fun k => ⟨term_join (ts k) a, transported_term_eval P (ts k) a _ (fun x hx => variable_le_term_join (ts k) a hx)⟩ from funext ih]
    have hj := (term_join_op a s ts).symm
    have hle (k : Fin (arity s+1)) : term_join (ts k) a ≤ term_join (.op s ts) a :=
      term_join_le (ts k) a _ (fun x hx =>
        variable_le_term_join (.op s ts) a (PositiveTerm.child_variable ts k hx))
    rw [plonka_sum_op_at P s _ _ hj hle]
    congr 1
    congr 1
    funext k
    exact transport_term_eval P (ts k) a (fun x hx => variable_le_term_join (ts k) a hx) (hle k)


/-- Math Workspace anchor: h-66adc56ea100de59 plonka_term_eval_at. -/
theorem plonka_term_eval_at (P : PlonkaSystem A arity) (t : PositiveTerm V arity)
    (a : V → (Σ i, A i)) (j : I) (hj : term_join t a = j)
    (h : ∀ x ∈ t.varSet, (a x).1 ≤ j) :
    t.eval (plonka_sum_op P) a = ⟨j, transported_term_eval P t a j h⟩ := by
  subst j
  exact plonka_term_evaluation P t a

/-- Math Workspace anchor: h-97f251f1d282df5b SatisfiesIdentity. -/
def SatisfiesIdentity {B : Type z} (ops : ∀ s : Ω, (Fin (arity s+1) → B) → B)
    (t s : PositiveTerm V arity) : Prop :=
  ∀ a : V → B, t.eval ops a = s.eval ops a

/-- Math Workspace anchor: h-97f251f1d282df5b IsRegularIdentity. -/
def IsRegularIdentity (t s : PositiveTerm V arity) : Prop := t.varSet = s.varSet

/-- Math Workspace anchor: h-97f251f1d282df5b plonka_identity_implies_fibers. -/
theorem plonka_identity_implies_fibers (P : PlonkaSystem A arity) (t s : PositiveTerm V arity)
    (h : SatisfiesIdentity (plonka_sum_op P) t s) :
    ∀ i, SatisfiesIdentity (P.ops i) t s := by
  intro i a
  have hsum := h (fun x => (⟨i,a x⟩ : Σ i, A i))
  rw [← PositiveTerm.eval_natural (P.ops i) (plonka_sum_op P) (Sigma.mk i)
    (fun k y => (plonka_sum_embedding P i k y).symm) t a,
    ← PositiveTerm.eval_natural (P.ops i) (plonka_sum_op P) (Sigma.mk i)
    (fun k y => (plonka_sum_embedding P i k y).symm) s a] at hsum
  exact Sigma.mk.inj_iff.mp hsum |>.2 |> eq_of_heq

/-- Math Workspace anchor: h-97f251f1d282df5b regular_identity_of_fibers. -/
theorem regular_identity_of_fibers (P : PlonkaSystem A arity) (hA : ∀ i, Nonempty (A i))
    (t s : PositiveTerm V arity) (hreg : IsRegularIdentity t s)
    (h : ∀ i, SatisfiesIdentity (P.ops i) t s) :
    SatisfiesIdentity (plonka_sum_op P) t s := by
  classical
  intro a
  let j := term_join t a
  have hst : s.varSet = t.varSet := hreg.symm
  have hs : term_join s a = j := by
    unfold term_join j
    exact Finset.sup'_congr _ hst (fun _ _ => rfl)
  have htUpper : ∀ x ∈ t.varSet, (a x).1 ≤ j :=
    fun _ hx => variable_le_term_join t a hx
  have hsUpper : ∀ x ∈ s.varSet, (a x).1 ≤ j := fun x hx =>
    htUpper x (hst ▸ hx)
  let b : V → A j := fun x => if hx : x ∈ t.varSet then P.transport (htUpper x hx) (a x).2
    else Classical.choice (hA j)
  have hte : transported_term_eval P t a j htUpper = t.eval (P.ops j) b := by
    unfold transported_term_eval PositiveTerm.eval
    congr 1
    funext x hx
    simp [b, hx]
  have hse : transported_term_eval P s a j hsUpper = s.eval (P.ops j) b := by
    unfold transported_term_eval PositiveTerm.eval
    congr 1
    funext x hx
    simp [b, hst ▸ hx]
  rw [plonka_term_eval_at P t a j rfl htUpper, plonka_term_eval_at P s a j hs hsUpper,
    hte, hse, h j b]

/-- Math Workspace anchor: h-97f251f1d282df5b plonka_regular_identity_iff_fibers. -/
theorem plonka_regular_identity_iff_fibers (P : PlonkaSystem A arity) (hA : ∀ i, Nonempty (A i))
    (t s : PositiveTerm V arity) (hreg : IsRegularIdentity t s) :
    SatisfiesIdentity (plonka_sum_op P) t s ↔ ∀ i, SatisfiesIdentity (P.ops i) t s :=
  ⟨plonka_identity_implies_fibers P t s, regular_identity_of_fibers P hA t s hreg⟩

/-- Math Workspace anchor: h-97f251f1d282df5b nontrivial_semilattice_has_lt. -/
theorem nontrivial_semilattice_has_lt [Nontrivial I] : ∃ i j : I, i < j := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  by_cases h : i ≤ j
  · exact ⟨i,j,lt_of_le_of_ne h hij⟩
  · refine ⟨j,i⊔j,lt_of_le_of_ne le_sup_right ?_⟩
    intro heq
    exact h (sup_eq_right.mp heq.symm)

/-- Math Workspace anchor: h-97f251f1d282df5b plonka_missing_variable_failure. -/
theorem plonka_missing_variable_failure (P : PlonkaSystem A arity) (hA : ∀ i, Nonempty (A i))
    {t s : PositiveTerm V arity} {x : V} (hxt : x ∈ t.varSet) (hxs : x ∉ s.varSet)
    {i j : I} (hij : i < j) : ¬ SatisfiesIdentity (plonka_sum_op P) t s := by
  classical
  let a : V → (Σ k, A k) := fun y =>
    if y = x then ⟨j,Classical.choice (hA j)⟩ else ⟨i,Classical.choice (hA i)⟩
  have ht : term_join t a = j := by
    apply le_antisymm
    · apply term_join_le
      intro y hy
      by_cases heq : y = x <;> simp [a, heq, hij.le]
    · simpa [a] using variable_le_term_join t a hxt
  have hs : term_join s a = i := by
    have hlow (y : V) (hy : y ∈ s.varSet) : (a y).1 = i := by
      have hne : y ≠ x := fun he => hxs (he ▸ hy)
      simp [a, hne]
    apply le_antisymm
    · exact term_join_le _ _ _ (fun y hy => (hlow y hy).le)
    · obtain ⟨y,hy⟩ := s.varSet_nonempty
      simpa [hlow y hy] using variable_le_term_join s a hy
  intro h
  have hsum := congrArg Sigma.fst (h a)
  rw [plonka_term_evaluation P t a, plonka_term_evaluation P s a] at hsum
  change term_join t a = term_join s a at hsum
  rw [ht, hs] at hsum
  exact hij.ne hsum.symm

/-- Math Workspace anchor: h-97f251f1d282df5b plonka_nonregular_identity_fails. -/
theorem plonka_nonregular_identity_fails (P : PlonkaSystem A arity)
    (hA : ∀ i, Nonempty (A i)) [Nontrivial I] (t s : PositiveTerm V arity)
    (hreg : ¬ IsRegularIdentity t s) : ¬ SatisfiesIdentity (plonka_sum_op P) t s := by
  classical
  obtain ⟨i,j,hij⟩ := nontrivial_semilattice_has_lt (I := I)
  by_cases ht : t.varSet ⊆ s.varSet
  · have hn : ¬ s.varSet ⊆ t.varSet := fun hs => hreg (Finset.Subset.antisymm ht hs)
    obtain ⟨x, hx, hxn⟩ := Finset.not_subset.mp hn
    intro heq
    exact plonka_missing_variable_failure P hA hx hxn hij (fun a => (heq a).symm)
  · obtain ⟨x,hx,hxn⟩ := Finset.not_subset.mp ht
    exact plonka_missing_variable_failure P hA hx hxn hij

end MathLibrary.UniversalAlgebra

