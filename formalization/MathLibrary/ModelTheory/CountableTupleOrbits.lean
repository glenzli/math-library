import MathLibrary.ModelTheory.TransfiniteBackAndForth
import Mathlib.ModelTheory.ElementaryMaps

/-!
# From a back-and-forth family to a countable isomorphism

An alternating sequence covers both enumerated domains. The consistency of
finite approximations gives a bijection. Placing any finite input tuple and
its output in one stage verifies that the bijection is a language isomorphism.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Structure

namespace MathLibrary.ModelTheory

universe u v w

variable {L : Language.{u,v}}
variable {A B : Type} [L.Structure A] [L.Structure B]

private structure TuplePair (R : ∀ n : ℕ, (Fin n → A) → (Fin n → B) → Prop) (n : ℕ) where
  left : Fin n → A
  right : Fin n → B
  agrees : R n left right

section AlternatingChain

variable {R : ∀ n : ℕ, (Fin n → A) → (Fin n → B) → Prop}
variable (forth : ∀ {n} {a : Fin n → A} {b : Fin n → B}, R n a b →
  ∀ x : A, ∃ y : B, R (n + 1) (Fin.snoc a x) (Fin.snoc b y))
variable (back : ∀ {n} {a : Fin n → A} {b : Fin n → B}, R n a b →
  ∀ y : B, ∃ x : A, R (n + 1) (Fin.snoc a x) (Fin.snoc b y))

private noncomputable def appendOnLeft {n : ℕ} (pair : TuplePair R n) (x : A) :
    TuplePair R (n + 1) :=
  ⟨Fin.snoc pair.left x, Fin.snoc pair.right (Classical.choose (forth pair.agrees x)),
    Classical.choose_spec (forth pair.agrees x)⟩

private noncomputable def appendOnRight {n : ℕ} (pair : TuplePair R n) (y : B) :
    TuplePair R (n + 1) :=
  ⟨Fin.snoc pair.left (Classical.choose (back pair.agrees y)), Fin.snoc pair.right y,
    Classical.choose_spec (back pair.agrees y)⟩

variable {n : ℕ} (start : TuplePair R n) (enumA : ℕ → A) (enumB : ℕ → B)

private noncomputable def alternatingChain : ∀ k : ℕ, TuplePair R (n + k)
  | 0 => start
  | k + 1 =>
    if k % 2 = 0 then
      appendOnLeft forth (alternatingChain k) (enumA (k / 2))
    else
      appendOnRight back (alternatingChain k) (enumB (k / 2))

local notation "chain" => alternatingChain forth back start enumA enumB

private theorem chain_preserves_entries {k m : ℕ} (le : k ≤ m) (p : Fin (n + k)) :
    (chain m).left (Fin.castLE (Nat.add_le_add_left le n) p) = (chain k).left p ∧
      (chain m).right (Fin.castLE (Nat.add_le_add_left le n) p) = (chain k).right p := by
  induction m, le using Nat.le_induction with
  | base => simp
  | succ m le ih =>
    have slot : Fin.castLE (Nat.add_le_add_left (Nat.le.step le) n) p =
        (Fin.castLE (Nat.add_le_add_left le n) p).castSucc := Fin.ext rfl
    rw [slot, alternatingChain]
    split <;> simpa only [appendOnLeft, appendOnRight, Fin.snoc_castSucc] using ih

private theorem chain_covers_left (surj : Function.Surjective enumA) (x : A) :
    ∃ (k : ℕ) (p : Fin (n + k)), (chain k).left p = x := by
  obtain ⟨i, rfl⟩ := surj x
  refine ⟨2 * i + 1, Fin.last (n + 2 * i), ?_⟩
  have even : 2 * i % 2 = 0 := by omega
  have index : 2 * i / 2 = i := by omega
  simp [alternatingChain, even, index, appendOnLeft]

private theorem chain_covers_right (surj : Function.Surjective enumB) (y : B) :
    ∃ (k : ℕ) (p : Fin (n + k)), (chain k).right p = y := by
  obtain ⟨i, rfl⟩ := surj y
  refine ⟨2 * i + 1 + 1, Fin.last (n + (2 * i + 1)), ?_⟩
  have index : (2 * i + 1) / 2 = i := by omega
  simp [alternatingChain, index, appendOnRight]

private theorem chain_contains_finite_left_tuple {ι : Type w} [Finite ι]
    (surj : Function.Surjective enumA) (xs : ι → A) :
    ∃ (k : ℕ) (p : ι → Fin (n + k)), (chain k).left ∘ p = xs := by
  classical
  choose stage slot covered using fun i => chain_covers_left forth back start enumA enumB surj (xs i)
  obtain ⟨m, above⟩ := Finite.bddAbove_range stage
  let le (i : ι) : stage i ≤ m := above ⟨i, rfl⟩
  refine ⟨m, fun i => Fin.castLE (Nat.add_le_add_left (le i) n) (slot i), funext fun i => ?_⟩
  exact (chain_preserves_entries forth back start enumA enumB (le i) (slot i)).1.trans (covered i)

end AlternatingChain

private theorem agreement_equality {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (agreement : QuantifierFreeTupleAgreement (L := L) a b) (i j : Fin n) :
    a i = a j ↔ b i = b j := by
  let first : L.Term (Fin n) := .var i
  let second : L.Term (Fin n) := .var j
  exact agreement (first.equal second) (BoundedFormula.IsAtomic.equal _ _).isQF

/-- A back-and-forth family decides isomorphism for any of its matched tuples
in nonempty countable structures. -/
theorem equiv_of_countable_back_and_forth_family [Nonempty A] [Nonempty B] [Countable A] [Countable B]
    (R : ∀ n : ℕ, (Fin n → A) → (Fin n → B) → Prop)
    (qf : ∀ {n} {a : Fin n → A} {b : Fin n → B}, R n a b → QuantifierFreeTupleAgreement (L := L) a b)
    (forth : ∀ {n} {a : Fin n → A} {b : Fin n → B}, R n a b →
      ∀ x : A, ∃ y : B, R (n + 1) (Fin.snoc a x) (Fin.snoc b y))
    (back : ∀ {n} {a : Fin n → A} {b : Fin n → B}, R n a b →
      ∀ y : B, ∃ x : A, R (n + 1) (Fin.snoc a x) (Fin.snoc b y))
    {n : ℕ} {a : Fin n → A} {b : Fin n → B} (agrees : R n a b) :
    ∃ e : A ≃[L] B, ∀ i, e (a i) = b i := by
  classical
  obtain ⟨enumA, surjA⟩ := exists_surjective_nat A
  obtain ⟨enumB, surjB⟩ := exists_surjective_nat B
  let start : TuplePair R n := ⟨a, b, agrees⟩
  let chain := alternatingChain forth back start enumA enumB
  choose stage slot covered using chain_covers_left forth back start enumA enumB surjA
  let f (x : A) : B := (chain (stage x)).right (slot x)
  have stage_agreement {k : ℕ} (p : Fin (n + k)) :
      f ((chain k).left p) = (chain k).right p := by
    let x := (chain k).left p
    let m := max (stage x) k
    let hp := le_max_right (stage x) k
    let hx := le_max_left (stage x) k
    let pm := Fin.castLE (Nat.add_le_add_left hp n) p
    let xm := Fin.castLE (Nat.add_le_add_left hx n) (slot x)
    have left := chain_preserves_entries forth back start enumA enumB hp p
    have right := chain_preserves_entries forth back start enumA enumB hx (slot x)
    have equalAtM : (chain m).left xm = (chain m).left pm :=
      right.1.trans ((covered x).trans left.1.symm)
    have rightAtM := (agreement_equality (qf (chain m).agrees) xm pm).mp equalAtM
    exact right.2.symm.trans (rightAtM.trans left.2)
  have f_surj : Function.Surjective f := by
    intro y
    obtain ⟨k,p,hy⟩ := chain_covers_right forth back start enumA enumB surjB y
    exact ⟨(chain k).left p, (stage_agreement p).trans hy⟩
  have f_inj : Function.Injective f := by
    intro x y eq
    let values : Fin 2 → A := ![x,y]
    obtain ⟨k, p, inStage⟩ :=
      chain_contains_finite_left_tuple forth back start enumA enumB surjA values
    have left (i : Fin 2) : (chain k).left (p i) = values i := congrFun inStage i
    have right (i : Fin 2) : (chain k).right (p i) = f (values i) :=
      (stage_agreement (p i)).symm.trans (congrArg f (left i))
    have equalRight : (chain k).right (p 0) = (chain k).right (p 1) :=
      (right 0).trans (eq.trans (right 1).symm)
    exact (left 0).symm.trans
      (((agreement_equality (qf (chain k).agrees) (p 0) (p 1)).mpr equalRight).trans (left 1))
  let e : A ≃[L] B :=
    { _root_.Equiv.ofBijective f ⟨f_inj, f_surj⟩ with
      map_fun' := by
        intro arity op xs
        let vals : Fin arity ⊕ Unit → A := Sum.elim xs (fun _ => funMap op xs)
        obtain ⟨k, slots, inStage⟩ :=
          chain_contains_finite_left_tuple forth back start enumA enumB surjA vals
        let name (i : Fin arity ⊕ Unit) : L.Term (Fin (n + k)) := .var (slots i)
        let φ := (name (.inr ())).equal (Term.func op (fun i => name (.inl i)))
        have evalLeft (i : Fin arity ⊕ Unit) :
            (chain k).left (slots i) = vals i := congrFun inStage i
        have evalRight (i : Fin arity ⊕ Unit) :
            (chain k).right (slots i) = f (vals i) :=
          (stage_agreement (slots i)).symm.trans (congrArg f (evalLeft i))
        have truth : φ.Realize (chain k).left := by
          simp [φ, name, evalLeft, vals, Term.realize]
        have transported := (qf (chain k).agrees φ (BoundedFormula.IsAtomic.equal _ _).isQF).mp truth
        simpa [φ, name, evalRight, vals, Term.realize, Function.comp_def] using transported
      map_rel' := by
        intro arity rel xs
        obtain ⟨k, slots, inStage⟩ :=
          chain_contains_finite_left_tuple forth back start enumA enumB surjA xs
        let φ := rel.formula (fun i => Term.var (slots i))
        have evalLeft (i : Fin arity) : (chain k).left (slots i) = xs i := congrFun inStage i
        have evalRight (i : Fin arity) : (chain k).right (slots i) = f (xs i) :=
          (stage_agreement (slots i)).symm.trans (congrArg f (evalLeft i))
        have comparison := qf (chain k).agrees φ (BoundedFormula.IsAtomic.rel _ _).isQF
        simpa [φ, evalLeft, evalRight, Term.realize, Function.comp_def] using comparison.symm }
  exact ⟨e, fun i => stage_agreement (k := 0) i⟩

open scoped Ordinal in
/-- Math Workspace anchor: h-ead11f1da606330b (往返层的可数稳定).
At a common countable stabilization rank, equality of back-and-forth
types is precisely membership in the same automorphism orbit. -/
theorem countable_back_and_forth_stabilization_and_orbits
    (M : Type) [L.Structure M] [Countable M] [Nonempty M] :
    ∃ rank : Ordinal.{0}, rank < ω₁ ∧
      (∀ {n : ℕ} (a b : Fin n → M), BackAndForthMatches (L := L) rank a b ↔
        BackAndForthMatches (L := L) (Order.succ rank) a b) ∧
      ∀ {n : ℕ} (a b : Fin n → M), BackAndForthMatches (L := L) rank a b ↔
        ∃ e : M ≃[L] M, ∀ i, e (a i) = b i := by
  obtain ⟨rank, countable, stable⟩ := countable_back_and_forth_stabilizes (L := L) M
  refine ⟨rank, countable, stable, fun {n} a b => ⟨?_, ?_⟩⟩
  · intro agreement
    let R (n : ℕ) (x y : Fin n → M) := BackAndForthMatches (L := L) rank x y
    apply equiv_of_countable_back_and_forth_family R (fun h => h.quantifierFree) ?_ ?_ agreement
    · intro m x y holds
      exact ((back_and_forth_successor_iff rank x y).mp ((stable x y).mp holds)).2.1
    · intro m x y holds
      exact ((back_and_forth_successor_iff rank x y).mp ((stable x y).mp holds)).2.2
  · rintro ⟨e, eq⟩
    rw [← funext eq]
    exact back_and_forth_of_equiv e rank a

end MathLibrary.ModelTheory
