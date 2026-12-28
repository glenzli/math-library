import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finite.Sum

/-!
# Uniform finiteness in strongly minimal theories

If finite unary fibers are unbounded, compactness in the language naming the
parameters produces one fiber whose set and complement are both infinite.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

variable {L : Language.{u,v}}

/-- The solutions of a unary formula with a specified parameter assignment. -/
def UnarySolutions {M : Type w} [L.Structure M] {n : ℕ} (φ : L.BoundedFormula (Fin n) 1)
    (a : Fin n → M) := {x : M // φ.Realize a (fun _ => x)}

/-- Each model is infinite and each unary definable set is finite or cofinite. -/
def StronglyMinimalTheory (T : L.Theory) : Prop :=
  ∀ M : Theory.ModelType.{u,v,max u v} T,
    Infinite M ∧ ∀ {n : ℕ} (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M),
      Finite (UnarySolutions φ a) ∨ Finite (UnarySolutions φ.not a)

private def atWitness {n k : ℕ} (φ : L.BoundedFormula (Fin n) 1) (i : Fin k) :
    L.BoundedFormula (Fin n) k :=
  BoundedFormula.relabel (Sum.map id (fun _ : Fin 1 => i)) φ.toFormula

private theorem realizes_at_witness {M : Type w} [L.Structure M]
    {n k : ℕ} (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M) (xs : Fin k → M) (i : Fin k) :
    (atWitness φ i).Realize a xs ↔ φ.Realize a (fun _ => xs i) := by
  rw [atWitness, BoundedFormula.realize_relabel]
  have empty : xs ∘ Fin.natAdd k = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [empty]
  change φ.toFormula.Realize ((Sum.elim a (xs ∘ Fin.castAdd 0)) ∘ Sum.map id (fun _ : Fin 1 => i)) ↔ _
  rw [BoundedFormula.realize_toFormula]
  simp [Function.comp_def]

private noncomputable def distinctWitnesses (n k : ℕ) : L.BoundedFormula (Fin n) k :=
  BoundedFormula.iInf (fun ij : Fin k × Fin k =>
    if ij.1 = ij.2 then ⊤
    else ((Term.var (.inr ij.1)).bdEqual (Term.var (.inr ij.2))).not)

private theorem realizes_distinct_witnesses {M : Type w} [L.Structure M]
    {n k : ℕ} (a : Fin n → M) (xs : Fin k → M) :
    (distinctWitnesses (L := L) n k).Realize a xs ↔ Function.Injective xs := by
  rw [distinctWitnesses, BoundedFormula.realize_iInf]
  constructor
  · intro distinct i j same
    by_contra different
    have instantiated := distinct (i,j)
    have unequal : xs i ≠ xs j := by simpa [different] using instantiated
    exact unequal same
  · intro inj ⟨i,j⟩
    by_cases same : i = j
    · simp [same]
    · simpa [same] using inj.ne same

/-- The first-order formula saying that the unary fiber has at least the
specified number of distinct solutions. -/
noncomputable def atLeastUnaryWitnesses {n : ℕ} (φ : L.BoundedFormula (Fin n) 1) (k : ℕ) :
    L.Formula (Fin n) :=
  (distinctWitnesses n k ⊓ BoundedFormula.iInf (fun i : Fin k => atWitness φ i)).exs

theorem realizes_at_least_unary_witnesses {M : Type w} [L.Structure M]
    {n : ℕ} (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M) (k : ℕ) :
    (atLeastUnaryWitnesses φ k).Realize a ↔ Nonempty (Fin k ↪ UnarySolutions φ a) := by
  rw [atLeastUnaryWitnesses, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_inf, realizes_distinct_witnesses,
    BoundedFormula.realize_iInf, realizes_at_witness]
  constructor
  · rintro ⟨xs, inj, each⟩
    exact ⟨⟨fun i => ⟨xs i, each i⟩, fun _ _ eq => inj (congrArg Subtype.val eq)⟩⟩
  · rintro ⟨e⟩
    exact ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

private theorem infinite_complement_of_finite_unary_solutions {M : Type w} [L.Structure M]
    [Infinite M] {n : ℕ} (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M)
    (finite : Finite (UnarySolutions φ a)) : Infinite (UnarySolutions φ.not a) := by
  classical
  letI := finite
  by_contra h
  letI := Finite.of_not_infinite h
  let decode : UnarySolutions φ a ⊕ UnarySolutions φ.not a → M := Sum.elim Subtype.val Subtype.val
  let place (x : M) : UnarySolutions φ a ⊕ UnarySolutions φ.not a :=
    if hx : φ.Realize a (fun _ => x) then .inl ⟨x,hx⟩
    else .inr ⟨x, BoundedFormula.realize_not.mpr hx⟩
  have leftInverse : Function.LeftInverse decode place := by
    intro x
    by_cases hx : φ.Realize a (fun _ => x) <;> simp [place, decode, hx]
  exact (Finite.not_infinite (Finite.of_injective place leftInverse.injective)) inferInstance

private theorem infinite_of_distinct_finite_witnesses (M : Type w)
    (all : ∀ k : ℕ, Nonempty (Fin k ↪ M)) : Infinite M := by
  classical
  by_contra h
  letI : Finite M := Finite.of_not_infinite h
  letI := Fintype.ofFinite M
  obtain ⟨e⟩ := all (Fintype.card M + 1)
  have card := Fintype.card_le_of_injective e e.injective
  exact (Nat.not_succ_le_self (Fintype.card M)) (by simpa only [Fintype.card_fin] using card)

private theorem finitely_many_unary_witnesses_have_uniform_bound {T : L.Theory}
    (minimal : StronglyMinimalTheory T) {n : ℕ} (φ : L.BoundedFormula (Fin n) 1) :
    ∃ N : ℕ, ∀ (M : Theory.ModelType.{u,v,max u v} T) (a : Fin n → M),
      Finite (UnarySolutions φ a) → ¬ Nonempty (Fin (N + 1) ↪ UnarySolutions φ a) := by
  classical
  by_contra noBound
  push Not at noBound
  let formula (k : ℕ) (positive : Bool) : L.Formula (Fin n) :=
    atLeastUnaryWitnesses (if positive then φ else φ.not) k
  let named (p : ℕ × Bool) : (L[[Fin n]]).Sentence := Formula.equivSentence (formula p.1 p.2)
  let W := (L.lhomWithConstants (Fin n)).onTheory T ∪ Set.range named
  have sat : W.IsSatisfiable := by
    apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    intro Δ subset
    let growth := Δ.filter (· ∈ Set.range named)
    have preimage (σ : growth) : ∃ pair, named pair = σ.val := (Finset.mem_filter.mp σ.property).2
    choose idx represents using preimage
    let N := Finset.univ.sup (fun σ : growth => (idx σ).1)
    obtain ⟨M,a,finite,⟨enough⟩⟩ := noBound N
    letI : Infinite M := (minimal M).1
    letI : Infinite (UnarySolutions φ.not a) := infinite_complement_of_finite_unary_solutions φ a finite
    letI : (constantsOn (Fin n)).Structure M := constantsOn.structure a
    haveI : M ⊨ (Δ : (L[[Fin n]]).Theory) := by
      constructor
      intro σ mem
      rcases subset mem with old | new
      · exact ((LHom.onTheory_model _ _).mpr M.is_model).realize_of_mem σ old
      · let q : growth := ⟨σ, Finset.mem_filter.mpr ⟨mem,new⟩⟩
        have le : (idx q).1 ≤ N := Finset.le_sup (f := fun s : growth => (idx s).1) (Finset.mem_univ q)
        change M ⊨ q.val
        rw [← represents q]
        apply (Formula.realize_equivSentence M _).mpr
        apply (realizes_at_least_unary_witnesses _ a _).mpr
        change Nonempty (Fin (idx q).1 ↪ UnarySolutions (if (idx q).2 then φ else φ.not) a)
        cases (idx q).2
        · simp only [Bool.false_eq_true, if_false]
          let e : Fin (idx q).1 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
          exact ⟨e.trans (Infinite.natEmbedding (UnarySolutions φ.not a))⟩
        · simp only [if_true]
          exact ⟨(Fin.castLEEmb (le.trans (Nat.le_succ N))).trans enough⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨P⟩ := sat
  letI : L.Structure P := (L.lhomWithConstants (Fin n)).reduct P
  letI : (L.lhomWithConstants (Fin n)).IsExpansionOn P := LHom.isExpansionOn_reduct _ _
  let a (i : Fin n) : P := L.con i
  haveI : P ⊨ T := (LHom.onTheory_model _ _).mp (P.is_model.mono Set.subset_union_left)
  let M := Theory.ModelType.of T P
  have all (k : ℕ) (positive : Bool) :
      Nonempty (Fin k ↪ UnarySolutions (if positive then φ else φ.not) a) :=
    (realizes_at_least_unary_witnesses _ a _).mp
      ((Formula.realize_equivSentence P _).mp
        (P.is_model.realize_of_mem (named (k,positive)) (Or.inr ⟨(k,positive),rfl⟩)))
  have pos : Infinite (UnarySolutions φ a) :=
    infinite_of_distinct_finite_witnesses _ (fun k => by simpa using all k true)
  have neg : Infinite (UnarySolutions φ.not a) :=
    infinite_of_distinct_finite_witnesses _ (fun k => by simpa using all k false)
  rcases (minimal M).2 φ a with fp | fn
  · exact Finite.not_infinite fp pos
  · exact Finite.not_infinite fn neg

/-- A common finite bound controls both finite and cofinite sides of a unary
formula. At least one more witness characterizes an infinite fiber.

Math Workspace anchor: h-285392625fe4921a -/
theorem strongly_minimal_uniform_finiteness {T : L.Theory} (minimal : StronglyMinimalTheory T)
    {n : ℕ} (φ : L.BoundedFormula (Fin n) 1) :
    ∃ N : ℕ, ∀ (M : Theory.ModelType.{u,v,max u v} T) (a : Fin n → M),
      (Finite (UnarySolutions φ a) → Nat.card (UnarySolutions φ a) ≤ N) ∧
      (Finite (UnarySolutions φ.not a) → Nat.card (UnarySolutions φ.not a) ≤ N) ∧
      ((atLeastUnaryWitnesses φ (N + 1)).Realize a ↔ Infinite (UnarySolutions φ a)) := by
  classical
  obtain ⟨P, pos⟩ := finitely_many_unary_witnesses_have_uniform_bound minimal φ
  obtain ⟨Q, neg⟩ := finitely_many_unary_witnesses_have_uniform_bound minimal φ.not
  let N := max P Q
  refine ⟨N, fun M a => ⟨?_, ?_, ?_⟩⟩
  · intro finite
    letI := finite
    letI := Fintype.ofFinite (UnarySolutions φ a)
    by_contra bad
    have actual : P + 1 ≤ Fintype.card (UnarySolutions φ a) := by
      simp only [Nat.card_eq_fintype_card, not_le] at bad
      exact (le_max_left P Q).trans_lt bad
    exact pos M a finite ⟨(Fin.castLEEmb actual).trans (Fintype.equivFin _).symm.toEmbedding⟩
  · intro finite
    letI := finite
    letI := Fintype.ofFinite (UnarySolutions φ.not a)
    by_contra bad
    have actual : Q + 1 ≤ Fintype.card (UnarySolutions φ.not a) := by
      simp only [Nat.card_eq_fintype_card, not_le] at bad
      exact (le_max_right P Q).trans_lt bad
    exact neg M a finite ⟨(Fin.castLEEmb actual).trans (Fintype.equivFin _).symm.toEmbedding⟩
  · rw [realizes_at_least_unary_witnesses]
    constructor
    · rintro ⟨e⟩
      by_contra notInfinite
      exact pos M a (Finite.of_not_infinite notInfinite)
        ⟨(Fin.castLEEmb (Nat.succ_le_succ (le_max_left P Q))).trans e⟩
    · intro infinite
      letI := infinite
      let e : Fin (N + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
      exact ⟨e.trans (Infinite.natEmbedding (UnarySolutions φ a))⟩

end MathLibrary.ModelTheory
