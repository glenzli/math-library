import MathLibrary.ModelTheory.UniversalTheoryEmbeddings
import MathLibrary.ModelTheory.RobinsonCriterion
import MathLibrary.ModelTheory.ElementaryChainLimits

/-!
# Uniqueness of model companions

Alternating embeddings give two elementary chains. Their direct limits are
canonically isomorphic because each stage on either side maps into a later
stage on the other side.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

variable {L : Language.{u,v}}

/-- A model companion is model complete and has the same embedding possibilities. -/
def ModelCompanion (S T : L.Theory) : Prop :=
  ModelComplete T ∧ ModelsEmbed S T ∧ ModelsEmbed T S

private theorem nat_transition_succ {A : ℕ → Type w} [∀ i, L.Structure (A i)]
    (f : ∀ i, A i ↪[L] A (i + 1)) {i j : ℕ} (h : i ≤ j) (x : A i) :
    Language.DirectedSystem.natLERec f i (j + 1) (Nat.le.step h) x =
      f j (Language.DirectedSystem.natLERec f i j h x) := by
  simp only [Language.DirectedSystem.coe_natLERec]
  exact Nat.leRecOn_succ h x

section AlternatingLimits

variable {A B : ℕ → Type w} [∀ i, L.Structure (A i)] [∀ i, L.Structure (B i)]
variable (f : ∀ i, A i ↪[L] B i) (g : ∀ i, B i ↪[L] A (i + 1))

private def firstSteps (i : ℕ) : A i ↪[L] A (i + 1) := (g i).comp (f i)

private def secondSteps (i : ℕ) : B i ↪[L] B (i + 1) := (f (i + 1)).comp (g i)

local notation "moveA" => Language.DirectedSystem.natLERec (firstSteps f g)

local notation "moveB" => Language.DirectedSystem.natLERec (secondSteps f g)

private theorem alternating_square {i j : ℕ} (hij : i ≤ j) (x : A i) :
    moveB i j hij (f i x) = f j (moveA i j hij x) := by
  induction j, hij using Nat.le_induction with
  | base =>
    simp only [Language.DirectedSystem.coe_natLERec, Nat.leRecOn_self]
  | succ j h ih =>
    rw [nat_transition_succ (secondSteps f g) h, nat_transition_succ (firstSteps f g) h, ih]
    rfl

private noncomputable def equivalent_alternating_limits :
    Language.DirectLimit A moveA ≃[L] Language.DirectLimit B moveB := by
  let intoA := Language.DirectLimit.of L ℕ A moveA
  let intoB := Language.DirectLimit.of L ℕ B moveB
  let intoLimit (i : ℕ) := (intoB i).comp (f i)
  have compatible (i j : ℕ) (hij : i ≤ j) (x : A i) :
      intoLimit j (moveA i j hij x) = intoLimit i x := by
    change intoB j (f j (moveA i j hij x)) = intoB i (f i x)
    rw [← alternating_square f g hij x]
    exact Language.DirectLimit.of_f
  let lift := Language.DirectLimit.lift L ℕ A moveA intoLimit compatible
  have surj : Function.Surjective lift := by
    intro y
    obtain ⟨i, b, hb⟩ := Language.DirectLimit.exists_of y
    refine ⟨intoA (i + 1) (g i b), ?_⟩
    rw [← hb, Language.DirectLimit.lift_of]
    change intoB (i + 1) (secondSteps f g i b) = intoB i b
    have step : moveB i (i + 1) (Nat.le.step (Nat.le_refl i)) b = secondSteps f g i b := by
      rw [nat_transition_succ (secondSteps f g) (Nat.le_refl i)]
      simp only [Language.DirectedSystem.coe_natLERec, Nat.leRecOn_self]
    rw [← step]
    exact Language.DirectLimit.of_f
  exact ⟨_root_.Equiv.ofBijective lift ⟨lift.injective, surj⟩, lift.map_fun, lift.map_rel⟩

end AlternatingLimits

private theorem nonempty_elementary_stage_of_elementary_transitions
    {A : ℕ → Type w} [∀ i, L.Structure (A i)]
    (transition : ∀ i j, i ≤ j → A i ↪[L] A j)
    [DirectedSystem A fun i j hij => transition i j hij]
    (elementary : ∃ j : ∀ i k, i ≤ k → A i ↪ₑ[L] A k,
      (fun i k hik => (j i k hik).toEmbedding) = transition)
    (i : ℕ) : Nonempty (A i ↪ₑ[L] Language.DirectLimit A transition) := by
  obtain ⟨j, rfl⟩ := elementary
  exact ⟨elementary_embedding_into_direct_limit j i⟩

private theorem nonempty_elementary_stage_of_model_complete {T : L.Theory}
    (complete : ModelComplete T) (A : ℕ → Theory.ModelType.{u,v,max u v} T)
    (transition : ∀ i j, i ≤ j → A i ↪[L] A j)
    [DirectedSystem (fun i => (A i : Type (max u v))) fun i j hij => transition i j hij]
    (i : ℕ) : Nonempty (A i ↪ₑ[L] Language.DirectLimit (fun i => A i) transition) := by
  classical
  apply nonempty_elementary_stage_of_elementary_transitions transition ?_ i
  have h (i j : ℕ) (hij : i ≤ j) :
      ∃ e : A i ↪ₑ[L] A j, ∀ x : A i, e x = transition i j hij x :=
    complete (A i) (A j) (transition i j hij)
  choose e agrees using h
  refine ⟨e, funext fun i => funext fun j => funext fun hij => ?_⟩
  ext x
  exact agrees i j hij x

private structure SuccessorPair (S T : L.Theory) (A : Theory.ModelType.{u,v,max u v} S) where
  middle : Theory.ModelType.{u,v,max u v} T
  next : Theory.ModelType.{u,v,max u v} S
  left : A ↪[L] middle
  right : middle ↪[L] next

private noncomputable def choose_pair {S T : L.Theory} (st : ModelsEmbed S T) (ts : ModelsEmbed T S)
    (A : Theory.ModelType.{u,v,max u v} S) : SuccessorPair S T A := by
  let B := Classical.choose (st A)
  let C := Classical.choose (ts B)
  exact ⟨B, C, Classical.choice (Classical.choose_spec (st A)),
    Classical.choice (Classical.choose_spec (ts B))⟩

private noncomputable def firstChain {S T : L.Theory} (st : ModelsEmbed S T) (ts : ModelsEmbed T S)
    (start : Theory.ModelType.{u,v,max u v} S) : ℕ → Theory.ModelType.{u,v,max u v} S
  | 0 => start
  | n + 1 => (choose_pair st ts (firstChain st ts start n)).next

/-- Model-complete theories with the same universal consequences entail one
another. This direction transports a sentence of the second theory across the
two elementary chains, starting from an arbitrary model of the first. -/
theorem models_of_model_complete_mutual_embeddings {S T : L.Theory}
    (completeS : ModelComplete S) (completeT : ModelComplete T)
    (st : ModelsEmbed S T) (ts : ModelsEmbed T S) (φ : L.Sentence) (φIn : φ ∈ T) :
    S ⊨ᵇ φ := by
  classical
  apply Theory.models_sentence_iff.mpr
  intro start
  let A := firstChain st ts start
  let pairs (i : ℕ) := choose_pair st ts (A i)
  let B (i : ℕ) := (pairs i).middle
  let f (i : ℕ) : A i ↪[L] B i := (pairs i).left
  let g (i : ℕ) : B i ↪[L] A (i + 1) := (pairs i).right
  let fA := Language.DirectedSystem.natLERec (firstSteps f g)
  let fB := Language.DirectedSystem.natLERec (secondSteps f g)
  obtain ⟨eA⟩ := nonempty_elementary_stage_of_model_complete completeS A fA 0
  obtain ⟨eB⟩ := nonempty_elementary_stage_of_model_complete completeT B fB 0
  let cross := (equivalent_alternating_limits f g).toElementaryEmbedding
  have inB := (eB.map_sentence φ).mp ((B 0).is_model.realize_of_mem φ φIn)
  exact (eA.map_sentence φ).mpr ((cross.map_sentence φ).mpr inB)

/-- Math Workspace anchor: h-424c6206bef2424d (模型伴侣唯一).
Two model companions of one theory are equivalent through entailment in
both directions. -/
theorem model_companions_logically_equivalent {T A B : L.Theory}
    (a : ModelCompanion T A) (b : ModelCompanion T B) :
    (∀ φ ∈ A, B ⊨ᵇ φ) ∧ (∀ φ ∈ B, A ⊨ᵇ φ) := by
  have aUniversal := (universalConsequences_eq_iff_mutual_embeddings T A).mpr a.2
  have bUniversal := (universalConsequences_eq_iff_mutual_embeddings T B).mpr b.2
  obtain ⟨ab, ba⟩ := (universalConsequences_eq_iff_mutual_embeddings A B).mp
    (aUniversal.symm.trans bUniversal)
  exact ⟨models_of_model_complete_mutual_embeddings b.1 a.1 ba ab,
    models_of_model_complete_mutual_embeddings a.1 b.1 ab ba⟩

end MathLibrary.ModelTheory
