import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Complexity

/-!
# Elementary embeddings into the union of a chain

The directed limit is Mathlib's quotient construction for the union. Every
canonical embedding into it is elementary when the transition embeddings are
elementary.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w z t

variable {L : Language.{u,v}} {ι : Type w} [Preorder ι] [IsDirectedOrder ι]
variable [Nonempty ι] {G : ι → Type z} [∀ i, L.Structure (G i)]

section

variable (maps : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
variable [DirectedSystem G fun i j h => (maps i j h).toEmbedding]

local notation "transition" => (fun i j h => ElementaryEmbedding.toEmbedding (maps i j h))

local notation "limit" => Language.DirectLimit G transition

local notation "stage" => Language.DirectLimit.of L ι G transition

private theorem realizes_at_stage {α : Type t} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ (i : ι) (a : α → G i) (xs : Fin n → G i),
      φ.Realize (stage i ∘ a) (stage i ∘ xs) ↔ φ.Realize a xs := by
  induction φ with
  | falsum => intro i a xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro i a xs
    exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding (stage i)
  | rel r terms =>
    intro i a xs
    exact (BoundedFormula.IsAtomic.rel r terms).isQF.realize_embedding (stage i)
  | imp p q hp hq =>
    intro i a xs
    simp only [BoundedFormula.realize_imp, hp i a xs, hq i a xs]
  | all p hp =>
    intro i a xs
    simp only [BoundedFormula.realize_all]
    constructor
    · intro holds x
      apply (hp i a (Fin.snoc xs x)).mp
      rw [Fin.comp_snoc]
      exact holds (stage i x)
    · intro holds x
      obtain ⟨j, y, xy⟩ := Language.DirectLimit.exists_of x
      obtain ⟨k, ik, jk⟩ := directed_of (· ≤ ·) i j
      let e := maps i k ik
      let d := maps j k jk
      have allAtK := (e.map_boundedFormula p.all a xs).mpr (BoundedFormula.realize_all.mpr holds)
      have atK := BoundedFormula.realize_all.mp allAtK (d y)
      have atLimit := (hp k (e ∘ a) (Fin.snoc (e ∘ xs) (d y))).mpr atK
      have fixEarlier (b : G i) : stage k (e b) = stage i b := Language.DirectLimit.of_f
      have fixWitness : stage k (d y) = x := Language.DirectLimit.of_f.trans xy
      have params : stage k ∘ (e ∘ a) = stage i ∘ a := funext fun b => fixEarlier (a b)
      have tuple : stage k ∘ (e ∘ xs) = stage i ∘ xs := funext fun b => fixEarlier (xs b)
      rw [Fin.comp_snoc, params, tuple, fixWitness] at atLimit
      exact atLimit

/-- Math Workspace anchor: h-452d0b9446741554 (初等链的并).
Every stage embeds elementarily into the directed limit of elementary maps. -/
noncomputable def elementary_embedding_into_direct_limit (i : ι) : G i ↪ₑ[L] limit where
  toFun := stage i
  map_formula' n φ x := by
    have holds := realizes_at_stage maps φ i x default
    rw [Unique.eq_default (stage i ∘ (default : Fin 0 → G i))] at holds
    exact holds

theorem elementary_embedding_into_direct_limit_apply (i : ι) (x : G i) :
    elementary_embedding_into_direct_limit maps i x = stage i x :=
  rfl

end

end MathLibrary.ModelTheory
