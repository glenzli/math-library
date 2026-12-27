import MathLibrary.Combinatorics.SymmetricChains.Products
import Mathlib.Algebra.BigOperators.Fin

/-!
# Symmetric chains in arbitrary finite products

The line is a single chain. The product construction applies inductively to the head
coordinate and the remaining coordinates of a dependent finite tuple.
-/

open scoped BigOperators

namespace MathLibrary.Combinatorics.SymmetricChains.FiniteProducts

noncomputable section

/-- A finite interval is itself one symmetric saturated chain. -/
def single_chain_partition (height : ℕ) :
    SymmetricChainPartition (Fin (height + 1)) Fin.val height where
  Index := Unit
  steps := fun _ => height
  points := (Equiv.sigmaEquivProd Unit (Fin (height + 1))).trans (Equiv.uniqueProd _ _)
  covers := by
    intro _ t
    change t.castSucc ⋖ t.succ
    refine ⟨?_, ?_⟩
    · change t.val < t.val + 1
      omega
    · intro c hleft hright
      change t.val < c.val at hleft
      change c.val < t.val + 1 at hright
      omega
  rank_at := by
    intro _ t
    change t.val = 0 + t.val
    exact (Nat.zero_add _).symm
  endpoint_rank_sum := by
    intro _
    change 0 + height = height
    exact Nat.zero_add _

/-- Sum of the coordinate ranks in a dependent finite tuple. -/
def tuple_rank {n : ℕ} (heights : Fin n → ℕ) (x : (i : Fin n) → Fin (heights i + 1)) : ℕ :=
  ∑ i, (x i).val

/-- Splitting off the first coordinate is an order isomorphism for coordinatewise order. -/
def cons_order_iso {n : ℕ} (heights : Fin (n + 1) → ℕ) :
    (Fin (heights 0 + 1) × ((i : Fin n) → Fin (heights i.succ + 1))) ≃o
      ((i : Fin (n + 1)) → Fin (heights i + 1)) where
  toEquiv := Fin.consEquiv (fun i => Fin (heights i + 1))
  map_rel_iff' := by
    intro x y
    change (∀ i : Fin (n + 1),
      Fin.cons (α := fun j : Fin (n + 1) => Fin (heights j + 1)) x.1 x.2 i ≤
      Fin.cons (α := fun j : Fin (n + 1) => Fin (heights j + 1)) y.1 y.2 i) ↔
      x.1 ≤ y.1 ∧ ∀ i, x.2 i ≤ y.2 i
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

/-- A product of a finite list of finite chains has a symmetric saturated chain partition. -/
def finite_product_partition : {n : ℕ} → (heights : Fin n → ℕ) →
    SymmetricChainPartition ((i : Fin n) → Fin (heights i + 1)) (tuple_rank heights) (∑ i, heights i)
  | 0, heights => {
      Index := Unit
      steps := fun _ => 0
      points := {
        toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ⟨(), 0⟩
        left_inv := by rintro ⟨⟨⟩, t⟩; have eq : t = 0 := Fin.ext (by have := t.isLt; omega); subst t; rfl
        right_inv := by intro x; funext i; exact Fin.elim0 i
      }
      covers := fun _ t => Fin.elim0 t
      rank_at := by
        intro _ t
        have eq : t = 0 := Fin.ext (by have := t.isLt; omega)
        subst t
        rfl
      endpoint_rank_sum := by intro _; simp [tuple_rank]
    }
  | n + 1, heights => by
      let tail := finite_product_partition (n := n) (fun i => heights i.succ)
      let combined := (single_chain_partition (heights 0)).prod tail
      have transported := combined.transport (cons_order_iso heights) (tuple_rank heights) (fun x => by
        change tuple_rank heights (Fin.cons x.1 x.2) = x.1.val + tuple_rank (fun i => heights i.succ) x.2
        simp only [tuple_rank, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ])
      rw [Fin.sum_univ_succ]
      exact transported

/-- The Boolean cube, with its usual number-of-ones rank. -/
def boolean_cube_partition (n : ℕ) :
    SymmetricChainPartition (Fin n → Fin 2) (fun x => ∑ i, (x i).val) n := by
  have C := finite_product_partition (n := n) (fun _ => 1)
  simpa [tuple_rank] using C

end

end MathLibrary.Combinatorics.SymmetricChains.FiniteProducts
