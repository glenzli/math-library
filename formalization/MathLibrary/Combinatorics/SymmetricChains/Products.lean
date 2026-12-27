import Mathlib.Order.Cover
import Mathlib.Order.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Products of symmetric saturated chain partitions

A rectangle is partitioned into the vertical-then-horizontal paths indexed by their
leftmost first coordinate. Each chain is given by its actual ordered enumeration.
-/

namespace MathLibrary.Combinatorics.SymmetricChains

noncomputable section

universe u v w z

/-- Indexed disjoint chains with consecutive covers and symmetric endpoint ranks. -/
structure SymmetricChainPartition (P : Type u) [PartialOrder P] (rank : P → ℕ) (top : ℕ) where
  Index : Type u
  steps : Index → ℕ
  points : (Σ i, Fin (steps i + 1)) ≃ P
  covers : ∀ i (t : Fin (steps i)), points ⟨i, t.castSucc⟩ ⋖ points ⟨i, t.succ⟩
  rank_at : ∀ i (t : Fin (steps i + 1)), rank (points ⟨i, t⟩) = rank (points ⟨i, 0⟩) + t.val
  endpoint_rank_sum : ∀ i, rank (points ⟨i, 0⟩) + rank (points ⟨i, Fin.last (steps i)⟩) = top

namespace SymmetricChainPartition

variable {P : Type u} [PartialOrder P] {rank : P → ℕ} {top : ℕ}

/-- Saturation gives the strictly increasing order along the entire chain. -/
theorem chain_strictMono (D : SymmetricChainPartition P rank top) (i : D.Index) :
    StrictMono (fun t : Fin (D.steps i + 1) => D.points ⟨i, t⟩) :=
  Fin.strictMono_iff_lt_succ.mpr (fun t => (D.covers i t).lt)

/-- Renaming the elements by an order isomorphism transports all chain data. -/
def transport {Q : Type u} [PartialOrder Q] (D : SymmetricChainPartition P rank top)
    (e : P ≃o Q) (newRank : Q → ℕ) (hrank : ∀ x, newRank (e x) = rank x) :
    SymmetricChainPartition Q newRank top where
  Index := D.Index
  steps := D.steps
  points := D.points.trans e.toEquiv
  covers i t := (apply_covBy_apply_iff e).mpr (D.covers i t)
  rank_at i t := by
    change newRank (e (D.points ⟨i, t⟩)) = newRank (e (D.points ⟨i, 0⟩)) + t.val
    rw [hrank, hrank]
    exact D.rank_at i t
  endpoint_rank_sum i := by
    change newRank (e (D.points ⟨i, 0⟩)) + newRank (e (D.points ⟨i, Fin.last (D.steps i)⟩)) = top
    rw [hrank, hrank]
    exact D.endpoint_rank_sum i

end SymmetricChainPartition

abbrev Rectangle (m n : ℕ) := Fin (m + 1) × Fin (n + 1)

/-- Rank in the product is the sum of the two coordinate ranks. -/
def rectangle_rank {m n : ℕ} (p : Rectangle m n) : ℕ := p.1.val + p.2.val

def rectangle_steps {m : ℕ} (n : ℕ) (r : Fin (m + 1)) : ℕ := m + n - 2 * r.val

/-- The positions on one path, including the corner exactly once. -/
def rectangle_point {m n : ℕ} (hmn : m ≤ n) (r : Fin (m + 1))
    (t : Fin (rectangle_steps n r + 1)) : Rectangle m n := by
  have hr := r.isLt
  have ht := t.isLt
  unfold rectangle_steps at ht
  exact (⟨r.val + (t.val - (n - r.val)), by omega⟩, ⟨min t.val (n - r.val), by omega⟩)

theorem rectangle_point_coordinates {m n : ℕ} (hmn : m ≤ n) (r : Fin (m + 1))
    (t : Fin (rectangle_steps n r + 1)) :
    (rectangle_point hmn r t).1.val = r.val + (t.val - (n - r.val)) ∧
    (rectangle_point hmn r t).2.val = min t.val (n - r.val) := ⟨rfl, rfl⟩

private theorem rectangle_rank_point {m n : ℕ} (hmn : m ≤ n) (r : Fin (m + 1))
    (t : Fin (rectangle_steps n r + 1)) : rectangle_rank (rectangle_point hmn r t) = r.val + t.val := by
  change r.val + (t.val - (n - r.val)) + min t.val (n - r.val) = r.val + t.val
  omega

private theorem rectangle_point_index {m n : ℕ} (hmn : m ≤ n) (r : Fin (m + 1))
    (t : Fin (rectangle_steps n r + 1)) :
    min (rectangle_point hmn r t).1.val (n - (rectangle_point hmn r t).2.val) = r.val := by
  change min (r.val + (t.val - (n - r.val))) (n - min t.val (n - r.val)) = r.val
  have hr := r.isLt
  omega

private theorem rectangle_points_bijective {m n : ℕ} (hmn : m ≤ n) :
    Function.Bijective (fun x : Σ r : Fin (m + 1), Fin (rectangle_steps n r + 1) =>
      rectangle_point hmn x.1 x.2) := by
  constructor
  · rintro ⟨r, t⟩ ⟨s, u⟩ equal
    have same_index : r = s := by
      apply Fin.ext
      have e := congrArg (fun p : Rectangle m n => min p.1.val (n - p.2.val)) equal
      exact (rectangle_point_index hmn r t).symm.trans (e.trans (rectangle_point_index hmn s u))
    subst s
    apply congrArg (Sigma.mk r)
    apply Fin.ext
    have e := congrArg rectangle_rank equal
    change rectangle_rank (rectangle_point hmn r t) = rectangle_rank (rectangle_point hmn r u) at e
    rw [rectangle_rank_point, rectangle_rank_point] at e
    omega
  · rintro ⟨i, j⟩
    let r : Fin (m + 1) := ⟨min i.val (n - j.val), by have := i.isLt; omega⟩
    have hi := i.isLt
    have hj := j.isLt
    have hr : r.val = min i.val (n - j.val) := rfl
    let t : Fin (rectangle_steps n r + 1) := ⟨i.val + j.val - r.val, by
      unfold rectangle_steps
      omega⟩
    have ht : t.val = i.val + j.val - r.val := rfl
    refine ⟨⟨r, t⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change r.val + (t.val - (n - r.val)) = i.val
      omega
    · change min t.val (n - r.val) = j.val
      omega

private theorem fin_covBy_of_val {n : ℕ} {a b : Fin n} (increment : b.val = a.val + 1) : a ⋖ b := by
  refine ⟨?_, ?_⟩
  · change a.val < b.val
    omega
  · intro c hac hcb
    change a.val < c.val at hac
    change c.val < b.val at hcb
    omega

private theorem rectangle_point_covers {m n : ℕ} (hmn : m ≤ n) (r : Fin (m + 1))
    (t : Fin (rectangle_steps n r)) : rectangle_point hmn r t.castSucc ⋖ rectangle_point hmn r t.succ := by
  apply Prod.covBy_iff.mpr
  by_cases beforeCorner : t.val < n - r.val
  · right
    refine ⟨fin_covBy_of_val ?_, Fin.ext ?_⟩
    · change min (t.val + 1) (n - r.val) = min t.val (n - r.val) + 1
      omega
    · change r.val + (t.val - (n - r.val)) = r.val + (t.val + 1 - (n - r.val))
      omega
  · left
    refine ⟨fin_covBy_of_val ?_, Fin.ext ?_⟩
    · change r.val + (t.val + 1 - (n - r.val)) = r.val + (t.val - (n - r.val)) + 1
      omega
    · change min t.val (n - r.val) = min (t.val + 1) (n - r.val)
      omega

/-- For `m ≤ n`, there are `m + 1` chains with the textbook's ranges and ranks. -/
def rectangle_partition_of_le {m n : ℕ} (hmn : m ≤ n) :
    SymmetricChainPartition (Rectangle m n) rectangle_rank (m + n) where
  Index := Fin (m + 1)
  steps := rectangle_steps n
  points := Equiv.ofBijective (fun x => rectangle_point hmn x.1 x.2) (rectangle_points_bijective hmn)
  covers := rectangle_point_covers hmn
  rank_at r t := by
    change rectangle_rank (rectangle_point hmn r t) = rectangle_rank (rectangle_point hmn r 0) + t.val
    rw [rectangle_rank_point, rectangle_rank_point]
    rfl
  endpoint_rank_sum r := by
    change rectangle_rank (rectangle_point hmn r 0) +
      rectangle_rank (rectangle_point hmn r (Fin.last (rectangle_steps n r))) = m + n
    rw [rectangle_rank_point, rectangle_rank_point]
    change r.val + 0 + (r.val + rectangle_steps n r) = m + n
    unfold rectangle_steps
    have hr := r.isLt
    omega

/-- The same rectangular construction after swapping columns when necessary. -/
def rectangle_partition (m n : ℕ) : SymmetricChainPartition (Rectangle m n) rectangle_rank (m + n) :=
  if h : m ≤ n then rectangle_partition_of_le h
  else by
    have swapped := (rectangle_partition_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))).transport
      (OrderIso.prodComm : Rectangle n m ≃o Rectangle m n) rectangle_rank
      (fun x => by change x.2.val + x.1.val = x.1.val + x.2.val; omega)
    rwa [Nat.add_comm n m] at swapped

private theorem fin_val_of_covBy {n : ℕ} {a b : Fin n} (cover : a ⋖ b) :
    b.val = a.val + 1 := by
  have hab : a.val < b.val := cover.lt
  by_contra ne
  have gap : a.val + 1 < b.val := by omega
  let middle : Fin n := ⟨a.val + 1, gap.trans b.isLt⟩
  have left : a < middle := by change a.val < a.val + 1; omega
  have right : middle < b := gap
  exact cover.2 left right

private theorem lift_chain_cover {P : Type u} [PartialOrder P] {rank : P → ℕ} {top : ℕ}
    (D : SymmetricChainPartition P rank top) (i : D.Index) {a b : Fin (D.steps i + 1)}
    (local_cover : a ⋖ b) : D.points ⟨i, a⟩ ⋖ D.points ⟨i, b⟩ := by
  have h := fin_val_of_covBy local_cover
  have hb := b.isLt
  let t : Fin (D.steps i) := ⟨a.val, by omega⟩
  have ha : a = t.castSucc := Fin.ext rfl
  have hb' : b = t.succ := Fin.ext h
  simpa only [← ha, ← hb'] using D.covers i t

private def separated_indices {I : Type u} {J : Type v} (A : I → Type w) (B : J → Type z) :
    (Σ p : I × J, A p.1 × B p.2) ≃ (Σ i, A i) × (Σ j, B j) where
  toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
  left_inv := by rintro ⟨⟨i, j⟩, a, b⟩; rfl
  right_inv := by rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩; rfl

/-- Products of symmetric saturated chain partitions have a symmetric saturated chain partition. -/
def SymmetricChainPartition.prod {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {rankP : P → ℕ} {rankQ : Q → ℕ} {topP topQ : ℕ}
    (D : SymmetricChainPartition P rankP topP) (E : SymmetricChainPartition Q rankQ topQ) :
    SymmetricChainPartition (P × Q) (fun p => rankP p.1 + rankQ p.2) (topP + topQ) := by
  let layout (p : D.Index × E.Index) := rectangle_partition (D.steps p.1) (E.steps p.2)
  let index := Σ p : D.Index × E.Index, (layout p).Index
  let steps (s : index) := (layout s.1).steps s.2
  let raw_chains : (Σ i : index, Fin (steps i + 1)) ≃
      (Σ p : D.Index × E.Index, Rectangle (D.steps p.1) (E.steps p.2)) :=
    (Equiv.sigmaAssoc (fun p i => Fin ((layout p).steps i + 1))).trans
      (Equiv.sigmaCongrRight (fun p => (layout p).points))
  let points : (Σ i : index, Fin (steps i + 1)) ≃ P × Q :=
    (raw_chains.trans (separated_indices (fun i => Fin (D.steps i + 1)) (fun j => Fin (E.steps j + 1)))).trans
      (D.points.prodCongr E.points)
  have point_rank (s : index) (t : Fin (steps s + 1)) :
      rankP (points ⟨s, t⟩).1 + rankQ (points ⟨s, t⟩).2 =
        rankP (D.points ⟨s.1.1, 0⟩) + rankQ (E.points ⟨s.1.2, 0⟩) +
          rectangle_rank ((layout s.1).points ⟨s.2, t⟩) := by
    let p := (layout s.1).points ⟨s.2, t⟩
    change rankP (D.points ⟨s.1.1, p.1⟩) + rankQ (E.points ⟨s.1.2, p.2⟩) = _
    rw [D.rank_at, E.rank_at]
    dsimp only [p, rectangle_rank]
    omega
  refine ⟨index, steps, points, ?_, ?_, ?_⟩
  · intro s t
    let x := (layout s.1).points ⟨s.2, t.castSucc⟩
    let y := (layout s.1).points ⟨s.2, t.succ⟩
    have local_cover : x ⋖ y := (layout s.1).covers s.2 t
    change (D.points ⟨s.1.1, x.1⟩, E.points ⟨s.1.2, x.2⟩) ⋖
      (D.points ⟨s.1.1, y.1⟩, E.points ⟨s.1.2, y.2⟩)
    apply Prod.mk_covBy_mk_iff.mpr
    rcases Prod.covBy_iff.mp local_cover with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨lift_chain_cover D s.1.1 hx, congrArg (fun v => E.points ⟨s.1.2, v⟩) hy⟩
    · exact Or.inr ⟨lift_chain_cover E s.1.2 hy, congrArg (fun v => D.points ⟨s.1.1, v⟩) hx⟩
  · intro s t
    change rankP (points ⟨s, t⟩).1 + rankQ (points ⟨s, t⟩).2 =
      rankP (points ⟨s, 0⟩).1 + rankQ (points ⟨s, 0⟩).2 + t.val
    rw [point_rank, point_rank, (layout s.1).rank_at]
    omega
  · intro s
    change (rankP (points ⟨s, 0⟩).1 + rankQ (points ⟨s, 0⟩).2) +
      (rankP (points ⟨s, Fin.last (steps s)⟩).1 + rankQ (points ⟨s, Fin.last (steps s)⟩).2) = topP + topQ
    rw [point_rank, point_rank]
    have hlocal := (layout s.1).endpoint_rank_sum s.2
    have hp := D.endpoint_rank_sum s.1.1
    have hq := E.endpoint_rank_sum s.1.2
    rw [D.rank_at s.1.1 (Fin.last (D.steps s.1.1))] at hp
    rw [E.rank_at s.1.2 (Fin.last (E.steps s.1.2))] at hq
    change rankP (D.points ⟨s.1.1, 0⟩) + (rankP (D.points ⟨s.1.1, 0⟩) + D.steps s.1.1) = topP at hp
    change rankQ (E.points ⟨s.1.2, 0⟩) + (rankQ (E.points ⟨s.1.2, 0⟩) + E.steps s.1.2) = topQ at hq
    change rectangle_rank ((layout s.1).points ⟨s.2, 0⟩) +
      rectangle_rank ((layout s.1).points ⟨s.2, Fin.last (steps s)⟩) = _ at hlocal
    omega

end

end MathLibrary.Combinatorics.SymmetricChains
