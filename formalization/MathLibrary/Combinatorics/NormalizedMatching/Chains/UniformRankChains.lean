import MathLibrary.Combinatorics.NormalizedMatching.Transport.UniformTransport
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Uniform distributions on finite rank chains

A path chooses one vertex in each rank. Its weight is obtained by extending
an already sampled prefix with the rescaled transport at its final rank.
The reverse implication takes the joint marginal on each pair of adjacent ranks.
-/

namespace MathLibrary.Combinatorics.NormalizedMatching.RankChains

open scoped BigOperators Classical

noncomputable section

universe u

/-- A choice of one vertex in every rank. -/
abbrev RankPath {h : ℕ} (A : Fin (h + 1) → Type*) := (i : Fin (h + 1)) → A i

/-- A relation for each successive pair of ranks. -/
abbrev AdjacentRelations {h : ℕ} (A : Fin (h + 1) → Type*) :=
  (i : Fin h) → A i.castSucc → A i.succ → Prop

section FiniteRanks

variable {h : ℕ} {A : Fin (h + 1) → Type*} [∀ i, Fintype (A i)]

/-- The weight of all paths whose vertex at rank `i` is `x`. -/
def marginal (weight : RankPath A → ℝ) (i : Fin (h + 1)) (x : A i) : ℝ :=
  ∑ p : RankPath A, if p i = x then weight p else 0

/-- A finite probability distribution supported on chains, with uniform rank marginals. -/
structure UniformRankChainDistribution (E : AdjacentRelations A) where
  weight : RankPath A → ℝ
  nonneg : ∀ p, 0 ≤ weight p
  total : ∑ p, weight p = 1
  off_edge : ∀ p i, ¬ E i (p i.castSucc) (p i.succ) → weight p = 0
  uniform : ∀ i x, marginal weight i x = 1 / Fintype.card (A i)

/-- Every path with positive probability follows the relation at every step. -/
theorem adjacent_of_positive {E : AdjacentRelations A} (D : UniformRankChainDistribution E)
    {p : RankPath A} (hp : 0 < D.weight p) (i : Fin h) : E i (p i.castSucc) (p i.succ) := by
  by_contra hn
  exact (ne_of_gt hp) (D.off_edge p i hn)

/-- If the adjacent edges are strict comparisons, each positive-weight path is a chain. -/
theorem strictMono_of_positive {E : AdjacentRelations A} (D : UniformRankChainDistribution E)
    {P : Type*} [Preorder P] (vertex : (i : Fin (h + 1)) → A i → P)
    (edge_lt : ∀ i x y, E i x y → vertex i.castSucc x < vertex i.succ y)
    {p : RankPath A} (hp : 0 < D.weight p) : StrictMono (fun i => vertex i (p i)) :=
  Fin.strictMono_iff_lt_succ.mpr fun i => edge_lt i _ _ (adjacent_of_positive D hp i)

private theorem sum_by_marginal (weight : RankPath A → ℝ) (i : Fin (h + 1)) (f : A i → ℝ) :
    (∑ x, marginal weight i x * f x) = ∑ p, weight p * f (p i) := by
  unfold marginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [ite_mul]

end FiniteRanks

section Transition

variable {L R : Type*} [Fintype L] [Fintype R] {E : L → R → Prop}

/-- The transition probability from `x` to `y` is `|L|` times the transport weight. -/
def transition (T : UniformTransport E ℝ) (x : L) (y : R) : ℝ :=
  (Fintype.card L : ℝ) * T.weight x y

theorem transition_row [Nonempty L] (T : UniformTransport E ℝ) (x : L) :
    ∑ y, transition T x y = 1 := by
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [transition, ← Finset.mul_sum, T.row]
  rw [mul_one_div, div_self hL]

theorem uniform_transition_col [Nonempty L] (T : UniformTransport E ℝ) (y : R) :
    ∑ x, (1 / (Fintype.card L : ℝ)) * transition T x y = 1 / Fintype.card R := by
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [transition, ← mul_assoc, div_mul_cancel₀ 1 hL, one_mul] using T.col y

end Transition

/-- A single rank has the uniform distribution on its vertices. -/
def singleRank {A : Fin 1 → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (E : AdjacentRelations A) : UniformRankChainDistribution E := by
  let e : RankPath A ≃ A 0 := Equiv.piUnique A
  have hA : (Fintype.card (A 0) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun _ => 1 / (Fintype.card (A 0) : ℝ), ?_, ?_, ?_, ?_⟩
  · intro p
    positivity
  · calc
      _ = ∑ _x : A 0, (1 / (Fintype.card (A 0) : ℝ)) := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 1 := by simp [div_eq_mul_inv, hA]
  · intro p i
    exact Fin.elim0 i
  · intro i x
    have hi : i = 0 := Fin.eq_zero i
    subst i
    calc
      marginal _ 0 x = ∑ y : A 0, if y = x then (1 / (Fintype.card (A 0) : ℝ)) else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by simp

section Append

variable {h : ℕ} {A : Fin (h + 2) → Type*} [∀ i, Fintype (A i)]

/-- The original ranks with the final rank omitted. -/
abbrev PrefixLayers (A : Fin (h + 2) → Type u) : Fin (h + 1) → Type u := fun i => A i.castSucc

/-- The adjacent relations among the original prefix ranks. -/
abbrev prefixRelations (E : AdjacentRelations A) : AdjacentRelations (PrefixLayers A) :=
  fun i => E i.castSucc

private theorem sum_paths_snoc (f : RankPath A → ℝ) :
    ∑ p, f p = ∑ q : RankPath (PrefixLayers A), ∑ y : A (Fin.last (h + 1)), f (Fin.snoc q y) := by
  let e : RankPath (PrefixLayers A) × A (Fin.last (h + 1)) ≃ RankPath A :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv A)
  calc
    _ = ∑ v : RankPath (PrefixLayers A) × A (Fin.last (h + 1)), f (e v) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

variable {E : AdjacentRelations A}

/-- Extend the probability of a prefix by multiplying by the final transition probability. -/
def appendWeight (D : UniformRankChainDistribution (prefixRelations E))
    (T : UniformTransport (E (Fin.last h)) ℝ) (p : RankPath A) : ℝ :=
  D.weight (Fin.init p) * transition T (p (Fin.last h).castSucc) (p (Fin.last (h + 1)))

theorem appendWeight_snoc (D : UniformRankChainDistribution (prefixRelations E))
    (T : UniformTransport (E (Fin.last h)) ℝ) (q : RankPath (PrefixLayers A))
    (y : A (Fin.last (h + 1))) :
    appendWeight D T (Fin.snoc q y) = D.weight q * transition T (q (Fin.last h)) y := by
  simp [appendWeight]

theorem appendWeight_prefix_mass [∀ i, Nonempty (A i)]
    (D : UniformRankChainDistribution (prefixRelations E)) (T : UniformTransport (E (Fin.last h)) ℝ)
    (q : RankPath (PrefixLayers A)) :
    ∑ y : A (Fin.last (h + 1)), appendWeight D T (Fin.snoc q y) = D.weight q := by
  simp only [appendWeight_snoc, ← Finset.mul_sum]
  have hrow : (∑ y : A (Fin.last (h + 1)), transition T (q (Fin.last h)) y) = 1 :=
    transition_row T (q (Fin.last h))
  exact (congrArg (D.weight q * ·) hrow).trans (mul_one _)

/-- Conditioning on a positive-weight prefix gives the transition from its final vertex. -/
theorem appendWeight_conditional [∀ i, Nonempty (A i)]
    (D : UniformRankChainDistribution (prefixRelations E)) (T : UniformTransport (E (Fin.last h)) ℝ)
    (q : RankPath (PrefixLayers A)) (hq : D.weight q ≠ 0) (y : A (Fin.last (h + 1))) :
    appendWeight D T (Fin.snoc q y) / (∑ z, appendWeight D T (Fin.snoc q z)) =
      transition T (q (Fin.last h)) y := by
  rw [appendWeight_prefix_mass, appendWeight_snoc, mul_comm (D.weight q), mul_div_cancel_right₀ _ hq]

/-- Extending by one rank preserves the earlier marginals and gives a uniform new marginal. -/
def appendRank [∀ i, Nonempty (A i)]
    (D : UniformRankChainDistribution (prefixRelations E)) (T : UniformTransport (E (Fin.last h)) ℝ) :
    UniformRankChainDistribution E := by
  refine ⟨appendWeight D T, ?_, ?_, ?_, ?_⟩
  · intro p
    exact mul_nonneg (D.nonneg _) (mul_nonneg (Nat.cast_nonneg _) (T.nonneg _ _))
  · rw [sum_paths_snoc]
    simpa only [appendWeight_prefix_mass] using D.total
  · intro p i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hn
      have hz : T.weight (p (Fin.last h).castSucc) (p (Fin.last (h + 1))) = 0 := T.off_edge _ _ hn
      simp only [appendWeight, transition, hz, mul_zero]
    · intro hn
      have hz : D.weight (Fin.init p) = 0 := D.off_edge (Fin.init p) j hn
      simp [appendWeight, hz]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro y
      unfold marginal
      rw [sum_paths_snoc]
      simp only [Fin.snoc_last, appendWeight_snoc]
      calc
        _ = ∑ q : RankPath (PrefixLayers A), D.weight q * transition T (q (Fin.last h)) y := by
          apply Finset.sum_congr rfl
          intro q _
          simp
        _ = ∑ x, marginal D.weight (Fin.last h) x * transition T x y :=
          (sum_by_marginal D.weight (Fin.last h) (fun x => transition T x y)).symm
        _ = _ := by
          simp only [D.uniform]
          exact uniform_transition_col T y
    · intro x
      unfold marginal
      rw [sum_paths_snoc]
      simp only [Fin.snoc_castSucc]
      calc
        _ = ∑ q : RankPath (PrefixLayers A), if q j = x then D.weight q else 0 := by
          apply Finset.sum_congr rfl
          intro q _
          by_cases hx : q j = x
          · simp only [hx, if_true, appendWeight_prefix_mass]
          · simp [hx]
        _ = _ := D.uniform j x

end Append

variable {h : ℕ} {A : Fin (h + 1) → Type*} [∀ i, Fintype (A i)]

/-- Starting at the uniform first rank and extending once per relation constructs the whole law. -/
def distributionOfTransports [∀ i, Nonempty (A i)] {E : AdjacentRelations A}
    (T : ∀ i, UniformTransport (E i) ℝ) :
    UniformRankChainDistribution E := by
  induction h with
  | zero => exact singleRank E
  | succ h ih => exact appendRank (ih (fun j => T j.castSucc)) (T (Fin.last h))

/-- Choose the adjacent transports supplied by the finite Hall equivalence. -/
def distributionOfNormalized [∀ i, Nonempty (A i)] {E : AdjacentRelations A}
    (H : ∀ i, HasNormalizedMatching (E i)) :
    UniformRankChainDistribution E :=
  distributionOfTransports fun i =>
    Classical.choice ((normalized_iff_uniform_transport (E i) ℝ).mp (H i))

/-- The probability of visiting the two specified vertices in consecutive ranks. -/
def adjacentJoint (weight : RankPath A → ℝ) (i : Fin h) (x : A i.castSucc) (y : A i.succ) : ℝ :=
  ∑ p : RankPath A, if p i.castSucc = x ∧ p i.succ = y then weight p else 0

theorem adjacentJoint_row (weight : RankPath A → ℝ) (i : Fin h) (x : A i.castSucc) :
    ∑ y, adjacentJoint weight i x y = marginal weight i.castSucc x := by
  unfold adjacentJoint marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hx : p i.castSucc = x <;> simp [hx]

theorem adjacentJoint_col (weight : RankPath A → ℝ) (i : Fin h) (y : A i.succ) :
    ∑ x, adjacentJoint weight i x y = marginal weight i.succ y := by
  unfold adjacentJoint marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hy : p i.succ = y <;> simp [hy]

section AppendJoint

variable {n : ℕ} {B : Fin (n + 2) → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {E : AdjacentRelations B}

/-- Appending a rank preserves the joint law of any earlier pair. -/
theorem appendWeight_joint_cast (D : UniformRankChainDistribution (prefixRelations E))
    (T : UniformTransport (E (Fin.last n)) ℝ) (i : Fin n)
    (x : B i.castSucc.castSucc) (y : B i.succ.castSucc) :
    adjacentJoint (appendWeight D T) i.castSucc x y = adjacentJoint D.weight i x y := by
  change (∑ p : RankPath B, if p i.castSucc.castSucc = x ∧ p i.succ.castSucc = y
    then appendWeight D T p else 0) = _
  rw [sum_paths_snoc]
  simp only [Fin.snoc_castSucc, adjacentJoint]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q i.castSucc = x ∧ q i.succ = y
  · simp only [if_pos hq]
    exact appendWeight_prefix_mass D T q
  · simp only [if_neg hq, Finset.sum_const_zero]

/-- The new adjacent joint law is exactly the transport used in the last step. -/
theorem appendWeight_joint_last (D : UniformRankChainDistribution (prefixRelations E))
    (T : UniformTransport (E (Fin.last n)) ℝ)
    (x : B (Fin.last n).castSucc) (y : B (Fin.last (n + 1))) :
    adjacentJoint (appendWeight D T) (Fin.last n) x y = T.weight x y := by
  change (∑ p : RankPath B, if p (Fin.last n).castSucc = x ∧ p (Fin.last (n + 1)) = y
    then appendWeight D T p else 0) = _
  rw [sum_paths_snoc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, appendWeight_snoc]
  calc
    _ = ∑ q : RankPath (PrefixLayers B),
        (if q (Fin.last n) = x then D.weight q else 0) * transition T x y := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hx : q (Fin.last n) = x <;> simp [hx]
    _ = marginal D.weight (Fin.last n) x * transition T x y := (Finset.sum_mul _ _ _).symm
    _ = _ := by
      have hcard : (Fintype.card (B (Fin.last n).castSucc) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [D.uniform, transition, ← mul_assoc, div_mul_cancel₀ 1 hcard, one_mul]

end AppendJoint

/-- The whole path law realizes every adjacent transport selected for the construction. -/
theorem distributionOfTransports_joint [∀ i, Nonempty (A i)] {E : AdjacentRelations A}
    (T : ∀ i, UniformTransport (E i) ℝ) (i : Fin h) (x : A i.castSucc) (y : A i.succ) :
    adjacentJoint (distributionOfTransports T).weight i x y = (T i).weight x y := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    revert x y
    let prev := distributionOfTransports (E := prefixRelations E) (fun j => T j.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro x y
      exact appendWeight_joint_last prev (T (Fin.last h)) x y
    · intro x y
      exact (appendWeight_joint_cast prev (T (Fin.last h)) j x y).trans
        (ih (E := prefixRelations E) (fun j => T j.castSucc) j x y)

/-- The global conditional probability given a vertex equals its prescribed outgoing kernel. -/
theorem distributionOfTransports_conditional [∀ i, Nonempty (A i)] {E : AdjacentRelations A}
    (T : ∀ i, UniformTransport (E i) ℝ) (i : Fin h) (x : A i.castSucc) (y : A i.succ) :
    adjacentJoint (distributionOfTransports T).weight i x y /
      marginal (distributionOfTransports T).weight i.castSucc x = transition (T i) x y := by
  rw [distributionOfTransports_joint, (distributionOfTransports T).uniform]
  simp [transition, div_eq_mul_inv, mul_comm]

/-- The two-rank joint law of a uniform chain is a transport supported on the given edges. -/
def adjacentTransport {E : AdjacentRelations A} (D : UniformRankChainDistribution E) (i : Fin h) :
    UniformTransport (E i) ℝ where
  weight := adjacentJoint D.weight i
  nonneg x y := by
    apply Finset.sum_nonneg
    intro p _
    split
    · exact D.nonneg p
    · exact le_rfl
  off_edge x y hn := by
    apply Finset.sum_eq_zero
    intro p _
    split
    · rename_i hp
      apply D.off_edge p i
      simpa only [hp.1, hp.2] using hn
    · rfl
  row x := (adjacentJoint_row D.weight i x).trans (D.uniform i.castSucc x)
  col y := (adjacentJoint_col D.weight i y).trans (D.uniform i.succ y)

/-- A random chain with uniform marginals forces normalized matching between adjacent ranks. -/
theorem normalized_of_distribution [∀ i, Nonempty (A i)] {E : AdjacentRelations A}
    (D : UniformRankChainDistribution E) (i : Fin h) : HasNormalizedMatching (E i) :=
  transport_implies_normalized (E i) ℝ (adjacentTransport D i)

/-- Normalized matching at every step is equivalent to a single uniform-marginal chain law. -/
theorem normalized_iff_uniform_rank_chain [∀ i, Nonempty (A i)] (E : AdjacentRelations A) :
    (∀ i, HasNormalizedMatching (E i)) ↔ Nonempty (UniformRankChainDistribution E) := by
  constructor
  · intro H
    exact ⟨distributionOfNormalized H⟩
  · rintro ⟨D⟩
    exact normalized_of_distribution D

end

end MathLibrary.Combinatorics.NormalizedMatching.RankChains
