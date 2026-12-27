import MathLibrary.Combinatorics.NormalizedMatching.Chains.UniformRankChains
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# LYM inequality and the strong Sperner property

A uniform rank chain visits an actual family at most as often as its chain
bound permits. The expected number of visits gives the LYM inequality.
Sorting by rank size then identifies an extremal union of full ranks.
-/

namespace MathLibrary.Combinatorics.NormalizedMatching.Lubell

open scoped BigOperators Classical
open RankChains

noncomputable section

/-- The actual elements of the poset at rank `i`. -/
abbrev RankFiber {n : ℕ} {P : Type*} (rank : P → Fin n) (i : Fin n) := {x : P // rank x = i}

/-- A family with no strictly increasing chain of `k + 1` elements. -/
def IsKFamily {P : Type*} [Preorder P] (F : Finset P) (k : ℕ) : Prop :=
  ¬ ∃ c : Fin (k + 1) → P, StrictMono c ∧ ∀ j, c j ∈ F

section Ranks

variable {h : ℕ} {P : Type*} [Fintype P]
variable (rank : P → Fin (h + 1))

/-- The elements of `F` in rank `i`, viewed with their verified rank. -/
def rankIntersection (F : Finset P) (i : Fin (h + 1)) : Finset (RankFiber rank i) :=
  Finset.univ.filter fun x => x.val ∈ F

/-- The size of the whole rank. -/
def rankSize (i : Fin (h + 1)) : ℕ := Fintype.card (RankFiber rank i)

/-- The proportion of rank `i` lying in `F`. -/
def rankFraction (F : Finset P) (i : Fin (h + 1)) : ℝ :=
  ((rankIntersection rank F i).card : ℝ) / rankSize rank i

theorem rankIntersection_card (F : Finset P) (i : Fin (h + 1)) :
    (rankIntersection rank F i).card = (F.filter fun x => rank x = i).card := by
  refine Finset.card_nbij Subtype.val ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.property⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro y hy
    obtain ⟨hyF, hyRank⟩ := Finset.mem_filter.mp hy
    exact ⟨⟨y, hyRank⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyF⟩, rfl⟩

theorem sum_rankIntersection_card (F : Finset P) :
    ∑ i, (rankIntersection rank F i).card = F.card := by
  simp_rw [rankIntersection_card]
  exact (Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.univ) (f := rank)
    (fun _ _ => Finset.mem_univ _)).symm

/-- The union of all whole ranks in the chosen set of rank indices. -/
def fullRanks (S : Finset (Fin (h + 1))) : Finset P :=
  Finset.univ.filter fun x => rank x ∈ S

theorem fullRanks_card (S : Finset (Fin (h + 1))) :
    (fullRanks rank S).card = ∑ i ∈ S, rankSize rank i := by
  rw [fullRanks, ← Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← rankIntersection_card rank Finset.univ i]
  simp [rankIntersection, rankSize]

variable [PartialOrder P]

/-- Adjacent ranks are joined by the actual strict comparisons in `P`. -/
def rankEdges : AdjacentRelations (RankFiber rank) := fun _ x y => x.val < y.val

/-- A strictly increasing chain uses at most one vertex of each selected rank. -/
theorem fullRanks_isKFamily (strict_rank : StrictMono rank) (S : Finset (Fin (h + 1))) :
    IsKFamily (fullRanks rank S) S.card := by
  rintro ⟨c, hc, hmem⟩
  let index (j : Fin (S.card + 1)) : S := ⟨rank (c j), (Finset.mem_filter.mp (hmem j)).2⟩
  have hinj : Function.Injective index := by
    intro i j hij
    exact (strict_rank.comp hc).injective (congrArg Subtype.val hij)
  have hcard := Fintype.card_le_of_injective index hinj
  simp at hcard

/-- The ranks where this particular path visits the family. -/
def hitRanks (F : Finset P) (p : RankPath (RankFiber rank)) : Finset (Fin (h + 1)) :=
  Finset.univ.filter fun i => (p i).val ∈ F

/-- Every positive-weight path visits a `k`-family at most `k` times. -/
theorem hitRanks_card_le (D : UniformRankChainDistribution (rankEdges rank))
    {F : Finset P} {k : ℕ} (hF : IsKFamily F k) {p : RankPath (RankFiber rank)}
    (positive : 0 < D.weight p) : (hitRanks rank F p).card ≤ k := by
  by_contra h
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ (hitRanks rank F p).card)
  let index := S.orderEmbOfFin hcard
  have hc : StrictMono (fun i => (p i).val) :=
    strictMono_of_positive D (fun _ x => x.val) (fun _ _ _ edge => edge) positive
  apply hF
  refine ⟨fun i => (p (index i)).val, hc.comp index.strictMono, ?_⟩
  intro i
  exact (Finset.mem_filter.mp (hS (S.orderEmbOfFin_mem hcard i))).2

private theorem rank_indicator_sum (D : UniformRankChainDistribution (rankEdges rank))
    (F : Finset P) (i : Fin (h + 1)) :
    rankFraction rank F i = ∑ p : RankPath (RankFiber rank), if (p i).val ∈ F then D.weight p else 0 := by
  calc
    rankFraction rank F i = ∑ x ∈ rankIntersection rank F i, marginal D.weight i x := by
      simp [D.uniform, rankFraction, rankSize, nsmul_eq_mul, div_eq_mul_inv]
    _ = _ := by
      unfold marginal
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      letI : DecidableEq (RankFiber rank i) := Classical.decEq _
      calc
        _ = if p i ∈ rankIntersection rank F i then D.weight p else 0 :=
          Finset.sum_ite_eq (rankIntersection rank F i) (p i) (fun _ => D.weight p)
        _ = _ := by simp [rankIntersection]

/-- The LYM sum is the expected number of visits to the family. -/
theorem lym_eq_expected_hits (D : UniformRankChainDistribution (rankEdges rank)) (F : Finset P) :
    ∑ i, rankFraction rank F i = ∑ p, ((hitRanks rank F p).card : ℝ) * D.weight p := by
  simp_rw [rank_indicator_sum rank D]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = ∑ i ∈ hitRanks rank F p, D.weight p := by rw [hitRanks, Finset.sum_filter]
    _ = _ := by simp [nsmul_eq_mul]

/-- The LYM inequality for an actual uniform chain distribution on the ranked poset. -/
theorem lym_of_distribution (D : UniformRankChainDistribution (rankEdges rank))
    {F : Finset P} {k : ℕ} (hF : IsKFamily F k) : ∑ i, rankFraction rank F i ≤ (k : ℝ) := by
  rw [lym_eq_expected_hits rank D F]
  calc
    _ ≤ ∑ p, (k : ℝ) * D.weight p := by
      apply Finset.sum_le_sum
      intro p _
      rcases eq_or_lt_of_le (D.nonneg p) with hz | hp
      · simp [← hz]
      · have hc : ((hitRanks rank F p).card : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast hitRanks_card_le rank D hF hp
        exact mul_le_mul_of_nonneg_right hc (D.nonneg p)
    _ = _ := by rw [← Finset.mul_sum, D.total, mul_one]

/-- Adjacent normalized matching supplies the law used in the LYM bound. -/
theorem lym_inequality (rank_surj : Function.Surjective rank)
    (matching : ∀ i, HasNormalizedMatching (rankEdges rank i))
    {F : Finset P} {k : ℕ} (hF : IsKFamily F k) : ∑ i, rankFraction rank F i ≤ (k : ℝ) := by
  letI (i : Fin (h + 1)) : Nonempty (RankFiber rank i) :=
    let ⟨x, hx⟩ := rank_surj i
    ⟨⟨x, hx⟩⟩
  exact lym_of_distribution rank (distributionOfNormalized matching) hF

end Ranks

section LargestRanks

variable {n : ℕ}

/-- Read rank indices in order of nonincreasing size. -/
def descendingRanks (sizes : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i => (OrderDual.toDual (sizes i))

theorem descendingRanks_antitone (sizes : Fin n → ℕ) :
    Antitone fun i => sizes (descendingRanks sizes i) :=
  Tuple.monotone_sort fun i => OrderDual.toDual (sizes i)

/-- Take the indices in the first `k` positions of the descending ordering. -/
def largestRanks (sizes : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) : Finset (Fin n) :=
  Finset.univ.map ((Fin.castLEEmb hk).trans (descendingRanks sizes).toEmbedding)

theorem largestRanks_card (sizes : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) :
    (largestRanks sizes hk).card = k := by
  simp [largestRanks]

theorem sum_largestRanks_eq_sorted_prefix (sizes : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ largestRanks sizes hk, sizes i = ∑ j : Fin k, sizes (descendingRanks sizes (j.castLE hk)) := by
  rw [largestRanks, Finset.sum_map]
  rfl

theorem mem_largestRanks (sizes : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) (i : Fin n) :
    i ∈ largestRanks sizes hk ↔ ((descendingRanks sizes).symm i).val < k := by
  constructor
  · intro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
    have he : descendingRanks sizes (j.castLE hk) = i := hj
    rw [← he, Equiv.symm_apply_apply]
    exact j.isLt
  · intro hi
    let j : Fin k := ⟨((descendingRanks sizes).symm i).val, hi⟩
    refine Finset.mem_map.mpr ⟨j, Finset.mem_univ _, ?_⟩
    change descendingRanks sizes (j.castLE hk) = i
    exact (descendingRanks sizes).apply_symm_apply i

private theorem order_cutoff (sizes : Fin n → ℕ) {k : ℕ} (positive : 0 < k) (hk : k ≤ n) :
    ∃ c : ℕ, (∀ i ∈ largestRanks sizes hk, c ≤ sizes i) ∧
      (∀ i ∉ largestRanks sizes hk, sizes i ≤ c) := by
  let j : Fin n := ⟨k - 1, by omega⟩
  refine ⟨sizes (descendingRanks sizes j), ?_, ?_⟩
  · intro i hi
    have hv := (mem_largestRanks sizes hk i).mp hi
    have hm : (descendingRanks sizes).symm i ≤ j := by
      change ((descendingRanks sizes).symm i).val ≤ k - 1
      omega
    simpa using descendingRanks_antitone sizes hm
  · intro i hi
    have hv : ¬ ((descendingRanks sizes).symm i).val < k := fun hh => hi ((mem_largestRanks sizes hk i).mpr hh)
    have hm : j ≤ (descendingRanks sizes).symm i := by
      change k - 1 ≤ ((descendingRanks sizes).symm i).val
      omega
    simpa using descendingRanks_antitone sizes hm

private theorem capped_weight_sum {ι : Type*} [Fintype ι] (s a : ι → ℝ) (S : Finset ι) (c : ℝ)
    (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (budget : ∑ i, a i ≤ (S.card : ℝ))
    (inside : ∀ i ∈ S, c ≤ s i) (outside : ∀ i ∉ S, s i ≤ c) :
    ∑ i, s i * a i ≤ ∑ i ∈ S, s i := by
  calc
    _ ≤ ∑ i, ((if i ∈ S then s i - c else 0) + c * a i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        calc
          s i * a i = (s i - c) * a i + c * a i := by ring
          _ ≤ _ := add_le_add
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha i).2 (sub_nonneg.mpr (inside i hi)))
            le_rfl
      · rw [if_neg hi, zero_add]
        exact mul_le_mul_of_nonneg_right (outside i hi) (ha i).1
    _ = (∑ i ∈ S, s i) - c * (S.card : ℝ) + c * (∑ i, a i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm]
    _ ≤ (∑ i ∈ S, s i) - c * (S.card : ℝ) + c * (S.card : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left budget hc)
    _ = _ := sub_add_cancel _ _

/-- The total with proportions in `[0,1]` is bounded by the sum of the largest `k` sizes. -/
theorem sum_mul_le_largestRanks (sizes : Fin n → ℕ) (a : Fin n → ℝ) {k : ℕ}
    (positive : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (budget : ∑ i, a i ≤ (k : ℝ)) :
    ∑ i, (sizes i : ℝ) * a i ≤ ∑ i ∈ largestRanks sizes hk, (sizes i : ℝ) := by
  obtain ⟨c, hi, ho⟩ := order_cutoff sizes positive hk
  apply capped_weight_sum _ _ _ (c : ℝ) (Nat.cast_nonneg c) ha
  · simpa only [largestRanks_card] using budget
  · intro i h
    exact_mod_cast hi i h
  · intro i h
    exact_mod_cast ho i h

end LargestRanks

section Extremal

variable {h : ℕ} {P : Type*} [Fintype P]
variable (rank : P → Fin (h + 1)) (rank_surj : Function.Surjective rank)

include rank_surj

private theorem rankSize_pos (i : Fin (h + 1)) : 0 < rankSize rank i := by
  obtain ⟨x, hx⟩ := rank_surj i
  letI : Nonempty (RankFiber rank i) := ⟨⟨x, hx⟩⟩
  exact Fintype.card_pos

theorem rankFraction_bounds (F : Finset P) (i : Fin (h + 1)) :
    0 ≤ rankFraction rank F i ∧ rankFraction rank F i ≤ 1 := by
  have hs : (0 : ℝ) < rankSize rank i := by exact_mod_cast rankSize_pos rank rank_surj i
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hs), (div_le_one hs).mpr ?_⟩
  exact_mod_cast (rankIntersection rank F i).card_le_univ

/-- Multiplying each rank proportion by its rank size recovers the family's exact size. -/
theorem sum_rankSize_mul_rankFraction (F : Finset P) :
    ∑ i, (rankSize rank i : ℝ) * rankFraction rank F i = (F.card : ℝ) := by
  rw [← sum_rankIntersection_card rank F, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (0 : ℝ) < rankSize rank i := by exact_mod_cast rankSize_pos rank rank_surj i
  rw [rankFraction, mul_comm, div_mul_cancel₀ _ (ne_of_gt hs)]

variable [PartialOrder P]

/-- The LYM bound implies the exact upper bound by the sum of the `k` largest ranks. -/
theorem kFamily_card_le_largestRanks (matching : ∀ i, HasNormalizedMatching (rankEdges rank i))
    {F : Finset P} {k : ℕ} (positive : 0 < k) (hk : k ≤ h + 1) (hF : IsKFamily F k) :
    F.card ≤ ∑ i ∈ largestRanks (rankSize rank) hk, rankSize rank i := by
  have h := sum_mul_le_largestRanks (rankSize rank) (rankFraction rank F) positive hk
    (rankFraction_bounds rank rank_surj F) (lym_inequality rank rank_surj matching hF)
  rw [sum_rankSize_mul_rankFraction rank rank_surj F, ← Nat.cast_sum] at h
  exact_mod_cast h

/-- The union of the `k` largest ranks is an actual maximum `k`-family. -/
theorem strong_sperner (strict_rank : StrictMono rank)
    (matching : ∀ i, HasNormalizedMatching (rankEdges rank i)) {k : ℕ} (positive : 0 < k) (hk : k ≤ h + 1) :
    ∃ F : Finset P, IsKFamily F k ∧ F.card = (∑ i ∈ largestRanks (rankSize rank) hk, rankSize rank i) ∧
      ∀ G : Finset P, IsKFamily G k → G.card ≤ F.card := by
  let S := largestRanks (rankSize rank) hk
  refine ⟨fullRanks rank S, ?_, fullRanks_card rank S, ?_⟩
  · have hs : S.card = k := largestRanks_card (rankSize rank) hk
    simpa only [hs] using fullRanks_isKFamily rank strict_rank S
  · intro G hG
    rw [fullRanks_card]
    exact kFamily_card_le_largestRanks rank rank_surj matching positive hk hG

end Extremal

end

end MathLibrary.Combinatorics.NormalizedMatching.Lubell
