import MathLibrary.Combinatorics.BooleanBracketChains.Matching
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the starts of Boolean bracket chains

Below or at the middle, the rank layer is in bijection with the actual
matching records whose chains start at or below that layer.
-/

namespace MathLibrary.Combinatorics.BooleanBracketChains.RankCounts

/-- A record that occurs in the actual stack scan. -/
abbrev ActualRecord (n : ℕ) := {P : Finset (Fin n × Fin n) // ∃ w : Word n, matchingRecord w = P}

/-- The minimum rank of the chain belonging to an actual record. -/
def startRank {n : ℕ} (P : ActualRecord n) : ℕ := P.val.card

abbrev RankLayer (n r : ℕ) := {w : Word n // wordRank w = r}
abbrev StartsAtMost (n r : ℕ) := {P : ActualRecord n // startRank P ≤ r}
abbrev StartsBelow (n r : ℕ) := {P : ActualRecord n // startRank P < r}
abbrev Starts (n r : ℕ) := {P : ActualRecord n // startRank P = r}
abbrev Fiber {n : ℕ} (P : ActualRecord n) := {w : Word n // matchingRecord w = P.val}

/-- A cursor in range produces the actual record at the indicated rank. -/
theorem cursor_on_record {n : ℕ} (P : ActualRecord n) {k : ℕ}
    (hk : k ≤ (freeSlots P.val).length) :
    matchingRecord (reconstruct P.val k) = P.val ∧ wordRank (reconstruct P.val k) = startRank P + k := by
  obtain ⟨w, he⟩ := P.property
  have hw : k ≤ (freeSlots (matchingRecord w)).length := by rwa [he]
  have hr : reconstruct P.val k = candidate w k := by
    rw [← he, candidate_eq_reconstruct]
  exact ⟨((congrArg matchingRecord hr).trans (candidate_matches w k)).trans he,
    (congrArg wordRank hr).trans (by simpa only [he, startRank] using candidate_rank w hw)⟩

/-- The actual record uses two positions per pair and leaves the rest free. -/
theorem record_width {n : ℕ} (P : ActualRecord n) :
    n = (freeSlots P.val).length + 2 * startRank P := by
  obtain ⟨w, he⟩ := P.property
  have hlen := ((scan_reduces (tagged w)).length_and_rank (tagged_ordered w)).1
  rw [residue_word] at hlen
  simp only [tagged, List.length_map, List.length_finRange] at hlen
  change n = (freeSlots (matchingRecord w)).length + 2 * (matchingRecord w).card at hlen
  simpa only [startRank, he] using hlen

private theorem start_le_rank {n : ℕ} (w : Word n) : (matchingRecord w).card ≤ wordRank w := by
  obtain ⟨k, hk, he⟩ := (matches_iff_candidate w w).mp rfl
  have hr := candidate_rank w hk
  rw [← he] at hr
  omega

/-- The rank determines the cursor once the actual record is fixed. -/
theorem reconstruct_from_rank {n : ℕ} (w : Word n) :
    reconstruct (matchingRecord w) (wordRank w - (matchingRecord w).card) = w := by
  obtain ⟨k, hk, he⟩ := (matches_iff_candidate w w).mp rfl
  have hr := candidate_rank w hk
  rw [← he] at hr
  have hc : wordRank w - (matchingRecord w).card = k := by omega
  rw [hc, ← candidate_eq_reconstruct]
  exact he.symm

/-- At or below the middle, the map to the actual matching record is a bijection
onto the records starting at or below the given rank. -/
noncomputable def rankLayerEquivRecords (n r : ℕ) (hr : r ≤ n / 2) :
    RankLayer n r ≃ StartsAtMost n r := by
  refine Equiv.ofBijective (fun w : RankLayer n r =>
    ⟨⟨matchingRecord w.val, ⟨w.val, rfl⟩⟩, by
      simpa only [startRank, w.property] using start_le_rank w.val⟩) ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have he : matchingRecord a.val = matchingRecord b.val :=
      congrArg (fun P : StartsAtMost n r => P.val.val) hab
    calc
      a.val = reconstruct (matchingRecord a.val) (wordRank a.val - (matchingRecord a.val).card) :=
        (reconstruct_from_rank a.val).symm
      _ = reconstruct (matchingRecord b.val) (wordRank b.val - (matchingRecord b.val).card) := by
        rw [a.property, b.property, he]
      _ = b.val := reconstruct_from_rank b.val
  · intro P
    have hw := record_width P.val
    have hstart := P.property
    have hcursor : r - startRank P.val ≤ (freeSlots P.val.val).length := by omega
    obtain ⟨hmatch, hrank⟩ := cursor_on_record P.val hcursor
    have htotal : wordRank (reconstruct P.val.val (r - startRank P.val)) = r := by omega
    exact ⟨⟨reconstruct P.val.val (r - startRank P.val), htotal⟩, Subtype.ext (Subtype.ext hmatch)⟩

/-- A word corresponds to the finite subset of positions occupied by a one. -/
def support {n : ℕ} (w : Word n) : Finset (Fin n) := ((List.finRange n).filter w).toFinset

theorem mem_support {n : ℕ} (w : Word n) (i : Fin n) : i ∈ support w ↔ w i = true := by
  simp [support]

def wordSupportEquiv (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun := support
  invFun s i := decide (i ∈ s)
  left_inv := by
    intro w
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [mem_support]
  right_inv := by
    intro s
    ext i
    simp [mem_support]

theorem wordRank_eq_card_support {n : ℕ} (w : Word n) : wordRank w = (support w).card := by
  rw [support, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter w)]
  simp [wordRank, taggedRank, tagged, List.count_eq_countP, List.countP_eq_length_filter,
    List.filter_map, Function.comp_def]

/-- Transport the rank layer to the standard type of subsets of the same size. -/
def rankLayerEquivSubsets (n r : ℕ) : RankLayer n r ≃ {s : Finset (Fin n) // s.card = r} :=
  (wordSupportEquiv n).subtypeEquiv (fun w => by
    change wordRank w = r ↔ (support w).card = r
    rw [wordRank_eq_card_support])

theorem rankLayer_card (n r : ℕ) : Nat.card (RankLayer n r) = n.choose r := by
  rw [Nat.card_congr (rankLayerEquivSubsets n r), Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin]

theorem startsAtMost_card {n r : ℕ} (hr : r ≤ n / 2) :
    Nat.card (StartsAtMost n r) = n.choose r :=
  (Nat.card_congr (rankLayerEquivRecords n r hr)).symm.trans (rankLayer_card n r)

/-- Split the records starting at or below the layer into lower starts and exact starts. -/
def splitStarts (n r : ℕ) : StartsAtMost n r ≃ StartsBelow n r ⊕ Starts n r where
  toFun P :=
    if h : startRank P.val < r then Sum.inl ⟨P.val, h⟩
    else Sum.inr ⟨P.val, le_antisymm P.property (Nat.le_of_not_gt h)⟩
  invFun
    | .inl P => ⟨P.val, Nat.le_of_lt P.property⟩
    | .inr P => ⟨P.val, le_of_eq P.property⟩
  left_inv := by
    intro P
    by_cases h : startRank P.val < r <;> simp [h]
  right_inv := by
    rintro (P | P)
    · simp [P.property]
    · have h : ¬ startRank P.val < r := by
        rw [P.property]
        exact lt_irrefl r
      simp [h]

/-- Previous-level cardinality, with the empty layer below rank zero handled separately. -/
def lowerLayerSize (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => n.choose r

/-- There is no actual chain with start strictly below rank zero. -/
theorem no_start_below_zero (n : ℕ) : IsEmpty (StartsBelow n 0) :=
  ⟨fun P => Nat.not_lt_zero _ P.property⟩

theorem startsBelow_card {n r : ℕ} (hr : r ≤ n / 2) :
    Nat.card (StartsBelow n r) = lowerLayerSize n r := by
  cases r with
  | zero =>
    letI : IsEmpty (StartsBelow n 0) := no_start_below_zero n
    exact Nat.card_of_isEmpty
  | succ r =>
    let e : StartsBelow n (r + 1) ≃ StartsAtMost n r :=
      Equiv.subtypeEquivRight (fun _ => Nat.lt_succ_iff)
    exact (Nat.card_congr e).trans (startsAtMost_card (by omega))

/-- Refine the layer count to records whose starting rank is exactly the given rank. -/
theorem starts_card {n r : ℕ} (hr : r ≤ n / 2) :
    Nat.card (Starts n r) = n.choose r - lowerLayerSize n r := by
  have h := Nat.card_congr (splitStarts n r)
  rw [Nat.card_sum, startsAtMost_card hr, startsBelow_card hr] at h
  omega

theorem starts_zero_card (n : ℕ) : Nat.card (Starts n 0) = 1 := by
  rw [starts_card (Nat.zero_le _)]
  simp [lowerLayerSize]

/-- Every point of the chain is recovered by one cursor, including the endpoints. -/
noncomputable def cursorEquivFiber {n : ℕ} (P : ActualRecord n) :
    Fin ((freeSlots P.val).length + 1) ≃ Fiber P := by
  refine Equiv.ofBijective (fun k : Fin ((freeSlots P.val).length + 1) =>
    ⟨reconstruct P.val k.val, (cursor_on_record P (Nat.le_of_lt_succ k.isLt)).1⟩) ⟨?_, ?_⟩
  · intro a b he
    apply Fin.ext
    have he' : wordRank (reconstruct P.val a.val) = wordRank (reconstruct P.val b.val) :=
      congrArg (fun x : Fiber P => wordRank x.val) he
    rw [(cursor_on_record P (Nat.le_of_lt_succ a.isLt)).2,
      (cursor_on_record P (Nat.le_of_lt_succ b.isLt)).2] at he'
    exact Nat.add_left_cancel he'
  · intro w
    obtain ⟨x, hx⟩ := P.property
    obtain ⟨k, hk, he⟩ :=
      (matches_iff_candidate x w.val).mp (w.property.trans hx.symm)
    rw [hx] at hk
    refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, Subtype.ext ?_⟩
    change reconstruct P.val k = w.val
    calc
      reconstruct P.val k = reconstruct (matchingRecord x) k := congrArg (fun R => reconstruct R k) hx.symm
      _ = candidate x k := (candidate_eq_reconstruct x k).symm
      _ = w.val := he.symm

theorem chain_length {n : ℕ} (P : ActualRecord n) :
    Nat.card (Fiber P) = n - 2 * startRank P + 1 := by
  have hw := record_width P
  rw [← Nat.card_congr (cursorEquivFiber P), Nat.card_fin]
  omega

/-- Every chain starts at or below the middle, hence meets the middle layer once. -/
theorem total_chain_count (n : ℕ) : Nat.card (ActualRecord n) = n.choose (n / 2) := by
  let e : ActualRecord n ≃ StartsAtMost n (n / 2) :=
    Equiv.subtypeUnivEquiv (fun P => by
      have hw := record_width P
      omega) |>.symm
  exact (Nat.card_congr e).trans (startsAtMost_card le_rfl)

end MathLibrary.Combinatorics.BooleanBracketChains.RankCounts
