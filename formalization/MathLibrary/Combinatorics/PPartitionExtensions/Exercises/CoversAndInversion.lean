import MathLibrary.Combinatorics.PPartitionExtensions.Weights.WeightSums
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum

namespace MathLibrary.Combinatorics.PPartitionExtensions.Exercises

open scoped BigOperators
open Weights
attribute [local instance] Classical.propDecidable

variable {P A : Type*} {n k : ℕ}

section Cover

variable [PartialOrder P] [LinearOrder A]

/-- The exact local conditions on a covering pair. -/
def CoverConditions (label : P ≃ Fin n) (f : P → A) : Prop :=
  ∀ ⦃p q⦄, p ⋖ q → f p ≤ f q ∧ (label q < label p → f p < f q)

/-- Covering means strict comparison without any strictly intermediate element. -/
theorem covBy_iff_strict_and_no_between {p q : P} :
    p ⋖ q ↔ p < q ∧ ¬ ∃ r, p < r ∧ r < q := by
  constructor
  · intro h
    exact ⟨h.lt, fun ⟨_, hpr, hrq⟩ ↦ h.2 hpr hrq⟩
  · rintro ⟨hpq, hn⟩
    exact ⟨hpq, fun _ hpr hrq ↦ hn ⟨_, hpr, hrq⟩⟩

/-- Composing local inequalities preserves the strict step required when
the labels of the two endpoints descend. -/
theorem cover_conditions_along_chain (label : P ≃ Fin n) {f : P → A}
    (hf : CoverConditions label f) {p q : P}
    (hchain : Relation.TransGen (fun x y : P ↦ x ⋖ y) p q) :
    f p ≤ f q ∧ (label q < label p → f p < f q) := by
  induction hchain with
  | single h => exact hf h
  | @tail r q _ h ih =>
    have hr := hf h
    refine ⟨ih.1.trans hr.1, fun hdesc ↦ ?_⟩
    rcases lt_or_ge (label r) (label p) with hfirst | hfirst
    · exact (ih.2 hfirst).trans_le hr.1
    · exact ih.1.trans_lt (hr.2 (hdesc.trans_le hfirst))

/-- Checking all covers of a finitely labeled poset is equivalent to checking
all strictly comparable pairs. -/
theorem cover_conditions_iff_p_partition (label : P ≃ Fin n) (f : P → A) :
    CoverConditions label f ↔ IsPPartition label f := by
  letI : Fintype P := Fintype.ofEquiv (Fin n) label.symm
  letI : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  constructor
  · intro hf p q hpq
    exact cover_conditions_along_chain label hf (lt_iff_transGen_covBy.mp hpq)
  · intro hf p q hpq
    exact hf hpq.lt

end Cover

/-- An internal gap is encoded by the zero-based index of its left position. -/
def cutPosition (k : ℕ) : Fin k ↪ Fin (k + 1) :=
  Fin.castSuccEmb

/-- A gap's one-based position among the endpoints. -/
def internalEndpoint (k : ℕ) : Fin k ↪ Fin (k + 2) :=
  (cutPosition k).trans (Fin.succEmb (k + 1))

/-- The internal cuts together with the endpoints zero and `k+1`. -/
def cutEndpoints (S : Finset (Fin k)) : Finset (Fin (k + 2)) :=
  insert 0 (insert (Fin.last (k + 1)) (S.map (internalEndpoint k)))

private theorem last_not_mem_internal (S : Finset (Fin k)) :
    Fin.last (k + 1) ∉ S.map (internalEndpoint k) := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  have he : i.val + 1 = k + 1 := congrArg Fin.val hi
  have hb := i.isLt
  omega

private theorem zero_not_mem_cut_endpoints_tail (S : Finset (Fin k)) :
    0 ∉ insert (Fin.last (k + 1)) (S.map (internalEndpoint k)) := by
  intro h
  rcases Finset.mem_insert.mp h with hlast | hmap
  · have he : 0 = k + 1 := congrArg Fin.val hlast
    omega
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmap
    have he : i.val + 1 = 0 := congrArg Fin.val hi
    omega

theorem card_cut_endpoints (S : Finset (Fin k)) : (cutEndpoints S).card = S.card + 2 := by
  rw [cutEndpoints, Finset.card_insert_of_notMem (zero_not_mem_cut_endpoints_tail S),
    Finset.card_insert_of_notMem (last_not_mem_internal S), Finset.card_map]

/-- The standard increasing listing of precisely the chosen endpoints. -/
noncomputable def sortedEndpoints (S : Finset (Fin k)) : Fin (S.card + 2) ↪o Fin (k + 2) :=
  (cutEndpoints S).orderEmbOfFin (card_cut_endpoints S)

theorem sorted_endpoints_range (S : Finset (Fin k)) :
    Set.range (sortedEndpoints S) = (cutEndpoints S : Set (Fin (k + 2))) :=
  Finset.range_orderEmbOfFin _ _

theorem sorted_endpoints_zero (S : Finset (Fin k)) : sortedEndpoints S 0 = 0 := by
  have h : (0 : Fin (k + 2)) ∈ Set.range (sortedEndpoints S) := by
    rw [sorted_endpoints_range]
    simp [cutEndpoints]
  obtain ⟨i, hi⟩ := h
  exact le_antisymm (hi ▸ (sortedEndpoints S).monotone (Fin.zero_le i)) (Fin.zero_le _)

theorem sorted_endpoints_last (S : Finset (Fin k)) :
    sortedEndpoints S (Fin.last (S.card + 1)) = Fin.last (k + 1) := by
  have h : Fin.last (k + 1) ∈ Set.range (sortedEndpoints S) := by
    rw [sorted_endpoints_range]
    simp [cutEndpoints]
  obtain ⟨i, hi⟩ := h
  exact le_antisymm (Fin.le_last _) (hi ▸ (sortedEndpoints S).monotone (Fin.le_last i))

/-- The exponent of a block is the gap between its consecutive endpoints. -/
noncomputable def cutBlockLengths (S : Finset (Fin k)) (j : Fin (S.card + 1)) : ℕ :=
  (sortedEndpoints S j.succ).val - (sortedEndpoints S j.castSucc).val

theorem cut_block_lengths_positive (S : Finset (Fin k)) (j : Fin (S.card + 1)) :
    0 < cutBlockLengths S j :=
  Nat.sub_pos_of_lt ((sortedEndpoints S).strictMono Fin.castSucc_lt_succ)

private theorem prefix_endpoint_differences {r N : ℕ} (e : Fin (r + 1) ↪o Fin N) (t : Fin r) :
    (∑ j ∈ Finset.Iic t, ((e j.succ).val - (e j.castSucc).val)) =
      (e t.succ).val - (e 0).val := by
  cases r with
  | zero => exact Fin.elim0 t
  | succ r =>
    induction t using Fin.induction with
    | zero =>
      have hs : Finset.Iic (0 : Fin (r + 1)) = {0} := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_singleton]
        exact ⟨fun h ↦ le_antisymm h (Fin.zero_le i), fun h ↦ h.le⟩
      rw [hs, Finset.sum_singleton]
      rfl
    | succ t ih =>
      have hs : Finset.Iic t.succ = insert t.succ (Finset.Iic t.castSucc) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, ← Fin.val_inj,
          Fin.val_succ, Fin.val_castSucc]
        omega
      have hn : t.succ ∉ Finset.Iic t.castSucc := by
        simp only [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hs, Finset.sum_insert hn, ih]
      have hm : (t.castSucc).succ = (t.succ).castSucc := Fin.ext rfl
      rw [hm]
      have h₁ : (e (t.succ).castSucc).val ≤ (e (t.succ).succ).val :=
        (e.monotone (Fin.castSucc_lt_succ (i := t.succ)).le)
      have h₀ : (e 0).val ≤ (e (t.succ).castSucc).val := e.monotone (Fin.zero_le _)
      omega

theorem cut_blocks_prefix_sum (S : Finset (Fin k)) (t : Fin (S.card + 1)) :
    (∑ j ∈ Finset.Iic t, cutBlockLengths S j) = (sortedEndpoints S t.succ).val := by
  unfold cutBlockLengths
  rw [prefix_endpoint_differences, sorted_endpoints_zero]
  rfl

theorem cut_blocks_total (S : Finset (Fin k)) :
    (∑ j : Fin (S.card + 1), cutBlockLengths S j) = k + 1 := by
  have hs : Finset.Iic (Fin.last S.card) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [← hs, cut_blocks_prefix_sum]
  change (sortedEndpoints S (Fin.last (S.card + 1))).val = k + 1
  rw [sorted_endpoints_last]
  rfl

/-- The monomial uses the consecutive batch variables from 1 through the number of blocks. -/
def cutBlockLetters (S : Finset (Fin k)) (j : Fin (S.card + 1)) : BoundedBatch (k + 1) :=
  ⟨j.val + 1, Nat.succ_pos _, by
    have hc : (cutEndpoints S).card ≤ k + 2 := by
      simpa using Finset.card_le_univ (cutEndpoints S)
    rw [card_cut_endpoints] at hc
    have hj := j.isLt
    omega⟩

theorem cut_block_letters_strict (S : Finset (Fin k)) : StrictMono (cutBlockLetters S) :=
  fun _ _ h ↦ Nat.succ_lt_succ h

/-- The cumulative block lengths recover exactly the original internal cuts. -/
theorem cut_block_boundaries (S : Finset (Fin k)) :
    blockBoundarySet (k + 1) (cutBlockLengths S) = S.map (cutPosition k) := by
  ext i
  simp only [blockBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨t, ht, hsum⟩
    rw [cut_blocks_prefix_sum] at hsum
    have hmem : sortedEndpoints S t.succ ∈ cutEndpoints S := by
      rw [← Finset.mem_coe, ← sorted_endpoints_range]
      exact ⟨t.succ, rfl⟩
    unfold cutEndpoints at hmem
    rcases Finset.mem_insert.mp hmem with hzero | hmem
    · have hv : (sortedEndpoints S t.succ).val = 0 := congrArg Fin.val hzero
      omega
    rcases Finset.mem_insert.mp hmem with hlast | hmem
    · have hlt : t.succ < Fin.last (S.card + 1) := ht
      exact (((sortedEndpoints S).strictMono hlt).ne
        (hlast.trans (sorted_endpoints_last S).symm)).elim
    obtain ⟨j, hj, hval⟩ := Finset.mem_map.mp hmem
    refine ⟨j, hj, Fin.ext ?_⟩
    have hv : j.val + 1 = (sortedEndpoints S t.succ).val := congrArg Fin.val hval
    change j.val = i.val
    omega
  · rintro ⟨j, hj, hji⟩
    have hmem : internalEndpoint k j ∈ cutEndpoints S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
    rw [← Finset.mem_coe, ← sorted_endpoints_range] at hmem
    obtain ⟨u, hu⟩ := hmem
    have h₀ : 0 < u.val := by
      by_contra! h
      have hu0 : u = 0 := Fin.ext (by
        change u.val = 0
        omega)
      rw [hu0, sorted_endpoints_zero] at hu
      have hv : 0 = j.val + 1 := congrArg Fin.val hu
      omega
    have hlast : u.val < S.card + 1 := by
      by_contra! h
      have hbound := u.isLt
      have he : u = Fin.last (S.card + 1) := Fin.ext (by
        change u.val = S.card + 1
        omega)
      rw [he, sorted_endpoints_last] at hu
      have hv : k + 1 = j.val + 1 := congrArg Fin.val hu
      have hjb := j.isLt
      omega
    let t : Fin (S.card + 1) := ⟨u.val - 1, by omega⟩
    have hts : t.succ = u := Fin.ext (by
      change u.val - 1 + 1 = u.val
      omega)
    refine ⟨t, ?_, ?_⟩
    · change u.val - 1 + 1 < S.card + 1
      omega
    · rw [cut_blocks_prefix_sum, hts, hu, ← hji]
      rfl

/-- The actual descent positions, confined to the internal gaps of the list. -/
noncomputable def internalDescents (label : P ≃ Fin (k + 1)) (w : Fin (k + 1) ≃ P) :
    Finset (Fin k) :=
  Finset.univ.filter fun i ↦ cutPosition k i ∈ descentSet label w

theorem map_internal_descents (label : P ≃ Fin (k + 1)) (w : Fin (k + 1) ≃ P) :
    (internalDescents label w).map (cutPosition k) = descentSet label w := by
  ext i
  simp only [Finset.mem_map, internalDescents, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    have hlt : i.val < k := by
      by_contra! h
      have hb := i.isLt
      have he : i = Fin.last k := Fin.ext (by
        change i.val = k
        omega)
      exact last_not_mem_descent_set label w (he ▸ hi)
    let j : Fin k := ⟨i.val, hlt⟩
    have hj : cutPosition k j = i := Fin.ext rfl
    exact ⟨j, hj.symm ▸ hi, hj⟩

section Counting

variable [PartialOrder P] [Fintype P]

/-- The actual coefficient of the monomial obtained from the chosen internal cuts. -/
noncomputable def cutCoefficient (label : P ≃ Fin (k + 1)) (S : Finset (Fin k)) : ℕ :=
  (partitionPolynomial label (k + 1)).coeff (blockExponents (cutBlockLetters S) (cutBlockLengths S))

/-- The coefficient of the prescribed monomial counts extensions whose
actual descents are contained in the chosen internal cuts. -/
theorem cut_coefficient_eq_contained_descents (label : P ≃ Fin (k + 1)) (S : Finset (Fin k)) :
    cutCoefficient label S =
      ((Finset.univ : Finset {w : Fin (k + 1) ≃ P // IsExtension w}).filter
        (fun w ↦ internalDescents label w.val ⊆ S)).card := by
  unfold cutCoefficient
  rw [partition_coeff_for_blocks label (cut_block_letters_strict S)
    (cut_block_lengths_positive S) (cut_blocks_total S), cut_block_boundaries]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← map_internal_descents label w.val, Finset.map_subset_map]

/-- The count of actual linear extensions with precisely the selected descents. -/
noncomputable def exactDescentCount (label : P ≃ Fin (k + 1)) (S : Finset (Fin k)) : ℕ :=
  ((Finset.univ : Finset {w : Fin (k + 1) ≃ P // IsExtension w}).filter
    (fun w ↦ internalDescents label w.val = S)).card

end Counting

/-- The contribution of one extension is the alternating sum for supersets
of its descent set within the chosen cuts. Complementing in the chosen cuts
identifies the terms with the powerset of the unused positions. -/
theorem alternating_extension_contribution (D S : Finset (Fin k)) :
    (∑ T ∈ S.powerset, if D ⊆ T then (-1 : ℤ) ^ (S.card - T.card) else 0) =
      if D = S then 1 else 0 := by
  by_cases hDS : D ⊆ S
  · calc
      _ = ∑ T ∈ S.powerset.filter (fun T ↦ D ⊆ T), (-1 : ℤ) ^ (S.card - T.card) := by
        rw [Finset.sum_filter]
      _ = ∑ U ∈ (S \ D).powerset, (-1 : ℤ) ^ U.card := by
        apply Finset.sum_bij' (fun T _ ↦ S \ T) (fun U _ ↦ S \ U)
        · intro T hT
          have hDT := (Finset.mem_filter.mp hT).2
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (fun _ h ↦ h) hDT)
        · intro U hU
          have hUD := Finset.mem_powerset.mp hU
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
          intro i hi
          exact Finset.mem_sdiff.mpr ⟨hDS hi, fun hiU ↦ (Finset.mem_sdiff.mp (hUD hiU)).2 hi⟩
        · intro T hT
          exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
        · intro U hU
          exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)
        · intro T hT
          rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
      _ = _ := by
        rw [Finset.sum_powerset_neg_one_pow_card]
        have he : S \ D = ∅ ↔ D = S := by
          constructor
          · exact fun h ↦ Finset.Subset.antisymm hDS (Finset.sdiff_eq_empty_iff_subset.mp h)
          · intro h
            subst D
            simp
        simp only [he]
  · have he : D ≠ S := by
      intro h
      subst D
      exact hDS (fun _ hm ↦ hm)
    rw [if_neg he]
    apply Finset.sum_eq_zero
    intro T hT
    exact if_neg (fun h ↦ hDS (h.trans (Finset.mem_powerset.mp hT)))

private theorem card_filter_cast_eq_sum_indicators {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    (((Finset.univ : Finset ι).filter p).card : ℤ) = ∑ i : ι, if p i then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

/-- The signed sum of actual polynomial coefficients counts the extensions
with exactly the specified descent set. -/
theorem cut_coefficients_mobius_inversion [PartialOrder P] [Fintype P]
    (label : P ≃ Fin (k + 1)) (S : Finset (Fin k)) :
    (exactDescentCount label S : ℤ) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (cutCoefficient label T : ℤ) := by
  symm
  simp only [cut_coefficient_eq_contained_descents, exactDescentCount,
    card_filter_cast_eq_sum_indicators, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_ite, mul_one, mul_zero]
  exact alternating_extension_contribution (internalDescents label w.val) S

end MathLibrary.Combinatorics.PPartitionExtensions.Exercises
