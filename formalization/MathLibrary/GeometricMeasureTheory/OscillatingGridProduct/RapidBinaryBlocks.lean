import MathLibrary.GeometricMeasureTheory.RestrictedBinary.RestrictedBinaryGridCount
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Order.LiminfLimsup

namespace MathLibrary.GeometricMeasureTheory

open Set Filter
open scoped Topology

/-- The first endpoint is zero and each subsequent endpoint is two raised
to the square of the block number.

Math Workspace anchor: h-e125ed546279387c
-/
def rapidBinaryEndpoint : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 ^ (j + 1)^2

theorem rapidBinaryEndpoint_of_pos {j : ℕ} (hj : 0 < j) : rapidBinaryEndpoint j = 2 ^ j^2 := by
  cases j with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ j => rfl

theorem rapidBinaryEndpoint_strictMono : StrictMono rapidBinaryEndpoint := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases hj : j = 0
  · subst j
    decide
  · rw [rapidBinaryEndpoint_of_pos (Nat.pos_of_ne_zero hj),
      rapidBinaryEndpoint_of_pos (Nat.succ_pos j)]
    exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_left (Nat.lt_succ_self j) (by decide))

theorem rapidBinaryEndpoint_ge_index (j : ℕ) : j ≤ rapidBinaryEndpoint j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt (rapidBinaryEndpoint_strictMono (Nat.lt_succ_self j)))

/-- The positive positions of a block, with its upper endpoint included. -/
def rapidBinaryBlock (j : ℕ) : Set ℕ :=
  Ioc (rapidBinaryEndpoint (j - 1)) (rapidBinaryEndpoint j)

/-- The digit positions obtained by selecting prescribed blocks.

Math Workspace anchor: h-e125ed546279387c
-/
def rapidBinaryBlockPositions (q : ℕ → Prop) : Set ℕ :=
  {i | ∃ j : ℕ, q j ∧ i ∈ rapidBinaryBlock j}

theorem rapidBinaryBlock_index_eq {i j k : ℕ} (hj : i ∈ rapidBinaryBlock j)
    (hk : i ∈ rapidBinaryBlock k) : j = k := by
  have hNot {j k : ℕ} (ha : i ∈ rapidBinaryBlock j) (hb : i ∈ rapidBinaryBlock k) : ¬ j < k := by
    intro h
    have hEnd := rapidBinaryEndpoint_strictMono.monotone (show j ≤ k - 1 by omega)
    exact hb.1.not_ge (ha.2.trans hEnd)
  exact le_antisymm (Nat.le_of_not_gt (hNot hk hj)) (Nat.le_of_not_gt (hNot hj hk))

theorem exists_rapidBinaryBlock_of_pos {i : ℕ} (hi : 0 < i) : ∃ j, i ∈ rapidBinaryBlock j := by
  let P (j : ℕ) := i ≤ rapidBinaryEndpoint j
  have hP : ∃ j, P j := ⟨i, rapidBinaryEndpoint_ge_index i⟩
  let j := Nat.find hP
  have hj : P j := Nat.find_spec hP
  have hjPos : 0 < j := by
    by_contra! h
    have h0 : j = 0 := by omega
    rw [h0] at hj
    exact hi.not_ge hj
  exact ⟨j, lt_of_not_ge (Nat.find_min hP (show j - 1 < Nat.find hP by change j - 1 < j; omega)), hj⟩

theorem rapidBinaryBlockPositions_subset_positive (q : ℕ → Prop) :
    rapidBinaryBlockPositions q ⊆ Ioi 0 := by
  rintro i ⟨j, _, h⟩
  exact (Nat.zero_le _).trans_lt h.1

theorem rapidBinaryBlockPositions_or (p q : ℕ → Prop) :
    rapidBinaryBlockPositions (fun j => p j ∨ q j) =
      rapidBinaryBlockPositions p ∪ rapidBinaryBlockPositions q := by
  ext i
  constructor
  · rintro ⟨j, hj | hj, hi⟩
    · exact Or.inl ⟨j, hj, hi⟩
    · exact Or.inr ⟨j, hj, hi⟩
  · rintro (⟨j, hj, hi⟩ | ⟨j, hj, hi⟩)
    · exact ⟨j, Or.inl hj, hi⟩
    · exact ⟨j, Or.inr hj, hi⟩

theorem rapidBinaryBlockPositions_disjoint_of_disjoint {p q : ℕ → Prop}
    (hd : ∀ j, p j → q j → False) :
    Disjoint (rapidBinaryBlockPositions p) (rapidBinaryBlockPositions q) := by
  rw [Set.disjoint_left]
  rintro i ⟨j, hj, hij⟩ ⟨k, hk, hik⟩
  rw [← rapidBinaryBlock_index_eq hij hik] at hk
  exact hd j hj hk

theorem rapidBinaryBlockPositions_compl_positive (q : ℕ → Prop) :
    rapidBinaryBlockPositions (fun j => ¬ q j) = Ioi 0 \ rapidBinaryBlockPositions q := by
  ext i
  constructor
  · rintro ⟨j, hj, hij⟩
    refine ⟨(Nat.zero_le _).trans_lt hij.1, ?_⟩
    rintro ⟨k, hk, hik⟩
    rw [← rapidBinaryBlock_index_eq hij hik] at hk
    exact hj hk
  · rintro ⟨hi, hn⟩
    obtain ⟨j, hj⟩ := exists_rapidBinaryBlock_of_pos hi
    exact ⟨j, fun hq => hn ⟨j, hq, hj⟩, hj⟩

theorem rapidBinaryBlockPositions_infinite_of_frequently {q : ℕ → Prop}
    (hq : ∃ᶠ j : ℕ in atTop, q j) : (rapidBinaryBlockPositions q).Infinite := by
  refine infinite_iff_exists_gt.2 fun N => ?_
  obtain ⟨j, hj, hqj⟩ := frequently_atTop.1 hq (N + 1)
  have hjPos := (Nat.succ_pos N).trans_le hj
  have hMem : rapidBinaryEndpoint j ∈ rapidBinaryBlock j :=
    ⟨rapidBinaryEndpoint_strictMono (by omega), le_rfl⟩
  exact ⟨rapidBinaryEndpoint j, ⟨j, hqj, hMem⟩, hj.trans (rapidBinaryEndpoint_ge_index j)⟩

theorem restrictedBinaryPositionCount_le (S : Set ℕ) (k : ℕ) :
    restrictedBinaryPositionCount S k ≤ k := by
  simpa only [restrictedBinaryPositionCount, Set.ncard_Icc_nat, Nat.add_sub_cancel] using
    Set.ncard_le_ncard (inter_subset_right : S ∩ Icc 1 k ⊆ Icc 1 k)

theorem restrictedBinaryPositionCount_union_of_disjoint {S T : Set ℕ} (h : Disjoint S T) (k : ℕ) :
    restrictedBinaryPositionCount (S ∪ T) k =
      restrictedBinaryPositionCount S k + restrictedBinaryPositionCount T k := by
  have hFinite : (Icc 1 k).Finite := finite_Icc 1 k
  have hDisjoint : Disjoint (S ∩ Icc 1 k) (T ∩ Icc 1 k) := h.mono inter_subset_left inter_subset_left
  rw [restrictedBinaryPositionCount, union_inter_distrib_right,
    Set.ncard_union_eq hDisjoint (hFinite.subset inter_subset_right) (hFinite.subset inter_subset_right)]
  rfl

theorem restrictedBinaryPositionCount_positive_complement_sum {S : Set ℕ} (hS : S ⊆ Ioi 0) (k : ℕ) :
    restrictedBinaryPositionCount S k + restrictedBinaryPositionCount (Ioi 0 \ S) k = k := by
  have hD : Disjoint S (Ioi 0 \ S) := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => h₂.2 h₁
  have hU : S ∪ (Ioi 0 \ S) = Ioi 0 := by
    ext i
    by_cases hi : i ∈ S
    · simp only [mem_union, hi, true_or, iff_true_left]
      exact hS hi
    · simp [hi]
  rw [← restrictedBinaryPositionCount_union_of_disjoint hD, hU, restrictedBinaryPositionCount,
    inter_eq_right.2 (show Icc 1 k ⊆ Ioi 0 from fun _ hi => hi.1), Set.ncard_Icc_nat,
    Nat.add_sub_cancel]

/-- Selecting a block contributes its entire positive length at its upper
endpoint.

Math Workspace anchor: h-e125ed546279387c
-/
theorem rapidBinary_positionCount_lower {q : ℕ → Prop} {j : ℕ} (hj : q j) :
    rapidBinaryEndpoint j - rapidBinaryEndpoint (j - 1) ≤
      restrictedBinaryPositionCount (rapidBinaryBlockPositions q) (rapidBinaryEndpoint j) := by
  have hSub : rapidBinaryBlock j ⊆ rapidBinaryBlockPositions q ∩ Icc 1 (rapidBinaryEndpoint j) := by
    intro i hi
    exact ⟨⟨j, hj, hi⟩, (Nat.zero_le _).trans_lt hi.1, hi.2⟩
  simpa only [rapidBinaryBlock, Set.ncard_Ioc_nat, restrictedBinaryPositionCount] using
    Set.ncard_le_ncard hSub

/-- Omitting a block leaves only the positive positions at or before the
previous endpoint in the count.

Math Workspace anchor: h-e125ed546279387c
-/
theorem rapidBinary_positionCount_upper {q : ℕ → Prop} {j : ℕ} (hj : ¬ q j) :
    restrictedBinaryPositionCount (rapidBinaryBlockPositions q) (rapidBinaryEndpoint j) ≤
      rapidBinaryEndpoint (j - 1) := by
  have hSub : rapidBinaryBlockPositions q ∩ Icc 1 (rapidBinaryEndpoint j) ⊆
      Icc 1 (rapidBinaryEndpoint (j - 1)) := by
    rintro i ⟨⟨k, hk, hik⟩, hi⟩
    refine ⟨hi.1, le_of_not_gt fun h => ?_⟩
    rw [rapidBinaryBlock_index_eq hik (show i ∈ rapidBinaryBlock j from ⟨h, hi.2⟩)] at hk
    exact hj hk
  simpa only [restrictedBinaryPositionCount, Set.ncard_Icc_nat, Nat.add_sub_cancel] using
    Set.ncard_le_ncard hSub

/-- The ratio of successive endpoints is the stated decaying power of two.

Math Workspace anchor: h-e125ed546279387c
-/
theorem rapidBinaryEndpoint_ratio {j : ℕ} (hj : 2 ≤ j) :
    (rapidBinaryEndpoint (j - 1) : ℝ) / (rapidBinaryEndpoint j : ℝ) =
      (2⁻¹ : ℝ)^(2 * j - 1) := by
  have hExp : (j - 1)^2 + (2 * j - 1) = j^2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_sub_one, show 2 * n.succ - 1 = 2 * n + 1 by omega]
    change n^2 + (2 * n + 1) = (n + 1)^2
    ring
  rw [rapidBinaryEndpoint_of_pos (by omega : 0 < j - 1),
    rapidBinaryEndpoint_of_pos (by omega : 0 < j), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  conv_lhs =>
    arg 2
    rw [← hExp, pow_add]
  rw [inv_pow]
  field_simp

/-- The previous block endpoint is asymptotically negligible relative to the
current endpoint.

Math Workspace anchor: h-e125ed546279387c
-/
theorem rapidBinaryEndpoint_ratio_tendsto_zero :
    Tendsto (fun j : ℕ => (rapidBinaryEndpoint (j - 1) : ℝ) / (rapidBinaryEndpoint j : ℝ))
      atTop (𝓝 0) := by
  have hIndex : Tendsto (fun j : ℕ => 2 * j - 1) atTop atTop := by
    refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N + 1, fun j hj => ?_⟩
    omega
  have hPow : Tendsto (fun j : ℕ => (2⁻¹ : ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (hPow.comp hIndex).congr' ((eventually_ge_atTop 2).mono fun _ hj => (rapidBinaryEndpoint_ratio hj).symm)

noncomputable def restrictedBinaryPositionRatio (S : Set ℕ) (k : ℕ) : ℝ :=
  (restrictedBinaryPositionCount S k : ℝ) / (k : ℝ)

theorem restrictedBinaryPositionRatio_nonneg (S : Set ℕ) (k : ℕ) :
    0 ≤ restrictedBinaryPositionRatio S k := by
  unfold restrictedBinaryPositionRatio
  positivity

theorem restrictedBinaryPositionRatio_le_one (S : Set ℕ) (k : ℕ) :
    restrictedBinaryPositionRatio S k ≤ 1 := by
  cases k with
  | zero => simp [restrictedBinaryPositionRatio]
  | succ k =>
    exact (div_le_one (by positivity)).2 (Nat.cast_le.2 (restrictedBinaryPositionCount_le S k.succ))

private theorem rapidBinary_ratio_lower {q : ℕ → Prop} {j : ℕ} (hj : 0 < j) (hq : q j) :
    1 - (rapidBinaryEndpoint (j - 1) : ℝ) / (rapidBinaryEndpoint j : ℝ) ≤
      restrictedBinaryPositionRatio (rapidBinaryBlockPositions q) (rapidBinaryEndpoint j) := by
  have hMono := rapidBinaryEndpoint_strictMono.monotone (Nat.sub_le j 1)
  have hPos : 0 < (rapidBinaryEndpoint j : ℝ) := by
    exact_mod_cast hj.trans_le (rapidBinaryEndpoint_ge_index j)
  have hCount : ((rapidBinaryEndpoint j - rapidBinaryEndpoint (j - 1) : ℕ) : ℝ) ≤
      (restrictedBinaryPositionCount (rapidBinaryBlockPositions q) (rapidBinaryEndpoint j) : ℝ) :=
    Nat.cast_le.2 (rapidBinary_positionCount_lower hq)
  rw [Nat.cast_sub hMono] at hCount
  unfold restrictedBinaryPositionRatio
  simpa only [sub_div, div_self hPos.ne'] using div_le_div_of_nonneg_right hCount hPos.le

private theorem rapidBinary_ratio_upper {q : ℕ → Prop} {j : ℕ} (hj : ¬ q j) :
    restrictedBinaryPositionRatio (rapidBinaryBlockPositions q) (rapidBinaryEndpoint j) ≤
      (rapidBinaryEndpoint (j - 1) : ℝ) / (rapidBinaryEndpoint j : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (rapidBinary_positionCount_upper hj)) (by positivity)

/-- Frequent inclusion and omission of entire rapidly increasing blocks
force the lower and upper density limits to be zero and one. The scaled
version also applies to products whose exponent is a constant multiple.

Math Workspace anchor: h-e125ed546279387c
-/
theorem rapidBinary_density_limits (q : ℕ → Prop)
    (hq : ∃ᶠ j : ℕ in atTop, q j) (hnq : ∃ᶠ j : ℕ in atTop, ¬ q j)
    {c : ℝ} (hc : 0 ≤ c) :
    liminf (fun k : ℕ => c * restrictedBinaryPositionRatio (rapidBinaryBlockPositions q) k) atTop = 0 ∧
      limsup (fun k : ℕ => c * restrictedBinaryPositionRatio (rapidBinaryBlockPositions q) k) atTop = c := by
  by_cases hc0 : c = 0
  · subst c
    simp only [zero_mul, liminf_const, limsup_const, and_self]
  have hcPos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  let u := fun k : ℕ => c * restrictedBinaryPositionRatio (rapidBinaryBlockPositions q) k
  have hBelow : ∀ᶠ k in atTop, 0 ≤ u k := Eventually.of_forall fun k =>
    mul_nonneg hc (restrictedBinaryPositionRatio_nonneg _ k)
  have hAbove : ∀ᶠ k in atTop, u k ≤ c := Eventually.of_forall fun k =>
    mul_le_of_le_one_right hc (restrictedBinaryPositionRatio_le_one _ k)
  have hB := isBoundedUnder_of_eventually_ge hBelow
  have hA := isBoundedUnder_of_eventually_le hAbove
  have hSmall (ε : ℝ) (hε : 0 < ε) : ∃ᶠ k : ℕ in atTop, u k < ε := by
    refine frequently_atTop.2 fun N => ?_
    have h := rapidBinaryEndpoint_ratio_tendsto_zero.eventually (Iio_mem_nhds (div_pos hε hcPos))
    obtain ⟨j, hj, hqj, hRatio⟩ := frequently_atTop.1 (hnq.and_eventually h) N
    have hLt : (rapidBinaryEndpoint (j - 1) : ℝ) / (rapidBinaryEndpoint j : ℝ) < ε / c := hRatio
    have hBound := (rapidBinary_ratio_upper hqj).trans_lt hLt
    exact ⟨rapidBinaryEndpoint j, hj.trans (rapidBinaryEndpoint_ge_index j),
      by simpa only [u, mul_comm c] using (lt_div_iff₀ hcPos).1 hBound⟩
  have hBig (x : ℝ) (hx : x < c) : ∃ᶠ k : ℕ in atTop, x < u k := by
    refine frequently_atTop.2 fun N => ?_
    have hThreshold : 0 < 1 - x / c := sub_pos.2 ((div_lt_one hcPos).2 hx)
    have h := rapidBinaryEndpoint_ratio_tendsto_zero.eventually (Iio_mem_nhds hThreshold)
    obtain ⟨j, hj, hqj, hRatio⟩ := frequently_atTop.1 (hq.and_eventually h) (N + 1)
    have hPos := (Nat.succ_pos N).trans_le hj
    have hLow := rapidBinary_ratio_lower hPos hqj
    have hLt : (rapidBinaryEndpoint (j - 1) : ℝ) / (rapidBinaryEndpoint j : ℝ) < 1 - x / c := hRatio
    have hBnd : x / c < restrictedBinaryPositionRatio (rapidBinaryBlockPositions q) (rapidBinaryEndpoint j) :=
      (by linarith only [hLt, hLow])
    exact ⟨rapidBinaryEndpoint j, (Nat.le_succ N).trans (hj.trans (rapidBinaryEndpoint_ge_index j)),
      by simpa only [u, mul_comm c] using (div_lt_iff₀ hcPos).1 hBnd⟩
  change liminf u atTop = 0 ∧ limsup u atTop = c
  exact ⟨le_antisymm ((liminf_le_iff hA.isCoboundedUnder_ge hB).2 hSmall)
      (le_liminf_of_le hA.isCoboundedUnder_ge hBelow),
    le_antisymm (limsup_le_of_le hB.isCoboundedUnder_le hAbove)
      ((le_limsup_iff hB.isCoboundedUnder_le hA).2 hBig)⟩

end MathLibrary.GeometricMeasureTheory
