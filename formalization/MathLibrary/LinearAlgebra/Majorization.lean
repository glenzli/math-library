import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# Majorization and doubly stochastic mixing

Prefix sums distinguish coordinate order from majorization. The adjacent reduction
makes each two-coordinate mixing step explicit.
-/

open scoped BigOperators Matrix
open Finset

namespace MathLibrary.LinearAlgebra.Majorization

variable {n : ℕ}

/-- Sum of the first `k` coordinates in their current order. -/
def prefix_sum (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), x i

@[simp] theorem prefix_sum_zero (x : Fin n → ℝ) : prefix_sum x 0 = 0 := by
  simp [prefix_sum]

@[simp] theorem prefix_sum_full (x : Fin n → ℝ) : prefix_sum x n = ∑ i, x i := by
  simp [prefix_sum]

/-- Separating the first coordinate gives the prefix sum in the tail. -/
theorem prefix_sum_succ (x : Fin (n + 1) → ℝ) (k : ℕ) :
    prefix_sum x (k + 1) = x 0 + prefix_sum (Fin.tail x) k := by
  simp only [prefix_sum, sum_filter]
  rw [Fin.sum_univ_succ]
  simp [Fin.tail]

/-- Prefix comparison for two vectors already in nonincreasing order. -/
def SortedMajorized (x y : Fin n → ℝ) : Prop :=
  (∀ k ≤ n, prefix_sum x k ≤ prefix_sum y k) ∧ (∑ i, x i) = ∑ i, y i

/-- Split off `c` from the two adjacent coordinates `k` and `k+1`, leaving one
coordinate in their place. -/
def merge_adjacent (y : Fin (n + 2) → ℝ) (k : Fin (n + 1)) (c : ℝ) : Fin (n + 1) → ℝ :=
  fun i => if i = k then y k.castSucc + y k.succ - c else y (k.succ.succAbove i)

private theorem prefix_sum_merge_add (y : Fin (n + 2) → ℝ) (k : Fin (n + 1))
    (c : ℝ) (l : ℕ) (h : k.val < l) :
    prefix_sum y (l + 1) = c + prefix_sum (merge_adjacent y k c) l := by
  have hindex (i : Fin (n + 1)) : (k.succ.succAbove i).val < l + 1 ↔ i.val < l := by
    by_cases hi : i ≤ k
    · rw [Fin.succAbove_succ_of_le _ _ hi, Fin.val_castSucc]
      have hivi : i.val ≤ k.val := hi
      omega
    · rw [Fin.succAbove_succ_of_lt _ _ (lt_of_not_ge hi), Fin.val_succ]
      omega
  simp only [prefix_sum, sum_filter]
  conv_lhs =>
    rw [Fin.sum_univ_succAbove _ k.succ, Fin.sum_univ_succAbove _ k]
  conv_rhs => rw [Fin.sum_univ_succAbove _ k]
  have hprev : k.val < l + 1 := by omega
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_lt_succ_iff, if_pos h, if_pos hprev,
    merge_adjacent, ↓reduceIte, hindex, Fin.succAbove_ne, Fin.succAbove_succ_self]
  ring

private theorem antitone_merge_adjacent {y : Fin (n + 2) → ℝ} (hy : Antitone y)
    (k : Fin (n + 1)) {c : ℝ} (hc₁ : y k.succ ≤ c) (hc₂ : c ≤ y k.castSucc) :
    Antitone (merge_adjacent y k c) := by
  rw [antitone_iff_forall_lt]
  intro i j hij
  by_cases hi : i = k
  · subst i
    rw [merge_adjacent, merge_adjacent, if_pos rfl, if_neg (ne_of_gt hij),
      Fin.succAbove_succ_of_lt _ _ hij]
    have hs := hy (Fin.succ_le_succ_iff.mpr hij.le)
    linarith
  by_cases hj : j = k
  · subst j
    rw [merge_adjacent, merge_adjacent, if_neg hi, if_pos rfl,
      Fin.succAbove_succ_of_le _ _ hij.le]
    have hs := hy (Fin.castSucc_le_castSucc_iff.mpr hij.le)
    linarith
  · rw [merge_adjacent, merge_adjacent, if_neg hi, if_neg hj]
    exact hy ((Fin.strictMono_succAbove k.succ) hij).le

/-- The adjacent reduction in “优序等价于双随机混合”. Splitting off
`x 0` leaves a sorted input that still majorizes `Fin.tail x`. -/
theorem sorted_majorized_tail_merge {x y : Fin (n + 2) → ℝ} (hx : Antitone x)
    (hy : Antitone y) (h : SortedMajorized x y) (k : Fin (n + 1))
    (hlo : y k.succ ≤ x 0) (hhi : x 0 ≤ y k.castSucc) :
    Antitone (merge_adjacent y k (x 0)) ∧
      SortedMajorized (Fin.tail x) (merge_adjacent y k (x 0)) := by
  refine ⟨antitone_merge_adjacent hy k hlo hhi, ?_, ?_⟩
  · intro l hl
    by_cases hk : k.val < l
    · have hpre := h.1 (l + 1) (by omega)
      rw [prefix_sum_succ x l, prefix_sum_merge_add y k (x 0) l hk] at hpre
      exact le_of_add_le_add_left hpre
    · unfold prefix_sum
      apply sum_le_sum
      intro i hi
      have hik : i < k := by
        have hival := (mem_filter.mp hi).2
        exact Fin.lt_def.mpr (by omega)
      rw [merge_adjacent, if_neg (ne_of_lt hik), Fin.succAbove_succ_of_le _ _ hik.le]
      exact (hx (Fin.zero_le i.succ)).trans (hhi.trans (hy (Fin.castSucc_le_castSucc_iff.mpr hik.le)))
  · have htotal := h.2
    have hmerge := prefix_sum_merge_add y k (x 0) (n + 1) k.isLt
    rw [prefix_sum_full, prefix_sum_full] at hmerge
    rw [Fin.sum_univ_succ x, hmerge] at htotal
    exact add_left_cancel htotal

private theorem card_prefix_indices (k : ℕ) (hk : k ≤ n) :
    (univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have heq : (univ : Finset (Fin k)).map (Fin.castLEEmb hk) =
      univ.filter (fun i : Fin n => i.val < k) := by
    ext i
    simp only [mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rw [← heq, card_map, card_univ, Fintype.card_fin]

private theorem prefix_sum_step (x : Fin n → ℝ) (i : Fin n) :
    prefix_sum x (i.val + 1) = prefix_sum x i.val + x i := by
  have heq : univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [mem_insert, mem_univ, true_and, mem_filter, Fin.ext_iff]
    omega
  unfold prefix_sum
  rw [heq, sum_insert (by simp)]
  ring

/-- Lemma “分数权选取的上界”. A fractional choice of exactly `k` coordinates
cannot exceed the sum of the `k` largest coordinates. -/
theorem sum_mul_le_prefix_sum_of_antitone {y c : Fin n → ℝ} (hy : Antitone y)
    (k : ℕ) (hk : k ≤ n) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    (hc : ∑ i, c i = (k : ℝ)) : ∑ i, c i * y i ≤ prefix_sum y k := by
  by_cases hk₀ : k = 0
  · subst k
    have hw (i : Fin n) : c i = 0 := by
      have hi := single_le_sum (fun j _ => hc₀ j) (mem_univ i)
      simp only [Nat.cast_zero] at hc
      rw [hc] at hi
      exact le_antisymm hi (hc₀ i)
    simp [hw]
  let j : Fin n := ⟨k - 1, by omega⟩
  let t := y j
  have hpoint (i : Fin n) : c i * (y i - t) ≤ if i.val < k then y i - t else 0 := by
    by_cases hi : i.val < k
    · rw [if_pos hi]
      have h : t ≤ y i := hy (by change i.val ≤ k - 1; omega)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc₁ i) (sub_nonneg.mpr h)
    · rw [if_neg hi]
      have h : y i ≤ t := hy (by change k - 1 ≤ i.val; omega)
      exact mul_nonpos_of_nonneg_of_nonpos (hc₀ i) (sub_nonpos.mpr h)
  have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hpoint i
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hc, ← sum_filter] at hsum
  rw [sum_const, card_prefix_indices k hk, nsmul_eq_mul] at hsum
  change ∑ i, c i * y i ≤ ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), y i
  linarith

/-- A coordinate permutation that sorts a vector in nonincreasing order. -/
noncomputable def decreasing_perm (x : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => OrderDual.toDual (x i))

/-- The nonincreasing rearrangement `x↓` of a vector. -/
noncomputable def descending (x : Fin n → ℝ) : Fin n → ℝ := x ∘ decreasing_perm x

private theorem antitone_descending (x : Fin n → ℝ) : Antitone (descending x) :=
  Tuple.monotone_sort (fun i => OrderDual.toDual (x i))

private theorem descending_eq_of_antitone {x : Fin n → ℝ} (hx : Antitone x) :
    descending x = x := by
  exact (Tuple.comp_sort_eq_comp_iff_monotone (f := fun i => OrderDual.toDual (x i))
    (σ := Equiv.refl (Fin n))).2 hx |>.symm

private theorem descending_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    descending (x ∘ σ) = descending x :=
  Tuple.comp_perm_comp_sort_eq_comp_sort (f := fun i => OrderDual.toDual (x i)) (σ := σ)

/-- Majorization, “优序”, compares the nonincreasing prefixes at equal total sum. -/
def Majorized (x y : Fin n → ℝ) : Prop := SortedMajorized (descending x) (descending y)

/-- Already nonincreasing vectors may be compared directly by prefix sums. -/
theorem majorized_iff_of_antitone {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y) :
    Majorized x y ↔ SortedMajorized x y := by
  simp only [Majorized, descending_eq_of_antitone hx, descending_eq_of_antitone hy]

/-- Mutual majorization is exactly reordering of the same coordinates. -/
theorem mutually_majorized_iff_exists_perm {x y : Fin n → ℝ} :
    Majorized x y ∧ Majorized y x ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  constructor
  · rintro ⟨hxy, hyx⟩
    have hp (k : ℕ) (hk : k ≤ n) : prefix_sum (descending x) k = prefix_sum (descending y) k :=
      le_antisymm (hxy.1 k hk) (hyx.1 k hk)
    have hv (i : Fin n) : descending x i = descending y i := by
      have h := hp (i.val + 1) i.isLt
      rw [prefix_sum_step, prefix_sum_step, hp i.val i.isLt.le] at h
      exact add_left_cancel h
    refine ⟨(decreasing_perm x).symm.trans (decreasing_perm y), funext fun i => ?_⟩
    simpa [descending, Function.comp_apply, Equiv.trans_apply] using hv ((decreasing_perm x).symm i)
  · rintro ⟨σ, rfl⟩
    simp [Majorized, descending_comp_perm, SortedMajorized]

/-- The vector consequence of Birkhoff's theorem: doubly stochastic images of a
vector form the convex hull of all its coordinate permutations. -/
theorem mem_convex_hull_permutations_iff_exists_doubly_stochastic {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x y : ι → ℝ) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι => y ∘ σ) ↔
      ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ y = x := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) := (Matrix.mulVecBilin ℝ ℝ).flip y
  have himage : L '' {σ.permMatrix ℝ | σ : Equiv.Perm ι} =
      Set.range (fun σ : Equiv.Perm ι => y ∘ σ) := by
    ext z
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, (Matrix.permMatrix_mulVec (σ := σ) (v := y)).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.permMatrix ℝ, ⟨σ, rfl⟩, Matrix.permMatrix_mulVec σ⟩
  change x ∈ _ ↔ x ∈ L '' (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ))
  rw [doublyStochastic_eq_convexHull_permMatrix, L.image_convexHull, himage]


private theorem sorted_majorized_mulVec {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {y : Fin n → ℝ} (hy : Antitone y) :
    SortedMajorized (D *ᵥ y) y := by
  refine ⟨?_, sum_mulVec_of_mem_doublyStochastic hD⟩
  intro k hk
  let S := univ.filter (fun i : Fin n => i.val < k)
  let c : Fin n → ℝ := fun j => ∑ i ∈ S, D i j
  have hc₀ (j : Fin n) : 0 ≤ c j := sum_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hD
  have hc₁ (j : Fin n) : c j ≤ 1 := by
    rw [← sum_col_of_mem_doublyStochastic hD j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ =>
      nonneg_of_mem_doublyStochastic hD
  have hc : ∑ j, c j = (k : ℝ) := by
    unfold c
    rw [sum_comm]
    simp only [sum_row_of_mem_doublyStochastic hD, sum_const, nsmul_eq_mul, mul_one]
    rw [card_prefix_indices k hk]
  calc
    prefix_sum (D *ᵥ y) k = ∑ j, c j * y j := by
      change ∑ i ∈ S, ∑ j, D i j * y j = _
      rw [sum_comm]
      simp only [c, sum_mul]
    _ ≤ prefix_sum y k := sum_mul_le_prefix_sum_of_antitone hy k hk hc₀ hc₁ hc

/-- Doubly stochastic mixing can only decrease a vector in the majorization
order. The proof uses the row fractions selected by the largest outputs. -/
theorem majorized_mulVec {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) (y : Fin n → ℝ) : Majorized (D *ᵥ y) y := by
  let σ := decreasing_perm (D *ᵥ y)
  let τ := decreasing_perm y
  let τinv : Equiv.Perm (Fin n) := τ.symm
  let P : Matrix (Fin n) (Fin n) ℝ := σ.permMatrix ℝ * D * τinv.permMatrix ℝ
  have hP : P ∈ doublyStochastic ℝ (Fin n) :=
    mul_mem (mul_mem permMatrix_mem_doublyStochastic hD) permMatrix_mem_doublyStochastic
  have hSorted : P *ᵥ descending y = descending (D *ᵥ y) := by
    have hf : (descending y) ∘ τinv = y := by
      funext i
      simp [descending, τinv, τ]
    simp only [P, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, hf]
    rfl
  change SortedMajorized (descending (D *ᵥ y)) (descending y)
  rw [← hSorted]
  exact sorted_majorized_mulVec hP (antitone_descending y)

private theorem exists_adjacent_bracket {y : Fin (n + 2) → ℝ} {c : ℝ}
    (hlo : y (Fin.last (n + 1)) ≤ c) (hhi : c ≤ y 0) :
    ∃ k : Fin (n + 1), y k.succ ≤ c ∧ c ≤ y k.castSucc := by
  let S := univ.filter (fun i : Fin (n + 1) => c ≤ y i.castSucc)
  have hS : S.Nonempty := ⟨0, by simpa [S] using hhi⟩
  let k := S.max' hS
  have hk : c ≤ y k.castSucc := (mem_filter.mp (max'_mem S hS)).2
  refine ⟨k, ?_, hk⟩
  by_cases hlast : k.succ = Fin.last (n + 1)
  · simpa [hlast] using hlo
  · have hlt : k.val + 1 < n + 1 := by
      have hklt := k.isLt
      have hne : k.val + 1 ≠ n + 1 := fun h => hlast (Fin.ext h)
      omega
    let j : Fin (n + 1) := ⟨k.val + 1, hlt⟩
    by_contra! hc
    have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _, hc.le⟩
    have hle : j.val ≤ k.val := le_max' S j hj
    change k.val + 1 ≤ k.val at hle
    omega

private theorem sorted_majorized_first_bounds {x y : Fin (n + 2) → ℝ} (hx : Antitone x)
    (hy : Antitone y) (h : SortedMajorized x y) : y (Fin.last (n + 1)) ≤ x 0 ∧ x 0 ≤ y 0 := by
  constructor
  · by_contra! hbad
    have hxsum : ∑ i, x i ≤ ∑ _i : Fin (n + 2), x 0 := sum_le_sum fun i _ => hx (Fin.zero_le i)
    have hysum : ∑ _i : Fin (n + 2), x 0 < ∑ i, y i :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => hbad.trans_le (hy (Fin.le_last i))
    exact (not_lt_of_ge hxsum) (hysum.trans_eq h.2.symm)
  · simpa only [prefix_sum_succ, prefix_sum_zero, add_zero] using h.1 1 (by omega)

/-- The first coordinate of the target is bracketed in the sorted input, so an
adjacent pair for the majorization reduction always exists when `n + 2 ≥ 2`. -/
theorem exists_bracket_of_sorted_majorized {x y : Fin (n + 2) → ℝ} (hx : Antitone x)
    (hy : Antitone y) (h : SortedMajorized x y) :
    ∃ k : Fin (n + 1), y k.succ ≤ x 0 ∧ x 0 ≤ y k.castSucc := by
  obtain ⟨hlo, hhi⟩ := sorted_majorized_first_bounds hx hy h
  exact exists_adjacent_bracket hlo hhi


/-- Two-coordinate mixing with parameter `θ`: mix the identity and `i,j` swap. -/
def two_point_mix (x : Fin n → ℝ) (i j : Fin n) (θ : ℝ) : Fin n → ℝ :=
  fun a => (1 - θ) * x a + θ * x (Equiv.swap i j a)

/-- A path of coordinate permutations and two-point mixes, recording only the
number of mixes. The parameter of each mix belongs to `[0,1]`. -/
inductive MixingSteps (x : Fin n → ℝ) : ℕ → (Fin n → ℝ) → Prop
  | refl : MixingSteps x 0 x
  | permute {k : ℕ} {y : Fin n → ℝ} : MixingSteps x k y →
      (σ : Equiv.Perm (Fin n)) → MixingSteps x k (y ∘ σ)
  | mix {k : ℕ} {y : Fin n → ℝ} {i j : Fin n} {θ : ℝ} : MixingSteps x k y →
      i ≠ j → 0 ≤ θ → θ ≤ 1 → MixingSteps x (k + 1) (two_point_mix y i j θ)

private theorem MixingSteps.trans {x y z : Fin n → ℝ} {a b : ℕ}
    (hxy : MixingSteps x a y) (hyz : MixingSteps y b z) : MixingSteps x (a + b) z := by
  induction hyz with
  | refl => simpa using hxy
  | permute h σ ih => exact ih.permute σ
  | mix h hij hθ₀ hθ₁ ih => simpa only [Nat.add_assoc] using ih.mix hij hθ₀ hθ₁

private theorem MixingSteps.cons {x y : Fin n → ℝ} {k : ℕ} (h : MixingSteps x k y) (c : ℝ) :
    MixingSteps (Fin.cons c x) k (Fin.cons c y) := by
  induction h with
  | refl => exact .refl
  | @permute l v _ σ ih =>
      let τ := Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), σ)
      have heq : Fin.cons c v ∘ τ = Fin.cons c (v ∘ σ) := by
        funext a
        refine Fin.cases ?_ (fun i => ?_) a
        · simp [τ]
        · simp [τ, Function.comp_apply]
      rw [← heq]
      exact ih.permute τ
  | @mix l v i j θ _ hij hθ₀ hθ₁ ih =>
      have hmix : two_point_mix (Fin.cons c v) i.succ j.succ θ =
          Fin.cons c (two_point_mix v i j θ) := by
        funext a
        refine Fin.cases ?_ (fun p => ?_) a
        · rw [two_point_mix, Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero i))
            (Ne.symm (Fin.succ_ne_zero j))]
          simp only [Fin.cons_zero]
          ring
        · have hs : Equiv.swap i.succ j.succ p.succ = (Equiv.swap i j p).succ := by
            simp only [Equiv.swap_apply_def, Fin.succ_inj]
            split_ifs <;> rfl
          simp [two_point_mix, hs]
      rw [← hmix]
      exact ih.mix ((Fin.succ_injective _).ne hij) hθ₀ hθ₁

private theorem castSucc_ne_succ (k : Fin (n + 1)) : k.castSucc ≠ k.succ := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem exists_adjacent_mix (y : Fin (n + 2) → ℝ) (k : Fin (n + 1)) {c : ℝ}
    (hlo : y k.succ ≤ c) (hhi : c ≤ y k.castSucc) :
    ∃ theta : ℝ, 0 ≤ theta ∧ theta ≤ 1 ∧
      two_point_mix y k.castSucc k.succ theta = k.castSucc.insertNth c (merge_adjacent y k c) := by
  have hconv : ∃ theta : ℝ, 0 ≤ theta ∧ theta ≤ 1 ∧
      (1 - theta) * y k.castSucc + theta * y k.succ = c := by
    by_cases heq : y k.castSucc = y k.succ
    · exact ⟨0, le_rfl, zero_le_one, by simpa using le_antisymm (heq ▸ hlo) hhi⟩
    · have hd : 0 < y k.castSucc - y k.succ := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) (Ne.symm heq))
      let theta := (y k.castSucc - c) / (y k.castSucc - y k.succ)
      have htheta : theta * (y k.castSucc - y k.succ) = y k.castSucc - c := div_mul_cancel₀ _ hd.ne'
      refine ⟨theta, div_nonneg (sub_nonneg.mpr hhi) hd.le, (div_le_one hd).mpr (by linarith), ?_⟩
      linarith
  obtain ⟨theta, htheta₀, htheta₁, hfirst⟩ := hconv
  refine ⟨theta, htheta₀, htheta₁, Fin.eq_insertNth_iff.mpr ⟨?_, ?_⟩⟩
  · simpa [two_point_mix] using hfirst
  · funext i
    change two_point_mix y k.castSucc k.succ theta (k.castSucc.succAbove i) = merge_adjacent y k c i
    by_cases hi : i = k
    · subst i
      simp only [Fin.succAbove_castSucc_self, merge_adjacent, ↓reduceIte, two_point_mix,
        Equiv.swap_apply_right]
      linarith
    · have hsame : k.castSucc.succAbove i = k.succ.succAbove i := by
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · rw [Fin.succAbove_castSucc_of_lt _ _ hlt, Fin.succAbove_succ_of_le _ _ hlt.le]
        · rw [Fin.succAbove_castSucc_of_le _ _ hgt.le, Fin.succAbove_succ_of_lt _ _ hgt]
      have hne : k.castSucc.succAbove i ≠ k.succ := hsame ▸ Fin.succAbove_ne _ _
      rw [two_point_mix, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) hne,
        merge_adjacent, if_neg hi, hsame]
      ring

private theorem sorted_mixing_bound (x y : Fin n → ℝ) (hx : Antitone x) (hy : Antitone y)
    (h : SortedMajorized x y) : ∃ k ≤ n - 1, MixingSteps y k x := by
  induction n with
  | zero =>
      obtain rfl : x = y := Subsingleton.elim x y
      exact ⟨0, Nat.zero_le _, .refl⟩
  | succ n ih =>
      cases n with
      | zero =>
          have hzero : x 0 = y 0 := by simpa [Fin.sum_univ_one] using h.2
          obtain rfl : x = y := funext fun i => by simpa only [Fin.eq_zero i] using hzero
          exact ⟨0, Nat.zero_le _, .refl⟩
      | succ n =>
          obtain ⟨k, hlo, hhi⟩ := exists_bracket_of_sorted_majorized hx hy h
          obtain ⟨hm, htail⟩ := sorted_majorized_tail_merge hx hy h k hlo hhi
          have ht : Antitone (Fin.tail x) := fun _ _ hi => hx (Fin.succ_le_succ_iff.mpr hi)
          obtain ⟨l, hl, hpath⟩ := ih (Fin.tail x) (merge_adjacent y k (x 0)) ht hm htail
          obtain ⟨theta, htheta₀, htheta₁, hmix⟩ := exists_adjacent_mix y k hlo hhi
          have first := (MixingSteps.refl (x := y)).mix (castSucc_ne_succ k) htheta₀ htheta₁
          rw [hmix] at first
          have first' := first.permute k.castSucc.cycleRange.symm
          rw [Fin.insertNth_comp_cycleRange_symm] at first'
          refine ⟨1 + l, by omega, ?_⟩
          simpa using first'.trans (hpath.cons (x 0))

private theorem MixingSteps.exists_doubly_stochastic {x y : Fin n → ℝ} {k : ℕ}
    (h : MixingSteps x k y) : ∃ D ∈ doublyStochastic ℝ (Fin n), D *ᵥ x = y := by
  induction h with
  | refl => exact ⟨1, one_mem _, Matrix.one_mulVec _⟩
  | permute h σ ih =>
      obtain ⟨D, hD, hDx⟩ := ih
      exact ⟨σ.permMatrix ℝ * D, mul_mem permMatrix_mem_doublyStochastic hD, by
        rw [← Matrix.mulVec_mulVec, hDx, Matrix.permMatrix_mulVec]⟩
  | @mix k y i j theta _ hij htheta₀ htheta₁ ih =>
      obtain ⟨D, hD, hDx⟩ := ih
      let S : Matrix (Fin n) (Fin n) ℝ := (1 - theta) • 1 + theta • (Equiv.swap i j).permMatrix ℝ
      have hS : S ∈ doublyStochastic ℝ (Fin n) := convex_doublyStochastic
        (one_mem (doublyStochastic ℝ (Fin n))) permMatrix_mem_doublyStochastic
        (sub_nonneg.mpr htheta₁) htheta₀ (sub_add_cancel 1 theta)
      refine ⟨S * D, mul_mem hS hD, ?_⟩
      rw [← Matrix.mulVec_mulVec, hDx]
      funext a
      simp [S, two_point_mix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.permMatrix_mulVec]

/-- Majorization is equivalent to at most `n - 1` two-coordinate mixes, with
free coordinate permutations. This includes empty and singleton vectors. -/
theorem majorized_iff_mixing_steps (x y : Fin n → ℝ) :
    Majorized x y ↔ ∃ k ≤ n - 1, MixingSteps y k x := by
  constructor
  · intro h
    obtain ⟨k, hk, hpath⟩ := sorted_mixing_bound _ _ (antitone_descending x) (antitone_descending y) h
    have hsort : MixingSteps y 0 (descending y) := MixingSteps.refl.permute (decreasing_perm y)
    refine ⟨k, hk, ?_⟩
    have hsortback : descending x ∘ (decreasing_perm x).symm = x := by
      funext i
      simp [descending]
    have hfinal := (hsort.trans hpath).permute (decreasing_perm x).symm
    simpa [hsortback] using hfinal
  · rintro ⟨k, hk, hpath⟩
    obtain ⟨D, hD, rfl⟩ := hpath.exists_doubly_stochastic
    exact majorized_mulVec hD y

/-- The matrix equivalence in “优序等价于双随机混合”. -/
theorem majorized_iff_exists_doubly_stochastic (x y : Fin n → ℝ) :
    Majorized x y ↔ ∃ D ∈ doublyStochastic ℝ (Fin n), D *ᵥ y = x := by
  constructor
  · intro h
    obtain ⟨k, _, hpath⟩ := (majorized_iff_mixing_steps x y).mp h
    exact hpath.exists_doubly_stochastic
  · rintro ⟨D, hD, rfl⟩
    exact majorized_mulVec hD y

/-- A vector is majorized precisely when it belongs to the convex hull of the
other vector's coordinate permutations. -/
theorem majorized_iff_mem_convex_hull_permutations (x y : Fin n → ℝ) :
    Majorized x y ↔ x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ) :=
  (majorized_iff_exists_doubly_stochastic x y).trans
    (mem_convex_hull_permutations_iff_exists_doubly_stochastic x y).symm


private theorem row_convex_le {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ doublyStochastic ℝ (Fin n))
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ s) (i : Fin n) :
    f ((D *ᵥ y) i) ≤ ∑ j, D i j * f (y j) := by
  simpa only [Matrix.mulVec, dotProduct, smul_eq_mul] using
    hf.map_sum_le (t := univ) (w := D i) (p := y)
      (fun _ _ => nonneg_of_mem_doublyStochastic hD) (sum_row_of_mem_doublyStochastic hD i)
      (fun j _ => hy j)

private theorem sum_rows_eq_of_col_sum {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) (z : Fin n → ℝ) :
    ∑ i, ∑ j, D i j * z j = ∑ j, z j := by
  rw [sum_comm]
  simp only [← sum_mul, sum_col_of_mem_doublyStochastic hD, one_mul]

/-- Separable convex functions are nondecreasing under majorization, as in
“凸比较与折线检验”. The function only needs to be convex on a set containing the
input coordinates. -/
theorem sum_convex_le_of_majorized {x y : Fin n → ℝ} (h : Majorized x y)
    {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) (hy : ∀ j, y j ∈ s) :
    ∑ i, f (x i) ≤ ∑ j, f (y j) := by
  obtain ⟨D, hD, rfl⟩ := (majorized_iff_exists_doubly_stochastic x y).mp h
  calc
    ∑ i, f ((D *ᵥ y) i) ≤ ∑ i, ∑ j, D i j * f (y j) :=
      sum_le_sum fun i _ => row_convex_le hf hD hy i
    _ = ∑ j, f (y j) := sum_rows_eq_of_col_sum hD (f ∘ y)

/-- Strict convex comparison, with equality only for coordinate permutations. -/
theorem sum_strictConvex_lt_of_majorized {x y : Fin n → ℝ} (h : Majorized x y)
    {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f) (hy : ∀ j, y j ∈ s)
    (hn : ¬∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) : ∑ i, f (x i) < ∑ j, f (y j) := by
  obtain ⟨D, hD, hDx⟩ := (majorized_iff_exists_doubly_stochastic x y).mp h
  rw [← hDx]
  by_contra! hge
  have hrow (i : Fin n) : f ((D *ᵥ y) i) = ∑ j, D i j * f (y j) := by
    by_contra hne
    have hlt := sum_lt_sum (fun a _ => row_convex_le hf.convexOn hD hy a)
      ⟨i, mem_univ i, lt_of_le_of_ne (row_convex_le hf.convexOn hD hy i) hne⟩
    have hs : ∑ i, ∑ j, D i j * f (y j) = ∑ j, f (y j) := sum_rows_eq_of_col_sum hD (f ∘ y)
    rw [hs] at hlt
    exact (not_lt_of_ge hge) hlt
  obtain ⟨w, hw, hwtot, hDsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  obtain ⟨σ, hσ⟩ : ∃ σ, w σ ≠ 0 := by
    by_contra! hz
    simp [hz] at hwtot
  have hsupport (i : Fin n) : D i (σ i) ≠ 0 := by
    have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i (σ i)) hDsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    have hnonneg (τ : Equiv.Perm (Fin n)) : 0 ≤ w τ * τ.permMatrix ℝ i (σ i) :=
      mul_nonneg (hw τ) (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic)
    have hsel : σ.permMatrix ℝ i (σ i) = 1 := by
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hle := single_le_sum (fun τ _ => hnonneg τ) (mem_univ σ)
    rw [hentry, hsel, mul_one] at hle
    exact ne_of_gt ((lt_of_le_of_ne (hw σ) (Ne.symm hσ)).trans_le hle)
  apply hn
  refine ⟨σ, ?_⟩
  rw [← hDx]
  funext i
  have hJ := hf.map_sum_eq_iff' (t := univ) (w := D i) (p := y)
    (fun _ _ => nonneg_of_mem_doublyStochastic hD) (sum_row_of_mem_doublyStochastic hD i)
    (fun j _ => hy j)
  have hi := hJ.mp (by simpa only [Matrix.mulVec, dotProduct, smul_eq_mul] using hrow i)
    (σ i) (mem_univ _) (hsupport i)
  simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hi.symm

/-- The sum of positive parts above a real threshold. -/
def positive_part_sum (x : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, max (x i - t) 0

private theorem positive_part_sum_descending (x : Fin n → ℝ) (t : ℝ) :
    positive_part_sum (descending x) t = positive_part_sum x t :=
  Equiv.sum_comp (decreasing_perm x) (fun i => max (x i - t) 0)

private theorem prefix_sum_le_positive_part_sum (x : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) (t : ℝ) :
    prefix_sum x k ≤ (k : ℝ) * t + positive_part_sum x t := by
  let S := univ.filter (fun i : Fin n => i.val < k)
  calc
    prefix_sum x k = (k : ℝ) * t + ∑ i ∈ S, (x i - t) := by
      change ∑ i ∈ S, x i = _
      rw [sum_sub_distrib, sum_const, card_prefix_indices k hk, nsmul_eq_mul]
      ring
    _ ≤ (k : ℝ) * t + ∑ i ∈ S, max (x i - t) 0 := by gcongr; exact le_max_left _ _
    _ ≤ (k : ℝ) * t + positive_part_sum x t := by
      apply add_le_add_right
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => le_max_right _ _

private theorem threshold_attains_prefix {x : Fin n → ℝ} (hx : Antitone x) (k : ℕ)
    (hk₀ : 0 < k) (hk : k ≤ n) : ∃ t : ℝ, prefix_sum x k = (k : ℝ) * t + positive_part_sum x t := by
  let j : Fin n := ⟨k - 1, by omega⟩
  let t : ℝ := x j
  have hp (i : Fin n) : max (x i - t) 0 = if i.val < k then x i - t else 0 := by
    by_cases h : i.val < k
    · rw [if_pos h, max_eq_left]
      exact sub_nonneg.mpr (hx (by change i.val ≤ k - 1; omega))
    · rw [if_neg h, max_eq_right]
      exact sub_nonpos.mpr (hx (by change k - 1 ≤ i.val; omega))
  refine ⟨t, ?_⟩
  simp only [positive_part_sum, hp, ← sum_filter, sum_sub_distrib, sum_const,
    card_prefix_indices k hk, nsmul_eq_mul, prefix_sum]
  ring

/-- Formula “凸比较与折线检验”: the top-`k` sum is the attained minimum of
`k * t + ∑ i, max (x i - t) 0`. -/
theorem prefix_sum_descending_is_least (x : Fin n → ℝ) (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n) :
    IsLeast (Set.range fun t : ℝ => (k : ℝ) * t + positive_part_sum x t)
      (prefix_sum (descending x) k) := by
  obtain ⟨t, ht⟩ := threshold_attains_prefix (antitone_descending x) k hk₀ hk
  refine ⟨⟨t, ?_⟩, ?_⟩
  · change (k : ℝ) * t + positive_part_sum x t = prefix_sum (descending x) k
    rw [← positive_part_sum_descending x, ht]
  · rintro _ ⟨u, rfl⟩
    change prefix_sum (descending x) k ≤ (k : ℝ) * u + positive_part_sum x u
    rw [← positive_part_sum_descending x]
    exact prefix_sum_le_positive_part_sum _ k hk u

/-- For equal-total vectors, the threshold comparisons detect all the
sorted prefix inequalities. -/
theorem majorized_of_positive_part_sum_le {x y : Fin n → ℝ} (hs : ∑ i, x i = ∑ i, y i)
    (h : ∀ t : ℝ, positive_part_sum x t ≤ positive_part_sum y t) : Majorized x y := by
  refine ⟨?_, (Equiv.sum_comp (decreasing_perm x) x).trans (hs.trans (Equiv.sum_comp (decreasing_perm y) y).symm)⟩
  intro k hk
  by_cases hk₀ : k = 0
  · simp [hk₀]
  obtain ⟨t, ht⟩ := (prefix_sum_descending_is_least y k (Nat.pos_of_ne_zero hk₀) hk).1
  calc
    prefix_sum (descending x) k ≤ (k : ℝ) * t + positive_part_sum x t :=
      (prefix_sum_descending_is_least x k (Nat.pos_of_ne_zero hk₀) hk).2 ⟨t, rfl⟩
    _ ≤ (k : ℝ) * t + positive_part_sum y t := add_le_add_right (h t) _
    _ = prefix_sum (descending y) k := ht

/-- Exercise `ch25-ex05`: every permutation-invariant convex function on the full
coordinate vector is nondecreasing under majorization. -/
theorem convex_symmetric_le_of_majorized {x y : Fin n → ℝ} (h : Majorized x y)
    {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hsym : ∀ z (σ : Equiv.Perm (Fin n)), f (z ∘ σ) = f z) : f x ≤ f y := by
  have hconv : Convex ℝ {z | f z ≤ f y} := by simpa using hf.convex_le (f y)
  have hsub : Set.range (fun σ : Equiv.Perm (Fin n) => y ∘ σ) ⊆ {z | f z ≤ f y} := by
    rintro z ⟨σ, rfl⟩
    exact (hsym y σ).le
  exact convexHull_min hsub hconv ((majorized_iff_mem_convex_hull_permutations x y).mp h)


/-- The largest coordinate minus the smallest, for a nonempty tuple. -/
noncomputable def coordinate_range (x : Fin (n + 1) → ℝ) : ℝ :=
  (univ.image x).max' (univ_nonempty.image x) - (univ.image x).min' (univ_nonempty.image x)

/-- The range is also the maximum of all pairwise differences. -/
theorem coordinate_range_is_greatest_difference (x : Fin (n + 1) → ℝ) :
    IsGreatest (Set.range fun p : Fin (n + 1) × Fin (n + 1) => x p.1 - x p.2)
      (coordinate_range x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := mem_image.mp (max'_mem (univ.image x) (univ_nonempty.image x))
    obtain ⟨j, _, hj⟩ := mem_image.mp (min'_mem (univ.image x) (univ_nonempty.image x))
    exact ⟨(i, j), by simp [coordinate_range, hi, hj]⟩
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact sub_le_sub (le_max' _ _ (mem_image_of_mem x (mem_univ i)))
      (min'_le _ _ (mem_image_of_mem x (mem_univ j)))

private theorem coordinate_range_convex :
    ConvexOn ℝ Set.univ (coordinate_range (n := n)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨⟨i, j⟩, heq⟩ := (coordinate_range_is_greatest_difference (a • x + b • y)).1
  rw [← heq]
  have hxi := (coordinate_range_is_greatest_difference x).2 ⟨(i, j), rfl⟩
  have hyi := (coordinate_range_is_greatest_difference y).2 ⟨(i, j), rfl⟩
  change x i - x j ≤ coordinate_range x at hxi
  change y i - y j ≤ coordinate_range y at hyi
  change a * x i + b * y i - (a * x j + b * y j) ≤ a * coordinate_range x + b * coordinate_range y
  nlinarith [mul_le_mul_of_nonneg_left hxi ha, mul_le_mul_of_nonneg_left hyi hb]

private theorem coordinate_range_comp_perm (x : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    coordinate_range (x ∘ σ) = coordinate_range x := by
  apply le_antisymm
  · obtain ⟨⟨i, j⟩, heq⟩ := (coordinate_range_is_greatest_difference (x ∘ σ)).1
    rw [← heq]
    exact (coordinate_range_is_greatest_difference x).2 ⟨(σ i, σ j), rfl⟩
  · obtain ⟨⟨i, j⟩, heq⟩ := (coordinate_range_is_greatest_difference x).1
    rw [← heq]
    apply (coordinate_range_is_greatest_difference (x ∘ σ)).2
    exact ⟨(σ.symm i, σ.symm j), by simp⟩

/-- Exercise `ch25-ex05`: majorization can only decrease the coordinate range. -/
theorem coordinate_range_le_of_majorized {x y : Fin (n + 1) → ℝ} (h : Majorized x y) :
    coordinate_range x ≤ coordinate_range y :=
  convex_symmetric_le_of_majorized h coordinate_range_convex coordinate_range_comp_perm

/-- Exercise `ch25-ex01`: the two initial vectors are comparable by both the prefix
sums and one mix. The second pair gives two opposite strict prefix inequalities. -/
theorem one_mix_and_incomparable_prefixes :
    let x : Fin 4 → ℝ := ![4, 4, 2, 0]
    let y : Fin 4 → ℝ := ![6, 2, 2, 0]
    let u : Fin 3 → ℝ := ![4, 4, 0]
    let v : Fin 3 → ℝ := ![5, 2, 1]
    SortedMajorized x y ∧ Majorized x y ∧ two_point_mix y 0 1 (1 / 2) = x ∧
      ((∑ i, u i) = 8 ∧ (∑ i, v i) = 8) ∧
      (prefix_sum u 1 < prefix_sum v 1 ∧ prefix_sum v 2 < prefix_sum u 2) ∧
      ¬Majorized u v ∧ ¬Majorized v u := by
  intro x y u v
  have hx : Antitone x := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [x, Matrix.cons_val_two])
  have hy : Antitone y := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [y, Matrix.cons_val_two])
  have hu : Antitone u := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [u, Matrix.cons_val_two])
  have hv : Antitone v := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [v, Matrix.cons_val_two])
  have hpre : SortedMajorized x y := by
    constructor
    · intro k hk
      interval_cases k <;> norm_num [prefix_sum, sum_filter, Fin.sum_univ_succ, x, y]
    · norm_num [Fin.sum_univ_succ, x, y]
  have h1 : prefix_sum u 1 < prefix_sum v 1 := by
    norm_num [prefix_sum, sum_filter, Fin.sum_univ_succ, u, v]
  have h2 : prefix_sum v 2 < prefix_sum u 2 := by
    norm_num [prefix_sum, sum_filter, Fin.sum_univ_succ, u, v]
  refine ⟨hpre, (majorized_iff_of_antitone hx hy).mpr hpre, ?_, ?_, ⟨h1, h2⟩, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [two_point_mix, Equiv.swap_apply_def, x, y]
  · norm_num [Fin.sum_univ_succ, u, v]
  · intro h
    exact (not_lt_of_ge ((majorized_iff_of_antitone hu hv).mp h |>.1 2 (by decide))) h2
  · intro h
    exact (not_lt_of_ge ((majorized_iff_of_antitone hv hu).mp h |>.1 1 (by decide))) h1

/-- Exercise `ch25-ex02`: the actual doubly stochastic matrix, expressed in the three
answer-supported permutations `(1,2,3)`, `(2,1,3)`, `(2,3,1)`. The identity
coefficient is the minimum on its support. -/
theorem three_permutation_decomposition :
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 1 / 2, 0; 1 / 4, 1 / 2, 1 / 4; 1 / 4, 0, 3 / 4]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    D ∈ doublyStochastic ℝ (Fin 3) ∧ D 0 0 = 1 / 2 ∧ (∀ i, 1 / 2 ≤ D i i) ∧
      (1 / 2 + 1 / 4 + 1 / 4 : ℝ) = 1 ∧ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∧ (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∧
      D = (1 / 2 : ℝ) • 1 + (1 / 4 : ℝ) • σ.permMatrix ℝ + (1 / 4 : ℝ) • τ.permMatrix ℝ ∧
      D - (1 / 2 : ℝ) • 1 = (1 / 4 : ℝ) • σ.permMatrix ℝ + (1 / 4 : ℝ) • τ.permMatrix ℝ := by
  intro D σ τ
  have hD : D ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [D]
    · intro i
      fin_cases i <;> norm_num [D, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [D, Fin.sum_univ_succ]
  have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 := by decide
  have hτ : τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0 := by decide
  have hmin (i : Fin 3) : (1 / 2 : ℝ) ≤ D i i := by fin_cases i <;> norm_num [D]
  have hsum : D = (1 / 2 : ℝ) • 1 + (1 / 4 : ℝ) • σ.permMatrix ℝ + (1 / 4 : ℝ) • τ.permMatrix ℝ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.one_apply, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, σ, τ, -Matrix.permMatrix_mul, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Fin.ext_iff]
  refine ⟨hD, by norm_num [D], hmin, by norm_num, hσ, hτ, hsum, ?_⟩
  rw [hsum]
  abel

/-- Exercise `ch25-ex03`: the three successive mixes and each actual intermediate tuple. -/
theorem three_mix_construction :
    let y : Fin 4 → ℝ := ![7, 3, 1, -3]
    let u : Fin 4 → ℝ := ![4, 6, 1, -3]
    let v : Fin 4 → ℝ := ![4, 2, 5, -3]
    let x : Fin 4 → ℝ := ![4, 2, 1, 1]
    SortedMajorized x y ∧ Majorized x y ∧ MixingSteps y 3 x ∧
      two_point_mix y 0 1 (3 / 4) = u ∧ two_point_mix u 1 2 (4 / 5) = v ∧
      two_point_mix v 2 3 (1 / 2) = x := by
  intro y u v x
  have hx : Antitone x := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [x, Matrix.cons_val_two])
  have hy : Antitone y := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [y, Matrix.cons_val_two])
  have hpre : SortedMajorized x y := by
    constructor
    · intro k hk
      interval_cases k <;> norm_num [prefix_sum, sum_filter, Fin.sum_univ_succ, x, y]
    · norm_num [Fin.sum_univ_succ, x, y]
  have h1 : two_point_mix y 0 1 (3 / 4) = u := by
    funext i
    fin_cases i <;> norm_num [two_point_mix, Equiv.swap_apply_def, y, u]
  have h2 : two_point_mix u 1 2 (4 / 5) = v := by
    funext i
    fin_cases i <;> norm_num [two_point_mix, Equiv.swap_apply_def, u, v, Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three]
  have h3 : two_point_mix v 2 3 (1 / 2) = x := by
    funext i
    fin_cases i <;> norm_num [two_point_mix, Equiv.swap_apply_def, v, x, Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three]
  have hu : MixingSteps y 1 u := h1 ▸ MixingSteps.refl.mix (by decide) (by norm_num) (by norm_num)
  have hv : MixingSteps y 2 v := h2 ▸ hu.mix (by decide) (by norm_num) (by norm_num)
  have hg : MixingSteps y 3 x := h3 ▸ hv.mix (by decide) (by norm_num) (by norm_num)
  exact ⟨hpre, (majorized_iff_of_antitone hx hy).mpr hpre, hg, h1, h2, h3⟩

/-- Exercise `ch25-ex04`: smaller square sum with a larger first prefix, detected at the
specified threshold `4`. -/
theorem smaller_square_sum_without_majorization :
    let x : Fin 3 → ℝ := ![5, 2, 1]
    let y : Fin 3 → ℝ := ![4, 4, 0]
    (∑ i, x i) = 8 ∧ (∑ i, y i) = 8 ∧
      (∑ i, (x i) ^ 2) = 30 ∧ (∑ i, (y i) ^ 2) = 32 ∧
      prefix_sum x 1 = 5 ∧ prefix_sum y 1 = 4 ∧
      positive_part_sum x 4 = 1 ∧ positive_part_sum y 4 = 0 ∧ ¬Majorized x y := by
  intro x y
  have hx : Antitone x := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [x, Matrix.cons_val_two])
  have hy : Antitone y := Fin.antitone_iff_succ_le.mpr (by
    intro i; fin_cases i <;> norm_num [y, Matrix.cons_val_two])
  have hx1 : prefix_sum x 1 = 5 := by norm_num [prefix_sum_succ, x]
  have hy1 : prefix_sum y 1 = 4 := by norm_num [prefix_sum_succ, y]
  refine ⟨?_, ?_, ?_, ?_, hx1, hy1, ?_, ?_, ?_⟩
  · norm_num [x, Fin.sum_univ_succ]
  · norm_num [y, Fin.sum_univ_succ]
  · norm_num [x, Fin.sum_univ_succ]
  · norm_num [y, Fin.sum_univ_succ]
  · norm_num [positive_part_sum, x, Fin.sum_univ_succ, max_def]
  · norm_num [positive_part_sum, y, Fin.sum_univ_succ, max_def]
  · intro h
    have hp := ((majorized_iff_of_antitone hx hy).mp h).1 1 (by decide)
    rw [hx1, hy1] at hp
    norm_num at hp

end MathLibrary.LinearAlgebra.Majorization
