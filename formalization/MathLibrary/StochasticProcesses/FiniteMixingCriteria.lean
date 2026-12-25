import MathLibrary.StochasticProcesses.TwoStateMixingExamples

/-!
# Two criteria for strict contraction on finite state sets

A mass common to all rows bounds the pairwise coefficient. Pairwise overlaps can still
be positive without a common column. In the other direction, if the stationary row is
unique and all rows converge, a finite block contracts strictly.
-/

open Filter
open scoped BigOperators Matrix Topology

namespace MathLibrary.StochasticProcesses

section Criteria

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- The least entry in a column of a nonempty finite matrix. -/
noncomputable def columnMinimum (P : Matrix S S ℝ) (j : S) : ℝ := by
  classical
  exact (Finset.univ.image (fun i => P i j)).min' (Finset.univ_nonempty.image _)

omit [DecidableEq S] in
theorem columnMinimum_le (P : Matrix S S ℝ) (i j : S) : columnMinimum P j ≤ P i j := by
  classical
  let D := Finset.univ.image (fun x => P x j)
  have h : P i j ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact Finset.min'_le D _ h

omit [DecidableEq S] in
theorem columnMinimum_attained (P : Matrix S S ℝ) (j : S) : ∃ i, columnMinimum P j = P i j := by
  classical
  have hm := Finset.min'_mem (Finset.univ.image (fun i => P i j)) (Finset.univ_nonempty.image _)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact ⟨i,hi.symm⟩

/-- The sum of column minima gives the mass common to all rows. -/
noncomputable def globalCommonMass (P : Matrix S S ℝ) : ℝ := ∑ j, columnMinimum P j

theorem dobrushin_le_one_sub_globalCommonMass {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    dobrushin P ≤ 1 - globalCommonMass P := by
  obtain ⟨⟨i,j⟩,he⟩ := (dobrushin_commonMass_min hP).1
  change commonMass (P i) (P j) = 1 - dobrushin P at he
  have hb : globalCommonMass P ≤ commonMass (P i) (P j) :=
    Finset.sum_le_sum fun x _ => le_min (columnMinimum_le P i x) (columnMinimum_le P j x)
  linarith

omit [DecidableEq S] [Nonempty S] in
private theorem coordinate_limit_of_row_tvDistance (u : ℕ → S → ℝ) (l : S → ℝ)
    (h : Tendsto (fun n => tvDistance (u n) l) atTop (𝓝 0)) (j : S) :
    Tendsto (fun n => u n j) atTop (𝓝 (l j)) := by
  have hsum (n : ℕ) : |u n j - l j| ≤ 2 * tvDistance (u n) l := by
    have hh := Finset.single_le_sum (f := fun x => |u n x - l x|)
      (fun x _ => abs_nonneg (u n x - l x)) (Finset.mem_univ j)
    unfold tvDistance
    linarith
  have hupper : Tendsto (fun n => 2 * tvDistance (u n) l) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (2 : ℝ)
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simp only [Real.dist_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => abs_nonneg (u n j - l j)) hsum)

private noncomputable def maxRowDeviation (P : Matrix S S ℝ) (l : S → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image (fun i => tvDistance (P i) l)).max' (Finset.univ_nonempty.image _)

omit [DecidableEq S] in
private theorem maxRowDeviation_attained (P : Matrix S S ℝ) (l : S → ℝ) :
    ∃ i, maxRowDeviation P l = tvDistance (P i) l := by
  classical
  have h := Finset.max'_mem (Finset.univ.image (fun i => tvDistance (P i) l)) (Finset.univ_nonempty.image _)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact ⟨i,hi.symm⟩

omit [DecidableEq S] in
private theorem tvDistance_row_le_maxRowDeviation (P : Matrix S S ℝ) (l : S → ℝ) (i : S) :
    tvDistance (P i) l ≤ maxRowDeviation P l := by
  classical
  let D := Finset.univ.image (fun x => tvDistance (P x) l)
  have h : tvDistance (P i) l ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact Finset.le_max' D _ h

omit [DecidableEq S] in
private theorem dobrushin_le_twice_maxRowDeviation (P : Matrix S S ℝ) (l : S → ℝ) :
    dobrushin P ≤ 2 * maxRowDeviation P l := by
  apply dobrushin_le
  intro i j
  have h := tvDistance_triangle (P i) l (P j)
  rw [tvDistance_symm l (P j)] at h
  linarith [tvDistance_row_le_maxRowDeviation P l i, tvDistance_row_le_maxRowDeviation P l j]

/-- Row limits need not be presumed equal. Uniqueness makes them all stationary at the same row. -/
theorem dobrushin_pow_tendsto_zero_of_row_limits {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hu : ∃! l, IsStationaryRow P l)
    (hl : ∀ i, ∃ l : S → ℝ, Tendsto (fun n => tvDistance ((P ^ n) i) l) atTop (𝓝 0)) :
    Tendsto (fun n => dobrushin (P ^ n)) atTop (𝓝 0) := by
  obtain ⟨l, _, huniq⟩ := hu
  have hrow (i : S) : Tendsto (fun n => tvDistance ((P ^ n) i) l) atTop (𝓝 0) := by
    obtain ⟨q,hq⟩ := hl i
    have hcoord (j : S) : Tendsto (fun n => (pointMass i ᵥ* P ^ n) j) atTop (𝓝 (q j)) := by
      simp_rw [pointMass_vecMul]
      exact coordinate_limit_of_row_tvDistance _ _ hq j
    rw [huniq q (stationary_of_pow_coordinate_limit hP (pointMass_isProbabilityRow i) hcoord)] at hq
    exact hq
  have hsum : Tendsto (fun n => ∑ i, tvDistance ((P ^ n) i) l) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => hrow i)
  have hmax : Tendsto (fun n => maxRowDeviation (P ^ n) l) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    · intro n
      change 0 ≤ maxRowDeviation (P ^ n) l
      obtain ⟨i,hi⟩ := maxRowDeviation_attained (P ^ n) l
      rw [hi]
      exact tvDistance_nonneg _ _
    · intro n
      change maxRowDeviation (P ^ n) l ≤ ∑ i, tvDistance ((P ^ n) i) l
      obtain ⟨i,hi⟩ := maxRowDeviation_attained (P ^ n) l
      rw [hi]
      exact Finset.single_le_sum (fun j _ => tvDistance_nonneg ((P ^ n) j) l) (Finset.mem_univ i)
  have ht : Tendsto (fun n => 2 * maxRowDeviation (P ^ n) l) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmax.const_mul (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => dobrushin_nonneg (P ^ n)) (fun n => dobrushin_le_twice_maxRowDeviation (P ^ n) l)

theorem exists_strict_block_of_row_limits {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hu : ∃! l, IsStationaryRow P l)
    (hl : ∀ i, ∃ l : S → ℝ, Tendsto (fun n => tvDistance ((P ^ n) i) l) atTop (𝓝 0)) :
    ∃ m : ℕ, 0 < m ∧ dobrushin (P ^ m) < 1 := by
  have ht := dobrushin_pow_tendsto_zero_of_row_limits hP hu hl
  exact ((eventually_ge_atTop (1 : ℕ)).and (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists

end Criteria

/-- The original four-state kernel, with its unique zero in each column and row. -/
noncomputable def staggeredZero : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/3,1/3,1/3,0; 0,1/3,1/3,1/3; 1/3,0,1/3,1/3; 1/3,1/3,0,1/3]

theorem staggeredZero_stochastic : staggeredZero ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [staggeredZero, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;> norm_num [staggeredZero, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail]

theorem staggeredZero_column_has_zero (j : Fin 4) : ∃ i, staggeredZero i j = 0 := by
  fin_cases j
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨0,rfl⟩

theorem staggeredZero_globalCommonMass : globalCommonMass staggeredZero = 0 := by
  have hz (j : Fin 4) : columnMinimum staggeredZero j = 0 := by
    obtain ⟨r,hr⟩ := staggeredZero_column_has_zero j
    obtain ⟨i,hi⟩ := columnMinimum_attained staggeredZero j
    exact le_antisymm ((columnMinimum_le staggeredZero r j).trans_eq hr)
      ((Matrix.nonneg_of_mem_rowStochastic staggeredZero_stochastic).trans_eq hi.symm)
  simp [globalCommonMass, hz]

theorem staggeredZero_pair_commonMass (i j : Fin 4) :
    commonMass (staggeredZero i) (staggeredZero j) = if i = j then 1 else 2 / 3 := by
  fin_cases i <;> fin_cases j <;> norm_num [commonMass, staggeredZero, Fin.sum_univ_succ, min_def,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]

theorem staggeredZero_dobrushin : dobrushin staggeredZero = 1 / 3 := by
  have h (i j : Fin 4) : tvDistance (staggeredZero i) (staggeredZero j) = 1 - commonMass (staggeredZero i) (staggeredZero j) := by
    linarith [commonMass_eq_one_sub_tvDistance (probabilityRow_of_stochastic staggeredZero_stochastic i)
      (probabilityRow_of_stochastic staggeredZero_stochastic j)]
  apply le_antisymm
  · apply dobrushin_le
    intro i j
    rw [h, staggeredZero_pair_commonMass]
    split_ifs <;> norm_num
  · have hb := tvDistance_rows_le_dobrushin staggeredZero 0 1
    rw [h, staggeredZero_pair_commonMass] at hb
    norm_num at hb ⊢
    linarith

/-- The rows overlap pairwise even though a positive common column does not exist. -/
theorem staggeredZero_pairwise_not_global :
    (∀ i j, ∃ z, 0 < staggeredZero i z ∧ 0 < staggeredZero j z) ∧
      ¬ ∃ z, ∀ i, 0 < staggeredZero i z := by
  constructor
  · apply (dobrushin_lt_one_iff staggeredZero_stochastic).mp
    rw [staggeredZero_dobrushin]
    norm_num
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi⟩ := staggeredZero_column_has_zero z
    exact (ne_of_gt (hz i)) hi

/-- A unique stationary distribution alone does not imply strict block contraction. -/
theorem flip_unique_stationary_without_block :
    (∃! l, IsStationaryRow (twoState 1 1) l) ∧ ¬ ∃ m : ℕ, 0 < m ∧ dobrushin (twoState 1 1 ^ m) < 1 := by
  have hstat (l : Fin 2 → ℝ) := twoState_stationary 1 1 (by norm_num) (by norm_num) (by norm_num) l
  constructor
  · refine ⟨![1 / 2, 1 / 2],?_,fun l hl => ?_⟩
    · apply (hstat _).mpr
      norm_num
    · have he := (hstat l).mp hl
      norm_num at he
      exact he
  · rintro ⟨m,_,hm⟩
    exact (lt_irrefl 1) ((flip_dobrushin_pow m) ▸ hm)

/-- An identity kernel has convergent rows and no strictly contracting block in two states. -/
theorem identity_row_limits_without_block :
    (∀ i : Fin 2, ∃ l : Fin 2 → ℝ,
       Tendsto (fun n : ℕ => tvDistance (((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ n) i) l) atTop (𝓝 0)) ∧
    ¬ ∃ m : ℕ, 0 < m ∧ dobrushin ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ m) < 1 := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  constructor
  · intro i
    refine ⟨I i,?_⟩
    simpa only [I, one_pow, tvDistance_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · rintro ⟨m,_,hm⟩
    have hb := tvDistance_rows_le_dobrushin I 0 1
    rw [← pointMass_vecMul I 0, ← pointMass_vecMul I 1] at hb
    have hr : (1 : ℝ) ≤ dobrushin I := by
      simpa [I, Matrix.vecMul_one, tvDistance_pointMass (by decide : (0 : Fin 2) ≠ 1)] using hb
    rw [one_pow] at hm
    exact (not_lt_of_ge hr) hm

end MathLibrary.StochasticProcesses
