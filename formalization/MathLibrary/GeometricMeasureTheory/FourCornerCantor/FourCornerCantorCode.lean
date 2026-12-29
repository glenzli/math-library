import MathLibrary.GeometricMeasureTheory.CantorRetention.RetentionCantorProbability

/-! # The base-four code of the four-corner Cantor construction -/

open Filter Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

private theorem retentionCantorInterval_append_subset {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (w v : List Bool) : retentionCantorInterval a (w ++ v) ⊆ retentionCantorInterval a w := by
  induction w with
  | nil => simpa only [List.nil_append, retentionCantorInterval_nil] using
      retentionCantorInterval_subset_unit ha ha₁ v
  | cons d w ih =>
    intro x hx
    rw [List.cons_append, retentionCantorInterval_cons_mem ha] at hx
    exact (retentionCantorInterval_cons_mem ha d w x).mpr (ih hx)

/-- Each point retained at all levels is represented by a sequence of
left and right choices. The positive gap gives compatibility of the
chosen words, and their interval lengths tend to zero. -/
theorem range_retentionCantorCode_eq_retentionCantorSet {a : ℝ} (ha : 0 < a)
    (ha₂ : a < 1 / 2) : range (retentionCantorCode a) = retentionCantorSet a := by
  have ha₁ : a < 1 := by linarith
  apply Subset.antisymm
  · rintro x ⟨bits, rfl⟩
    exact retentionCantorCode_mem_set ha ha₁ bits
  · intro x hx
    have existsWord (n : ℕ) : ∃ w : List Bool, w.length = n ∧ x ∈ retentionCantorInterval a w :=
      retentionCantorSet_subset_level a n hx
    choose word hLength hWord using existsWord
    have compatible {m n : ℕ} (hmn : m ≤ n) : (word n).take m = word m := by
      have hPrefixLength : ((word n).take m).length = (word m).length := by
        rw [List.length_take, hLength, hLength, Nat.min_eq_left hmn]
      have hPrefix : x ∈ retentionCantorInterval a ((word n).take m) := by
        apply retentionCantorInterval_append_subset ha ha₁.le _ ((word n).drop m)
        simpa only [List.take_append_drop] using hWord n
      by_contra hne
      have hGap := retentionCantorInterval_separation ha ha₂ hPrefixLength hne hPrefix (hWord m)
      rw [dist_self] at hGap
      exact (not_le_of_gt (mul_pos (by linarith) (pow_pos ha _))) hGap
    let bits (i : ℕ) : Bool := (word (i + 1))[i]'(by rw [hLength]; omega)
    have prefix_eq_word (n : ℕ) : List.ofFn (fun i : Fin n => bits i) = word n := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hLength]
      · intro i hi hj
        have hin : i < n := by simpa only [hLength] using hj
        have hiSmall : i < (word (i + 1)).length := by rw [hLength]; omega
        have hOption := congrArg (fun w : List Bool => w[i]?) (compatible (Nat.succ_le_of_lt hin))
        simp only [List.getElem?_take_of_lt (Nat.lt_succ_self i), List.getElem?_eq_getElem hiSmall,
          List.getElem?_eq_getElem hj] at hOption
        rw [List.getElem_ofFn]
        exact (Option.some.inj hOption).symm
    have hDist (n : ℕ) : dist (retentionCantorCode a bits) x ≤ a ^ n := by
      have hy := retentionCantorCode_mem_prefix ha ha₁ bits n
      have hx' := hWord n
      rw [prefix_eq_word] at hy
      rw [retentionCantorInterval_eq_Icc ha, hLength] at hy hx'
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hx'.2, hy.1], by linarith [hy.2, hx'.1]⟩
    have hLimit := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha₁
    have hZero := le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit hDist
    exact ⟨bits, dist_eq_zero.mp (le_antisymm hZero dist_nonneg)⟩

/-- The book's set C: all infinite base-four expansions using the digits 0 and 3. -/
noncomputable def fourCornerCantorSet : Set ℝ :=
  range (fun bits : ℕ → Bool =>
    ∑' j : ℕ, (if bits j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1))

/-- The stated base-four series gives exactly the closed set obtained by
retaining the two quarter-length end intervals at every stage. -/
theorem four_corner_cantor_set_eq_retention :
    fourCornerCantorSet = retentionCantorSet (1 / 4 : ℝ) := by
  have hCode : (fun bits : ℕ → Bool =>
      ∑' j : ℕ, (if bits j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)) =
      retentionCantorCode (1 / 4 : ℝ) := by
    funext bits
    rw [retentionCantorCode]
    congr 1
    funext j
    cases bits j
    · simp
    · simp only [Bool.cond_true, if_true, pow_succ]
      ring
  rw [fourCornerCantorSet, hCode,
    range_retentionCantorCode_eq_retentionCantorSet (by norm_num) (by norm_num)]

end MathLibrary.GeometricMeasureTheory
