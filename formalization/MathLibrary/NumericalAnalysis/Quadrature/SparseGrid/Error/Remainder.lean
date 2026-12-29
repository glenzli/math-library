import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Error.Cube
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Nodes.Indices
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The total-level Smolyak remainder for the actual tensor quadrature -/

open Finset Filter Set
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The source's total-level sparse rule (S_L). -/
def smolyakRule {d : ℕ} (L : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ level ∈ levelIndices d L, dyadicBlock level f

private def levelBox (d K : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ => range (K + 1))

private theorem box_contains {d L K : ℕ} (h : L ≤ K) :
    levelIndices d L ⊆ levelBox d K := by
  intro level hl
  apply Fintype.mem_piFinset.mpr
  intro i
  have b := Finset.single_le_sum (fun j _ => Nat.zero_le (level j)) (mem_univ i)
  exact mem_range.mpr (Nat.lt_succ_of_le ((b.trans (mem_levelIndices.mp hl)).trans h))

private theorem box_in_levels {d K : ℕ} :
    levelBox d K ⊆ levelIndices d (d * K) := by
  intro l hl
  apply mem_levelIndices.mpr
  have step : ∀ i, l i ≤ K := fun i =>
    Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hl i))
  calc
    totalLevel l ≤ ∑ _i : Fin d, K := Finset.sum_le_sum (fun i _ => step i)
    _ = _ := by simp

private theorem polynomial_summable (d : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d * (1 / 4 : ℝ) ^ n) := by
  have b := summable_pow_mul_geometric_of_norm_lt_one d (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
  have c := (summable_nat_add_iff 1).2 b
  refine (c.mul_left (4 : ℝ)).congr ?_
  intro n
  simp only [Nat.cast_add, Nat.cast_one, pow_succ (1 / 4 : ℝ) n]
  ring

private theorem nodePoly_nonneg (d j : ℕ) : 0 ≤ ((j : ℝ) + 1) ^ d * (1 / 4 : ℝ) ^ j :=
  mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by norm_num) _)

private theorem binomial_tail_summable (d L : ℕ) :
    Summable (fun m : ℕ => if L < m then ((m + d).choose d : ℝ) * (1 / 4 : ℝ) ^ m else 0) := by
  apply Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) _ (polynomial_summable d)
  intro m
  split_ifs with ht
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := levelShell_card_bound d m
    rw [levelShell_card] at h
    exact_mod_cast h
  · exact nodePoly_nonneg d m

/-- Finite rectangular sums have exactly the tail of total levels beyond the sparse cutoff. -/
theorem sparse_rectangular_error {d K L : ℕ} {M : ℝ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hM : 0 ≤ M) (hf : MixedRegular M f) (hLK : L ≤ K) :
    |tensorTrapezoid K f - smolyakRule L f| ≤
      M * ∑ m ∈ (range ((d + 1) * K + 1)).filter (L < ·),
        ((m + d).choose d : ℝ) * (1 / 4 : ℝ) ^ m := by
  classical
  let box := levelBox (d + 1) K
  let short := levelIndices (d + 1) L
  let upper := levelIndices (d + 1) ((d + 1) * K)
  let a := fun (m : ℕ) => (1 / 4 : ℝ) ^ m
  have inside : short ⊆ box := box_contains hLK
  have diff_eq : tensorTrapezoid K f - smolyakRule L f = ∑ l ∈ box \ short, dyadicBlock l f := by
    have eq := Finset.sum_sdiff inside (f := fun l => dyadicBlock l f)
    have rect : (∑ l ∈ box, dyadicBlock l f) = tensorTrapezoid K f := tensor_rectangular_telescope K f
    change tensorTrapezoid K f - ∑ l ∈ short, dyadicBlock l f = _
    linarith only [eq, rect]
  rw [diff_eq]
  calc
    _ ≤ ∑ l ∈ box \ short, |dyadicBlock l f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ box \ short, M * a (totalLevel l) :=
      Finset.sum_le_sum (fun l _ => dyadicBlock_mixed_bound hM hf l)
    _ ≤ ∑ l ∈ upper.filter (fun l => L < totalLevel l), M * a (totalLevel l) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg hM (by positivity))
      intro l hl
      obtain ⟨hb, hn⟩ := mem_sdiff.mp hl
      exact mem_filter.mpr ⟨box_in_levels hb, lt_of_not_ge (fun h => hn (mem_levelIndices.mpr h))⟩
    _ = _ := by
      rw [sum_filter, sum_levelIndices_by_shell]
      have h (m : ℕ) : (∑ l ∈ levelShell (d + 1) m, if L < totalLevel l then M * a (totalLevel l) else 0) =
          if L < m then M * (((m + d).choose d : ℝ) * a m) else 0 := by
        have constant : (∑ l ∈ levelShell (d + 1) m, if L < totalLevel l then M * a (totalLevel l) else 0) =
            ∑ _l ∈ levelShell (d + 1) m, (if L < m then M * a m else 0) :=
          Finset.sum_congr rfl (fun l hl => by rw [mem_levelShell.mp hl])
        rw [constant, sum_const, nsmul_eq_mul, levelShell_card]
        split_ifs <;> ring
      simp_rw [h]
      rw [Finset.mul_sum, sum_filter]

/-- Math Workspace anchor: h-3ced95fe45ef36b9
The actual integral error is bounded by the infinite binomial tail in the book. -/
theorem sparse_error_binomial {d L : ℕ} {M : ℝ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hM : 0 ≤ M) (hf : MixedRegular M f) :
    |cubeIntegral f - smolyakRule L f| ≤
      M * ∑' m : ℕ, if L < m then ((m + d).choose d : ℝ) * (1 / 4 : ℝ) ^ m else 0 := by
  have converges := ((tensorTrapezoid_tendsto hM hf).sub_const (smolyakRule L f)).norm
  apply le_of_tendsto (by simpa only [Real.norm_eq_abs] using converges)
  filter_upwards [eventually_ge_atTop L] with K hK
  refine (sparse_rectangular_error hM hf hK).trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [sum_filter]
  exact (binomial_tail_summable d L).sum_le_tsum _ (fun m _ => by split_ifs <;> positivity)

private theorem binomial_tail_scale (d L : ℕ) :
    (∑' m : ℕ, if L < m then ((m + d).choose d : ℝ) * (1 / 4 : ℝ) ^ m else 0) ≤
      (1 / 4 : ℝ) ^ L * ((L : ℝ) + 1) ^ d *
        ∑' j : ℕ, ((j : ℝ) + 1) ^ d * (1 / 4 : ℝ) ^ j := by
  let q : ℝ := 1 / 4
  let w := fun j : ℕ => ((j : ℝ) + 1) ^ d * q ^ j
  let c := q ^ L * ((L : ℝ) + 1) ^ d
  have c0 : 0 ≤ c := by positivity
  apply (binomial_tail_summable d L).tsum_le_of_sum_le
  intro s
  rw [← sum_filter]
  let t := s.filter (L < ·)
  have bound (m : ℕ) (hm : m ∈ t) :
      ((m + d).choose d : ℝ) * q ^ m ≤ c * w (m - L) := by
    have mh := (mem_filter.mp hm).2.le
    have sz := levelShell_card_bound d m
    rw [levelShell_card] at sz
    have castSz : ((m + d).choose d : ℝ) ≤ ((m : ℝ) + 1) ^ d := by exact_mod_cast sz
    have plus : L + (m - L) = m := Nat.add_sub_of_le mh
    have split : (m : ℝ) = (L : ℝ) + ((m - L : ℕ) : ℝ) := by
      exact_mod_cast plus.symm
    have linear : (m : ℝ) + 1 ≤ ((L : ℝ) + 1) * (((m - L : ℕ) : ℝ) + 1) := by
      rw [split]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) (m - L))]
    have qp : q ^ m = q ^ L * q ^ (m - L) := by rw [← pow_add, plus]
    refine (mul_le_mul_of_nonneg_right castSz (by positivity)).trans ?_
    calc
      _ ≤ (((L : ℝ) + 1) * (((m - L : ℕ) : ℝ) + 1)) ^ d * q ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) linear _) (by positivity)
      _ = _ := by rw [mul_pow, qp]; unfold c w; ring
  have inj : Set.InjOn (fun m : ℕ => m - L) ↑t := by
    intro a ha b hb eq
    have aL := (mem_filter.mp (show a ∈ t from ha)).2
    have bL := (mem_filter.mp (show b ∈ t from hb)).2
    change a - L = b - L at eq
    omega
  change ∑ m ∈ t, ((m + d).choose d : ℝ) * q ^ m ≤ c * ∑' j : ℕ, w j
  refine (Finset.sum_le_sum bound).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_image inj]
  exact mul_le_mul_of_nonneg_left ((polynomial_summable d).sum_le_tsum _ (fun j _ => nodePoly_nonneg d j)) c0


/-- Math Workspace anchor: h-3ced95fe45ef36b9
The series of absolute mixed block values is summable over all multi-indices. -/
theorem smolyak_blocks_absolutely_summable {d : ℕ} {M : ℝ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hM : 0 ≤ M) (hf : MixedRegular M f) :
    Summable (fun l : Fin (d + 1) → ℕ => |dyadicBlock l f|) := by
  let weight := fun m : ℕ => (1 / 4 : ℝ) ^ m
  refine summable_of_sum_le (fun _ => abs_nonneg _) (c := M *
    ∑' m : ℕ, ((m : ℝ) + 1) ^ d * weight m) ?_
  intro s
  let K := s.sup totalLevel
  have inside : s ⊆ levelIndices (d + 1) K := fun _ h =>
    mem_levelIndices.mpr (Finset.le_sup h)
  have shell (m : ℕ) :
      (∑ l ∈ levelShell (d + 1) m, M * weight (totalLevel l)) ≤ M * (((m : ℝ) + 1) ^ d * weight m) := by
    have constant : (∑ l ∈ levelShell (d + 1) m, M * weight (totalLevel l)) =
        ∑ _l ∈ levelShell (d + 1) m, M * weight m :=
      Finset.sum_congr rfl (fun l hl => by rw [mem_levelShell.mp hl])
    rw [constant, sum_const, nsmul_eq_mul,
      show M * (((m : ℝ) + 1) ^ d * weight m) = ((m : ℝ) + 1) ^ d * (M * weight m) by ring]
    have count : ((levelShell (d + 1) m).card : ℝ) ≤ ((m : ℝ) + 1) ^ d := by
      exact_mod_cast levelShell_card_bound d m
    exact mul_le_mul_of_nonneg_right count (mul_nonneg hM (by positivity))
  calc
    _ ≤ ∑ l ∈ s, M * weight (totalLevel l) := Finset.sum_le_sum (fun l _ => dyadicBlock_mixed_bound hM hf l)
    _ ≤ ∑ l ∈ levelIndices (d + 1) K, M * weight (totalLevel l) :=
      Finset.sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => mul_nonneg hM (by positivity))
    _ ≤ M * ∑ m ∈ range (K + 1), ((m : ℝ) + 1) ^ d * weight m := by
      rw [sum_levelIndices_by_shell, Finset.mul_sum]
      exact Finset.sum_le_sum (fun m _ => shell m)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((polynomial_summable d).sum_le_tsum _ (fun j _ => nodePoly_nonneg d j)) hM

/-- Math Workspace anchor: h-3ced95fe45ef36b9
The absolutely convergent tensor-block series has the actual cube integral as its sum. -/
theorem smolyak_blocks_sum_integral {d : ℕ} {M : ℝ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hM : 0 ≤ M) (hf : MixedRegular M f) :
    HasSum (fun l : Fin (d + 1) → ℕ => dyadicBlock l f) (cubeIntegral f) := by
  have exhausts : Tendsto (fun K => levelBox (d + 1) K) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup totalLevel)] with K hK
    exact (show s ⊆ levelIndices (d + 1) (s.sup totalLevel) from
      fun _ h => mem_levelIndices.mpr (Finset.le_sup h)).trans (box_contains hK)
  have limit : Tendsto (fun K => ∑ l ∈ levelBox (d + 1) K, dyadicBlock l f) atTop (𝓝 (cubeIntegral f)) := by
    simpa only [levelBox, tensor_rectangular_telescope] using tensorTrapezoid_tendsto hM hf
  exact hasSum_of_subseq_of_summable
    (by simpa only [Real.norm_eq_abs] using smolyak_blocks_absolutely_summable hM hf)
    exhausts limit

/-- Math Workspace anchor: h-3ced95fe45ef36b9
Theorem 17.1 with the real cube integral, native Smolyak rule and a dimension-only constant. -/
theorem smolyak_mixed_error (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {f : (Fin (d + 1) → ℝ) → ℝ},
      0 ≤ M → MixedRegular M f → ∀ L : ℕ,
        |cubeIntegral f - smolyakRule L f| ≤
          C * M * (1 / 4 : ℝ) ^ L * ((L : ℝ) + 1) ^ d := by
  let total := ∑' j : ℕ, ((j : ℝ) + 1) ^ d * (1 / 4 : ℝ) ^ j
  have pos : 0 ≤ total := tsum_nonneg (nodePoly_nonneg d)
  refine ⟨1 + total, by linarith, ?_⟩
  intro M f hM hf L
  refine (sparse_error_binomial hM hf).trans
    ((mul_le_mul_of_nonneg_left (binomial_tail_scale d L) hM).trans ?_)
  calc
    _ = total * M * (1 / 4 : ℝ) ^ L * ((L : ℝ) + 1) ^ d := by unfold total; ring
    _ ≤ _ := by
      have h : total ≤ 1 + total := by linarith
      gcongr

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
