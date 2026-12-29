import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Nodes.Candidates
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Positive-dimensional candidate-node growth -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

private theorem birthSize_bounds (ℓ : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ ≤ birthSize ℓ ∧
      (birthSize ℓ : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ := by
  cases ℓ with
  | zero => norm_num [birthSize]
  | succ ℓ =>
    simp only [birthSize, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    constructor
    · linarith
    · have p : 0 ≤ (2 : ℝ) ^ ℓ := by positivity
      linarith

private theorem birthProduct_bounds {d : ℕ} (level : Fin d → ℕ) :
    (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ totalLevel level ≤ (↑(∏ i, birthSize (level i)) : ℝ) ∧
      (↑(∏ i, birthSize (level i)) : ℝ) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ totalLevel level := by
  push_cast
  constructor
  · have bound := Finset.prod_le_prod (s := (univ : Finset (Fin d)))
      (fun i _ => by positivity : ∀ i ∈ (univ : Finset (Fin d)), 0 ≤ (1 / 2 : ℝ) * 2 ^ level i)
      (fun i _ => (birthSize_bounds (level i)).1)
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, totalLevel] using bound
  · have bound := Finset.prod_le_prod (s := (univ : Finset (Fin d)))
      (fun i _ => Nat.cast_nonneg (birthSize (level i))) (fun i _ => (birthSize_bounds (level i)).2)
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, totalLevel] using bound

private theorem candidate_upper (d L : ℕ) :
    ((candidateNodes (d + 1) L).card : ℝ) ≤
      (2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ L * ((L : ℝ) + 1) ^ d := by
  rw [candidateNodes_card, sum_levelIndices_by_shell]
  push_cast
  have shell (m : ℕ) (hm : m ∈ range (L + 1)) :
      (∑ level ∈ levelShell (d + 1) m, ∏ i, (birthSize (level i) : ℝ)) ≤
        ((L : ℝ) + 1) ^ d * ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m) := by
    calc
      _ ≤ ∑ _level ∈ levelShell (d + 1) m, (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m := by
        apply Finset.sum_le_sum
        intro l hl
        have bound := (birthProduct_bounds l).2
        rw [mem_levelShell.mp hl] at bound
        exact_mod_cast bound
      _ = ((levelShell (d + 1) m).card : ℝ) * ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have card : ((levelShell (d + 1) m).card : ℝ) ≤ ((m : ℝ) + 1) ^ d := by
          exact_mod_cast levelShell_card_bound d m
        have ml : (m : ℝ) + 1 ≤ (L : ℝ) + 1 := by
          exact_mod_cast (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hm)))
        exact card.trans (pow_le_pow_left₀ (by positivity) ml d)
  refine (Finset.sum_le_sum shell).trans ?_
  simp_rw [← mul_assoc]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  rw [show (2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ L * ((L : ℝ) + 1) ^ d =
      (((L : ℝ) + 1) ^ d * (2 : ℝ) ^ (d + 1)) * (2 : ℝ) ^ (L + 1) by
    rw [pow_succ (2 : ℝ) (d + 1), pow_succ (2 : ℝ) L]
    ring]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

private theorem candidate_lower (d L : ℕ) :
    ((1 / 2 : ℝ) ^ (d + 1) / ((d : ℝ) + 1) ^ d) * (2 : ℝ) ^ L * ((L : ℝ) + 1) ^ d ≤
      ((candidateNodes (d + 1) L).card : ℝ) := by
  let q := L / (d + 1)
  let box := Fintype.piFinset (fun _ : Fin d => range (q + 1))
  let liftLevel : (Fin d → ℕ) → Fin (d + 1) → ℕ := fun t => Fin.cons (L - totalLevel t) t
  have levels : ∀ t ∈ box, totalLevel (liftLevel t) = L := by
    intro t ht
    have total : totalLevel t ≤ d * q := by
      calc
        _ ≤ ∑ _i : Fin d, q := Finset.sum_le_sum (fun i _ =>
          Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp ht i)))
        _ = _ := by simp
    have dq : d * q ≤ L := by
      calc
        _ ≤ (d + 1) * q := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ _ := Nat.mul_div_le L (d + 1)
    simp only [liftLevel, totalLevel, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact Nat.sub_add_cancel (total.trans dq)
  have subset : box.image liftLevel ⊆ levelIndices (d + 1) L := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
    exact mem_levelIndices.mpr (levels t ht).le
  have inj : Function.Injective liftLevel := fun s t h => by
    simpa only [liftLevel, Fin.tail_cons] using congrArg (fun l : Fin (d + 1) → ℕ => Fin.tail l) h
  have hcard : (box.image liftLevel).card = (q + 1) ^ d := by
    rw [card_image_of_injective _ inj]
    simp [box, Fintype.card_piFinset]
  have width : (L : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((q : ℝ) + 1) := by
    have r := Nat.mod_lt L (Nat.succ_pos d)
    have e : L % (d + 1) + (d + 1) * q = L := Nat.mod_add_div _ _
    have w : L + 1 ≤ (d + 1) * (q + 1) := calc
      _ = (d + 1) * q + (L % (d + 1) + 1) := by rw [← Nat.add_assoc, Nat.add_comm ((d + 1) * q), e]
      _ ≤ _ := by
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left (Nat.succ_le_of_lt r) _
    exact_mod_cast w
  have width' : ((L : ℝ) + 1) / ((d : ℝ) + 1) ≤ (q : ℝ) + 1 :=
    (div_le_iff₀ (by positivity)).mpr (width.trans_eq (mul_comm _ _))
  have power := pow_le_pow_left₀ (by positivity : 0 ≤ ((L : ℝ) + 1) / ((d : ℝ) + 1)) width' d
  rw [candidateNodes_card]
  push_cast
  calc
    _ = ((L : ℝ) + 1) ^ d / ((d : ℝ) + 1) ^ d * ((1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L) := by ring
    _ ≤ ((q : ℝ) + 1) ^ d * ((1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L) := by
      rw [← div_pow]
      exact mul_le_mul_of_nonneg_right power (by positivity)
    _ = ∑ _l ∈ box.image liftLevel, (1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L := by
      rw [sum_const, nsmul_eq_mul, hcard]
      push_cast
      rfl
    _ ≤ ∑ l ∈ box.image liftLevel, ∏ i, (birthSize (l i) : ℝ) := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
      have h := (birthProduct_bounds (liftLevel t)).1
      rw [levels t ht] at h
      exact_mod_cast h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun l _ _ => Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (birthSize (l i))))

/-- Math Workspace anchor: h-a242bfbf3d2afc69
The actual candidate count is comparable to 2ᴸ(L+1)ᵈ⁻¹ in every positive dimension. -/
theorem candidateNodes_growth (d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ,
      c * (2 : ℝ) ^ L * ((L : ℝ) + 1) ^ d ≤ ((candidateNodes (d + 1) L).card : ℝ) ∧
      ((candidateNodes (d + 1) L).card : ℝ) ≤ C * (2 : ℝ) ^ L * ((L : ℝ) + 1) ^ d :=
  ⟨(1 / 2 : ℝ) ^ (d + 1) / ((d : ℝ) + 1) ^ d, (2 : ℝ) ^ (d + 2), by positivity, by positivity,
    fun L => ⟨candidate_lower d L, candidate_upper d L⟩⟩

end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
