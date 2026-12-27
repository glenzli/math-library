import MathLibrary.Analysis.MonotoneInverseMeasure.InverseSquareMiddleRemovalLengths
import Mathlib.Data.Fin.Tuple.Basic

namespace MathLibrary.Analysis

open Set

noncomputable def inverseSquareStageWidth : ℕ → ℝ
  | 0 => 1
  | n + 1 => inverseSquareStageWidth n * (1 - inverseSquareMiddleRemovalRatio (n + 1)) / 2

private theorem inverseSquareMiddleRemovalRatio_succ_bounds (n : ℕ) :
    0 < inverseSquareMiddleRemovalRatio (n + 1) ∧ inverseSquareMiddleRemovalRatio (n + 1) < 1 := by
  unfold inverseSquareMiddleRemovalRatio
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

theorem inverseSquareStageWidth_pos (n : ℕ) : 0 < inverseSquareStageWidth n := by
  induction n with
  | zero => norm_num [inverseSquareStageWidth]
  | succ n ih =>
    exact div_pos (mul_pos ih (sub_pos.mpr (inverseSquareMiddleRemovalRatio_succ_bounds n).2)) two_pos

theorem inverseSquareStageWidth_succ_lt_half (n : ℕ) :
    inverseSquareStageWidth (n + 1) < inverseSquareStageWidth n / 2 := by
  rw [inverseSquareStageWidth]
  nlinarith [mul_pos (inverseSquareStageWidth_pos n) (inverseSquareMiddleRemovalRatio_succ_bounds n).1]

/-- A word records which closed child interval is retained at every stage. -/
noncomputable def inverseSquareStageLeft : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, p => inverseSquareStageLeft n (Fin.init p) +
      if p (Fin.last n) then inverseSquareStageWidth n - inverseSquareStageWidth (n + 1) else 0

noncomputable def inverseSquareStageCell (n : ℕ) (p : Fin n → Bool) : Set ℝ :=
  Icc (inverseSquareStageLeft n p) (inverseSquareStageLeft n p + inverseSquareStageWidth n)

private theorem inverseSquareStageCell_left (n : ℕ) (p : Fin n → Bool) :
    inverseSquareStageCell (n + 1) (Fin.snoc p false) =
      Icc (inverseSquareStageLeft n p) (inverseSquareStageLeft n p + inverseSquareStageWidth (n + 1)) := by
  simp [inverseSquareStageCell, inverseSquareStageLeft]

private theorem inverseSquareStageCell_right (n : ℕ) (p : Fin n → Bool) :
    inverseSquareStageCell (n + 1) (Fin.snoc p true) =
      Icc (inverseSquareStageLeft n p + (inverseSquareStageWidth n - inverseSquareStageWidth (n + 1)))
        (inverseSquareStageLeft n p + inverseSquareStageWidth n) := by
  simp [inverseSquareStageCell, inverseSquareStageLeft, add_assoc]

/-- The children of a cell remove exactly its open middle interval. -/
theorem inverseSquareStageCell_middleRemoval (n : ℕ) (p : Fin n → Bool) :
    inverseSquareStageCell (n + 1) (Fin.snoc p false) ∪
        inverseSquareStageCell (n + 1) (Fin.snoc p true) =
      inverseSquareStageCell n p \ Ioo (inverseSquareStageLeft n p + inverseSquareStageWidth (n + 1))
        (inverseSquareStageLeft n p + (inverseSquareStageWidth n - inverseSquareStageWidth (n + 1))) := by
  rw [inverseSquareStageCell_left, inverseSquareStageCell_right, inverseSquareStageCell]
  ext x
  simp only [mem_union, mem_diff, mem_Icc, mem_Ioo]
  have hSmall := inverseSquareStageWidth_succ_lt_half n
  have hWidth := inverseSquareStageWidth_pos n
  constructor
  · rintro (⟨hStart, hEnd⟩ | ⟨hStart, hEnd⟩)
    · exact ⟨⟨hStart, by linarith⟩, fun h => (not_lt_of_ge hEnd) h.1⟩
    · exact ⟨⟨by linarith, hEnd⟩, fun h => (not_lt_of_ge hStart) h.2⟩
  · rintro ⟨⟨hStart, hEnd⟩, hGap⟩
    by_cases h : x ≤ inverseSquareStageLeft n p + inverseSquareStageWidth (n + 1)
    · exact Or.inl ⟨hStart, h⟩
    · exact Or.inr ⟨le_of_not_gt fun hRight => hGap ⟨lt_of_not_ge h, hRight⟩, hEnd⟩

theorem inverseSquareStageCell_gap_length (n : ℕ) (p : Fin n → Bool) :
    (inverseSquareStageLeft n p + (inverseSquareStageWidth n - inverseSquareStageWidth (n + 1))) -
      (inverseSquareStageLeft n p + inverseSquareStageWidth (n + 1)) =
        inverseSquareMiddleRemovalRatio (n + 1) * inverseSquareStageWidth n := by
  rw [inverseSquareStageWidth]
  ring

private theorem inverseSquareStageCell_snoc_subset (n : ℕ) (p : Fin n → Bool) (b : Bool) :
    inverseSquareStageCell (n + 1) (Fin.snoc p b) ⊆ inverseSquareStageCell n p := by
  have hRemoval := inverseSquareStageCell_middleRemoval n p
  cases b
  · exact (subset_union_left.trans_eq hRemoval).trans diff_subset
  · exact (subset_union_right.trans_eq hRemoval).trans diff_subset

theorem inverseSquareStageCell_parent_subset (n : ℕ) (p : Fin (n + 1) → Bool) :
    inverseSquareStageCell (n + 1) p ⊆ inverseSquareStageCell n (Fin.init p) := by
  simpa only [Fin.snoc_init_self] using inverseSquareStageCell_snoc_subset n (Fin.init p) (p (Fin.last n))

private theorem disjoint_inverseSquareStageCell_siblings (n : ℕ) (p : Fin n → Bool) :
    Disjoint (inverseSquareStageCell (n + 1) (Fin.snoc p false))
      (inverseSquareStageCell (n + 1) (Fin.snoc p true)) := by
  rw [inverseSquareStageCell_left, inverseSquareStageCell_right, disjoint_left]
  intro x hxL hxR
  have hSmall := inverseSquareStageWidth_succ_lt_half n
  linarith [hxL.2, hxR.1]

theorem pairwise_disjoint_inverseSquareStageCells (n : ℕ) :
    Pairwise (fun p q => Disjoint (inverseSquareStageCell n p) (inverseSquareStageCell n q)) := by
  induction n with
  | zero =>
    intro p q hpq
    exact (hpq (Subsingleton.elim p q)).elim
  | succ n ih =>
    intro p q hpq
    by_cases hPrefix : Fin.init p = Fin.init q
    · have hp := (Fin.snoc_init_self p).symm
      have hq := (Fin.snoc_init_self q).symm
      have hLast : p (Fin.last n) ≠ q (Fin.last n) := by
        intro hEqual
        apply hpq
        calc
          p = Fin.snoc (Fin.init p) (p (Fin.last n)) := hp
          _ = Fin.snoc (Fin.init q) (q (Fin.last n)) := by rw [hPrefix, hEqual]
          _ = q := hq.symm
      rw [hp, hq, hPrefix]
      cases hpLast : p (Fin.last n) <;> cases hqLast : q (Fin.last n)
      · exact (hLast (hpLast.trans hqLast.symm)).elim
      · exact disjoint_inverseSquareStageCell_siblings n (Fin.init q)
      · exact (disjoint_inverseSquareStageCell_siblings n (Fin.init q)).symm
      · exact (hLast (hpLast.trans hqLast.symm)).elim
    · exact (ih hPrefix).mono (inverseSquareStageCell_parent_subset n p)
        (inverseSquareStageCell_parent_subset n q)

noncomputable def inverseSquareRetainedStage (n : ℕ) : Set ℝ := ⋃ p, inverseSquareStageCell n p

theorem inverseSquareRetainedStage_zero : inverseSquareRetainedStage 0 = Icc (0 : ℝ) 1 := by
  simp [inverseSquareRetainedStage, inverseSquareStageCell, inverseSquareStageLeft, inverseSquareStageWidth,
    iUnion_const]

theorem inverseSquareRetainedStage_succ (n : ℕ) :
    inverseSquareRetainedStage (n + 1) =
      ⋃ p, inverseSquareStageCell n p \ Ioo (inverseSquareStageLeft n p + inverseSquareStageWidth (n + 1))
        (inverseSquareStageLeft n p + (inverseSquareStageWidth n - inverseSquareStageWidth (n + 1))) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨Fin.init u, ?_⟩
    rw [← inverseSquareStageCell_middleRemoval, mem_union]
    have hChild : x ∈ inverseSquareStageCell (n + 1) (Fin.snoc (Fin.init u) (u (Fin.last n))) := by
      simpa only [Fin.snoc_init_self] using hu
    rcases Bool.eq_false_or_eq_true (u (Fin.last n)) with hRight | hLeft
    · right
      rwa [← hRight]
    · left
      rwa [← hLeft]
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    rw [← inverseSquareStageCell_middleRemoval, mem_union] at hp
    exact mem_iUnion.mpr (hp.elim (fun h => ⟨Fin.snoc p false, h⟩) (fun h => ⟨Fin.snoc p true, h⟩))

theorem isClosed_inverseSquareRetainedStage (n : ℕ) : IsClosed (inverseSquareRetainedStage n) :=
  isClosed_iUnion_of_finite fun _ => isClosed_Icc

theorem antitone_inverseSquareRetainedStage : Antitone inverseSquareRetainedStage := by
  apply antitone_nat_of_succ_le
  intro n x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨Fin.init p, inverseSquareStageCell_parent_subset n p hp⟩

end MathLibrary.Analysis
