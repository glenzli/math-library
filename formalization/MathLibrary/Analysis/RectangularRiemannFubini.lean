import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.JordanRiemannSubstitution

/-!
# Darboux integration on a closed rectangle

The grid is a pair of one-dimensional partitions. Every cell extremum is taken
over the product of two closed intervals, and the cell weight is the product
of their lengths. The iterated integral below uses the ordinary Darboux
integral on every slice, including slices at the endpoints.
-/

namespace MathLibrary.Analysis.RectangularDarboux

open Set Finset
open scoped BigOperators
open MathLibrary.Analysis.Darboux (Cell Partition closedCell width width_nonneg cellInf cellSup)

variable {a b c d : ℝ} {f : ℝ × ℝ → ℝ}

def rectangle (a b c d : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d

private def cellRectangle (I J : Cell) : Set (ℝ × ℝ) := closedCell I ×ˢ closedCell J

private theorem closedCell_nonempty (I : Cell) : (closedCell I).Nonempty :=
  nonempty_Icc.mpr (I.lower_le_upper 0)

private theorem cellRectangle_nonempty (I J : Cell) : (cellRectangle I J).Nonempty :=
  (closedCell_nonempty I).prod (closedCell_nonempty J)

private theorem cellRectangle_subset {P : Partition a b} {Q : Partition c d}
    {I J : Cell} (hI : I ∈ P.cells) (hJ : J ∈ Q.cells) :
    cellRectangle I J ⊆ rectangle a b c d :=
  Set.prod_mono (P.closedCell_subset hI) (Q.closedCell_subset hJ)

noncomputable def rectCellInf (f : ℝ × ℝ → ℝ) (I J : Cell) : ℝ :=
  sInf (f '' cellRectangle I J)

noncomputable def rectCellSup (f : ℝ × ℝ → ℝ) (I J : Cell) : ℝ :=
  sSup (f '' cellRectangle I J)

private noncomputable def weightedGridSum (entry : Cell → Cell → ℝ)
    (P : Partition a b) (Q : Partition c d) : ℝ :=
  ∑ I ∈ P.cells, (∑ J ∈ Q.cells, entry I J * width J) * width I

noncomputable def lowerSum (f : ℝ × ℝ → ℝ) (P : Partition a b) (Q : Partition c d) : ℝ :=
  weightedGridSum (rectCellInf f) P Q

noncomputable def upperSum (f : ℝ × ℝ → ℝ) (P : Partition a b) (Q : Partition c d) : ℝ :=
  weightedGridSum (rectCellSup f) P Q

private theorem weightedGridSum_swap (entry : Cell → Cell → ℝ)
    (P : Partition a b) (Q : Partition c d) :
    weightedGridSum (fun J I => entry I J) Q P = weightedGridSum entry P Q := by
  simp only [weightedGridSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

private theorem image_swap_cellRectangle (f : ℝ × ℝ → ℝ) (I J : Cell) :
    (fun p : ℝ × ℝ => f p.swap) '' cellRectangle J I = f '' cellRectangle I J := by
  ext value
  constructor <;> rintro ⟨⟨x, y⟩, hp, rfl⟩ <;> exact ⟨(y, x), ⟨hp.2, hp.1⟩, rfl⟩

theorem lowerSum_swap (f : ℝ × ℝ → ℝ) (P : Partition a b) (Q : Partition c d) :
    lowerSum (fun p => f p.swap) Q P = lowerSum f P Q := by
  unfold lowerSum
  have heq : rectCellInf (fun p => f p.swap) = fun J I => rectCellInf f I J := by
    funext J I
    rw [rectCellInf, image_swap_cellRectangle, rectCellInf]
  rw [heq, weightedGridSum_swap]

theorem upperSum_swap (f : ℝ × ℝ → ℝ) (P : Partition a b) (Q : Partition c d) :
    upperSum (fun p => f p.swap) Q P = upperSum f P Q := by
  unfold upperSum
  have heq : rectCellSup (fun p => f p.swap) = fun J I => rectCellSup f I J := by
    funext J I
    rw [rectCellSup, image_swap_cellRectangle, rectCellSup]
  rw [heq, weightedGridSum_swap]

private theorem image_swap_rectangle (f : ℝ × ℝ → ℝ) :
    (fun p : ℝ × ℝ => f p.swap) '' rectangle c d a b = f '' rectangle a b c d := by
  ext value
  constructor <;> rintro ⟨⟨x, y⟩, hp, rfl⟩ <;> exact ⟨(y, x), ⟨hp.2, hp.1⟩, rfl⟩

private theorem slice_image_subset (f : ℝ × ℝ → ℝ) {x : ℝ} {s t : Set ℝ} (hx : x ∈ s) :
    (fun y => f (x, y)) '' t ⊆ f '' (s ×ˢ t) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private theorem rectCellInf_le_sliceInf {I J : Cell}
    (hf : BddBelow (f '' cellRectangle I J)) {x : ℝ} (hx : x ∈ closedCell I) :
    rectCellInf f I J ≤ cellInf (fun y => f (x, y)) J :=
  csInf_le_csInf hf ((closedCell_nonempty J).image _) (slice_image_subset f hx)

private theorem sliceSup_le_rectCellSup {I J : Cell}
    (hf : BddAbove (f '' cellRectangle I J)) {x : ℝ} (hx : x ∈ closedCell I) :
    cellSup (fun y => f (x, y)) J ≤ rectCellSup f I J :=
  csSup_le_csSup hf ((closedCell_nonempty J).image _) (slice_image_subset f hx)

private theorem rectCellInf_eq_iterated {I J : Cell}
    (hf : BddBelow (f '' cellRectangle I J)) :
    rectCellInf f I J = cellInf (fun x => cellInf (fun y => f (x, y)) J) I := by
  have hrow : ∀ x ∈ closedCell I, rectCellInf f I J ≤ cellInf (fun y => f (x, y)) J :=
    fun _ hx => rectCellInf_le_sliceInf hf hx
  have hrows : BddBelow ((fun x => cellInf (fun y => f (x, y)) J) '' closedCell I) :=
    ⟨rectCellInf f I J, by rintro _ ⟨x, hx, rfl⟩; exact hrow x hx⟩
  apply le_antisymm
  · refine le_csInf ((closedCell_nonempty I).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hrow x hx
  · refine le_csInf ((cellRectangle_nonempty I J).image _) ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact (Darboux.cellInf_le hrows hxy.1).trans
      (Darboux.cellInf_le (hf.mono (slice_image_subset f hxy.1)) hxy.2)

private theorem rectCellSup_eq_iterated {I J : Cell}
    (hf : BddAbove (f '' cellRectangle I J)) :
    rectCellSup f I J = cellSup (fun x => cellSup (fun y => f (x, y)) J) I := by
  have hrow : ∀ x ∈ closedCell I, cellSup (fun y => f (x, y)) J ≤ rectCellSup f I J :=
    fun _ hx => sliceSup_le_rectCellSup hf hx
  have hrows : BddAbove ((fun x => cellSup (fun y => f (x, y)) J) '' closedCell I) :=
    ⟨rectCellSup f I J, by rintro _ ⟨x, hx, rfl⟩; exact hrow x hx⟩
  apply le_antisymm
  · refine csSup_le ((cellRectangle_nonempty I J).image _) ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact (Darboux.le_cellSup (hf.mono (slice_image_subset f hxy.1)) hxy.2).trans
      (Darboux.le_cellSup hrows hxy.1)
  · refine csSup_le ((closedCell_nonempty I).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hrow x hx

private theorem slice_extrema_between {J : Cell} {x lo hi : ℝ}
    (hlo : ∀ y ∈ closedCell J, lo ≤ f (x, y)) (hhi : ∀ y ∈ closedCell J, f (x, y) ≤ hi) :
    lo ≤ cellInf (fun y => f (x, y)) J ∧
      cellInf (fun y => f (x, y)) J ≤ cellSup (fun y => f (x, y)) J ∧
      cellSup (fun y => f (x, y)) J ≤ hi := by
  have hbddLo : BddBelow ((fun y => f (x, y)) '' closedCell J) :=
    ⟨lo, by rintro _ ⟨y, hy, rfl⟩; exact hlo y hy⟩
  have hbddHi : BddAbove ((fun y => f (x, y)) '' closedCell J) :=
    ⟨hi, by rintro _ ⟨y, hy, rfl⟩; exact hhi y hy⟩
  have hy : J.upper 0 ∈ closedCell J := ⟨J.lower_le_upper 0, le_rfl⟩
  exact ⟨le_csInf ((closedCell_nonempty J).image _) (fun _ ⟨y, hy, heq⟩ => heq ▸ hlo y hy),
    (Darboux.cellInf_le hbddLo hy).trans (Darboux.le_cellSup hbddHi hy),
    csSup_le ((closedCell_nonempty J).image _) (fun _ ⟨y, hy, heq⟩ => heq ▸ hhi y hy)⟩

private theorem sums_of_x_refinement (P P' : Partition a b) (Q : Partition c d)
    (hP : P'.Refines P) (hf₁ : BddBelow (f '' rectangle a b c d))
    (hf₂ : BddAbove (f '' rectangle a b c d)) :
    lowerSum f P Q ≤ lowerSum f P' Q ∧ upperSum f P' Q ≤ upperSum f P Q := by
  rcases hf₁ with ⟨lo, hlo⟩
  rcases hf₂ with ⟨hi, hhi⟩
  have hbounds {J : Cell} (hJ : J ∈ Q.cells) {x : ℝ} (hx : x ∈ Icc a b) :=
    slice_extrema_between (J := J) (x := x)
      (fun y hy => hlo ⟨(x, y), ⟨hx, Q.closedCell_subset hJ hy⟩, rfl⟩)
      (fun y hy => hhi ⟨(x, y), ⟨hx, Q.closedCell_subset hJ hy⟩, rfl⟩)
  constructor
  · simp only [lowerSum, ← weightedGridSum_swap (rectCellInf f)]
    apply Finset.sum_le_sum
    intro J hJ
    apply mul_le_mul_of_nonneg_right _ (width_nonneg J)
    have hrewrite (S : Partition a b) :
        (∑ I ∈ S.cells, rectCellInf f I J * width I) =
          Darboux.lowerSum (fun x => cellInf (fun y => f (x, y)) J) S := by
      exact Finset.sum_congr rfl fun I hI => by
        rw [rectCellInf_eq_iterated ((show BddBelow (f '' rectangle a b c d) from ⟨lo, hlo⟩).mono
          (Set.image_mono (cellRectangle_subset hI hJ)))]
    rw [hrewrite P, hrewrite P']
    exact (Darboux.sums_of_refinement P P' hP
      ⟨lo, by rintro _ ⟨x, hx, rfl⟩; exact (hbounds hJ hx).1⟩
      ⟨hi, by rintro _ ⟨x, hx, rfl⟩; exact (hbounds hJ hx).2.1.trans (hbounds hJ hx).2.2⟩).1
  · simp only [upperSum, ← weightedGridSum_swap (rectCellSup f)]
    apply Finset.sum_le_sum
    intro J hJ
    apply mul_le_mul_of_nonneg_right _ (width_nonneg J)
    have hrewrite (S : Partition a b) :
        (∑ I ∈ S.cells, rectCellSup f I J * width I) =
          Darboux.upperSum (fun x => cellSup (fun y => f (x, y)) J) S := by
      exact Finset.sum_congr rfl fun I hI => by
        rw [rectCellSup_eq_iterated ((show BddAbove (f '' rectangle a b c d) from ⟨hi, hhi⟩).mono
          (Set.image_mono (cellRectangle_subset hI hJ)))]
    rw [hrewrite P', hrewrite P]
    exact (Darboux.sums_of_refinement P P' hP
      ⟨lo, by rintro _ ⟨x, hx, rfl⟩; exact (hbounds hJ hx).1.trans (hbounds hJ hx).2.1⟩
      ⟨hi, by rintro _ ⟨x, hx, rfl⟩; exact (hbounds hJ hx).2.2⟩).2.2

theorem sums_of_refinement (P P' : Partition a b) (Q Q' : Partition c d)
    (hP : P'.Refines P) (hQ : Q'.Refines Q) (hf₁ : BddBelow (f '' rectangle a b c d))
    (hf₂ : BddAbove (f '' rectangle a b c d)) :
    lowerSum f P Q ≤ lowerSum f P' Q' ∧ upperSum f P' Q' ≤ upperSum f P Q := by
  have hx := sums_of_x_refinement P P' Q hP hf₁ hf₂
  have hy := sums_of_x_refinement Q Q' P' hQ
    (f := fun p : ℝ × ℝ => f p.swap)
    (by simpa only [image_swap_rectangle] using hf₁)
    (by simpa only [image_swap_rectangle] using hf₂)
  simp only [lowerSum_swap, upperSum_swap] at hy
  exact ⟨hx.1.trans hy.1, hy.2.trans hx.2⟩

theorem lowerSum_le_upperSum (P : Partition a b) (Q : Partition c d)
    (hf₁ : BddBelow (f '' rectangle a b c d)) (hf₂ : BddAbove (f '' rectangle a b c d)) :
    lowerSum f P Q ≤ upperSum f P Q := by
  refine Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J))
    (width_nonneg I)
  obtain ⟨p, hp⟩ := cellRectangle_nonempty I J
  have hmem : f p ∈ f '' cellRectangle I J := mem_image_of_mem _ hp
  have hsub := Set.image_mono (f := f) (cellRectangle_subset hI hJ)
  exact (csInf_le (hf₁.mono hsub) hmem).trans (le_csSup (hf₂.mono hsub) hmem)

theorem lowerSum_le_upperSum_of_grids (P P' : Partition a b) (Q Q' : Partition c d)
    (hf₁ : BddBelow (f '' rectangle a b c d)) (hf₂ : BddAbove (f '' rectangle a b c d)) :
    lowerSum f P Q ≤ upperSum f P' Q' := by
  obtain ⟨R, hRP, hRP'⟩ := P.common_refinement P'
  obtain ⟨S, hSQ, hSQ'⟩ := Q.common_refinement Q'
  exact (sums_of_refinement P R Q S hRP hSQ hf₁ hf₂).1.trans
    ((lowerSum_le_upperSum R S hf₁ hf₂).trans (sums_of_refinement P' R Q' S hRP' hSQ' hf₁ hf₂).2)

noncomputable def lowerIntegral (f : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  sSup (range (fun grid : Partition a b × Partition c d => lowerSum f grid.1 grid.2))

noncomputable def upperIntegral (f : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  sInf (range (fun grid : Partition a b × Partition c d => upperSum f grid.1 grid.2))

def IntegrableOn (f : ℝ × ℝ → ℝ) (a b c d : ℝ) : Prop :=
  a ≤ b ∧ c ≤ d ∧ BddBelow (f '' rectangle a b c d) ∧ BddAbove (f '' rectangle a b c d) ∧
    lowerIntegral f a b c d = upperIntegral f a b c d

private theorem sums_bounded (P : Partition a b) (Q : Partition c d)
    (hf₁ : BddBelow (f '' rectangle a b c d)) (hf₂ : BddAbove (f '' rectangle a b c d)) :
    BddAbove (range (fun grid : Partition a b × Partition c d => lowerSum f grid.1 grid.2)) ∧
      BddBelow (range (fun grid : Partition a b × Partition c d => upperSum f grid.1 grid.2)) := by
  refine ⟨⟨upperSum f P Q, ?_⟩, ⟨lowerSum f P Q, ?_⟩⟩
  · rintro _ ⟨⟨P', Q'⟩, rfl⟩
    exact lowerSum_le_upperSum_of_grids P' P Q' Q hf₁ hf₂
  · rintro _ ⟨⟨P', Q'⟩, rfl⟩
    exact lowerSum_le_upperSum_of_grids P P' Q Q' hf₁ hf₂

theorem integrals_between_sums (P : Partition a b) (Q : Partition c d)
    (hf₁ : BddBelow (f '' rectangle a b c d)) (hf₂ : BddAbove (f '' rectangle a b c d)) :
    lowerSum f P Q ≤ lowerIntegral f a b c d ∧ lowerIntegral f a b c d ≤ upperIntegral f a b c d ∧
      upperIntegral f a b c d ≤ upperSum f P Q := by
  haveI : Nonempty (Partition a b × Partition c d) := ⟨(P, Q)⟩
  obtain ⟨hL, hU⟩ := sums_bounded P Q hf₁ hf₂
  refine ⟨le_csSup hL (mem_range_self (P, Q)), ?_, csInf_le hU (mem_range_self (P, Q))⟩
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨⟨P', Q'⟩, rfl⟩
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨⟨P'', Q''⟩, rfl⟩
  exact lowerSum_le_upperSum_of_grids P'' P' Q'' Q' hf₁ hf₂

/-- Rectangular Darboux integrability is equivalent to arbitrarily small gaps
between the upper and lower sums of a single grid. -/
theorem integrableOn_iff_exists_grid (hab : a ≤ b) (hcd : c ≤ d)
    (hf₁ : BddBelow (f '' rectangle a b c d)) (hf₂ : BddAbove (f '' rectangle a b c d)) :
    IntegrableOn f a b c d ↔
      ∀ ε > (0 : ℝ), ∃ (P : Partition a b) (Q : Partition c d), upperSum f P Q - lowerSum f P Q < ε := by
  haveI := Partition.nonempty_of_le hab
  haveI := Partition.nonempty_of_le hcd
  obtain ⟨P₀⟩ := ‹Nonempty (Partition a b)›
  obtain ⟨Q₀⟩ := ‹Nonempty (Partition c d)›
  constructor
  · rintro ⟨_, _, _, _, hEq⟩ ε hε
    obtain ⟨hL, hU⟩ := sums_bounded P₀ Q₀ hf₁ hf₂
    have hLow : lowerIntegral f a b c d - ε / 2 < lowerIntegral f a b c d := by linarith
    have hHigh : upperIntegral f a b c d < upperIntegral f a b c d + ε / 2 := by linarith
    obtain ⟨_, ⟨⟨P, Q⟩, rfl⟩, hPQ⟩ := (lt_csSup_iff hL (range_nonempty _)).mp hLow
    obtain ⟨_, ⟨⟨P', Q'⟩, rfl⟩, hPQ'⟩ := (csInf_lt_iff hU (range_nonempty _)).mp hHigh
    obtain ⟨R, hRP, hRP'⟩ := P.common_refinement P'
    obtain ⟨S, hSQ, hSQ'⟩ := Q.common_refinement Q'
    have hRSL := (sums_of_refinement P R Q S hRP hSQ hf₁ hf₂).1
    have hRSU := (sums_of_refinement P' R Q' S hRP' hSQ' hf₁ hf₂).2
    exact ⟨R, S, by dsimp only at hPQ hPQ'; linarith⟩
  · intro h
    refine ⟨hab, hcd, hf₁, hf₂, le_antisymm (integrals_between_sums P₀ Q₀ hf₁ hf₂).2.1 ?_⟩
    by_contra! hGap
    obtain ⟨P, Q, hPQ⟩ := h _ (sub_pos.mpr hGap)
    obtain ⟨hL, _, hU⟩ := integrals_between_sums P Q hf₁ hf₂
    linarith

private theorem cells_empty_of_eq {u v : ℝ} (h : u = v) (P : Partition u v) : P.cells = ∅ := by
  cases P with
  | singleton _ => rfl
  | ofBoxes hlt _ _ => exact (hlt.ne h).elim

/-- A zero-width side gives zero lower and upper integrals. -/
theorem integrals_eq_zero_of_eq_side (hab : a ≤ b) (hcd : c ≤ d) (hSide : a = b ∨ c = d) :
    lowerIntegral f a b c d = 0 ∧ upperIntegral f a b c d = 0 := by
  haveI := Partition.nonempty_of_le hab
  haveI := Partition.nonempty_of_le hcd
  have hGrid (entry : Cell → Cell → ℝ) (P : Partition a b) (Q : Partition c d) :
      weightedGridSum entry P Q = 0 := by
    rcases hSide with h | h
    · simp [weightedGridSum, cells_empty_of_eq h P]
    · simp [weightedGridSum, cells_empty_of_eq h Q]
  have hL : (fun grid : Partition a b × Partition c d => lowerSum f grid.1 grid.2) = fun _ => 0 :=
    funext fun grid => hGrid (rectCellInf f) grid.1 grid.2
  have hU : (fun grid : Partition a b × Partition c d => upperSum f grid.1 grid.2) = fun _ => 0 :=
    funext fun grid => hGrid (rectCellSup f) grid.1 grid.2
  simp [lowerIntegral, upperIntegral, hL, hU]

private theorem lowerIntegral_swap (f : ℝ × ℝ → ℝ) :
    lowerIntegral (fun p => f p.swap) c d a b = lowerIntegral f a b c d := by
  unfold lowerIntegral
  apply congrArg sSup
  ext value
  constructor
  · rintro ⟨⟨Q, P⟩, rfl⟩
    exact ⟨(P, Q), (lowerSum_swap f P Q).symm⟩
  · rintro ⟨⟨P, Q⟩, rfl⟩
    exact ⟨(Q, P), lowerSum_swap f P Q⟩

private theorem upperIntegral_swap (f : ℝ × ℝ → ℝ) :
    upperIntegral (fun p => f p.swap) c d a b = upperIntegral f a b c d := by
  unfold upperIntegral
  apply congrArg sInf
  ext value
  constructor
  · rintro ⟨⟨Q, P⟩, rfl⟩
    exact ⟨(P, Q), (upperSum_swap f P Q).symm⟩
  · rintro ⟨⟨P, Q⟩, rfl⟩
    exact ⟨(Q, P), upperSum_swap f P Q⟩

private theorem grid_sums_bound_slice_sums (P : Partition a b) (Q : Partition c d)
    (hf₁ : BddBelow (f '' rectangle a b c d)) (hf₂ : BddAbove (f '' rectangle a b c d))
    (hSlice : ∀ x ∈ Icc a b, Darboux.IntegrableOn (fun y => f (x, y)) c d) :
    lowerSum f P Q ≤ Darboux.lowerSum (fun x => Darboux.lowerIntegral (fun y => f (x, y)) c d) P ∧
      Darboux.upperSum (fun x => Darboux.lowerIntegral (fun y => f (x, y)) c d) P ≤ upperSum f P Q := by
  let g (x : ℝ) := Darboux.lowerIntegral (fun y => f (x, y)) c d
  have hRow {I : Cell} (hI : I ∈ P.cells) {x : ℝ} (hx : x ∈ closedCell I) :
      (∑ J ∈ Q.cells, rectCellInf f I J * width J) ≤ g x ∧
        g x ≤ ∑ J ∈ Q.cells, rectCellSup f I J * width J := by
    obtain ⟨_, hL, hU, hEq⟩ := hSlice x (P.closedCell_subset hI hx)
    obtain ⟨hLow, _, hHigh⟩ := Darboux.integrals_between_sums Q hL hU
    refine ⟨?_, ?_⟩
    · refine le_trans (Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)) hLow
      exact rectCellInf_le_sliceInf (hf₁.mono (Set.image_mono (cellRectangle_subset hI hJ))) hx
    · refine le_trans (hEq.trans_le hHigh) (Finset.sum_le_sum fun J hJ =>
        mul_le_mul_of_nonneg_right ?_ (width_nonneg J))
      exact sliceSup_le_rectCellSup (hf₂.mono (Set.image_mono (cellRectangle_subset hI hJ))) hx
  constructor
  · refine Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_right ?_ (width_nonneg I)
    refine le_csInf ((closedCell_nonempty I).image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hRow hI hx).1
  · refine Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_right ?_ (width_nonneg I)
    refine csSup_le ((closedCell_nonempty I).image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hRow hI hx).2

/-- Fubini for ordinary Darboux integrals. The hypothesis holds at each closed
interval point, so the inner integral is available at every point of the outer interval. -/
theorem fubini_vertical (hf : IntegrableOn f a b c d)
    (hSlice : ∀ x ∈ Icc a b, Darboux.IntegrableOn (fun y => f (x, y)) c d) :
    Darboux.IntegrableOn (fun x => Darboux.lowerIntegral (fun y => f (x, y)) c d) a b ∧
      lowerIntegral f a b c d =
        Darboux.lowerIntegral (fun x => Darboux.lowerIntegral (fun y => f (x, y)) c d) a b := by
  obtain ⟨hab, hcd, hf₁, hf₂, hEq⟩ := hf
  haveI := Partition.nonempty_of_le hab
  haveI := Partition.nonempty_of_le hcd
  obtain ⟨Q₀⟩ := ‹Nonempty (Partition c d)›
  let g (x : ℝ) := Darboux.lowerIntegral (fun y => f (x, y)) c d
  let lo := Classical.choose hf₁
  let hi := Classical.choose hf₂
  have hlo := Classical.choose_spec hf₁
  have hhi := Classical.choose_spec hf₂
  have hBounds (x : ℝ) (hx : x ∈ Icc a b) : lo * (d - c) ≤ g x ∧ g x ≤ hi * (d - c) := by
    obtain ⟨hL, _, hU⟩ := Darboux.sums_between_constants Q₀
      (f := fun y => f (x, y))
      (fun y hy => hlo ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
      (fun y hy => hhi ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    obtain ⟨_, hSliceL, hSliceU, hSliceEq⟩ := hSlice x hx
    obtain ⟨hSumL, _, hSumU⟩ := Darboux.integrals_between_sums Q₀ hSliceL hSliceU
    exact ⟨hL.trans hSumL, hSliceEq.trans_le (hSumU.trans hU)⟩
  have hg₁ : BddBelow (g '' Icc a b) :=
    ⟨lo * (d - c), by rintro _ ⟨x, hx, rfl⟩; exact (hBounds x hx).1⟩
  have hg₂ : BddAbove (g '' Icc a b) :=
    ⟨hi * (d - c), by rintro _ ⟨x, hx, rfl⟩; exact (hBounds x hx).2⟩
  have hGrid (P : Partition a b) (Q : Partition c d) :=
    grid_sums_bound_slice_sums P Q hf₁ hf₂ hSlice
  have hg : Darboux.IntegrableOn g a b := by
    apply (Darboux.integrableOn_iff_exists_partition hab hg₁ hg₂).mpr
    intro ε hε
    obtain ⟨P, Q, hPQ⟩ := (integrableOn_iff_exists_grid hab hcd hf₁ hf₂).mp
      ⟨hab, hcd, hf₁, hf₂, hEq⟩ ε hε
    obtain ⟨hLow, hHigh⟩ := hGrid P Q
    exact ⟨P, by linarith⟩
  refine ⟨hg, le_antisymm ?_ ?_⟩
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨⟨P, Q⟩, rfl⟩
    exact (hGrid P Q).1.trans (Darboux.integrals_between_sums P hg₁ hg₂).1
  · rw [hEq]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨⟨P, Q⟩, rfl⟩
    exact hg.2.2.2.trans_le ((Darboux.integrals_between_sums P hg₁ hg₂).2.2.trans (hGrid P Q).2)

theorem fubini_horizontal (hf : IntegrableOn f a b c d)
    (hSlice : ∀ y ∈ Icc c d, Darboux.IntegrableOn (fun x => f (x, y)) a b) :
    Darboux.IntegrableOn (fun y => Darboux.lowerIntegral (fun x => f (x, y)) a b) c d ∧
      lowerIntegral f a b c d =
        Darboux.lowerIntegral (fun y => Darboux.lowerIntegral (fun x => f (x, y)) a b) c d := by
  obtain ⟨hab, hcd, hf₁, hf₂, hEq⟩ := hf
  have hSwap : IntegrableOn (fun p => f p.swap) c d a b := by
    exact ⟨hcd, hab, by rwa [image_swap_rectangle], by rwa [image_swap_rectangle],
      by rwa [lowerIntegral_swap, upperIntegral_swap]⟩
  simpa only [lowerIntegral_swap] using fubini_vertical hSwap hSlice

private theorem dist_le_width {I : Cell} {s t : ℝ} (hs : s ∈ closedCell I) (ht : t ∈ closedCell I) :
    dist s t ≤ width I := by
  rw [Real.dist_eq, abs_le]
  exact ⟨by dsimp [width]; linarith [hs.1, ht.2], by dsimp [width]; linarith [hs.2, ht.1]⟩

/-- Uniform continuity controls the oscillation on every closed cell of a fine grid. -/
theorem integrableOn_of_continuousOn (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (rectangle a b c d)) : IntegrableOn f a b c d := by
  have hRect : IsCompact (rectangle a b c d) := isCompact_Icc.prod isCompact_Icc
  have hImage := hRect.image_of_continuousOn hf
  apply (integrableOn_iff_exists_grid hab hcd hImage.bddBelow hImage.bddAbove).mpr
  intro ε hε
  let area := (b - a) * (d - c)
  have hArea : 0 ≤ area := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
  let η := ε / (area + 1)
  have hDenom : 0 < area + 1 := by linarith
  have hη : 0 < η := div_pos hε hDenom
  have hε' : η * (area + 1) = ε := div_mul_cancel₀ _ hDenom.ne'
  obtain ⟨δ, hδ, hClose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hRect.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨P, hP⟩ := Darboux.exists_fine_partition hab hδ
  obtain ⟨Q, hQ⟩ := Darboux.exists_fine_partition hcd hδ
  have hOsc {I J : Cell} (hI : I ∈ P.cells) (hJ : J ∈ Q.cells) :
      rectCellSup f I J - rectCellInf f I J ≤ η := by
    apply sub_le_comm.mp
    refine le_csInf ((cellRectangle_nonempty I J).image f) ?_
    rintro _ ⟨p, hp, rfl⟩
    apply sub_le_iff_le_add.mpr
    refine csSup_le ((cellRectangle_nonempty I J).image f) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hpq : dist q p < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_le_width hq.1 hp.1).trans_lt (hP I hI),
        (dist_le_width hq.2 hp.2).trans_lt (hQ J hJ)⟩
    have hDiff := hClose q (cellRectangle_subset hI hJ hq) p (cellRectangle_subset hI hJ hp) hpq
    rw [Real.dist_eq, abs_lt] at hDiff
    linarith [hDiff.2]
  refine ⟨P, Q, ?_⟩
  calc
    upperSum f P Q - lowerSum f P Q =
        ∑ I ∈ P.cells, (∑ J ∈ Q.cells, (rectCellSup f I J - rectCellInf f I J) * width J) * width I := by
      simp only [upperSum, lowerSum, weightedGridSum, ← Finset.sum_sub_distrib, ← sub_mul]
    _ ≤ ∑ I ∈ P.cells, (∑ J ∈ Q.cells, η * width J) * width I :=
      Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right (hOsc hI hJ) (width_nonneg J))
        (width_nonneg I)
    _ = η * area := by
      simp only [← Finset.mul_sum, Q.sum_width, P.sum_width, area]
      ring
    _ < ε := by nlinarith

theorem verticalSlices_integrable_of_continuousOn (hcd : c ≤ d)
    (hf : ContinuousOn f (rectangle a b c d)) :
    ∀ x ∈ Icc a b, Darboux.IntegrableOn (fun y => f (x, y)) c d := by
  intro x hx
  apply Darboux.integrableOn_of_continuousOn hcd
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)

theorem horizontalSlices_integrable_of_continuousOn (hab : a ≤ b)
    (hf : ContinuousOn f (rectangle a b c d)) :
    ∀ y ∈ Icc c d, Darboux.IntegrableOn (fun x => f (x, y)) a b := by
  intro y hy
  apply Darboux.integrableOn_of_continuousOn hab
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hy⟩)

open MeasureTheory in
private theorem lowerIntervalIntegral_eq_setIntegral {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : ContinuousOn g (Icc u v)) :
    Darboux.lowerIntegral g u v = ∫ x in Icc u v, g x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv,
    ← Darboux.orientedIntegral_of_le huv]
  apply Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn
  rwa [uIcc_of_le huv]

open MeasureTheory in
/-- For a continuous integrand the closed-grid value also equals the planar
Lebesgue set integral. This comparison uses the ordinary one-variable Darboux
integral on the inner and outer intervals. -/
theorem lowerIntegral_eq_setIntegral_of_continuousOn (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (rectangle a b c d)) :
    lowerIntegral f a b c d = ∫ p in rectangle a b c d, f p := by
  let clamp (p : ℝ × ℝ) : rectangle a b c d :=
    ⟨((projIcc a b hab p.1 : ℝ), (projIcc c d hcd p.2 : ℝ)),
      ⟨(projIcc a b hab p.1).2, (projIcc c d hcd p.2).2⟩⟩
  have hClamp : Continuous clamp :=
    (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)).subtype_mk _
  let F : ℝ × ℝ → ℝ := (rectangle a b c d).restrict f ∘ clamp
  have hF : Continuous F := (continuousOn_iff_continuous_restrict.mp hf).comp hClamp
  have hFeq : EqOn F f (rectangle a b c d) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change f ((projIcc a b hab x : ℝ), (projIcc c d hcd y : ℝ)) = f (x, y)
    rw [projIcc_of_mem hab hx, projIcc_of_mem hcd hy]
  let g (x : ℝ) := Darboux.lowerIntegral (fun y => f (x, y)) c d
  have hSliceCont {x : ℝ} (hx : x ∈ Icc a b) : ContinuousOn (fun y => f (x, y)) (Icc c d) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
  have hInner (x : ℝ) (hx : x ∈ Icc a b) :
      g x = ∫ y in Icc c d, f (x, y) :=
    lowerIntervalIntegral_eq_setIntegral hcd (hSliceCont hx)
  have hOuter : Continuous (fun x : ℝ => ∫ y in Icc c d, F (x, y)) :=
    continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun x y => F (x, y)) hF isCompact_Icc
  have hg : ContinuousOn g (Icc a b) := hOuter.continuousOn.congr fun x hx =>
    (hInner x hx).trans (setIntegral_congr_fun measurableSet_Icc fun y hy => (hFeq ⟨hx, hy⟩).symm)
  have hFubini := fubini_vertical (integrableOn_of_continuousOn hab hcd hf)
    (verticalSlices_integrable_of_continuousOn hcd hf)
  have hInt : MeasureTheory.IntegrableOn f (rectangle a b c d) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc
    lowerIntegral f a b c d = Darboux.lowerIntegral g a b := hFubini.2
    _ = ∫ x in Icc a b, g x := lowerIntervalIntegral_eq_setIntegral hab hg
    _ = ∫ x in Icc a b, ∫ y in Icc c d, f (x, y) :=
      setIntegral_congr_fun measurableSet_Icc hInner
    _ = ∫ p in rectangle a b c d, f p := (setIntegral_prod f hInt).symm

open MeasureTheory in
private theorem rectangle_frontier_jordanNull (hab : a ≤ b) (hcd : c ≤ d) :
    HasJordanZeroArea (frontier (rectangle a b c d)) := by
  have hRect : IsCompact (rectangle a b c d) := isCompact_Icc.prod isCompact_Icc
  have hPair (u v : ℝ) : volume ({u, v} : Set ℝ) = 0 := by
    rw [← singleton_union]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  apply hasJordanZeroArea_of_isCompact_of_volume_eq_zero
    (hRect.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hRect.isClosed))
  rw [rectangle, frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
    frontier_Icc hab, frontier_Icc hcd]
  apply measure_union_null
  · change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Icc a b ×ˢ {c, d}) = 0
    rw [Measure.prod_prod, hPair c d, mul_zero]
  · change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ({a, b} ×ˢ Icc c d) = 0
    rw [Measure.prod_prod, hPair a b, zero_mul]

/-- The continuous closed-grid integral equals the tagged-box Riemann integral,
also when computed in a containing rectangle with zero extension. -/
theorem lowerIntegral_eq_jordanIntegralOnBox_of_continuousOn (I : BoxIntegral.Box (Fin 2))
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (rectangle a b c d))
    (hBox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' rectangle a b c d ⊆ I.Icc) :
    lowerIntegral f a b c d = jordanIntegralOnBox I (rectangle a b c d) f := by
  have hRect : IsCompact (rectangle a b c d) := isCompact_Icc.prod isCompact_Icc
  have hWeighted := jordanIntegralOnBox_eq_setIntegral I hRect.isBounded
    (rectangle_frontier_jordanNull hab hcd) (by rwa [hRect.isClosed.closure_eq])
    (by rwa [hRect.isClosed.closure_eq])
  exact (lowerIntegral_eq_setIntegral_of_continuousOn hab hcd hf).trans hWeighted.symm

end MathLibrary.Analysis.RectangularDarboux
