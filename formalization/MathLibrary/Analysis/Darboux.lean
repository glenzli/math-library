import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Real.Irrational

/-!
# Darboux sums on a closed real interval

Mathlib's one-dimensional box partitions use half-open cells for disjointness.
The extrema in a Darboux sum are taken over the corresponding **closed** cells.
-/

namespace MathLibrary.Analysis.Darboux

open BoxIntegral Finset Set
open scoped BigOperators

abbrev Cell := Box (Fin 1)

def intervalBox {a b : ℝ} (h : a < b) : Cell :=
  ⟨fun _ => a, fun _ => b, fun _ => h⟩

def closedCell (J : Cell) : Set ℝ := Icc (J.lower 0) (J.upper 0)

def width (J : Cell) : ℝ := J.upper 0 - J.lower 0

theorem width_nonneg (J : Cell) : 0 ≤ width J :=
  sub_nonneg.mpr (J.lower_le_upper 0)

theorem closedCell_mono {J K : Cell} (h : J ≤ K) : closedCell J ⊆ closedCell K :=
  Icc_subset_Icc (Box.antitone_lower h 0) (Box.monotone_upper h 0)

@[simp]
theorem closedCell_intervalBox {a b : ℝ} (h : a < b) :
    closedCell (intervalBox h) = Icc a b :=
  rfl

@[simp]
theorem width_intervalBox {a b : ℝ} (h : a < b) :
    width (intervalBox h) = b - a :=
  rfl

private theorem sum_width_boxes {I : Cell} {π : Prepartition I} (hπ : π.IsPartition) :
    ∑ J ∈ π.boxes, width J = width I := by
  simpa only [Box.volume_apply, Fin.prod_univ_one, width] using
    (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).toBoxAdditive.sum_partition_boxes
      (le_top : (I : WithTop Cell) ≤ ⊤) hπ

/-- A finite partition of an ordered real interval. A nondegenerate interval is
partitioned by consecutive boxes. A one-point interval has no positive-length cells. -/
inductive Partition (a b : ℝ) where
  | singleton (eq : a = b)
  | ofBoxes (pos : a < b) (boxes : Prepartition (intervalBox pos)) (covers : boxes.IsPartition)

namespace Partition

variable {a b : ℝ}

noncomputable def cells : Partition a b → Finset Cell
  | .singleton _ => ∅
  | .ofBoxes _ π _ => π.boxes

theorem endpoints_ordered : Partition a b → a ≤ b
  | .singleton h => h.le
  | .ofBoxes h _ _ => h.le

theorem nonempty_of_le (h : a ≤ b) : Nonempty (Partition a b) := by
  rcases h.lt_or_eq with hab | hab
  · exact ⟨.ofBoxes hab ⊤ (Prepartition.isPartitionTop _)⟩
  · exact ⟨.singleton hab⟩

theorem closedCell_subset {P : Partition a b} {J : Cell} (hJ : J ∈ P.cells) :
    closedCell J ⊆ Icc a b := by
  cases P with
  | singleton _ => exact (Finset.notMem_empty J hJ).elim
  | ofBoxes hab π _ =>
    exact closedCell_mono (π.le_of_mem hJ)

theorem sum_width (P : Partition a b) : ∑ J ∈ P.cells, width J = b - a := by
  cases P with
  | singleton h => simp [cells, h]
  | ofBoxes _ _ hπ => exact sum_width_boxes hπ

/-- Each cell of the finer partition is contained in a cell of the coarser partition. -/
def Refines (fine coarse : Partition a b) : Prop :=
  ∀ J ∈ fine.cells, ∃ K ∈ coarse.cells, J ≤ K

theorem common_refinement (P Q : Partition a b) :
    ∃ R : Partition a b, R.Refines P ∧ R.Refines Q := by
  cases P with
  | singleton hab =>
    refine ⟨.singleton hab, ?_, ?_⟩ <;> simp [Refines, cells]
  | ofBoxes hab π hπ =>
    cases Q with
    | singleton heq => exact (hab.ne heq).elim
    | ofBoxes _ ρ hρ =>
      refine ⟨.ofBoxes hab (π ⊓ ρ) (hπ.inf hρ), ?_, ?_⟩
      · change π ⊓ ρ ≤ π
        exact inf_le_left
      · change π ⊓ ρ ≤ ρ
        exact inf_le_right

end Partition

private theorem const_mem_cell (J : Cell) (x : ℝ) :
    (fun _ : Fin 1 => x) ∈ J ↔ x ∈ Ioc (J.lower 0) (J.upper 0) := by
  refine ⟨fun h => h 0, fun h i => ?_⟩
  simpa only [Fin.eq_zero i] using h

private theorem cell_le_of_endpoints {J K : Cell}
    (hlo : K.lower 0 ≤ J.lower 0) (hhi : J.upper 0 ≤ K.upper 0) : J ≤ K :=
  Box.le_iff_bounds.mpr ⟨fun i => by simpa only [Fin.eq_zero i] using hlo,
    fun i => by simpa only [Fin.eq_zero i] using hhi⟩

namespace Partition

variable {a b : ℝ}

/-- The left endpoint together with the right endpoints of all the cells. -/
noncomputable def points (P : Partition a b) : Finset ℝ := by
  classical
  exact insert a (P.cells.image fun J => J.upper 0)

theorem left_mem_points (P : Partition a b) : a ∈ P.points := by
  classical
  simp [points]

theorem upper_mem_points (P : Partition a b) {J : Cell} (hJ : J ∈ P.cells) :
    J.upper 0 ∈ P.points := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hJ)

theorem points_subset (P : Partition a b) {x : ℝ} (hx : x ∈ P.points) : x ∈ Icc a b := by
  classical
  simp only [points, Finset.mem_insert, Finset.mem_image] at hx
  rcases hx with rfl | ⟨J, hJ, rfl⟩
  · exact ⟨le_rfl, P.endpoints_ordered⟩
  · exact P.closedCell_subset hJ ⟨J.lower_le_upper 0, le_rfl⟩

private theorem exists_cell (P : Partition a b) {x : ℝ} (hx : x ∈ Ioc a b) :
    ∃ J ∈ P.cells, x ∈ Ioc (J.lower 0) (J.upper 0) := by
  cases P with
  | singleton hab => exact (hx.1.not_ge (hx.2.trans hab.ge)).elim
  | ofBoxes hab π hπ =>
    obtain ⟨J, hJ, hxJ⟩ := hπ _ ((const_mem_cell (intervalBox hab) x).mpr hx)
    exact ⟨J, hJ, (const_mem_cell J x).mp hxJ⟩

theorem right_mem_points (P : Partition a b) : b ∈ P.points := by
  rcases P.endpoints_ordered.lt_or_eq with h | h
  · obtain ⟨J, hJ, hb⟩ := P.exists_cell ⟨h, le_rfl⟩
    have hJb := (P.closedCell_subset hJ ⟨J.lower_le_upper 0, le_rfl⟩).2
    simpa only [le_antisymm hJb hb.2] using P.upper_mem_points hJ
  · subst b
    exact P.left_mem_points

theorem no_point_inside_cell (P : Partition a b) {J : Cell} (hJ : J ∈ P.cells)
    {x : ℝ} (hx : x ∈ P.points) : x ∉ Ioo (J.lower 0) (J.upper 0) := by
  classical
  intro hinside
  simp only [points, Finset.mem_insert, Finset.mem_image] at hx
  rcases hx with rfl | ⟨K, hK, rfl⟩
  · exact hinside.1.not_ge (P.closedCell_subset hJ ⟨le_rfl, J.lower_le_upper 0⟩).1
  · cases P with
    | singleton _ => exact (Finset.notMem_empty J hJ).elim
    | ofBoxes hab π hπ =>
      let x : Fin 1 → ℝ := fun _ => K.upper 0
      have hxK : x ∈ K := (const_mem_cell K _).mpr ⟨K.lower_lt_upper 0, le_rfl⟩
      have hxJ : x ∈ J := (const_mem_cell J _).mpr ⟨hinside.1, hinside.2.le⟩
      have h := π.eq_of_mem_of_mem hK hJ hxK hxJ
      exact hinside.2.ne (congrArg (fun L : Cell => L.upper 0) h)

theorem lower_mem_points (P : Partition a b) {J : Cell} (hJ : J ∈ P.cells) :
    J.lower 0 ∈ P.points := by
  have hJlo := P.closedCell_subset hJ ⟨le_rfl, J.lower_le_upper 0⟩
  rcases hJlo.1.lt_or_eq with hlo | hlo
  · obtain ⟨K, hK, hKm⟩ := P.exists_cell ⟨hlo, hJlo.2⟩
    have hku : K.upper 0 = J.lower 0 := by
      apply le_antisymm ?_ hKm.2
      by_contra! hgt
      cases P with
      | singleton _ => exact (Finset.notMem_empty J hJ).elim
      | ofBoxes hab π hπ =>
        obtain ⟨z, hzl, hzu⟩ := exists_between (lt_min hgt (J.lower_lt_upper 0))
        have hzK := (const_mem_cell K z).mpr
          ⟨hKm.1.trans hzl, (lt_min_iff.mp hzu).1.le⟩
        have hzJ := (const_mem_cell J z).mpr ⟨hzl, (lt_min_iff.mp hzu).2.le⟩
        exact hKm.1.ne (congrArg (fun L : Cell => L.lower 0) (π.eq_of_mem_of_mem hK hJ hzK hzJ))
    rw [← hku]
    exact P.upper_mem_points hK
  · rw [← hlo]
    exact P.left_mem_points

/-- The cells are exactly the intervals between consecutive points of the partition. -/
theorem mem_cells_iff (P : Partition a b) (J : Cell) :
    J ∈ P.cells ↔ J.lower 0 ∈ P.points ∧ J.upper 0 ∈ P.points ∧
      ∀ x ∈ P.points, x ∉ Ioo (J.lower 0) (J.upper 0) := by
  constructor
  · intro hJ
    exact ⟨P.lower_mem_points hJ, P.upper_mem_points hJ, fun _ hx =>
      P.no_point_inside_cell hJ hx⟩
  · rintro ⟨hlo, hhi, hnone⟩
    have hjlo := (P.points_subset hlo).1
    have hjhi := (P.points_subset hhi).2
    obtain ⟨K, hK, hx⟩ := P.exists_cell ⟨hjlo.trans_lt (J.lower_lt_upper 0), hjhi⟩
    have hku : K.upper 0 = J.upper 0 := by
      exact le_antisymm (not_lt.mp (fun h => P.no_point_inside_cell hK hhi ⟨hx.1, h⟩)) hx.2
    have hkl : K.lower 0 = J.lower 0 := by
      apply le_antisymm
      · exact not_lt.mp (fun h => hnone _ (P.lower_mem_points hK) ⟨h, hx.1⟩)
      · exact not_lt.mp (fun h => P.no_point_inside_cell hK hlo
          ⟨h, (J.lower_lt_upper 0).trans_eq hku.symm⟩)
    have heq : J = K := le_antisymm
      (cell_le_of_endpoints hkl.le hku.ge) (cell_le_of_endpoints hkl.ge hku.le)
    exact heq ▸ hK

theorem ext_points (P Q : Partition a b) (hPoints : P.points = Q.points) : P = Q := by
  have hcells : P.cells = Q.cells := by
    ext J
    rw [P.mem_cells_iff, Q.mem_cells_iff, hPoints]
  cases P with
  | singleton heq =>
    cases Q with
    | singleton _ => rfl
    | ofBoxes h _ _ => exact (h.ne heq).elim
  | ofBoxes h π _ =>
    cases Q with
    | singleton heq => exact (h.ne heq).elim
    | ofBoxes _ ρ _ =>
      have hπρ : π = ρ := Prepartition.injective_boxes hcells
      cases hπρ
      rfl

/-- Refinement is inclusion of the sets of division points. -/
theorem refines_iff_points_subset (P Q : Partition a b) :
    Q.Refines P ↔ P.points ⊆ Q.points := by
  constructor
  · intro h x hx
    rcases (P.points_subset hx).1.lt_or_eq with hax | hax
    · obtain ⟨J, hJ, hxJ⟩ := Q.exists_cell ⟨hax, (P.points_subset hx).2⟩
      obtain ⟨K, hK, hJK⟩ := h J hJ
      have heq : x = J.upper 0 := by
        apply le_antisymm hxJ.2
        exact not_lt.mp (fun h => P.no_point_inside_cell hK hx
          ⟨(Box.antitone_lower hJK 0).trans_lt hxJ.1, h.trans_le (Box.monotone_upper hJK 0)⟩)
      rw [heq]
      exact Q.upper_mem_points hJ
    · rw [← hax]
      exact Q.left_mem_points
  · intro h J hJ
    have hj := Q.closedCell_subset hJ
    let x := (J.lower 0 + J.upper 0) / 2
    have hxL : J.lower 0 < x := by dsimp [x]; linarith [J.lower_lt_upper 0]
    have hxU : x < J.upper 0 := by dsimp [x]; linarith [J.lower_lt_upper 0]
    obtain ⟨K, hK, hxK⟩ := P.exists_cell
      ⟨(hj ⟨le_rfl, J.lower_le_upper 0⟩).1.trans_lt hxL,
        hxU.le.trans (hj ⟨J.lower_le_upper 0, le_rfl⟩).2⟩
    refine ⟨K, hK, cell_le_of_endpoints ?_ ?_⟩
    · exact not_lt.mp (fun hlt => Q.no_point_inside_cell hJ (h (P.lower_mem_points hK))
        ⟨hlt, hxK.1.trans hxU⟩)
    · exact not_lt.mp (fun hlt => Q.no_point_inside_cell hJ (h (P.upper_mem_points hK))
        ⟨hxL.trans_le hxK.2, hlt⟩)

private theorem upper_eq_or_mem_of_splitMany {I J : Cell} {s : Finset (Fin 1 × ℝ)}
    (hJ : J ∈ Prepartition.splitMany I s) : J.upper 0 = I.upper 0 ∨ (0, J.upper 0) ∈ s := by
  classical
  induction s using Finset.induction_on generalizing J with
  | empty =>
    rw [Prepartition.splitMany_empty, Prepartition.mem_top] at hJ
    simp [hJ]
  | insert p s _ ih =>
    have hsplit : Prepartition.splitMany I (insert p s) =
        Prepartition.splitMany I s ⊓ Prepartition.split I p.1 p.2 := by
      rw [Prepartition.splitMany, Finset.inf_insert, inf_comm, Prepartition.splitMany]
    rw [hsplit, Prepartition.inf_split] at hJ
    obtain ⟨K, hK, hJK⟩ := (Prepartition.mem_biUnion (π := Prepartition.splitMany I s)).mp hJ
    have h := ih hK
    obtain ⟨i, t⟩ := p
    have hi : i = 0 := Fin.eq_zero i
    subst i
    by_cases ht : t ∈ Ioo (K.lower 0) (K.upper 0)
    · rcases Prepartition.mem_split_iff.mp hJK with hl | hu
      · rw [Box.splitLower_def ht, WithBot.coe_inj] at hl
        right
        have hupper : J.upper 0 = t := by
          simpa only [Function.update_self] using congrArg (fun L : Cell => L.upper 0) hl
        rw [hupper]
        exact Finset.mem_insert_self _ _
      · rw [Box.splitUpper_def ht, WithBot.coe_inj] at hu
        have hupper := congrArg (fun L : Cell => L.upper 0) hu
        change J.upper 0 = K.upper 0 at hupper
        rw [hupper, Finset.mem_insert]
        tauto
    · rw [Prepartition.split_of_notMem_Ioo ht, Prepartition.mem_top] at hJK
      rw [hJK, Finset.mem_insert]
      tauto

private theorem not_inside_of_le_split {I J : Cell} {x : ℝ} {π : Prepartition I}
    (h : π ≤ Prepartition.split I 0 x) (hJ : J ∈ π) :
    x ∉ Ioo (J.lower 0) (J.upper 0) := by
  intro hx
  obtain ⟨K, hK, hJK⟩ := h hJ
  rcases Prepartition.mem_split_iff'.mp hK with hl | hr
  · have hU : J.upper ∈ (K : Set (Fin 1 → ℝ)) := (Box.le_def (I := J) (J := K)).mp hJK _ J.upper_mem
    rw [hl] at hU
    exact hx.2.not_ge hU.2
  · have hL : (fun _ : Fin 1 => x) ∈ (K : Set (Fin 1 → ℝ)) :=
      (Box.le_def (I := J) (J := K)).mp hJK _ ((const_mem_cell J x).mpr ⟨hx.1, hx.2.le⟩)
    rw [hr] at hL
    exact (lt_irrefl x) hL.2

/-- Every finite subset of the interval containing both endpoints determines a partition. -/
theorem exists_points (s : Finset ℝ) (ha : a ∈ s) (hb : b ∈ s)
    (hs : ∀ x ∈ s, x ∈ Icc a b) : ∃ P : Partition a b, P.points = s := by
  classical
  rcases (hs a ha).2.lt_or_eq with hab | hab
  · let cuts := s.image (fun x => ((0 : Fin 1), x))
    let π := Prepartition.splitMany (intervalBox hab) cuts
    let P : Partition a b := .ofBoxes hab π (Prepartition.isPartition_splitMany _ _)
    refine ⟨P, Finset.ext ?_⟩
    intro x
    constructor
    · intro hx
      simp only [points, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨J, hJ, rfl⟩
      · exact ha
      · rcases upper_eq_or_mem_of_splitMany (show J ∈ π from hJ) with hJb | hJb
        · simpa only [hJb] using hb
        · obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hJb
          have hEq : t = J.upper 0 := congrArg Prod.snd htx
          simpa only [hEq] using ht
    · intro hx
      rcases (hs x hx).1.lt_or_eq with hax | hax
      · obtain ⟨J, hJ, hxJ⟩ := P.exists_cell ⟨hax, (hs x hx).2⟩
        have hcut : ((0 : Fin 1), x) ∈ cuts := Finset.mem_image_of_mem _ hx
        have hsplit : π ≤ Prepartition.split (intervalBox hab) 0 x :=
          Prepartition.splitMany_le_split (I := intervalBox hab) (s := cuts) (p := (0, x)) hcut
        have hnone := not_inside_of_le_split hsplit (show J ∈ π from hJ)
        have hxupper : x = J.upper 0 :=
          le_antisymm hxJ.2 (not_lt.mp fun hlt => hnone ⟨hxJ.1, hlt⟩)
        rw [hxupper]
        exact P.upper_mem_points hJ
      · rw [← hax]
        exact P.left_mem_points
  · subst b
    refine ⟨.singleton rfl, Finset.ext ?_⟩
    intro x
    simp only [points, cells, Finset.image_empty, Finset.insert_empty, Finset.mem_singleton]
    exact ⟨fun h => h.symm ▸ ha, fun hx => le_antisymm (hs x hx).2 (hs x hx).1⟩

end Partition

variable {a b : ℝ} {f : ℝ → ℝ}

noncomputable def cellInf (f : ℝ → ℝ) (J : Cell) : ℝ := sInf (f '' closedCell J)

noncomputable def cellSup (f : ℝ → ℝ) (J : Cell) : ℝ := sSup (f '' closedCell J)

noncomputable def lowerSum (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ J ∈ P.cells, cellInf f J * width J

noncomputable def upperSum (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ J ∈ P.cells, cellSup f J * width J

private theorem image_closedCell_nonempty (f : ℝ → ℝ) (J : Cell) :
    (f '' closedCell J).Nonempty :=
  (Set.nonempty_Icc.mpr (J.lower_le_upper 0)).image f

theorem cellInf_le {J : Cell} (hf : BddBelow (f '' closedCell J)) {x : ℝ}
    (hx : x ∈ closedCell J) : cellInf f J ≤ f x :=
  csInf_le hf (mem_image_of_mem _ hx)

theorem le_cellSup {J : Cell} (hf : BddAbove (f '' closedCell J)) {x : ℝ}
    (hx : x ∈ closedCell J) : f x ≤ cellSup f J :=
  le_csSup hf (mem_image_of_mem _ hx)

theorem lowerSum_le_upperSum (P : Partition a b) (hf₁ : BddBelow (f '' Icc a b))
    (hf₂ : BddAbove (f '' Icc a b)) : lowerSum f P ≤ upperSum f P := by
  refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
  have hmono := Set.image_mono (f := f) (P.closedCell_subset hJ)
  have hx : J.upper 0 ∈ closedCell J := ⟨J.lower_le_upper 0, le_rfl⟩
  exact (cellInf_le (hf₁.mono hmono) hx).trans (le_cellSup (hf₂.mono hmono) hx)

private theorem sum_refinement {I : Cell} {π ρ : Prepartition I} (h : ρ ≤ π) (g : Cell → ℝ) :
    ∑ J ∈ ρ.boxes, g J = ∑ K ∈ π.boxes, ∑ J ∈ (ρ.restrict K).boxes, g J := by
  calc
    ∑ J ∈ ρ.boxes, g J = ∑ J ∈ (π.biUnion fun K => ρ.restrict K).boxes, g J := by
      rw [← Prepartition.inf_def, inf_eq_right.mpr h]
    _ = _ := Prepartition.sum_biUnion_boxes _ _ _

private theorem lowerSum_mono (P Q : Partition a b) (h : Q.Refines P)
    (hf : BddBelow (f '' Icc a b)) : lowerSum f P ≤ lowerSum f Q := by
  cases P with
  | singleton heq =>
    cases Q with
    | singleton _ => rfl
    | ofBoxes hab _ _ => exact (hab.ne heq).elim
  | ofBoxes hab π _ =>
    cases Q with
    | singleton heq => exact (hab.ne heq).elim
    | ofBoxes _ ρ hρ =>
      change ρ ≤ π at h
      simp only [lowerSum, Partition.cells]
      rw [sum_refinement h]
      refine Finset.sum_le_sum fun K hK => ?_
      have hKbounded := hf.mono (Set.image_mono (closedCell_mono (π.le_of_mem hK)))
      calc
        cellInf f K * width K =
            ∑ J ∈ (ρ.restrict K).boxes, cellInf f K * width J := by
          rw [← Finset.mul_sum, sum_width_boxes (hρ.restrict (π.le_of_mem hK))]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
          exact csInf_le_csInf hKbounded (image_closedCell_nonempty f J)
            (Set.image_mono (closedCell_mono ((ρ.restrict K).le_of_mem hJ)))

private theorem upperSum_anti (P Q : Partition a b) (h : Q.Refines P)
    (hf : BddAbove (f '' Icc a b)) : upperSum f Q ≤ upperSum f P := by
  cases P with
  | singleton heq =>
    cases Q with
    | singleton _ => rfl
    | ofBoxes hab _ _ => exact (hab.ne heq).elim
  | ofBoxes hab π _ =>
    cases Q with
    | singleton heq => exact (hab.ne heq).elim
    | ofBoxes _ ρ hρ =>
      change ρ ≤ π at h
      simp only [upperSum, Partition.cells]
      rw [sum_refinement h]
      refine Finset.sum_le_sum fun K hK => ?_
      have hKbounded := hf.mono (Set.image_mono (closedCell_mono (π.le_of_mem hK)))
      calc
        _ ≤ ∑ J ∈ (ρ.restrict K).boxes, cellSup f K * width J := by
          refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
          exact csSup_le_csSup hKbounded (image_closedCell_nonempty f J)
            (Set.image_mono (closedCell_mono ((ρ.restrict K).le_of_mem hJ)))
        _ = cellSup f K * width K := by
          rw [← Finset.mul_sum, sum_width_boxes (hρ.restrict (π.le_of_mem hK))]

theorem sums_of_refinement (P Q : Partition a b) (h : Q.Refines P)
    (hf₁ : BddBelow (f '' Icc a b)) (hf₂ : BddAbove (f '' Icc a b)) :
    lowerSum f P ≤ lowerSum f Q ∧ lowerSum f Q ≤ upperSum f Q ∧ upperSum f Q ≤ upperSum f P :=
  ⟨lowerSum_mono P Q h hf₁, lowerSum_le_upperSum Q hf₁ hf₂, upperSum_anti P Q h hf₂⟩

theorem lowerSum_le_upperSum_of_partitions (P Q : Partition a b)
    (hf₁ : BddBelow (f '' Icc a b)) (hf₂ : BddAbove (f '' Icc a b)) :
    lowerSum f P ≤ upperSum f Q := by
  obtain ⟨R, hRP, hRQ⟩ := P.common_refinement Q
  exact (lowerSum_mono P R hRP hf₁).trans
    ((lowerSum_le_upperSum R hf₁ hf₂).trans (upperSum_anti Q R hRQ hf₂))

noncomputable def lowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (range (fun P : Partition a b => lowerSum f P))

noncomputable def upperIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (range (fun P : Partition a b => upperSum f P))

def IntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ BddBelow (f '' Icc a b) ∧ BddAbove (f '' Icc a b) ∧
    lowerIntegral f a b = upperIntegral f a b

private theorem sums_bounded (P : Partition a b) (hf₁ : BddBelow (f '' Icc a b))
    (hf₂ : BddAbove (f '' Icc a b)) :
    BddAbove (range (fun Q : Partition a b => lowerSum f Q)) ∧
      BddBelow (range (fun Q : Partition a b => upperSum f Q)) := by
  refine ⟨⟨upperSum f P, ?_⟩, ⟨lowerSum f P, ?_⟩⟩
  · rintro _ ⟨Q, rfl⟩
    exact lowerSum_le_upperSum_of_partitions Q P hf₁ hf₂
  · rintro _ ⟨Q, rfl⟩
    exact lowerSum_le_upperSum_of_partitions P Q hf₁ hf₂

theorem integrals_between_sums (P : Partition a b) (hf₁ : BddBelow (f '' Icc a b))
    (hf₂ : BddAbove (f '' Icc a b)) :
    lowerSum f P ≤ lowerIntegral f a b ∧ lowerIntegral f a b ≤ upperIntegral f a b ∧
      upperIntegral f a b ≤ upperSum f P := by
  haveI : Nonempty (Partition a b) := ⟨P⟩
  obtain ⟨hL, hU⟩ := sums_bounded P hf₁ hf₂
  refine ⟨le_csSup hL (mem_range_self P), ?_, csInf_le hU (mem_range_self P)⟩
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨Q, rfl⟩
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨R, rfl⟩
  exact lowerSum_le_upperSum_of_partitions R Q hf₁ hf₂

theorem integrableOn_singleton (f : ℝ → ℝ) (a : ℝ) :
    IntegrableOn f a a ∧ lowerIntegral f a a = 0 ∧ upperIntegral f a a = 0 := by
  have h₁ : BddBelow (f '' Icc a a) := by simp
  have h₂ : BddAbove (f '' Icc a a) := by simp
  have h := integrals_between_sums (.singleton rfl : Partition a a) h₁ h₂
  simp only [lowerSum, upperSum, Partition.cells, Finset.sum_empty] at h
  have hL : lowerIntegral f a a = 0 := le_antisymm (h.2.1.trans h.2.2) h.1
  have hU : upperIntegral f a a = 0 := le_antisymm h.2.2 (h.1.trans h.2.1)
  exact ⟨⟨le_rfl, h₁, h₂, hL.trans hU.symm⟩, hL, hU⟩

/-- A bounded function is Darboux integrable exactly when for each positive
tolerance there is a partition whose upper and lower sums differ by less than that tolerance. -/
theorem integrableOn_iff_exists_partition (hab : a ≤ b)
    (hf₁ : BddBelow (f '' Icc a b)) (hf₂ : BddAbove (f '' Icc a b)) :
    IntegrableOn f a b ↔
      ∀ ε > (0 : ℝ), ∃ P : Partition a b, upperSum f P - lowerSum f P < ε := by
  haveI : Nonempty (Partition a b) := Partition.nonempty_of_le hab
  obtain ⟨P₀⟩ := ‹Nonempty (Partition a b)›
  constructor
  · rintro ⟨_, _, _, hI⟩ ε hε
    obtain ⟨hL, hU⟩ := sums_bounded P₀ hf₁ hf₂
    have h₁ : lowerIntegral f a b - ε / 2 < lowerIntegral f a b := by linarith
    have h₂ : upperIntegral f a b < upperIntegral f a b + ε / 2 := by linarith
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (lt_csSup_iff hL (range_nonempty _)).mp h₁
    obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := (csInf_lt_iff hU (range_nonempty _)).mp h₂
    obtain ⟨R, hRP, hRQ⟩ := P.common_refinement Q
    have h₃ := lowerSum_mono P R hRP hf₁
    have h₄ := upperSum_anti Q R hRQ hf₂
    exact ⟨R, by linarith⟩
  · intro h
    refine ⟨hab, hf₁, hf₂, le_antisymm (integrals_between_sums P₀ hf₁ hf₂).2.1 ?_⟩
    by_contra! hgap
    obtain ⟨P, hP⟩ := h _ (sub_pos.mpr hgap)
    obtain ⟨hL, _, hU⟩ := integrals_between_sums P hf₁ hf₂
    linarith

/-- A tagged rectangle sum with tags in the closed cells lies between the Darboux sums. -/
theorem tagged_sum_between (P : Partition a b) (tag : Cell → ℝ)
    (htag : ∀ J ∈ P.cells, tag J ∈ closedCell J)
    (hf₁ : BddBelow (f '' Icc a b)) (hf₂ : BddAbove (f '' Icc a b)) :
    lowerSum f P ≤ (∑ J ∈ P.cells, f (tag J) * width J) ∧
      (∑ J ∈ P.cells, f (tag J) * width J) ≤ upperSum f P := by
  constructor
  · exact Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right
      (cellInf_le (hf₁.mono (Set.image_mono (P.closedCell_subset hJ))) (htag J hJ))
      (width_nonneg J)
  · exact Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right
      (le_cellSup (hf₂.mono (Set.image_mono (P.closedCell_subset hJ))) (htag J hJ))
      (width_nonneg J)

theorem sums_between_constants (P : Partition a b) {lo hi : ℝ}
    (hlo : ∀ x ∈ Icc a b, lo ≤ f x) (hhi : ∀ x ∈ Icc a b, f x ≤ hi) :
    lo * (b - a) ≤ lowerSum f P ∧ lowerSum f P ≤ upperSum f P ∧ upperSum f P ≤ hi * (b - a) := by
  have hboundedLo : BddBelow (f '' Icc a b) := ⟨lo, by rintro _ ⟨x, hx, rfl⟩; exact hlo x hx⟩
  have hboundedHi : BddAbove (f '' Icc a b) := ⟨hi, by rintro _ ⟨x, hx, rfl⟩; exact hhi x hx⟩
  refine ⟨?_, lowerSum_le_upperSum P hboundedLo hboundedHi, ?_⟩
  · rw [← P.sum_width, Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
    refine le_csInf (image_closedCell_nonempty f J) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hlo x (P.closedCell_subset hJ hx)
  · rw [← P.sum_width, Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
    refine csSup_le (image_closedCell_nonempty f J) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hhi x (P.closedCell_subset hJ hx)

theorem sum_gap (f : ℝ → ℝ) (P : Partition a b) :
    upperSum f P - lowerSum f P = ∑ J ∈ P.cells, (cellSup f J - cellInf f J) * width J := by
  simp only [upperSum, lowerSum, ← Finset.sum_sub_distrib, sub_mul]

theorem exists_fine_partition (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Partition a b, ∀ J ∈ P.cells, width J < δ := by
  rcases hab.lt_or_eq with hab | hab
  · let r : (Fin 1 → ℝ) → Ioi (0 : ℝ) := fun _ => ⟨δ / 3, div_pos hδ (by norm_num)⟩
    obtain ⟨π, hπ, _, hr, _, _⟩ :=
      (intervalBox hab).exists_taggedPartition_isHenstock_isSubordinate_homothetic r
    refine ⟨.ofBoxes hab π.toPrepartition hπ, fun J hJ => ?_⟩
    have hdiam := hr.diam_le (show J ∈ π.boxes from hJ)
    have hw : width J ≤ Metric.diam (Box.Icc J) := calc
      width J = dist (J.upper 0) (J.lower 0) := by
        rw [Real.dist_eq]
        exact (abs_of_nonneg (width_nonneg J)).symm
      _ ≤ dist J.upper J.lower := dist_le_pi_dist _ _ _
      _ ≤ _ := Metric.dist_le_diam_of_mem J.isBounded_Icc J.upper_mem_Icc J.lower_mem_Icc
    change Metric.diam (Box.Icc J) ≤ 2 * (δ / 3) at hdiam
    linarith
  · exact ⟨.singleton hab, by simp [Partition.cells]⟩

/-- A continuous function on a closed bounded real interval is Darboux integrable. -/
theorem integrableOn_of_continuousOn (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn f a b := by
  have hcompact := isCompact_Icc.image_of_continuousOn hf
  apply (integrableOn_iff_exists_partition hab hcompact.bddBelow hcompact.bddAbove).mpr
  intro ε hε
  let η := ε / (b - a + 1)
  have hdenom : 0 < b - a + 1 := by linarith
  have hη : 0 < η := div_pos hε hdenom
  have hprod : η * (b - a + 1) = ε := div_mul_cancel₀ _ hdenom.ne'
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨P, hP⟩ := exists_fine_partition hab hδ
  refine ⟨P, ?_⟩
  calc
    upperSum f P - lowerSum f P =
        ∑ J ∈ P.cells, (cellSup f J - cellInf f J) * width J := sum_gap f P
    _ ≤ ∑ J ∈ P.cells, η * width J := by
      refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
      have hosc : cellSup f J - η ≤ cellInf f J := by
        refine le_csInf (image_closedCell_nonempty f J) ?_
        rintro _ ⟨t, ht, rfl⟩
        apply sub_le_iff_le_add.mpr
        refine csSup_le (image_closedCell_nonempty f J) ?_
        rintro _ ⟨s, hs, rfl⟩
        have hst : dist s t ≤ width J := by
          rw [Real.dist_eq, abs_le]
          change (-(J.upper 0 - J.lower 0) ≤ s - t) ∧ (s - t ≤ J.upper 0 - J.lower 0)
          exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
        have hfclose := hclose s (P.closedCell_subset hJ hs) t (P.closedCell_subset hJ ht)
          (hst.trans_lt (hP J hJ))
        rw [Real.dist_eq, abs_lt] at hfclose
        linarith [hfclose.2]
      linarith
    _ = η * (b - a) := by rw [← Finset.mul_sum, P.sum_width]
    _ < ε := by nlinarith

private theorem sums_of_dense_zero_and_one (hab : a < b)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ u v : ℝ, u < v → ∃ x ∈ Ioo u v, f x = 0)
    (hone : ∀ u v : ℝ, u < v → ∃ x ∈ Ioo u v, f x = 1) :
    (∀ P : Partition a b, lowerSum f P = 0 ∧ upperSum f P = b - a) ∧ ¬IntegrableOn f a b := by
  have hL (J : Cell) : BddBelow (f '' closedCell J) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (hf x).1⟩
  have hU (J : Cell) : BddAbove (f '' closedCell J) :=
    ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (hf x).2⟩
  have hInf (J : Cell) : cellInf f J = 0 := by
    obtain ⟨x, hx, hx0⟩ := hzero _ _ (J.lower_lt_upper 0)
    apply le_antisymm
    · simpa only [hx0] using cellInf_le (hL J) (show x ∈ closedCell J from ⟨hx.1.le, hx.2.le⟩)
    · refine le_csInf (image_closedCell_nonempty f J) ?_
      rintro _ ⟨y, _, rfl⟩
      exact (hf y).1
  have hSup (J : Cell) : cellSup f J = 1 := by
    obtain ⟨x, hx, hx1⟩ := hone _ _ (J.lower_lt_upper 0)
    apply le_antisymm
    · refine csSup_le (image_closedCell_nonempty f J) ?_
      rintro _ ⟨y, _, rfl⟩
      exact (hf y).2
    · simpa only [hx1] using le_cellSup (hU J) (show x ∈ closedCell J from ⟨hx.1.le, hx.2.le⟩)
  have hS (P : Partition a b) : lowerSum f P = 0 ∧ upperSum f P = b - a := by
    simp only [lowerSum, upperSum, hInf, hSup, zero_mul, one_mul, Finset.sum_const_zero, P.sum_width,
      and_self]
  refine ⟨hS, ?_⟩
  intro h
  obtain ⟨P, hP⟩ := (integrableOn_iff_exists_partition hab.le h.2.1 h.2.2.1).mp h
    (b - a) (sub_pos.mpr hab)
  rw [(hS P).1, (hS P).2, sub_zero] at hP
  exact (lt_irrefl _) hP

/-- The indicator of rational numbers, regarded as a real-valued function. -/
noncomputable def rationalIndicator (x : ℝ) : ℝ := by
  classical
  exact if Irrational x then 0 else 1

theorem rationalIndicator_mem (x : ℝ) : rationalIndicator x ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold rationalIndicator
  split_ifs <;> norm_num

/-- Rational and irrational indicators have the same extremal sums on every
partition and neither is Darboux integrable on an interval of positive length. -/
theorem rational_and_irrational_indicators (hab : a < b) :
    ((∀ P : Partition a b, lowerSum rationalIndicator P = 0 ∧
          upperSum rationalIndicator P = b - a) ∧ ¬IntegrableOn rationalIndicator a b) ∧
    ((∀ P : Partition a b, lowerSum (fun x => 1 - rationalIndicator x) P = 0 ∧
          upperSum (fun x => 1 - rationalIndicator x) P = b - a) ∧
        ¬IntegrableOn (fun x => 1 - rationalIndicator x) a b) := by
  classical
  have hzero (u v : ℝ) (huv : u < v) : ∃ x ∈ Ioo u v, rationalIndicator x = 0 := by
    obtain ⟨x, hx, hxu, hxv⟩ := exists_irrational_btwn huv
    exact ⟨x, ⟨hxu, hxv⟩, by simp [rationalIndicator, hx]⟩
  have hone (u v : ℝ) (huv : u < v) : ∃ x ∈ Ioo u v, rationalIndicator x = 1 := by
    obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn huv
    exact ⟨q, ⟨hqu, hqv⟩, by simp [rationalIndicator, q.not_irrational]⟩
  refine ⟨sums_of_dense_zero_and_one hab rationalIndicator_mem hzero hone, ?_⟩
  apply sums_of_dense_zero_and_one hab
  · intro x
    exact ⟨sub_nonneg.mpr (rationalIndicator_mem x).2, sub_le_self _ (rationalIndicator_mem x).1⟩
  · intro u v huv
    obtain ⟨x, hx, hx1⟩ := hone u v huv
    exact ⟨x, hx, by rw [hx1, sub_self]⟩
  · intro u v huv
    obtain ⟨x, hx, hx0⟩ := hzero u v huv
    exact ⟨x, hx, by rw [hx0, sub_zero]⟩

private def endpointDifferences (G : ℝ → ℝ) : BoxAdditiveMap (Fin 1) ℝ ⊤ :=
  BoxAdditiveMap.ofMapSplitAdd (fun J => G (J.upper 0) - G (J.lower 0)) ⊤ (by
    intro J _ i x h
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rw [Box.splitLower_def h, Box.splitUpper_def h]
    change (G (Function.update J.upper 0 x 0) - G (J.lower 0)) +
      (G (J.upper 0) - G (Function.update J.lower 0 x 0)) = G (J.upper 0) - G (J.lower 0)
    simp only [Function.update_self]
    abel)

private theorem sum_endpoint_differences (G : ℝ → ℝ) (P : Partition a b) :
    ∑ J ∈ P.cells, (G (J.upper 0) - G (J.lower 0)) = G b - G a := by
  cases P with
  | singleton heq => simp [Partition.cells, heq]
  | ofBoxes hab π hπ => exact (endpointDifferences G).sum_partition_boxes le_top hπ

/-- An antiderivative of a Darboux integrable function recovers the integral from
its endpoint values. The mean value theorem uses only interior derivative values. -/
theorem lowerIntegral_eq_sub_of_hasDerivAt {G : ℝ → ℝ} (hf : IntegrableOn f a b)
    (hG : ContinuousOn G (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt G (f x) x) :
    lowerIntegral f a b = G b - G a := by
  haveI : Nonempty (Partition a b) := Partition.nonempty_of_le hf.1
  have hbounds (P : Partition a b) : lowerSum f P ≤ G b - G a ∧ G b - G a ≤ upperSum f P := by
    rw [← sum_endpoint_differences G P]
    suffices ∀ J ∈ P.cells, cellInf f J * width J ≤ G (J.upper 0) - G (J.lower 0) ∧
        G (J.upper 0) - G (J.lower 0) ≤ cellSup f J * width J by
      exact ⟨Finset.sum_le_sum fun J hJ => (this J hJ).1,
        Finset.sum_le_sum fun J hJ => (this J hJ).2⟩
    intro J hJ
    have hj := P.closedCell_subset hJ
    have hinner : Ioo (J.lower 0) (J.upper 0) ⊆ Ioo a b :=
      Ioo_subset_Ioo (hj ⟨le_rfl, J.lower_le_upper 0⟩).1 (hj ⟨J.lower_le_upper 0, le_rfl⟩).2
    obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope G f (J.lower_lt_upper 0) (hG.mono hj)
      (fun x hx => hderiv x (hinner hx))
    have hxC : x ∈ closedCell J := ⟨hx.1.le, hx.2.le⟩
    have heq' : f x * width J = G (J.upper 0) - G (J.lower 0) :=
      (eq_div_iff (sub_pos.mpr (J.lower_lt_upper 0)).ne').mp heq
    have hbelow := hf.2.1.mono (Set.image_mono hj)
    have habove := hf.2.2.1.mono (Set.image_mono hj)
    rw [← heq']
    exact ⟨mul_le_mul_of_nonneg_right (cellInf_le hbelow hxC) (width_nonneg J),
      mul_le_mul_of_nonneg_right (le_cellSup habove hxC) (width_nonneg J)⟩
  apply le_antisymm
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨P, rfl⟩
    exact (hbounds P).1
  · rw [hf.2.2.2]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨P, rfl⟩
    exact (hbounds P).2

/-- The Darboux integral with oriented endpoints. Its value is used when the
function is Darboux integrable between the two endpoints. -/
noncomputable def orientedIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := by
  classical
  exact if a ≤ b then lowerIntegral f a b else -lowerIntegral f b a

theorem orientedIntegral_of_le (hab : a ≤ b) :
    orientedIntegral f a b = lowerIntegral f a b := by
  simp [orientedIntegral, hab]

theorem orientedIntegral_of_lt (hba : b < a) :
    orientedIntegral f a b = -lowerIntegral f b a := by
  simp [orientedIntegral, hba.not_ge]

@[simp]
theorem orientedIntegral_same (f : ℝ → ℝ) (a : ℝ) : orientedIntegral f a a = 0 := by
  rw [orientedIntegral_of_le le_rfl, (integrableOn_singleton f a).2.1]

theorem orientedIntegral_symm (f : ℝ → ℝ) (a b : ℝ) :
    orientedIntegral f b a = -orientedIntegral f a b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [orientedIntegral_of_lt hab, orientedIntegral_of_le hab.le]
  · subst b
    simp
  · rw [orientedIntegral_of_le hab.le, orientedIntegral_of_lt hab, neg_neg]

/-- The Newton–Leibniz formula for a continuous real integrand, in either orientation. -/
theorem orientedIntegral_eq_sub_of_continuousOn {G : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hG : ContinuousOn G (uIcc a b))
    (hderiv : ∀ x ∈ uIoo a b, HasDerivAt G (f x) x) :
    IntegrableOn f (min a b) (max a b) ∧ orientedIntegral f a b = G b - G a := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hf hG
    rw [uIoo_of_le hab] at hderiv
    rw [min_eq_left hab, max_eq_right hab, orientedIntegral_of_le hab]
    have hfInt := integrableOn_of_continuousOn hab hf
    exact ⟨hfInt, lowerIntegral_eq_sub_of_hasDerivAt hfInt hG hderiv⟩
  · rw [uIcc_of_ge hba] at hf hG
    rw [uIoo_of_ge hba] at hderiv
    rw [min_eq_right hba, max_eq_left hba, ← neg_neg (orientedIntegral f a b),
      ← orientedIntegral_symm f a b, orientedIntegral_of_le hba, ← neg_sub]
    have hfInt := integrableOn_of_continuousOn hba hf
    exact ⟨hfInt, congrArg Neg.neg (lowerIntegral_eq_sub_of_hasDerivAt hfInt hG hderiv)⟩

/-- On a continuous integrand, the Darboux integral agrees with Mathlib's
Lebesgue interval integral. The integrand need only be continuous on the closed interval. -/
theorem orientedIntegral_eq_intervalIntegral_of_continuousOn
    (hf : ContinuousOn f (uIcc a b)) : orientedIntegral f a b = ∫ x in a..b, f x := by
  let g (x : ℝ) : ℝ := f (projIcc (min a b) (max a b) (min_le_max) x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_restrict.mp hf).comp continuous_projIcc
  have hfg : EqOn f g (uIcc a b) := by
    intro x hx
    simp [g, projIcc_of_mem _ hx]
  let G (y : ℝ) : ℝ := ∫ x in a..y, g x
  have hG (x : ℝ) : HasDerivAt G (g x) x := (hg.integral_hasStrictDerivAt a x).hasDerivAt
  have hderiv (x : ℝ) (hx : x ∈ uIoo a b) : HasDerivAt G (f x) x := by
    rw [hfg (uIoo_subset_uIcc_self hx)]
    exact hG x
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  calc
    orientedIntegral f a b = G b - G a :=
      (orientedIntegral_eq_sub_of_continuousOn hf hGcont.continuousOn hderiv).2
    _ = _ := by
      simp only [G, intervalIntegral.integral_same, sub_zero]
      exact (intervalIntegral.integral_congr hfg).symm

end MathLibrary.Analysis.Darboux
