import MathLibrary.Analysis.RectangularRiemannFubini
import Mathlib.Topology.Instances.Irrational

/-!
# Examples of planar Darboux integrability and Jordan area

For rational pairs, closures and extrema are taken in the closed unit square.
The square-root graph example computes the width times the height of the
rectangles and then enlarges them to get an open cover.
-/

namespace MathLibrary.Analysis.RectangularDarboux

open Set MeasureTheory
open scoped BigOperators
open MathLibrary.Analysis.Darboux (Cell Partition closedCell width)

private def rationals : Set ℝ := range (fun q : ℚ => (q : ℝ))

def rationalPairs : Set (ℝ × ℝ) := rationals ×ˢ rationals

noncomputable def rationalPairIndicator : ℝ × ℝ → ℝ :=
  rationalPairs.indicator (fun _ => 1)

private theorem rationalPairIndicator_bounds (p : ℝ × ℝ) :
    rationalPairIndicator p ∈ Icc (0 : ℝ) 1 := by
  by_cases hp : p ∈ rationalPairs <;> simp [rationalPairIndicator, hp]

/-- Every closed grid cell contains a point of each indicator value. -/
theorem rationalPairIndicator_cell_values (I J : Cell) :
    0 ∈ rationalPairIndicator '' (closedCell I ×ˢ closedCell J) ∧
      1 ∈ rationalPairIndicator '' (closedCell I ×ˢ closedCell J) := by
  obtain ⟨qx, hqx₁, hqx₂⟩ := exists_rat_btwn (I.lower_lt_upper 0)
  obtain ⟨qy, hqy₁, hqy₂⟩ := exists_rat_btwn (J.lower_lt_upper 0)
  obtain ⟨x, hx, hx₁, hx₂⟩ := exists_irrational_btwn (I.lower_lt_upper 0)
  have hy : (qy : ℝ) ∈ closedCell J := ⟨hqy₁.le, hqy₂.le⟩
  have hq : ((qx : ℝ), (qy : ℝ)) ∈ rationalPairs := ⟨⟨qx, rfl⟩, ⟨qy, rfl⟩⟩
  have hnq : (x, (qy : ℝ)) ∉ rationalPairs := fun hp => hx hp.1
  exact ⟨⟨(x, qy), ⟨⟨hx₁.le, hx₂.le⟩, hy⟩, by simp [rationalPairIndicator, hnq]⟩,
    ⟨(qx, qy), ⟨⟨hqx₁.le, hqx₂.le⟩, hy⟩, by simp [rationalPairIndicator, hq]⟩⟩

theorem rationalPairIndicator_cell_extrema (I J : Cell) :
    rectCellInf rationalPairIndicator I J = 0 ∧ rectCellSup rationalPairIndicator I J = 1 := by
  obtain ⟨hzero, hone⟩ := rationalPairIndicator_cell_values I J
  let E := rationalPairIndicator '' (closedCell I ×ˢ closedCell J)
  have hlo : ∀ t ∈ E, 0 ≤ t := by
    rintro _ ⟨p, _, rfl⟩
    exact (rationalPairIndicator_bounds p).1
  have hhi : ∀ t ∈ E, t ≤ 1 := by
    rintro _ ⟨p, _, rfl⟩
    exact (rationalPairIndicator_bounds p).2
  exact ⟨le_antisymm (csInf_le ⟨0, hlo⟩ hzero) (le_csInf ⟨0, hzero⟩ hlo),
    le_antisymm (csSup_le ⟨1, hone⟩ hhi) (le_csSup ⟨1, hhi⟩ hone)⟩

/-- On every unit-square grid, the lower sum is zero and the upper sum is one. -/
theorem rationalPairIndicator_grid_sums (P Q : Partition 0 1) :
    lowerSum rationalPairIndicator P Q = 0 ∧ upperSum rationalPairIndicator P Q = 1 := by
  constructor
  · change (∑ I ∈ P.cells, (∑ J ∈ Q.cells, rectCellInf rationalPairIndicator I J * width J) *
      width I) = 0
    simp only [(rationalPairIndicator_cell_extrema _ _).1, zero_mul, Finset.sum_const_zero]
  · change (∑ I ∈ P.cells, (∑ J ∈ Q.cells, rectCellSup rationalPairIndicator I J * width J) *
      width I) = 1
    simp only [(rationalPairIndicator_cell_extrema _ _).2, one_mul, Q.sum_width, P.sum_width, sub_zero]

theorem not_integrableOn_rationalPairIndicator :
    ¬ IntegrableOn rationalPairIndicator 0 1 0 1 := by
  intro hf
  obtain ⟨P, Q, hgap⟩ :=
    (integrableOn_iff_exists_grid hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1).mp hf 1 zero_lt_one
  obtain ⟨hL, hU⟩ := rationalPairIndicator_grid_sums P Q
  rw [hL, hU, sub_zero] at hgap
  exact (lt_irrefl 1) hgap

def rationalUnitSquarePoints : Set (ℝ × ℝ) := rectangle 0 1 0 1 ∩ rationalPairs

/-- The countable set of rational pairs in the unit square has the entire
closed square as its frontier. The frontier therefore fails the finite
open-rectangle cover criterion for Jordan area zero. -/
theorem rationalUnitSquarePoints_frontier :
    rationalUnitSquarePoints.Countable ∧
      frontier rationalUnitSquarePoints = rectangle 0 1 0 1 ∧
        ¬ HasJordanZeroArea (frontier rationalUnitSquarePoints) := by
  have hCount : rationals.Countable := countable_range _
  have hRat : Dense rationals := Rat.isDenseEmbedding_coe_real.dense
  have hRect : IsClosed (rectangle 0 1 0 1) := isClosed_Icc.prod isClosed_Icc
  let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hSub : U ∩ rationalPairs ⊆ rationalUnitSquarePoints :=
    inter_subset_inter (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) Subset.rfl
  have hClosure : closure rationalUnitSquarePoints = rectangle 0 1 0 1 := by
    refine Subset.antisymm (closure_minimal inter_subset_left hRect) ?_
    have hInside : U ⊆ closure rationalUnitSquarePoints :=
      ((hRat.prod hRat).open_subset_closure_inter hU).trans (closure_mono hSub)
    have hCloseU : closure U = rectangle 0 1 0 1 := by
      simp only [U, closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1), rectangle]
    exact hCloseU ▸ closure_minimal hInside isClosed_closure
  have hDenseCompl : Dense rationalUnitSquarePointsᶜ := by
    apply (dense_irrational.prod dense_univ).mono
    exact fun _ hp hq => hp.1 hq.2.1
  have hFrontier : frontier rationalUnitSquarePoints = rectangle 0 1 0 1 := by
    rw [frontier, interior_eq_empty_iff_dense_compl.mpr hDenseCompl, diff_empty, hClosure]
  refine ⟨(hCount.prod hCount).mono inter_subset_right, hFrontier, ?_⟩
  rw [hFrontier]
  intro hNull
  have hVolume : volume (rectangle 0 1 0 1) = 1 := by
    rw [rectangle, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  exact one_ne_zero (hVolume.symm.trans hNull.volume_eq_zero)

def sqrtUnitGraph : Set (ℝ × ℝ) :=
  (fun x : ℝ => (x, Real.sqrt x)) '' Icc 0 1

private theorem exists_uniform_cell {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ i : Fin n, (i.val : ℝ) / n ≤ x ∧ x ≤ ((i.val + 1 : ℕ) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hx.2.lt_or_eq with hlt | heq
  · let k := ⌊x * (n : ℝ)⌋₊
    have hz : 0 ≤ x * (n : ℝ) := mul_nonneg hx.1 hnR.le
    have hk : k < n := (Nat.floor_lt hz).mpr (by simpa using mul_lt_mul_of_pos_right hlt hnR)
    refine ⟨⟨k, hk⟩, (div_le_iff₀ hnR).mpr (Nat.floor_le hz), (le_div_iff₀ hnR).mpr ?_⟩
    simpa only [k, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (x * (n : ℝ))).le
  · subst x
    refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, (div_le_iff₀ hnR).mpr ?_, ?_⟩
    · simp only [one_mul]
      exact_mod_cast Nat.sub_le n 1
    · change (1 : ℝ) ≤ ((n - 1 + 1 : ℕ) : ℝ) / n
      rw [Nat.sub_add_cancel hn, div_self hnR.ne']

private theorem uniform_cell_width (n i : ℕ) :
    ((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n = 1 / n := by
  rw [← sub_div, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private theorem sqrt_heights_sum {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, (Real.sqrt (((i.val + 1 : ℕ) : ℝ) / n) -
      Real.sqrt ((i.val : ℝ) / n))) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let height (i : ℕ) := Real.sqrt ((i : ℝ) / n)
  change (∑ i : Fin n, (height (i.val + 1) - height i.val)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun i => height (i + 1) - height i) n,
    Finset.sum_range_sub height n]
  simp [height, hnR]

/-- The uniform closed covering rectangles have total area exactly (1/n). -/
theorem sqrtUnitGraph_closed_uniform_cover {n : ℕ} (hn : 0 < n) :
    let node (i : ℕ) : ℝ := (i : ℝ) / n
    sqrtUnitGraph ⊆ ⋃ i : Fin n, Icc (node i.val) (node (i.val + 1)) ×ˢ
      Icc (Real.sqrt (node i.val)) (Real.sqrt (node (i.val + 1))) ∧
    (∑ i : Fin n, (node (i.val + 1) - node i.val) *
      (Real.sqrt (node (i.val + 1)) - Real.sqrt (node i.val))) = 1 / (n : ℝ) := by
  dsimp only
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hL, hU⟩ := exists_uniform_cell hn hx
    exact mem_iUnion.mpr ⟨i, ⟨⟨hL, hU⟩, ⟨Real.sqrt_le_sqrt hL, Real.sqrt_le_sqrt hU⟩⟩⟩
  · simp_rw [uniform_cell_width]
    rw [← Finset.mul_sum, sqrt_heights_sum hn, mul_one]

/-- Enlarging each side by (1/(8n)) gives (n) open rectangles with
total area (25/(16n)), in particular smaller than (2/n). -/
theorem sqrtUnitGraph_open_uniform_cover {n : ℕ} (hn : 0 < n) :
    ∃ (a b c d : Fin n → ℝ), (∀ i, a i < b i ∧ c i < d i) ∧
      sqrtUnitGraph ⊆ ⋃ i, Ioo (a i) (b i) ×ˢ Ioo (c i) (d i) ∧
      (∑ i, (b i - a i) * (d i - c i)) < 2 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let node (i : ℕ) : ℝ := (i : ℝ) / n
  let r : ℝ := 1 / (8 * (n : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  let a (i : Fin n) := node i.val - r
  let b (i : Fin n) := node (i.val + 1) + r
  let c (i : Fin n) := Real.sqrt (node i.val) - r
  let d (i : Fin n) := Real.sqrt (node (i.val + 1)) + r
  refine ⟨a, b, c, d, ?_, ?_, ?_⟩
  · intro i
    have hNode : node i.val ≤ node (i.val + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) hnR.le
    have hSqrt := Real.sqrt_le_sqrt hNode
    dsimp only [a, b, c, d]
    constructor <;> linarith
  · intro p hp
    obtain ⟨i, hpI⟩ := mem_iUnion.mp ((sqrtUnitGraph_closed_uniform_cover hn).1 hp)
    refine mem_iUnion.mpr ⟨i, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · exact (sub_lt_self _ hr).trans_le hpI.1.1
    · exact hpI.1.2.trans_lt (lt_add_of_pos_right _ hr)
    · exact (sub_lt_self _ hr).trans_le hpI.2.1
    · exact hpI.2.2.trans_lt (lt_add_of_pos_right _ hr)
  · have hWidth (i : Fin n) : b i - a i = 1 / (n : ℝ) + 2 * r := by
      calc
        b i - a i = node (i.val + 1) - node i.val + 2 * r := by dsimp only [a, b]; ring
        _ = 1 / (n : ℝ) + 2 * r := by rw [show node (i.val + 1) - node i.val = _ from
          uniform_cell_width n i.val]
    have hHeight : (∑ i, (d i - c i)) = 1 + (n : ℝ) * (2 * r) := by
      calc
        (∑ i, (d i - c i)) =
            (∑ i : Fin n, (Real.sqrt (node (i.val + 1)) - Real.sqrt (node i.val))) +
              ∑ _i : Fin n, 2 * r := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [d, c]; ring
        _ = 1 + (n : ℝ) * (2 * r) := by
          rw [show (∑ i : Fin n, (Real.sqrt (node (i.val + 1)) -
            Real.sqrt (node i.val))) = 1 from sqrt_heights_sum hn]
          simp [nsmul_eq_mul]
    calc
      (∑ i, (b i - a i) * (d i - c i)) = (1 / (n : ℝ) + 2 * r) * (1 + (n : ℝ) * (2 * r)) := by
        simp_rw [hWidth]
        rw [← Finset.mul_sum, hHeight]
      _ = (25 / 16 : ℝ) / n := by dsimp [r]; field_simp; ring
      _ < 2 / (n : ℝ) := (div_lt_div_iff_of_pos_right hnR).mpr (by norm_num)

theorem sqrtUnitGraph_jordan_zero_area : HasJordanZeroArea sqrtUnitGraph := by
  have hK : IsCompact sqrtUnitGraph :=
    isCompact_Icc.image (continuous_id.prodMk Real.continuous_sqrt)
  refine ⟨hK.isBounded, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hnR : (0 : ℝ) < n := (div_pos (by norm_num) hε).trans hn
  have hnPos : 0 < n := by exact_mod_cast hnR
  have hSmall : 2 / (n : ℝ) < ε := (div_lt_iff₀ hnR).mpr (by
    have h := (div_lt_iff₀ hε).mp hn
    simpa [mul_comm] using h)
  obtain ⟨a, b, c, d, hPos, hCover, hArea⟩ := sqrtUnitGraph_open_uniform_cover hnPos
  exact ⟨n, a, b, c, d, hPos, hCover, hArea.trans hSmall⟩

end MathLibrary.Analysis.RectangularDarboux
