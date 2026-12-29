import MathLibrary.GeometricMeasureTheory.BrunnMinkowskiLineExamples.IntervalStepMass
import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerGrid.GridStepFunctions
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Topology.Constructions

open Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

/-- The open coordinate box with the specified physical endpoints. -/
def open_coordinate_box {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun i => Ioo (a i) (b i))

theorem mem_open_coordinate_box {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ open_coordinate_box a b ↔ ∀ i, x i ∈ Ioo (a i) (b i) := by
  simp [open_coordinate_box]

theorem isOpen_open_coordinate_box {d : ℕ} (a b : Fin d → ℝ) : IsOpen (open_coordinate_box a b) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- A finite family of genuine open coordinate boxes, with the empty family permitted. -/
def FiniteOpenBoxUnion {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∃ F : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
    (∀ q ∈ F, ∀ i, q.1 i < q.2 i) ∧ S = ⋃ q ∈ F, open_coordinate_box q.1 q.2

theorem FiniteOpenBoxUnion.empty (d : ℕ) : FiniteOpenBoxUnion (∅ : Set (Fin d → ℝ)) :=
  ⟨∅, by simp, by simp⟩

theorem FiniteOpenBoxUnion.single_box {d : ℕ} {a b : Fin d → ℝ} (h : ∀ i, a i < b i) :
    FiniteOpenBoxUnion (open_coordinate_box a b) := by
  refine ⟨{(a, b)}, ?_, by simp⟩
  rintro p hp i
  rw [Finset.mem_singleton.mp hp]
  exact h i

theorem FiniteOpenBoxUnion.isOpen {d : ℕ} {S : Set (Fin d → ℝ)} (hS : FiniteOpenBoxUnion S) :
    IsOpen S := by
  obtain ⟨F, _, rfl⟩ := hS
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_open_coordinate_box q.1 q.2

/-- The endpoints of the component boxes give an actual finite grid, retaining values at its cuts. -/
theorem FiniteOpenBoxUnion.euclideanGridStep_indicator {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : FiniteOpenBoxUnion S) : EuclideanGridStep (S.indicator (fun _ => (1 : ℝ))) := by
  classical
  obtain ⟨F, _, rfl⟩ := hS
  let S : Set (Fin d → ℝ) := ⋃ q ∈ F, open_coordinate_box q.1 q.2
  let C (i : Fin d) : Finset ℝ := F.biUnion fun q => {q.1 i, q.2 i}
  let cuts : Finset ℝ := Finset.univ.biUnion C
  let R : ℝ := ∑ c ∈ cuts, |c|
  have hEnds (q : (Fin d → ℝ) × (Fin d → ℝ)) (hq : q ∈ F) (i : Fin d) :
      q.1 i ∈ C i ∧ q.2 i ∈ C i :=
    ⟨Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩, Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩⟩
  have hBound (i : Fin d) (c : ℝ) (hc : c ∈ C i) : |c| ≤ R :=
    Finset.single_le_sum (f := fun b : ℝ => |b|) (fun a _ => abs_nonneg a)
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact indicator_nonneg fun _ _ => zero_le_one
  · refine ⟨1, fun x => ?_⟩
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact zero_le_one
  · refine ⟨R, Finset.sum_nonneg (fun a _ => abs_nonneg a), fun x hx => ?_⟩
    apply indicator_of_notMem
    intro hIn
    obtain ⟨i, hi⟩ := hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hIn
    obtain ⟨hqF, hxq⟩ := mem_iUnion.mp hq
    have hcoord := mem_open_coordinate_box.mp hxq i
    have he := hEnds q hqF i
    exact hi ⟨by linarith [hBound i _ he.1, neg_abs_le (q.1 i), hcoord.1],
      by linarith [hBound i _ he.2, le_abs_self (q.2 i), hcoord.2]⟩
  · refine ⟨C, fun x y hxy => ?_⟩
    have hIn : x ∈ S ↔ y ∈ S := by
      simp only [S, mem_iUnion]
      apply exists_congr
      intro q
      apply exists_congr
      intro hq
      simp only [mem_open_coordinate_box, mem_Ioo]
      apply forall_congr'
      intro i
      exact and_congr (hxy i _ (hEnds q hq i).1).2 (hxy i _ (hEnds q hq i).2).1
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (hIn.mp hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hIn.mpr hx)]

/-- A point in the actual set sum is witnessed by two physical points. -/
theorem mem_weighted_minkowski_add {d : ℕ} {S T : Set (Fin d → ℝ)} {t : ℝ} {z : Fin d → ℝ} :
    z ∈ (1 - t) • S + t • T ↔ ∃ x ∈ S, ∃ y ∈ T, (1 - t) • x + t • y = z := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

/-- For genuine boxes, each real coordinate can be split independently between the two sets. -/
theorem open_coordinate_box_weighted_minkowski_add {d : ℕ} {a b c e : Fin d → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hab : ∀ i, a i < b i) (hce : ∀ i, c i < e i) :
    (1 - t) • open_coordinate_box a b + t • open_coordinate_box c e =
      open_coordinate_box ((1 - t) • a + t • c) ((1 - t) • b + t • e) := by
  classical
  ext z
  rw [mem_weighted_minkowski_add, mem_open_coordinate_box]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ i
    have hi : line_mass_mix t (x i) (y i) ∈ image2 (line_mass_mix t) (Ioo (a i) (b i)) (Ioo (c i) (e i)) :=
      ⟨x i, mem_open_coordinate_box.mp hx i, y i, mem_open_coordinate_box.mp hy i, rfl⟩
    rw [line_mass_mix_intervals ht (hab i) (hce i)] at hi
    exact hi
  · intro hz
    have hPairs (i : Fin d) :
        ∃ x ∈ Ioo (a i) (b i), ∃ y ∈ Ioo (c i) (e i), line_mass_mix t x y = z i := by
      change z i ∈ image2 (line_mass_mix t) (Ioo (a i) (b i)) (Ioo (c i) (e i))
      rw [line_mass_mix_intervals ht (hab i) (hce i)]
      exact hz i
    choose x hx y hy hxy using hPairs
    exact ⟨x, mem_open_coordinate_box.mpr hx, y, mem_open_coordinate_box.mpr hy, funext hxy⟩

/-- The weighted Minkowski sum is a finite union of boxes with explicit strict endpoints. -/
theorem FiniteOpenBoxUnion.weighted_minkowski_add {d : ℕ} {S T : Set (Fin d → ℝ)}
    (hS : FiniteOpenBoxUnion S) (hT : FiniteOpenBoxUnion T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    FiniteOpenBoxUnion ((1 - t) • S + t • T) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hS
  obtain ⟨G, hG, rfl⟩ := hT
  let box (p : ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ))) :=
    ((1 - t) • p.1.1 + t • p.2.1, (1 - t) • p.1.2 + t • p.2.2)
  refine ⟨(F ×ˢ G).image box, ?_, ?_⟩
  · intro q hq i
    obtain ⟨⟨p, p'⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpF, hpG⟩ := Finset.mem_product.mp hp
    exact add_lt_add (mul_lt_mul_of_pos_left (hF p hpF i) (sub_pos.mpr ht.2))
      (mul_lt_mul_of_pos_left (hG p' hpG i) ht.1)
  · ext z
    rw [mem_weighted_minkowski_add]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x, ⟨p, hpF, hx⟩, y, ⟨p', hpG, hy⟩, rfl⟩
      have hPair : (1 - t) • x + t • y ∈ (1 - t) • open_coordinate_box p.1 p.2 +
          t • open_coordinate_box p'.1 p'.2 := mem_weighted_minkowski_add.mpr ⟨x, hx, y, hy, rfl⟩
      rw [open_coordinate_box_weighted_minkowski_add ht (hF p hpF) (hG p' hpG)] at hPair
      exact ⟨box (p, p'), Finset.mem_image.mpr ⟨(p, p'), Finset.mem_product.mpr ⟨hpF, hpG⟩, rfl⟩, hPair⟩
    · rintro ⟨q, hq, hz⟩
      obtain ⟨⟨p, p'⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpF, hpG⟩ := Finset.mem_product.mp hp
      have hPair : z ∈ (1 - t) • open_coordinate_box p.1 p.2 + t • open_coordinate_box p'.1 p'.2 := by
        rw [open_coordinate_box_weighted_minkowski_add ht (hF p hpF) (hG p' hpG)]
        exact hz
      obtain ⟨x, hx, y, hy, hxy⟩ := mem_weighted_minkowski_add.mp hPair
      exact ⟨x, ⟨p, hpF, hx⟩, y, ⟨p', hpG, hy⟩, hxy⟩

/-- The three actual indicators satisfy the pointwise condition, including on box boundaries. -/
theorem weighted_minkowski_indicator_dominates {d : ℕ} {S T : Set (Fin d → ℝ)} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (x y : Fin d → ℝ) :
    (S.indicator (fun _ => (1 : ℝ)) x) ^ (1 - t) * (T.indicator (fun _ => (1 : ℝ)) y) ^ t ≤
      ((1 - t) • S + t • T).indicator (fun _ => (1 : ℝ)) ((1 - t) • x + t • y) := by
  have hNonneg : 0 ≤ ((1 - t) • S + t • T).indicator (fun _ => (1 : ℝ)) ((1 - t) • x + t • y) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ T
    · have hz : (1 - t) • x + t • y ∈ (1 - t) • S + t • T :=
        mem_weighted_minkowski_add.mpr ⟨x, hx, y, hy, rfl⟩
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz, Real.one_rpow, Real.one_rpow, one_mul]
    · rw [indicator_of_notMem hy, Real.zero_rpow ht.1.ne', mul_zero]
      exact hNonneg
  · rw [indicator_of_notMem hx, Real.zero_rpow (sub_pos.mpr ht.2).ne', zero_mul]
    exact hNonneg

end MathLibrary.GeometricMeasureTheory
