import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Continuous.Cube
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Anisotropic.Weighted
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The anisotropic envelope, absolute summation, and the actual weighted remainder -/

open Filter Finset Set
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Separable nonnegative series over a finite tuple sum to the product of their one-axis sums. -/
theorem finite_tuple_series {d : ℕ} (u : Fin d → ℕ → ℝ)
    (nn : ∀ i n, 0 ≤ u i n) (s : ∀ i, Summable (u i)) :
    Summable (fun l : Fin d → ℕ => ∏ i, u i (l i)) ∧
      (∑' l : Fin d → ℕ, ∏ i, u i (l i)) = ∏ i, ∑' n : ℕ, u i n := by
  induction d with
  | zero =>
    letI : Unique (Fin 0 → ℕ) :=
      ⟨⟨0⟩, fun x => funext (fun i => Fin.elim0 i)⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    constructor
    · exact summable_of_hasFiniteSupport (Set.toFinite _)
    · rw [tsum_fintype]
      simp
  | succ d ih =>
    let e := Fin.insertNthEquiv (fun _ : Fin (d + 1) => ℕ) 0
    let tail : (Fin d → ℕ) → ℝ := fun l => ∏ i, u i.succ (l i)
    let product := fun p : ℕ × (Fin d → ℕ) => u 0 p.1 * tail p.2
    obtain ⟨tail_sum, tail_eq⟩ := ih (fun i => u i.succ) (fun i => nn i.succ) (fun i => s i.succ)
    have eq (p : ℕ × (Fin d → ℕ)) : (∏ i, u i ((e p) i)) = product p := by
      rw [Fin.prod_univ_succ]
      simp [product, tail, e]
    have sum_product : Summable product := by
      have prod_nn (p : ℕ × (Fin d → ℕ)) : 0 ≤ product p :=
        mul_nonneg (nn 0 p.1) (Finset.prod_nonneg (fun i _ => nn i.succ (p.2 i)))
      apply (summable_prod_of_nonneg prod_nn).mpr
      refine ⟨fun n => tail_sum.mul_left (u 0 n), ?_⟩
      change Summable (fun n : ℕ => ∑' l : Fin d → ℕ, u 0 n * tail l)
      simp_rw [tsum_mul_left]
      exact (s 0).mul_right _
    have transport : (fun l : Fin (d + 1) → ℕ => ∏ i, u i (l i)) ∘ e = product := funext eq
    refine ⟨e.summable_iff.mp (transport.symm ▸ sum_product), ?_⟩
    rw [← e.tsum_eq (fun l : Fin (d + 1) → ℕ => ∏ i, u i (l i))]
    simp_rw [eq]
    rw [sum_product.tsum_prod]
    change (∑' n : ℕ, ∑' l : Fin d → ℕ, u 0 n * tail l) = _
    simp_rw [tsum_mul_left, tsum_mul_right]
    rw [Fin.prod_univ_succ, tail_eq]

/-- The actual anisotropic decay factor in (18.1). -/
def rateEnvelope {d : ℕ} (rate : Fin d → ℝ) (level : Fin d → ℕ) : ℝ :=
  (2 : ℝ) ^ (-weightedLevel rate level)

/-- The input hypothesis uses the signed tensor blocks, with all coordinates included. -/
def AnisotropicEnvelope {d : ℕ} (rate : Fin d → ℝ) (A : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ level, |dyadicBlock level f| ≤ A * rateEnvelope rate level

/-- A real-power envelope is a product of its one-coordinate geometric factors. -/
theorem rateEnvelope_factor {d : ℕ} (rate : Fin d → ℝ) (level : Fin d → ℕ) :
    rateEnvelope rate level = ∏ i, ((2 : ℝ) ^ (-rate i)) ^ (level i) := by
  simp_rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), rateEnvelope, weightedLevel,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem rateEnvelope_summable {d : ℕ} {rate : Fin d → ℝ} (positive : ∀ i, 0 < rate i) :
    Summable (rateEnvelope rate) := by
  change Summable (fun l => rateEnvelope rate l)
  simp_rw [rateEnvelope_factor]
  apply (finite_tuple_series _ (fun i n => pow_nonneg (by positivity) n) ?_).1
  intro i
  apply summable_geometric_of_lt_one (by positivity)
  rw [← Real.rpow_zero (2 : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_neg_of_pos (positive i))

/-- Math Workspace anchor: h-a7d6903d4b960923
Under (18.1), the actual signed blocks are absolutely summable. -/
theorem anisotropic_envelope_absolutely_summable {d : ℕ} {rate : Fin d → ℝ}
    (positive : ∀ i, 0 < rate i) {A : ℝ} {f : (Fin d → ℝ) → ℝ}
    (envelope : AnisotropicEnvelope rate A f) :
    Summable (fun l : Fin d → ℕ => |dyadicBlock l f|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) envelope
    ((rateEnvelope_summable positive).mul_left A)

/-- Math Workspace anchor: h-a7d6903d4b960923
On continuous inputs the sum of the absolutely convergent block series is the original integral. -/
theorem anisotropic_envelope_hasSum {d : ℕ} {rate : Fin d → ℝ}
    (positive : ∀ i, 0 < rate i) {A : ℝ} {f : (Fin d → ℝ) → ℝ}
    (cont : ContinuousOn f (unitCube d)) (envelope : AnisotropicEnvelope rate A f) :
    HasSum (fun l : Fin d → ℕ => dyadicBlock l f) (cubeIntegral f) := by
  let box := fun K : ℕ => Fintype.piFinset (fun _ : Fin d => range (K + 1))
  have grows : Tendsto box atTop atTop := by
    apply tendsto_atTop.2
    intro finite
    filter_upwards [eventually_ge_atTop (finite.sup totalLevel)] with K hK
    intro level member
    apply Fintype.mem_piFinset.mpr
    intro i
    have one := Finset.single_le_sum (fun j _ => Nat.zero_le (level j)) (mem_univ i)
    exact mem_range.mpr (Nat.lt_succ_of_le ((one.trans (Finset.le_sup member)).trans hK))
  have sums : Tendsto (fun K => ∑ l ∈ box K, dyadicBlock l f) atTop (𝓝 (cubeIntegral f)) := by
    simpa only [box, tensor_rectangular_telescope] using tensorTrapezoid_tendsto_continuous cont
  exact hasSum_of_subseq_of_summable
    (by simpa only [Real.norm_eq_abs] using anisotropic_envelope_absolutely_summable positive envelope)
    grows sums

/-- The nonnegative envelope for the actual excluded levels. -/
def weightedTail {d : ℕ} (rate : Fin d → ℝ) (L : ℝ) (level : Fin d → ℕ) : ℝ :=
  if L < weightedLevel (smoothnessWeight rate) level then rateEnvelope rate level else 0

theorem weightedTail_summable {d : ℕ} {rate : Fin d → ℝ} (positive : ∀ i, 0 < rate i) (L : ℝ) :
    Summable (weightedTail rate L) := by
  apply Summable.of_nonneg_of_le (fun l => by unfold weightedTail rateEnvelope; split_ifs <;> positivity)
    _ (rateEnvelope_summable positive)
  intro l
  unfold weightedTail rateEnvelope
  split_ifs
  · exact le_rfl
  · positivity

/-- Math Workspace anchor: h-a7d6903d4b960923
The weighted rule's actual error is bounded by the excluded anisotropic envelope. -/
theorem weightedRule_error_envelope {d : ℕ} {rate : Fin d → ℝ}
    (positive : ∀ i, 0 < rate i) {A : ℝ} {f : (Fin d → ℝ) → ℝ}
    (cont : ContinuousOn f (unitCube d)) (envelope : AnisotropicEnvelope rate A f) (L : ℝ) :
    |cubeIntegral f - weightedRule rate L f| ≤ A * ∑' l, weightedTail rate L l := by
  classical
  let cut := weightedIndices (smoothnessWeight rate) L
  let term := fun l : Fin d → ℕ => dyadicBlock l f
  let tail := (↑cut : Set (Fin d → ℕ))ᶜ.indicator term
  have wpos (i : Fin d) : 0 < smoothnessWeight rate i := by
    unfold smoothnessWeight
    linarith [positive i]
  have summable := (anisotropic_envelope_hasSum positive cont envelope).summable
  have sum := (anisotropic_envelope_hasSum positive cont envelope).tsum_eq
  have tail_bound (l : Fin d → ℕ) : ‖tail l‖ ≤ A * weightedTail rate L l := by
    by_cases h : l ∈ cut
    · have lo := (weightedIndices_mem wpos).mp h
      simp [tail, h, weightedTail, not_lt_of_ge lo]
    · have hi : L < weightedLevel (smoothnessWeight rate) l :=
        lt_of_not_ge (fun z => h ((weightedIndices_mem wpos).mpr z))
      simpa [tail, h, weightedTail, hi, Real.norm_eq_abs, term] using envelope l
  have main : cubeIntegral f - weightedRule rate L f = ∑' l, tail l := by
    have combine := (summable.sum_add_tsum_compl (s := cut)).trans sum
    rw [_root_.tsum_subtype (↑cut : Set (Fin d → ℕ))ᶜ term] at combine
    change (∑ l ∈ cut, term l) + ∑' l, tail l = cubeIntegral f at combine
    unfold weightedRule
    change cubeIntegral f - ∑ l ∈ cut, term l = _
    linarith
  rw [main, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((weightedTail_summable positive L).mul_left A).hasSum tail_bound

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
