import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Whitney functions on compact metric hyperspaces
-/

open Set Filter Topology Metric TopologicalSpace

namespace MathLibrary.Topology.WhitneyHyperspace

variable {X : Type*} [MetricSpace X]

private theorem exists_maxDist (p : X) (A : NonemptyCompacts X) :
    ∃ x ∈ (A : Set X), ∀ y ∈ (A : Set X), dist p y ≤ dist p x :=
  A.isCompact.exists_isMaxOn A.nonempty (continuous_const.dist continuous_id).continuousOn

private noncomputable def maxDist (p : X) (A : NonemptyCompacts X) : ℝ :=
  dist p (Classical.choose (exists_maxDist p A))

private theorem maxDist_spec (p : X) (A : NonemptyCompacts X) :
    ∃ x ∈ (A : Set X), maxDist p A = dist p x ∧
      ∀ y ∈ (A : Set X), dist p y ≤ maxDist p A := by
  obtain ⟨hx, hmax⟩ := Classical.choose_spec (exists_maxDist p A)
  exact ⟨_, hx, rfl, hmax⟩

private theorem dist_le_maxDist (p : X) (A : NonemptyCompacts X) {x : X}
    (hx : x ∈ (A : Set X)) : dist p x ≤ maxDist p A := by
  obtain ⟨a, ha, hmax, h⟩ := maxDist_spec p A
  exact h x hx

/-- Oscillation of the distance from a fixed point on a nonempty compact set. -/
private noncomputable def oscillation (p : X) (A : NonemptyCompacts X) : ℝ :=
  maxDist p A - infDist p (A : Set X)

private theorem oscillation_nonneg (p : X) (A : NonemptyCompacts X) :
    0 ≤ oscillation p A := by
  obtain ⟨a, ha, hmax, _⟩ := maxDist_spec p A
  unfold oscillation
  rw [hmax]
  exact sub_nonneg.mpr (infDist_le_dist_of_mem ha)

private theorem oscillation_le_diam [CompactSpace X] (p : X) (A : NonemptyCompacts X) :
    oscillation p A ≤ diam (univ : Set X) := by
  obtain ⟨a, ha, hmax, _⟩ := maxDist_spec p A
  obtain ⟨b, hb, hmin⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty p
  unfold oscillation
  rw [hmax, hmin]
  have ht := dist_triangle p b a
  have hd := dist_le_diam_of_mem (isCompact_univ : IsCompact (univ : Set X)).isBounded
    (mem_univ b) (mem_univ a)
  linarith

private theorem hausdorff_finite (A B : NonemptyCompacts X) :
    hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
    A.isCompact.isBounded B.isCompact.isBounded

private theorem maxDist_le_add (p : X) (A B : NonemptyCompacts X) :
    maxDist p A ≤ maxDist p B + dist A B := by
  obtain ⟨a, ha, hmax, _⟩ := maxDist_spec p A
  obtain ⟨b, hb, hmin⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
  have hab := infDist_le_hausdorffDist_of_mem ha (hausdorff_finite A B)
  rw [hmin, ← NonemptyCompacts.dist_eq] at hab
  have hpb := dist_le_maxDist p B hb
  have ht := dist_triangle p b a
  rw [dist_comm b a] at ht
  linarith

private theorem oscillation_le_add (p : X) (A B : NonemptyCompacts X) :
    oscillation p A ≤ oscillation p B + 2 * dist A B := by
  have hmax := maxDist_le_add p A B
  have hmin := infDist_le_infDist_add_hausdorffDist (x := p) (hausdorff_finite A B)
  rw [← NonemptyCompacts.dist_eq] at hmin
  unfold oscillation
  linarith

private theorem maxDist_mono (p : X) {A B : NonemptyCompacts X}
    (hAB : (A : Set X) ⊆ (B : Set X)) : maxDist p A ≤ maxDist p B := by
  obtain ⟨a, ha, hmax, _⟩ := maxDist_spec p A
  rw [hmax]
  exact dist_le_maxDist p B (hAB ha)

private theorem minDist_anti (p : X) {A B : NonemptyCompacts X}
    (hAB : (A : Set X) ⊆ (B : Set X)) : infDist p (B : Set X) ≤ infDist p (A : Set X) := by
  obtain ⟨a, ha, hmin⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty p
  rw [hmin]
  exact infDist_le_dist_of_mem (hAB ha)

private theorem oscillation_mono (p : X) {A B : NonemptyCompacts X}
    (hAB : (A : Set X) ⊆ (B : Set X)) :
    oscillation p A ≤ oscillation p B :=
  sub_le_sub (maxDist_mono p hAB) (minDist_anti p hAB)

private theorem oscillation_singleton (p x : X) :
    oscillation p ({x} : NonemptyCompacts X) = 0 := by
  obtain ⟨a, ha, hmax, _⟩ := maxDist_spec p ({x} : NonemptyCompacts X)
  rw [NonemptyCompacts.coe_singleton, Set.mem_singleton_iff] at ha
  rw [oscillation, hmax, ha, NonemptyCompacts.coe_singleton, infDist_singleton, sub_self]

private theorem exists_strict_oscillation (p : ℕ → X) (hp : DenseRange p)
    {A B : NonemptyCompacts X} (hAB : (A : Set X) ⊂ (B : Set X)) :
    ∃ n, oscillation (p n) A < oscillation (p n) B := by
  obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hAB
  let δ := infDist b (A : Set X)
  have hδ : 0 < δ := (A.isCompact.isClosed.notMem_iff_infDist_pos A.nonempty).mp hbA
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hp b (δ / 3) (by positivity)
  have hminA : δ ≤ infDist (p n) (A : Set X) + dist b (p n) :=
    infDist_le_infDist_add_dist
  have hminB := infDist_le_dist_of_mem (x := p n) hbB
  rw [dist_comm (p n) b] at hminB
  have hm := maxDist_mono (p n) hAB.le
  refine ⟨n, ?_⟩
  unfold oscillation
  linarith

private noncomputable def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n+1)

private theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

private theorem summable_weight : Summable weight := by
  simpa only [weight, pow_succ] using
    (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).mul_right (1/2 : ℝ)

private theorem tsum_weight : ∑' n, weight n = 1 := by
  simp only [weight, pow_succ, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem summable_oscillation [CompactSpace X] (p : ℕ → X) (A : NonemptyCompacts X) :
    Summable (fun n => weight n * oscillation (p n) A) := by
  apply Summable.of_nonneg_of_le (f := fun n => weight n * diam (univ : Set X))
  · intro n
    exact mul_nonneg (weight_pos n).le (oscillation_nonneg (p n) A)
  · intro n
    exact mul_le_mul_of_nonneg_left (oscillation_le_diam (p n) A) (weight_pos n).le
  · exact summable_weight.mul_right _

/-- Math Workspace anchor: h-d3c6183df3846f08
Every nonempty compact metric space has a nonnegative 2-Lipschitz Whitney
function on its Hausdorff hyperspace, vanishing on singletons and strictly
increasing under proper inclusion. -/
theorem exists_whitney [CompactSpace X] [Nonempty X] :
    ∃ μ : NonemptyCompacts X → ℝ,
      LipschitzWith 2 μ ∧ (∀ A, 0 ≤ μ A) ∧
      (∀ x, μ ({x} : NonemptyCompacts X) = 0) ∧
      (∀ A B : NonemptyCompacts X, (A : Set X) ⊂ (B : Set X) → μ A < μ B) := by
  obtain ⟨p, hp⟩ := exists_dense_seq X
  let μ : NonemptyCompacts X → ℝ := fun A => ∑' n, weight n * oscillation (p n) A
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · have hle (A B : NonemptyCompacts X) : μ A ≤ μ B + 2 * dist A B := by
      have hsB := summable_oscillation p B
      have hsw := summable_weight.mul_right (2 * dist A B)
      calc
        μ A ≤ ∑' n, (weight n * oscillation (p n) B + weight n * (2 * dist A B)) := by
          apply Summable.tsum_le_tsum _ (summable_oscillation p A) (hsB.add hsw)
          intro n
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (oscillation_le_add (p n) A B) (weight_pos n).le
        _ = μ B + 2 * dist A B := by
          rw [hsB.tsum_add hsw, tsum_mul_right, tsum_weight, one_mul]
    apply LipschitzWith.of_dist_le_mul
    intro A B
    have h₁ := hle A B
    have h₂ := hle B A
    rw [dist_comm B A] at h₂
    rw [Real.dist_eq, abs_le]
    norm_num
    constructor <;> linarith
  · intro A
    exact tsum_nonneg fun n => mul_nonneg (weight_pos n).le (oscillation_nonneg (p n) A)
  · intro x
    simp [μ, oscillation_singleton]
  · intro A B hAB
    obtain ⟨n, hn⟩ := exists_strict_oscillation p hp hAB
    apply Summable.tsum_lt_tsum (i := n) _ _ (summable_oscillation p A) (summable_oscillation p B)
    · intro i
      exact mul_le_mul_of_nonneg_left (oscillation_mono (p i) hAB.le) (weight_pos i).le
    · exact mul_lt_mul_of_pos_left hn (weight_pos n)

end MathLibrary.Topology.WhitneyHyperspace
