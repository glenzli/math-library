import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.GDelta.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Every point of a Gδ set lies in a contained zero set
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.GDeltaZeroSet

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] [T1Space X]

/-- Math Workspace anchor: h-521e8c3a8e69cb3b
Every point of a Gδ subset of a normal T1 space (in particular a compact
Hausdorff space) lies in the zero set of a continuous [0,1]-valued real
function, and that entire zero set is contained in the original Gδ set.
The Gδ set need not be closed. -/
theorem exists_zeroSet_subset_of_gdelta {S : Set X} (hS : IsGδ S) {z : X} (hz : z ∈ S) :
    ∃ g : C(X, ℝ), (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ g z = 0 ∧ g ⁻¹' {0} ⊆ S := by
  obtain ⟨U, hUo, hU⟩ := hS.eq_iInter_nat
  have hzU (n : ℕ) : z ∈ U n := Set.mem_iInter.mp (hU ▸ hz) n
  have hsep (n : ℕ) : ∃ f : C(X, ℝ), EqOn f 0 {z} ∧
      EqOn f 1 (U n)ᶜ ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    apply exists_continuous_zero_one_of_isClosed isClosed_singleton (hUo n).isClosed_compl
    simpa only [disjoint_singleton_left, mem_compl_iff, not_not] using hzU n
  choose f hfz hf1 hfI using hsep
  let w : ℕ → ℝ := fun n => (1 : ℝ) / 2 / 2 ^ n
  have hwpos (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hwsum : Summable w := summable_geometric_two' 1
  have hwtotal : ∑' n, w n = 1 := tsum_geometric_two' 1
  have hterm_nonneg (n : ℕ) (x : X) : 0 ≤ w n * f n x :=
    mul_nonneg (hwpos n).le (hfI n x).1
  have hterm_le (n : ℕ) (x : X) : w n * f n x ≤ w n :=
    mul_le_of_le_one_right (hwpos n).le (hfI n x).2
  have hterm_sum (x : X) : Summable (fun n => w n * f n x) :=
    Summable.of_nonneg_of_le (fun n => hterm_nonneg n x) (fun n => hterm_le n x) hwsum
  let g : X → ℝ := fun x => ∑' n, w n * f n x
  have hgc : Continuous g := by
    apply continuous_tsum (u := w) (fun n => (f n).continuous.const_mul (w n)) hwsum
    intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg n x)]
    exact hterm_le n x
  refine ⟨⟨g, hgc⟩, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ g x ∧ g x ≤ 1
    refine ⟨tsum_nonneg (fun n => hterm_nonneg n x), ?_⟩
    rw [← hwtotal]
    exact Summable.tsum_le_tsum (fun n => hterm_le n x) (hterm_sum x) hwsum
  · change g z = 0
    have hfz' (n : ℕ) : f n z = 0 := hfz n (mem_singleton z)
    simp [g, hfz']
  · intro x hx
    change g x = 0 at hx
    rw [hU]
    apply Set.mem_iInter.mpr
    intro n
    by_contra hnot
    have hOne : f n x = 1 := hf1 n hnot
    have hle := (hterm_sum x).le_tsum n (fun j _ => hterm_nonneg j x)
    change w n * f n x ≤ g x at hle
    rw [hOne, mul_one, hx] at hle
    exact (not_le_of_gt (hwpos n)) hle

end MathLibrary.Topology.GDeltaZeroSet
