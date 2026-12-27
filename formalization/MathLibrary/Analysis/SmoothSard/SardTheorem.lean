import MathLibrary.Analysis.SmoothSard.SardCriticalDecomposition
import MathLibrary.Analysis.SmoothSard.SardFlatStratum
import MathLibrary.Analysis.SmoothSard.SardPositiveRankEuclidean

namespace MathLibrary.Analysis.SmoothSard

open Set MeasureTheory
open scoped ContDiff ENat Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem volume_critical_image_succ (m : ℕ) :
    ∀ (n : ℕ) (U : Set Space[m]) (f : Space[m] → Space[n + 1]),
      IsOpen U → ContDiffOn ℝ ∞ f U → volume (f '' sardCriticalSet f U) = 0 := by
  induction m with
  | zero =>
      intro n U f hU hf
      apply measure_mono_null _ (volume_image_eq_zero_of_contDiffOn_one_of_dim_lt
        (Nat.zero_lt_succ n) hU (hf.of_le (by simp)))
      exact image_mono fun _ hx => hx.1
  | succ m ih =>
      intro n U f hU hf
      let k := m + 1
      have hk : 0 < k := Nat.zero_lt_succ _
      have hLarge : m + 1 < (k + 1) * (n + 1) := by
        rw [Nat.mul_succ]
        dsimp [k]
        omega
      have hPos : volume (f '' (sardCriticalSet f U ∩ {x | fderiv ℝ f x ≠ 0})) = 0 := by
        have hSet : sardCriticalSet f U ∩ {x | fderiv ℝ f x ≠ 0} =
            {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0} := by
          ext x
          exact and_assoc
        rw [hSet]
        exact volume_image_positive_rank_critical_points_eq_zero_euclidean hU hf ih
      have hStratum (j : Fin (k - 1)) :
          volume (f '' (sardFlatSet f U (j.val + 1) \ sardFlatSet f U (j.val + 2))) = 0 :=
        volume_image_strict_flat_stratum_eq_zero hU hf (Nat.zero_lt_succ _)
          (fun V g hV hg => ih n V g hV hg)
      have hFinite : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by
        change ((↑(k + 1) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top
      have hTail := volume_image_sardFlatSet_eq_zero hU (hf.of_le hFinite) hLarge
      rw [sardCriticalSet_decomposition f U hk, image_union, image_union, image_iUnion]
      exact measure_union_null (measure_union_null hPos (measure_iUnion_null hStratum)) hTail

/-- Smooth Sard theorem on arbitrary open Euclidean domains. The dimension
induction includes the zero-dimensional source and every positive target dimension.

Math Workspace anchor: h-caf2cb3bba55a910
-/
theorem volume_image_sardCriticalSet_eq_zero {m n : ℕ} (hn : 0 < n)
    {U : Set Space[m]} {f : Space[m] → Space[n]} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : volume (f '' sardCriticalSet f U) = 0 := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n => exact volume_critical_image_succ m n U f hU hf

/-- The regular values, including values without preimages, form a dense set.

Math Workspace anchor: h-caf2cb3bba55a910
-/
theorem dense_sard_regular_values_of_contDiffOn {m n : ℕ} (hn : 0 < n)
    {U : Set Space[m]} {f : Space[m] → Space[n]} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : Dense (f '' sardCriticalSet f U)ᶜ := by
  apply (volume : Measure Space[n]).dense_of_ae
  simpa only [ae_iff, not_not, setOf_mem_eq] using volume_image_sardCriticalSet_eq_zero hn hU hf

end MathLibrary.Analysis.SmoothSard
