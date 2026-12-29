import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A Borel planar set has an increasing compact approximation modulo
any sigma-finite Borel measure. Inner regularity is applied on finite
measure sections; the approximation stays inside the original set. -/
theorem crofton_exists_monotone_compact_approximation
    (μ : Measure Plane) [SigmaFinite μ] {E : Set Plane} (hE : MeasurableSet E) :
    ∃ Q : ℕ → Set Plane, Monotone Q ∧ (∀ n, IsCompact (Q n)) ∧
      (∀ n, Q n ⊆ E) ∧ μ (E \ ⋃ n, Q n) = 0 := by
  let A (n : ℕ) := E ∩ spanningSets μ n
  have hAMeas (n : ℕ) : MeasurableSet (A n) := hE.inter (measurableSet_spanningSets μ n)
  have hAFinite (n : ℕ) : μ (A n) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
  let δ (n : ℕ) : ℝ≥0∞ := (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
  have hδ (n : ℕ) : δ n ≠ 0 := (show 0 < δ n by simp [δ]).ne'
  have hApprox (n j : ℕ) : ∃ K ⊆ A n, IsCompact K ∧ μ (A n \ K) < δ j :=
    (hAMeas n).exists_isCompact_diff_lt (hAFinite n) (hδ j)
  choose K hKSub hKCompact hKDiff using hApprox
  let square (n : ℕ) := (Finset.range (n + 1)).product (Finset.range (n + 1))
  let Q (n : ℕ) := ⋃ q ∈ square n, K q.1 q.2
  have hQCompact (n : ℕ) : IsCompact (Q n) :=
    (square n).isCompact_biUnion fun q _ => hKCompact q.1 q.2
  have hQSub (n : ℕ) : Q n ⊆ E := by
    intro x hx
    simp only [Q, mem_iUnion] at hx
    obtain ⟨q, _, hxK⟩ := hx
    exact (hKSub q.1 q.2 hxK).1
  have hMono : Monotone Q := by
    intro n m hnm x hx
    simp only [Q, mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨q, hq, hxK⟩ := hx
    have hqm : q ∈ square m := by
      change q ∈ (Finset.range (n + 1)).product (Finset.range (n + 1)) at hq
      change q ∈ (Finset.range (m + 1)).product (Finset.range (m + 1))
      obtain ⟨hFirst, hSecond⟩ := Finset.mem_product.1 hq
      exact Finset.mem_product.2 ⟨
        Finset.mem_range.2 ((Finset.mem_range.1 hFirst).trans_le (Nat.succ_le_succ hnm)),
        Finset.mem_range.2 ((Finset.mem_range.1 hSecond).trans_le (Nat.succ_le_succ hnm))⟩
    exact ⟨q, hqm, hxK⟩
  refine ⟨Q, hMono, hQCompact, hQSub, ?_⟩
  let D := E \ ⋃ n, Q n
  have hInterval (n j : ℕ) : K n j ⊆ Q (max n j) := by
    intro x hx
    have hPair : (n, j) ∈ square (max n j) :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_left _ _)),
        Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_right _ _))⟩
    simp only [Q, mem_iUnion, exists_prop]
    exact ⟨(n, j), hPair, hx⟩
  have hDSection (n j : ℕ) : D ∩ spanningSets μ n ⊆ A n \ K n j := by
    rintro x ⟨hx, hSpan⟩
    refine ⟨⟨hx.1, hSpan⟩, fun hPiece => hx.2 ?_⟩
    exact mem_iUnion.2 ⟨max n j, hInterval n j hPiece⟩
  have hLimit : Tendsto δ atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hZero (n : ℕ) : μ (D ∩ spanningSets μ n) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto hLimit
      (Eventually.of_forall fun j => (measure_mono (hDSection n j)).trans (hKDiff n j).le))
  have hFull : (⋃ n, D ∩ spanningSets μ n) = D := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  change μ D = 0
  rw [← hFull]
  exact measure_iUnion_null_iff.2 hZero

end MathLibrary.GeometricMeasureTheory
