import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Filter.CountablyGenerated

/-!
# Mathlib reuse: the explicit reciprocal-radius outer basis of a compact set

The actual compact-set neighborhood basis by positive thickenings is already
proved in Mathlib. Restrict it to 1/(n+1), equivalent to the textbook's positive
integer indices, using the standard archimedean lemma. All examples are
anonymous; no duplicate named compact-thickening theorem is introduced.
-/

open Set Topology Metric Filter

variable {E : Type*} [MetricSpace E] {K : Set E}

-- The literal infimal-distance expression is exactly the standard
-- open thickening at each positive radius.
example (hK : K.Nonempty) (n : ℕ) :
    {x : E | infDist x K < 1 / ((n : ℝ) + 1)} =
      thickening (1 / ((n : ℝ) + 1)) K := by
  ext x
  exact (mem_thickening_iff_infDist_lt hK).symm

-- Exact numbered statement, with the positive integer n+1 reindexing.
example (hK : IsCompact K) (hne : K.Nonempty) :
    (∀ n : ℕ, IsOpen {x : E | infDist x K < 1 / ((n : ℝ) + 1)} ∧
      K ⊆ {x : E | infDist x K < 1 / ((n : ℝ) + 1)}) ∧
    ∀ O : Set E, IsOpen O → K ⊆ O →
      ∃ n : ℕ, {x : E | infDist x K < 1 / ((n : ℝ) + 1)} ⊆ O := by
  have he (n : ℕ) : {x : E | infDist x K < 1 / ((n : ℝ) + 1)} =
      thickening (1 / ((n : ℝ) + 1)) K := by
    ext x
    exact (mem_thickening_iff_infDist_lt hne).symm
  constructor
  · intro n
    rw [he]
    exact ⟨isOpen_thickening, self_subset_thickening (by positivity) K⟩
  · intro O hO hKO
    obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hO hKO
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, (he n).symm ▸ (thickening_mono hn.le K).trans hsub⟩

-- Actual neighborhood filter of the entire compact set, not pointwise bases.
example (hK : IsCompact K) (hne : K.Nonempty) :
    (𝓝ˢ K).HasBasis (fun _ : ℕ => True)
      (fun n => {x : E | infDist x K < 1 / ((n : ℝ) + 1)}) := by
  have he (n : ℕ) : {x : E | infDist x K < 1 / ((n : ℝ) + 1)} =
      thickening (1 / ((n : ℝ) + 1)) K := by
    ext x
    exact (mem_thickening_iff_infDist_lt hne).symm
  simp_rw [he]
  apply (hasBasis_nhdsSet_thickening hK).to_hasBasis'
  · intro δ hδ
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n,trivial,thickening_mono hn.le K⟩
  · intro n _
    exact thickening_mem_nhdsSet K (by positivity)

-- Existing standard filter basis with the reciprocal-radius countable subbasis.
-- This general form does not require nonemptiness; the literal real infDist
-- formula of the textbook does, as verified above.
example (hK : IsCompact K) : (𝓝ˢ K).IsCountablyGenerated := by
  have hb : (𝓝ˢ K).HasBasis (fun _ : ℕ => True)
      (fun n => thickening (1 / ((n : ℝ) + 1)) K) := by
    apply (hasBasis_nhdsSet_thickening hK).to_hasBasis'
    · intro δ hδ
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
      exact ⟨n,trivial,thickening_mono hn.le K⟩
    · intro n _
      exact thickening_mem_nhdsSet K (by positivity)
  exact hb.isCountablyGenerated
