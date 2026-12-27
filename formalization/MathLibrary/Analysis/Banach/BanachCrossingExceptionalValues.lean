import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LocalExtr

namespace MathLibrary.Analysis

open Filter Set Topology

private theorem exists_rational_Icc_subset_nhds {x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∃ p q : ℚ, x ∈ Icc (p : ℝ) (q : ℝ) ∧ Icc (p : ℝ) (q : ℝ) ⊆ s := by
  obtain ⟨l, r, hx, hInterval⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨p, hlp, hpx⟩ := exists_rat_btwn hx.1
  obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn hx.2
  exact ⟨p, q, ⟨hpx.le, hxq.le⟩,
    fun _ hz => hInterval ⟨hlp.trans_le hz.1, hz.2.trans_lt hqr⟩⟩

/-- The values taken at interior local extrema of a real function on a closed
interval form a countable set. The extrema need not be strict. -/
theorem countable_interior_local_extremal_values (f : ℝ → ℝ) (a b : ℝ) :
    (f '' {t ∈ Ioo a b | IsLocalExtrOn f (Icc a b) t}).Countable := by
  let infValue (p : ℚ × ℚ) : ℝ := sInf (f '' Icc (p.1 : ℝ) (p.2 : ℝ))
  let supValue (p : ℚ × ℚ) : ℝ := sSup (f '' Icc (p.1 : ℝ) (p.2 : ℝ))
  refine ((countable_range infValue).union (countable_range supValue)).mono ?_
  rintro _ ⟨t, ⟨ht, extremum⟩, rfl⟩
  have intervalNeighborhood : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have unrestricted : IsLocalExtr f t := extremum.isLocalExtr intervalNeighborhood
  rcases unrestricted with hMin | hMax
  · have lowerNeighborhood : Icc a b ∩ {z | f t ≤ f z} ∈ 𝓝 t :=
      inter_mem intervalNeighborhood hMin
    obtain ⟨p, q, htIn, hSubset⟩ := exists_rational_Icc_subset_nhds lowerNeighborhood
    left
    refine ⟨(p, q), ?_⟩
    change sInf (f '' Icc (p : ℝ) (q : ℝ)) = f t
    refine IsLeast.csInf_eq ⟨⟨t, htIn, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hSubset hz).2
  · have upperNeighborhood : Icc a b ∩ {z | f z ≤ f t} ∈ 𝓝 t :=
      inter_mem intervalNeighborhood hMax
    obtain ⟨p, q, htIn, hSubset⟩ := exists_rational_Icc_subset_nhds upperNeighborhood
    right
    refine ⟨(p, q), ?_⟩
    change sSup (f '' Icc (p : ℝ) (q : ℝ)) = f t
    refine IsGreatest.csSup_eq ⟨⟨t, htIn, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hSubset hz).2

/-- At an interior preimage of a value outside the local extremal values,
every neighborhood contains interior points with values strictly below and
strictly above that value. -/
theorem exists_strict_signs_near_preimage
    {f : ℝ → ℝ} {a b t y : ℝ} (ht : t ∈ Ioo a b) (hValue : f t = y)
    (hy : y ∉ f '' {z ∈ Ioo a b | IsLocalExtrOn f (Icc a b) z})
    {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    (∃ x ∈ U ∩ Ioo a b, f x < y) ∧ (∃ x ∈ U ∩ Ioo a b, y < f x) := by
  classical
  have nearWithin : U ∩ Ioo a b ∈ 𝓝[Icc a b] t :=
    mem_nhdsWithin_of_mem_nhds (inter_mem hU (Ioo_mem_nhds ht.1 ht.2))
  have notExtremum : ¬ IsLocalExtrOn f (Icc a b) t :=
    fun h => hy ⟨t, ⟨ht, h⟩, hValue⟩
  constructor
  · by_contra noLower
    apply notExtremum
    left
    change {z | f t ≤ f z} ∈ 𝓝[Icc a b] t
    refine mem_of_superset nearWithin fun z hz => ?_
    change f t ≤ f z
    rw [hValue]
    exact le_of_not_gt fun h => noLower ⟨z, hz, h⟩
  · by_contra noUpper
    apply notExtremum
    right
    change {z | f z ≤ f t} ∈ 𝓝[Icc a b] t
    refine mem_of_superset nearWithin fun z hz => ?_
    change f z ≤ f t
    rw [hValue]
    exact le_of_not_gt fun h => noUpper ⟨z, hz, h⟩

end MathLibrary.Analysis
