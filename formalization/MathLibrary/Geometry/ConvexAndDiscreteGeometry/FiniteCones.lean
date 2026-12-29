import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Positivity

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set Topology
open scoped BigOperators

noncomputable section

section Algebraic

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/--
The cone of all nonnegative combinations of a finite indexed family.
Math Workspace anchor: h-876e6e14569531e5
-/
def finiteCone (u : ι → E) : Set E :=
  {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • u i) = x}

/--
Zero is represented by the empty support, every generator belongs to its cone,
and the cone is convex and stable under nonnegative scaling.
Math Workspace anchor: h-876e6e14569531e5
-/
theorem finiteCone_properties (u : ι → E) :
    (0 : E) ∈ finiteCone u ∧ (∀ i, u i ∈ finiteCone u) ∧ Convex ℝ (finiteCone u) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ finiteCone u, t • x ∈ finiteCone u := by
  classical
  refine ⟨⟨0, fun _ => le_rfl, by simp⟩, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases h : j = i <;> simp [h]
    · simp_rw [ite_smul, one_smul, zero_smul]
      simp
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ t s ht hs _
    refine ⟨fun i => t * a i + s * b i,
      fun i => add_nonneg (mul_nonneg ht (ha i)) (mul_nonneg hs (hb i)), ?_⟩
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro t ht x ⟨w, hw, rfl⟩
    refine ⟨fun i => t * w i, fun i => mul_nonneg ht (hw i), ?_⟩
    simp_rw [mul_smul, Finset.smul_sum]

/--
Minimizing positive support yields a nonnegative representation on a linearly
independent subfamily.
Math Workspace anchor: h-876e6e14569531e5
-/
theorem finiteCone_exists_independent (u : ι → E) {x : E} (hx : x ∈ finiteCone u) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • u i) = x ∧
      LinearIndepOn ℝ u (↑(Finset.univ.filter fun i => 0 < w i) : Set ι) := by
  classical
  let size (w : ι → ℝ) := (Finset.univ.filter fun i => 0 < w i).card
  let P (n : ℕ) := ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • u i) = x ∧ size w = n
  have hex : ∃ n, P n := by
    obtain ⟨w, hw, heq⟩ := hx
    exact ⟨size w, w, hw, heq, rfl⟩
  obtain ⟨w, hw, hwRep, hwMin⟩ := Nat.find_spec hex
  let s := Finset.univ.filter fun i => 0 < w i
  refine ⟨w, hw, hwRep, ?_⟩
  change LinearIndepOn ℝ u (s : Set ι)
  by_contra hdep
  obtain ⟨b, hb, k, hk, hknz⟩ := not_linearIndepOn_finset_iff.mp hdep
  have hsigned : ∃ β : ι → ℝ, (∑ i ∈ s, β i • u i) = 0 ∧ ∃ j ∈ s, 0 < β j := by
    rcases lt_or_gt_of_ne hknz with hneg | hpos
    · refine ⟨fun i => -b i, ?_, k, hk, neg_pos.mpr hneg⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hb, neg_zero]
    · exact ⟨b, hb, k, hk, hpos⟩
  obtain ⟨β, hβ, k, hk, hkβ⟩ := hsigned
  let t := s.filter fun i => 0 < β i
  obtain ⟨j, hj, hjmin⟩ := t.exists_min_image (fun i => w i / β i)
    ⟨k, Finset.mem_filter.mpr ⟨hk, hkβ⟩⟩
  obtain ⟨hjs, hjβ⟩ := Finset.mem_filter.mp hj
  let τ := w j / β j
  have hτ : 0 < τ := div_pos (Finset.mem_filter.mp hjs).2 hjβ
  let β₀ (i : ι) := if i ∈ s then β i else 0
  let w' (i : ι) := w i - τ * β₀ i
  have hβ₀ : (∑ i, β₀ i • u i) = 0 := calc
    _ = ∑ i ∈ s, β₀ i • u i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [β₀, hi]
    _ = ∑ i ∈ s, β i • u i := Finset.sum_congr rfl fun i hi => by simp [β₀, hi]
    _ = 0 := hβ
  have hnonneg (i : ι) : 0 ≤ w' i := by
    change 0 ≤ w i - τ * (if i ∈ s then β i else 0)
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      apply sub_nonneg.mpr
      by_cases hiβ : 0 < β i
      · exact (le_div_iff₀ hiβ).mp (hjmin i (Finset.mem_filter.mpr ⟨hi, hiβ⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hτ.le (le_of_not_gt hiβ)).trans (hw i)
    · simpa only [if_neg hi, mul_zero, sub_zero] using hw i
  have hRep : (∑ i, w' i • u i) = x := by
    simp_rw [w', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hβ₀, smul_zero,
      sub_zero, hwRep]
  have hzero : w' j = 0 := by
    dsimp only [w', β₀, τ]
    rw [if_pos hjs, div_mul_cancel₀ _ hjβ.ne', sub_self]
  let s' := Finset.univ.filter fun i => 0 < w' i
  have hsubset : s' ⊆ s := by
    intro i hi
    by_contra hni
    have hw0 : w i = 0 := le_antisymm
      (le_of_not_gt fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hw i)
    have hpos := (Finset.mem_filter.mp hi).2
    simp [w', β₀, hni, hw0] at hpos
  have hstrict : s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, fun heq =>
    (Finset.mem_filter.mp (heq.symm ▸ hjs : j ∈ s')).2.ne' hzero⟩
  have hmin : Nat.find hex ≤ s'.card := Nat.find_min' hex ⟨w', hnonneg, hRep, rfl⟩
  exact ((Finset.card_lt_card hstrict).trans_eq hwMin).not_ge hmin

/--
The independent support has no more members than the dimension of the ambient space.
Math Workspace anchor: h-876e6e14569531e5
-/
theorem finiteCone_exists_sparse [FiniteDimensional ℝ E] (u : ι → E) {x : E} (hx : x ∈ finiteCone u) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • u i) = x ∧
      (Finset.univ.filter fun i => w i ≠ 0).card ≤ Module.finrank ℝ E := by
  obtain ⟨w, hw, hRep, hli⟩ := finiteCone_exists_independent u hx
  refine ⟨w, hw, hRep, ?_⟩
  have hFilter : (Finset.univ.filter fun i => w i ≠ 0) = Finset.univ.filter fun i => 0 < w i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hn => lt_of_le_of_ne (hw i) hn.symm, fun hp => hp.ne'⟩
  rw [hFilter]
  let s := Finset.univ.filter fun i => 0 < w i
  have hi : LinearIndependent ℝ (fun i : s => u i) := hli
  change s.card ≤ Module.finrank ℝ E
  calc
    s.card = Fintype.card (s : Set ι) := (Fintype.card_coe s).symm
    _ ≤ _ := hi.fintype_card_le_finrank

end Algebraic

variable {ι E : Type*} [Fintype ι]

/--
The cone is a finite union of closed images of nonnegative orthants under the
injective linear maps belonging to independent index subsets.
Math Workspace anchor: h-876e6e14569531e5
-/
theorem isClosed_finiteCone [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ι → E) :
    IsClosed (finiteCone u) := by
  classical
  let S := {s : Finset ι // LinearIndepOn ℝ u (s : Set ι)}
  let L (s : S) : (s.1 → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun i : s.1 => u i)
  let A (s : S) : Set (s.1 → ℝ) := {w | ∀ i, 0 ≤ w i}
  have hEq : finiteCone u = ⋃ s : S, L s '' A s := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, hRep, hli⟩ := finiteCone_exists_independent u hx
      let s := Finset.univ.filter fun i => 0 < w i
      refine mem_iUnion.mpr ⟨⟨s, hli⟩, fun i => w i, fun i => hw i, ?_⟩
      change (∑ i : s, w i • u i) = x
      calc
        _ = ∑ i ∈ s, w i • u i := Finset.sum_attach s _
        _ = ∑ i, w i • u i := Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
          have h0 := le_antisymm
            (le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hw i)
          rw [h0, zero_smul]
        _ = x := hRep
    · intro hx
      obtain ⟨s, w, hw, rfl⟩ := mem_iUnion.mp hx
      let w' (i : ι) := if hi : i ∈ s.1 then w ⟨i, hi⟩ else 0
      refine ⟨w', ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ s.1
        · simpa [w', hi] using hw ⟨i, hi⟩
        · simp [w', hi]
      · change (∑ i, w' i • u i) = ∑ i : s.1, w i • u i
        rw [← Finset.sum_subset (Finset.subset_univ s.1) (fun i _ hi => by simp [w', hi])]
        rw [← Finset.sum_attach]
        exact Finset.sum_congr rfl fun i _ => by simp [w', i.2]
  rw [hEq]
  apply isClosed_iUnion_of_finite
  intro s
  have hL : IsClosedEmbedding (L s) := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr s.2.linearIndependent.fintypeLinearCombination_injective)
  have hA : IsClosed (A s) := by
    have hAeq : A s = ⋂ i : s.1, {w : (s.1 → ℝ) | 0 ≤ w i} := by
      ext w
      simp [A]
    rw [hAeq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact hL.isClosedMap _ hA

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
