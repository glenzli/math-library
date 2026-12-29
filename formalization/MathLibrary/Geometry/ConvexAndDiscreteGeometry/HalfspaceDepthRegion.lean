import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceDepth
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingSeparation
import Mathlib.Analysis.Convex.Topology

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace WeightedPointFamily

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : WeightedPointFamily ι E)

/--
The superlevel set of the weighted halfspace depth.
Math Workspace anchor: h-a70857263e277c15
-/
def depthRegion (r : ℝ) : Set E := {x | r ≤ μ.halfspaceDepth x}

variable [ProperSpace E] [Nontrivial E]

/--
At a threshold at most one, the depth region is the intersection of the convex
hulls of index sets whose weight strictly exceeds one minus the threshold.
Math Workspace anchor: h-a70857263e277c15
-/
theorem depthRegion_eq_iInter_convexHull {r : ℝ} (hr : r ≤ 1) :
    μ.depthRegion r =
      ⋂ (s : Finset ι) (_ : 1 - r < μ.indexWeight s), convexHull ℝ (μ.point '' (s : Set ι)) := by
  classical
  ext x
  simp only [depthRegion, mem_setOf_eq, mem_iInter]
  constructor
  · intro hx s hs
    by_contra hout
    have hsne : s.Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      have hneg : 1 - r < 0 := by simpa [he, indexWeight] using hs
      linarith
    let C := convexHull ℝ (μ.point '' (s : Set ι))
    have hsSet : (s : Set ι).Nonempty := Finset.coe_nonempty.mpr hsne
    have hne : C.Nonempty := (hsSet.image μ.point).mono (subset_convexHull ℝ _)
    have hclosed : IsClosed C := ((s.finite_toSet.image μ.point).isCompact_convexHull ℝ).isClosed
    have hconv : Convex ℝ C := convex_convexHull ℝ _
    let p := convexProjection hne hclosed hconv x
    let d := ‖x - p‖
    let a := d⁻¹ • (x - p)
    obtain ⟨hd, _, hsupport, hgap, _⟩ := projection_unit_normal hne hclosed hconv hout
    change 0 < d at hd
    change SupportsAt C p a ⟪a, p⟫ at hsupport
    change ⟪a, p⟫ = ⟪a, x⟫ - d at hgap
    have hab : ⟪a, p⟫ < ⟪a, x⟫ := by linarith
    let H := upperHalfspace a ⟪a, x⟫
    have hsub : μ.indicesIn H ⊆ sᶜ := by
      intro i hi
      refine Finset.mem_compl.mpr ?_
      intro his
      have hC : μ.point i ∈ C := subset_convexHull ℝ _ ⟨i, his, rfl⟩
      have hh : ⟪a, μ.point i⟫ < ⟪a, x⟫ := (hsupport.2.2.2 _ hC).trans_lt hab
      exact hh.not_ge (μ.mem_indicesIn.mp hi)
    have hmass : μ.massOf H ≤ μ.indexWeight sᶜ := μ.indexWeight_mono hsub
    have hdepth : μ.halfspaceDepth x ≤ μ.massOf H :=
      (μ.halfspaceDepth_isLeast x).2 ⟨a, ⟪a, x⟫, hsupport.2.1, le_rfl, rfl⟩
    linarith [μ.indexWeight_compl_add s]
  · intro hall
    by_contra hn
    have hlt : μ.halfspaceDepth x < r := lt_of_not_ge hn
    obtain ⟨a, _, hdepth⟩ := μ.depth_attained_at_boundary x
    let H := upperHalfspace a ⟪a, x⟫
    let s := (μ.indicesIn H)ᶜ
    have hsum : μ.indexWeight s + μ.massOf H = 1 := μ.indexWeight_compl_add _
    have hs : 1 - r < μ.indexWeight s := by
      change μ.halfspaceDepth x = μ.massOf H at hdepth
      linarith
    let G := {y : E | ⟪a, y⟫ < ⟪a, x⟫}
    have hconv : Convex ℝ G :=
      (convex_Iio ⟪a, x⟫).affine_preimage (innerSL ℝ a).toLinearMap.toAffineMap
    have hsub : μ.point '' (s : Set ι) ⊆ G := by
      rintro _ ⟨i, hi, rfl⟩
      have hnot : i ∉ μ.indicesIn H := Finset.mem_compl.mp hi
      change ⟪a, μ.point i⟫ < ⟪a, x⟫
      exact lt_of_not_ge fun hiH => hnot (μ.mem_indicesIn.mpr (show μ.point i ∈ H from hiH))
    have hG : x ∈ G := convexHull_min hsub hconv (hall s hs)
    change ⟪a, x⟫ < ⟪a, x⟫ at hG
    exact (lt_irrefl _) hG

/--
Positive depth regions are compact and convex.
Math Workspace anchor: h-a70857263e277c15
-/
theorem depthRegion_compact_convex {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    IsCompact (μ.depthRegion r) ∧ Convex ℝ (μ.depthRegion r) := by
  rw [μ.depthRegion_eq_iInter_convexHull hr₁]
  have hcompact (s : Finset ι) : IsCompact (convexHull ℝ (μ.point '' (s : Set ι))) :=
    (s.finite_toSet.image μ.point).isCompact_convexHull ℝ
  refine ⟨(hcompact Finset.univ).of_isClosed_subset
    (isClosed_iInter fun s => isClosed_iInter fun _ => (hcompact s).isClosed) ?_,
    convex_iInter fun _ => convex_iInter fun _ => convex_convexHull _ _⟩
  intro x hx
  exact mem_iInter.mp (mem_iInter.mp hx Finset.univ) (by simp [μ.indexWeight_univ, hr])

/--
For equal weights and threshold k/n, only hulls of exactly n - k + 1 indices
are needed.
Math Workspace anchor: h-a70857263e277c15
-/
theorem uniform_depthRegion_eq_iInter_card
    (hw : ∀ i, μ.weight i = 1 / (Fintype.card ι : ℝ)) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card ι) :
    μ.depthRegion ((k : ℝ) / (Fintype.card ι : ℝ)) =
      ⋂ (s : Finset ι) (_ : s.card = Fintype.card ι - k + 1), convexHull ℝ (μ.point '' (s : Set ι)) := by
  let n := Fintype.card ι
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hweight (s : Finset ι) : μ.indexWeight s = (s.card : ℝ) / (n : ℝ) := by
    simp [indexWeight, hw, n, nsmul_eq_mul, div_eq_mul_inv]
  have hscaled : (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - k := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  have hCard (s : Finset ι) :
      1 - (k : ℝ) / (n : ℝ) < μ.indexWeight s ↔ n - k + 1 ≤ s.card := by
    rw [hweight, lt_div_iff₀ hn, hscaled, ← Nat.cast_sub hkn, Nat.cast_lt, Nat.succ_le_iff]
  rw [μ.depthRegion_eq_iInter_convexHull ((div_le_one hn).mpr hknR)]
  ext x
  simp only [mem_iInter]
  constructor
  · intro h s hs
    exact h s ((hCard s).mpr hs.ge)
  · intro h s hs
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq ((hCard s).mp hs)
    exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hts)) (h t ht)

end WeightedPointFamily

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
