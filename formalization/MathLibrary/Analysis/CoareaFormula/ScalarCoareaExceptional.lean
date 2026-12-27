import MathLibrary.Analysis.Coarea.ScalarSliceMajorant
import Mathlib.Analysis.Calculus.Rademacher

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal Function NNReal Topology

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The points of a scalar parameter domain where an actual nonzero gradient exists. -/
def scalarRegularPoints {d : ℕ} (u : Space[d + 1] → ℝ) (U : Set Space[d + 1]) : Set Space[d + 1] :=
  {x ∈ U | DifferentiableAt ℝ u x ∧ gradient u x ≠ 0}

/-- In almost every level set, the points outside the regular set have zero
normalized codimension-one Hausdorff measure. -/
theorem ae_scalar_slice_diff_regular_eq_zero {d : ℕ} {s U : Set Space[d + 1]}
    {u : Space[d + 1] → ℝ} {K : ℝ≥0} (hU : IsOpen U)
    (hu : LipschitzOnWith K u U) (hs : s ⊆ U) :
    ∀ᵐ y : ℝ ∂volume,
      μHE[d] {x ∈ s \ scalarRegularPoints u U | u x = y} = 0 := by
  let N := {x ∈ s | ¬ DifferentiableAt ℝ u x}
  let C := {x ∈ s | DifferentiableAt ℝ u x ∧ gradient u x = 0}
  have hN : volume N = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hu.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx
    intro hBad
    have hxU := hs hBad.1
    exact hBad.2 ((hx hxU).differentiableAt (hU.mem_nhds hxU))
  have hNslice := ae_scalar_slice_eq_zero_of_volume_eq_zero d hu (fun _ hx => hs hx.1) hN
  have hCslice := ae_scalar_slice_eq_zero_of_gradient_zero d (fun _ (hx : _ ∈ C) => hx.2)
  have hSplit : s \ scalarRegularPoints u U = N ∪ C := by
    ext x
    by_cases hx : x ∈ s
    · have hxU := hs hx
      simp only [N, C, scalarRegularPoints, mem_diff, mem_union, mem_setOf_eq, hx, hxU, true_and]
      tauto
    · simp [N, C, hx]
  filter_upwards [hNslice, hCslice] with y hyN hyC
  have hfiber : {x ∈ s \ scalarRegularPoints u U | u x = y} =
      {x ∈ N | u x = y} ∪ {x ∈ C | u x = y} := by
    rw [hSplit]
    ext x
    simp only [mem_setOf_eq, mem_union]
    tauto
  apply le_antisymm _ (zero_le _)
  rw [hfiber]
  exact (measure_union_le _ _).trans (by rw [hyN, hyC, add_zero])

/-- A nonnegative weighted slice integral is unchanged almost everywhere
when restricted to regular parameters. -/
theorem ae_scalar_slice_lintegral_eq_inter_regular {d : ℕ} {s U : Set Space[d + 1]}
    {u : Space[d + 1] → ℝ} {K : ℝ≥0} (hU : IsOpen U)
    (hu : LipschitzOnWith K u U) (hs : s ⊆ U) (w : Space[d + 1] → ℝ≥0∞) :
    (fun y => ∫⁻ x in {x ∈ s | u x = y}, w x ∂μHE[d]) =ᵐ[volume]
      (fun y => ∫⁻ x in {x ∈ s ∩ scalarRegularPoints u U | u x = y}, w x ∂μHE[d]) := by
  filter_upwards [ae_scalar_slice_diff_regular_eq_zero hU hu hs] with y hy
  apply setLIntegral_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hy] with x hx
  change (x ∈ {x ∈ s | u x = y}) = (x ∈ {x ∈ s ∩ scalarRegularPoints u U | u x = y})
  apply propext
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    by_contra hBad
    exact hx ⟨⟨h.1, hBad⟩, h.2⟩
  · rintro ⟨⟨h, _⟩, hLevel⟩
    exact ⟨h, hLevel⟩

/-- Local scalar coarea identities on disjoint Borel pieces of the regular
points combine to the identity on the original parameter set. -/
theorem scalar_coarea_of_disjoint_regular_pieces {d : ℕ} {s U : Set Space[d + 1]}
    {u : Space[d + 1] → ℝ} {K : ℝ≥0} (hU : IsOpen U) (hu : LipschitzOnWith K u U)
    (hs : s ⊆ U) (hS : MeasurableSet s) (w : Space[d + 1] → ℝ≥0∞) (P : ℕ → Set Space[d + 1])
    (hMeas : ∀ i, MeasurableSet (P i)) (hDisj : Pairwise (Disjoint on P))
    (hCover : (⋃ i, P i) = s ∩ scalarRegularPoints u U)
    (hPiece : ∀ i,
      AEMeasurable (fun t => ∫⁻ x in {x ∈ P i | u x = t}, w x ∂μHE[d]) volume ∧
        (∫⁻ x in P i, w x * ENNReal.ofReal ‖gradient u x‖) =
        ∫⁻ t : ℝ, ∫⁻ x in {x ∈ P i | u x = t}, w x ∂μHE[d]) :
    AEMeasurable (fun t => ∫⁻ x in {x ∈ s | u x = t}, w x ∂μHE[d]) volume ∧
      (∫⁻ x in s, w x * ENNReal.ofReal ‖gradient u x‖) =
      ∫⁻ t : ℝ, ∫⁻ x in {x ∈ s | u x = t}, w x ∂μHE[d] := by
  let R := scalarRegularPoints u U
  let g (x : Space[d + 1]) := w x * ENNReal.ofReal ‖gradient u x‖
  have hAll : (⋃ i, P i) ⊆ s := by rw [hCover]; exact inter_subset_left
  have hSub (i : ℕ) : P i ⊆ s := (subset_iUnion P i).trans hAll
  have hDifference : s \ (⋃ i, P i) = s \ R := by
    rw [hCover]
    ext x
    simp only [R, mem_diff, mem_inter_iff]
    tauto
  have hOnException (x : Space[d + 1]) (hx : x ∈ s \ R) : g x = 0 := by
    have hxU := hs hx.1
    have hGrad : gradient u x = 0 := by
      by_cases hDiff : DifferentiableAt ℝ u x
      · by_contra hNe
        exact hx.2 ⟨hxU, hDiff, hNe⟩
      · exact gradient_eq_zero_of_not_differentiableAt hDiff
    simp [g, hGrad]
  have hUnionMeas : MeasurableSet (⋃ i, P i) := MeasurableSet.iUnion hMeas
  have hIntegrateException : (∫⁻ x in s \ (⋃ i, P i), g x) = 0 := by
    have hZero : ∀ x ∈ s \ (⋃ i, P i), g x = 0 := by
      rw [hDifference]
      exact hOnException
    rw [setLIntegral_congr_fun (hS.diff hUnionMeas) hZero, lintegral_zero]
  have hSource : (∫⁻ x in s, g x) = ∑' i, ∫⁻ x in P i, g x := by
    have hSplit := lintegral_inter_add_diff (μ := volume) g s hUnionMeas
    rw [inter_eq_right.mpr hAll, hIntegrateException, add_zero] at hSplit
    exact hSplit.symm.trans (lintegral_iUnion hMeas hDisj g)
  let L (t : ℝ) := ∫⁻ x in {x ∈ s | u x = t}, w x ∂μHE[d]
  let Lpiece (i : ℕ) (t : ℝ) := ∫⁻ x in {x ∈ P i | u x = t}, w x ∂μHE[d]
  have hMeasSlice (i : ℕ) (t : ℝ) : MeasurableSet {x ∈ P i | u x = t} := by
    have hCont : ContinuousOn u (P i) := hu.continuousOn.mono ((hSub i).trans hs)
    have hPre : MeasurableSet ((P i).restrict u ⁻¹' ({t} : Set ℝ)) :=
      hCont.restrict.measurable (measurableSet_singleton t)
    have hEq : (Subtype.val : P i → Space[d + 1]) '' ((P i).restrict u ⁻¹' ({t} : Set ℝ)) =
        {x ∈ P i | u x = t} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, mem_singleton_iff.mp hz⟩
      · intro hx
        exact ⟨⟨x, hx.1⟩, mem_singleton_iff.mpr hx.2, rfl⟩
    rw [hEq.symm]
    exact (MeasurableEmbedding.subtype_coe (hMeas i)).measurableSet_image' hPre
  have hSumLevel (t : ℝ) : (∫⁻ x in {x ∈ s ∩ R | u x = t}, w x ∂μHE[d]) = ∑' i, Lpiece i t := by
    let T (i : ℕ) := {x ∈ P i | u x = t}
    have hEq : {x ∈ s ∩ R | u x = t} = ⋃ i, T i := by
      change {x ∈ s ∩ scalarRegularPoints u U | u x = t} = _
      rw [← hCover]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
        exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact ⟨mem_iUnion.mpr ⟨i, hi.1⟩, hi.2⟩
    have hTDisjoint : Pairwise (Disjoint on T) := by
      intro i j hij
      exact (hDisj hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    rw [hEq, lintegral_iUnion (fun i => hMeasSlice i t) hTDisjoint]
  have hTarget : L =ᵐ[volume] fun t => ∑' i, Lpiece i t :=
    (ae_scalar_slice_lintegral_eq_inter_regular hU hu hs w).trans (Eventually.of_forall hSumLevel)
  have hMeasPiece (i : ℕ) : AEMeasurable (Lpiece i) volume := (hPiece i).1
  refine ⟨(AEMeasurable.ennreal_tsum hMeasPiece).congr hTarget.symm, ?_⟩
  calc
    _ = ∑' i, ∫⁻ x in P i, g x := hSource
    _ = ∑' i, ∫⁻ t, Lpiece i t := tsum_congr fun i => (hPiece i).2
    _ = ∫⁻ t, ∑' i, Lpiece i t := (lintegral_tsum hMeasPiece).symm
    _ = _ := (lintegral_congr_ae hTarget).symm

/-- On an open domain, nonzero ordinary gradient and nonzero relative
Fréchet derivative describe the same regular points. -/
theorem scalarRegularPoints_eq_differentiableWithinAt {d : ℕ} {u : Space[d + 1] → ℝ}
    {U : Set Space[d + 1]} (hU : IsOpen U) : scalarRegularPoints u U =
      {x ∈ U | DifferentiableWithinAt ℝ u U x ∧ fderivWithin ℝ u U x ≠ 0} := by
  ext x
  by_cases hx : x ∈ U
  · have hNhds := hU.mem_nhds hx
    have hGradient : gradient u x = 0 ↔ fderiv ℝ u x = 0 := by
      constructor
      · intro h
        change (InnerProductSpace.toDual ℝ Space[d + 1]).symm (fderiv ℝ u x) = 0 at h
        exact (InnerProductSpace.toDual ℝ Space[d + 1]).symm.injective (h.trans (map_zero _).symm)
      · intro h
        simp [gradient, h]
    have hDiff : DifferentiableWithinAt ℝ u U x ↔ DifferentiableAt ℝ u x :=
      ⟨fun h => h.differentiableAt hNhds, fun h => h.differentiableWithinAt⟩
    simp only [scalarRegularPoints, mem_setOf_eq, hx, true_and, ne_eq, hGradient,
      hDiff, fderivWithin_of_mem_nhds hNhds]
  · simp [scalarRegularPoints, hx]

end
end MathLibrary.Analysis
