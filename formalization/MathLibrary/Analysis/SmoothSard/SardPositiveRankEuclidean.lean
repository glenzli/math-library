import MathLibrary.Analysis.SmoothSard.SardEuclideanCoordinateTransport
import MathLibrary.Analysis.SmoothSard.SardPositiveRankChart
import MathLibrary.Analysis.SmoothSard.SardLocalNullImage

open Set MeasureTheory
open scoped ContDiff ENat

namespace MathLibrary.Analysis.SmoothSard

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem exists_apply_ne_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X →L[ℝ] Y} (hA : A ≠ 0) :
    ∃ x, A x ≠ 0 := by
  by_contra! h
  apply hA
  exact ContinuousLinearMap.ext h

private theorem exists_euclidean_pivots {m n : ℕ}
    {A : Space[m + 1] →L[ℝ] Space[n + 1]} (hA : A ≠ 0) :
    ∃ (i : Fin (m + 1)) (j : Fin (n + 1)), A (EuclideanSpace.single i 1) j ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_apply_ne_zero hA
  have hCoordinate : ∃ j, A x j ≠ 0 := by
    by_contra! h
    exact hx (PiLp.ext h)
  obtain ⟨j, hj⟩ := hCoordinate
  let L := (EuclideanSpace.proj j).comp A
  have hL : L ≠ 0 := by
    intro h
    apply hj
    change L x = (0 : Space[m + 1] →L[ℝ] ℝ) x
    exact DFunLike.congr_fun h x
  obtain ⟨i, hi⟩ := exists_nonzero_scalar_partial hL
  exact ⟨i, j, hi⟩

/-- At a point of nonzero derivative, pivoting on a nonzero matrix entry
allows the lower-source-dimensional Sard hypothesis to show local nullity
of the actual Euclidean critical image. -/
theorem exists_open_null_critical_image_of_positive_rank_euclidean {m n : ℕ}
    {U : Set Space[m + 1]} (hU : IsOpen U) {f : Space[m + 1] → Space[n + 2]}
    (hf : ContDiffOn ℝ ∞ f U) {x : Space[m + 1]} (hx : x ∈ U)
    (hPositive : fderiv ℝ f x ≠ 0)
    (hLower : ∀ (V : Set Space[m]) (g : Space[m] → Space[n + 1]),
      IsOpen V → ContDiffOn ℝ ∞ g V →
        volume (g '' {y ∈ V | ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    ∃ V : Set Space[m + 1], IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      volume (f '' {y ∈ V | ¬ Function.Surjective (fderiv ℝ f y)}) = 0 := by
  obtain ⟨i, j, hij⟩ := exists_euclidean_pivots hPositive
  let e := euclidean_pivot_prod i
  let d := euclidean_pivot_prod j
  let D : Set (ℝ × Space[m]) := e.symm ⁻¹' U
  let F (z : ℝ × Space[m]) : ℝ × Space[n + 1] := d (f (e.symm z))
  have hD : IsOpen D := hU.preimage e.symm.continuous
  have hF : ContDiffOn ℝ ∞ F D :=
    d.contDiff.comp_contDiffOn (hf.comp_continuousLinearMap e.symm.toContinuousLinearMap)
  have hxD : e x ∈ D := by simpa only [D, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hx
  have hDerivative {z : ℝ × Space[m]} (hz : z ∈ D) : HasFDerivAt F
      (d.toContinuousLinearMap.comp ((fderiv ℝ f (e.symm z)).comp e.symm.toContinuousLinearMap)) z := by
    have hAt : DifferentiableAt ℝ f (e.symm z) :=
      (hf.contDiffAt (hU.mem_nhds (show e.symm z ∈ U from hz))).differentiableAt (by simp)
    exact d.toContinuousLinearMap.hasFDerivAt.comp z
      (hAt.hasFDerivAt.comp z e.symm.toContinuousLinearMap.hasFDerivAt)
  have hAxis : e.symm (1, 0) = EuclideanSpace.single i 1 := by
    rw [show (1, (0 : Space[m])) = e (EuclideanSpace.single i 1) from
      (euclidean_pivot_prod_single i).symm, ContinuousLinearEquiv.symm_apply_apply]
  have hPivot : fderiv ℝ (fun z => (F z).1) (e x) (1, 0) ≠ 0 := by
    rw [(hDerivative hxD).fst.fderiv]
    change (d (fderiv ℝ f (e.symm (e x)) (e.symm (1, 0)))).1 ≠ 0
    simpa only [hAxis, ContinuousLinearEquiv.symm_apply_apply,
      d, euclidean_pivot_prod_apply] using hij
  have hSurjective {z : ℝ × Space[m]} (hz : z ∈ D) :
      Function.Surjective (fderiv ℝ F z) ↔ Function.Surjective (fderiv ℝ f (e.symm z)) := by
    rw [(hDerivative hz).fderiv]
    constructor
    · intro h y
      obtain ⟨w, hw⟩ := h (d y)
      exact ⟨e.symm w, d.injective hw⟩
    · intro h
      exact d.surjective.comp (h.comp e.symm.surjective)
  obtain ⟨W, hW, hxW, hWD, hNull⟩ := exists_open_null_critical_image_of_pivot
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space[n + 1])) hD hF hxD hPivot hLower
  let V : Set Space[m + 1] := e ⁻¹' W
  have hVU : V ⊆ U := by
    intro y hy
    have hEy := hWD (show e y ∈ W from hy)
    simpa only [D, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hEy
  let C := {y ∈ V | ¬ Function.Surjective (fderiv ℝ f y)}
  have hImage : d '' (f '' C) ⊆ F '' {z ∈ W | ¬ Function.Surjective (fderiv ℝ F z)} := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyW : e y ∈ W := hy.1
    refine ⟨e y, ⟨hyW, ?_⟩, ?_⟩
    · intro h
      apply hy.2
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using (hSurjective (hWD hyW)).mp h
    · simp only [F, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨V, hW.preimage e.continuous, hxW, hVU, ?_⟩
  exact (addHaar_image_eq_zero_iff_of_continuousLinearEquiv d (volume : Measure Space[n + 2])
    ((volume : Measure ℝ).prod (volume : Measure Space[n + 1])) (f '' C)).mp
      (measure_mono_null hImage hNull)

/-- The nonzero rank part of Sard's theorem for Euclidean spaces, using only
Sard's null-critical-image statement in the lower source dimension.

Math Workspace anchor: h-238d51524ce744d5
-/
theorem volume_image_positive_rank_critical_points_eq_zero_euclidean {m n : ℕ}
    {U : Set Space[m + 1]} (hU : IsOpen U) {f : Space[m + 1] → Space[n + 1]}
    (hf : ContDiffOn ℝ ∞ f U)
    (hLower : ∀ (k : ℕ) (V : Set Space[m]) (g : Space[m] → Space[k + 1]),
      IsOpen V → ContDiffOn ℝ ∞ g V →
        volume (g '' {y ∈ V | ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    volume (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}) = 0 := by
  classical
  cases n with
  | zero =>
      have hEmpty : {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hNonzero : (fderiv ℝ f x).toLinearMap ≠ 0 := by
          intro hZero
          apply hx.2.2
          apply ContinuousLinearMap.ext
          intro v
          exact DFunLike.congr_fun hZero v
        exact hx.2.1 (surjective_of_nonzero_of_finrank_eq_one
          (K := ℝ) (by simp : Module.finrank ℝ Space[1] = 1) hNonzero)
      rw [hEmpty, image_empty, measure_empty]
  | succ n =>
      apply measure_image_eq_zero_of_open_local
      intro x hx
      obtain ⟨V, hV, hxV, -, hNull⟩ :=
        exists_open_null_critical_image_of_positive_rank_euclidean hU hf hx.1 hx.2.2 (hLower n)
      refine ⟨V, hV, hxV, measure_mono_null ?_ hNull⟩
      exact image_mono (fun _ hy => ⟨hy.2, hy.1.2.1⟩)

end MathLibrary.Analysis.SmoothSard
