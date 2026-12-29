import Mathlib.Geometry.Euclidean.Volume.Measure

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem volume_ordConnected {I : Set ℝ} (hI : I.Nonempty)
    (hconn : OrdConnected I) (hbounded : Bornology.IsBounded I) :
    volume I = ENNReal.ofReal (sSup I - sInf I) := by
  have hleft : Ioo (sInf I) (sSup I) ⊆ I := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := exists_lt_of_csInf_lt hI hz.1
    obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup hI hz.2
    exact hconn.out hx hy ⟨hzx.le, hzy.le⟩
  have hright : I ⊆ Icc (sInf I) (sSup I) := fun _ hz =>
    ⟨csInf_le hbounded.bddBelow hz, le_csSup hbounded.bddAbove hz⟩
  exact le_antisymm ((measure_mono hright).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono hleft))

private theorem lipschitzWith_graph {I : Set ℝ} {g : I → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    LipschitzWith (Real.sqrt (1 + (K : ℝ)^2)).toNNReal
      (fun x : I => (WithLp.toLp 2 ![(x : ℝ), g x] : EuclideanSpace ℝ (Fin 2))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hg_sq : dist (g x) (g y) ^ 2 ≤ ((K : ℝ) * dist x y)^2 :=
    pow_le_pow_left₀ dist_nonneg (hg.dist_le_mul x y) 2
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  change Real.sqrt (dist x y ^ 2 + dist (g x) (g y) ^ 2) ≤
    ((Real.sqrt (1 + (K : ℝ)^2)).toNNReal : ℝ) * dist x y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt ((1 + (K : ℝ)^2) * dist x y ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith only [hg_sq])
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]

/-- The one-dimensional unnormalized Hausdorff measure of a Euclidean
Lipschitz graph lies between the base length and that length times
`sqrt (1 + K^2)`.

Math Workspace anchor: h-4914cd155634f156
-/
theorem hausdorffMeasure_lipschitz_graph {I : Set ℝ} (hI : I.Nonempty)
    (hconn : OrdConnected I) (hbounded : Bornology.IsBounded I)
    {g : I → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    ENNReal.ofReal (sSup I - sInf I) ≤
      μH[1] (range (fun x : I => (WithLp.toLp 2 ![(x : ℝ), g x] : EuclideanSpace ℝ (Fin 2)))) ∧
    μH[1] (range (fun x : I => (WithLp.toLp 2 ![(x : ℝ), g x] : EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal (Real.sqrt (1 + (K : ℝ)^2) * (sSup I - sInf I)) := by
  let F : I → EuclideanSpace ℝ (Fin 2) := fun x => WithLp.toLp 2 ![(x : ℝ), g x]
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => x 0
  change ENNReal.ofReal (sSup I - sInf I) ≤ μH[1] (range F) ∧
    μH[1] (range F) ≤ ENNReal.ofReal (Real.sqrt (1 + (K : ℝ)^2) * (sSup I - sInf I))
  have hp : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [p, NNReal.coe_one, one_mul] using PiLp.dist_apply_le x y 0
  have hp_image : p '' range F = I := by
    rw [← image_univ, image_image]
    change ((↑) : I → ℝ) '' univ = I
    rw [image_univ, Subtype.range_coe]
  have hvol : μH[1] I = ENNReal.ofReal (sSup I - sInf I) := by
    rw [hausdorffMeasure_real, volume_ordConnected hI hconn hbounded]
  have hv_subtype : μH[1] (univ : Set I) = ENNReal.ofReal (sSup I - sInf I) := by
    have h := (isometry_subtype_coe : Isometry ((↑) : I → ℝ)).hausdorffMeasure_image
      (d := 1) (Or.inl zero_le_one) (univ : Set I)
    rw [image_univ, Subtype.range_coe, hvol] at h
    exact h.symm
  constructor
  · have h := hp.hausdorffMeasure_image_le (d := 1) zero_le_one (range F)
    simpa only [hp_image, hvol, ENNReal.coe_one, ENNReal.rpow_one, one_mul] using h
  · have h := (lipschitzWith_graph hg).hausdorffMeasure_image_le (d := 1) zero_le_one
      (univ : Set I)
    rw [ENNReal.rpow_one, image_univ, hv_subtype] at h
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact h

end MathLibrary.GeometricMeasureTheory
