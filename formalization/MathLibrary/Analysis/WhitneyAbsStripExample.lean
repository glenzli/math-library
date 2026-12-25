import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A quadratic bridge for the absolute value on a coordinate strip

The bridge agrees in value and derivative at the two closed edges. The
deleted strip in the unit cube is a product rectangle in Lebesgue measure.
-/

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The explicit quadratic bridge, with the absolute value retained at the
two endpoints and outside the strip. -/
noncomputable def whitneyAbsBridge (η s : ℝ) : ℝ :=
  if η ≤ |s| then |s| else s ^ 2 / (2 * η) + η / 2

private theorem whitneyAbsBridge_eq_neg {η s : ℝ} (hη : 0 < η) (hs : s ≤ -η) :
    whitneyAbsBridge η s = -s := by
  have hs₀ : s ≤ 0 := by linarith
  rw [whitneyAbsBridge, abs_of_nonpos hs₀, if_pos (by linarith)]

private theorem whitneyAbsBridge_eq_pos {η s : ℝ} (hη : 0 < η) (hs : η ≤ s) :
    whitneyAbsBridge η s = s := by
  rw [whitneyAbsBridge, abs_of_pos (hη.trans_le hs), if_pos hs]

/-- The quadratic formula holds on the closed middle interval, including
the two points where it meets the absolute value branch. -/
theorem whitneyAbsBridge_eq_quadratic {η s : ℝ} (hη : 0 < η) (hs : s ∈ Icc (-η) η) :
    whitneyAbsBridge η s = s ^ 2 / (2 * η) + η / 2 := by
  by_cases h : η ≤ |s|
  · have he : |s| = η := le_antisymm (abs_le.mpr hs) h
    have hsq : s ^ 2 = η ^ 2 := by rw [← sq_abs, he]
    rw [whitneyAbsBridge, if_pos h, he, hsq]
    field_simp [hη.ne']
    ring
  · rw [whitneyAbsBridge, if_neg h]

private theorem absBridge_clamped_left {η s : ℝ} (hη : 0 < η) (hs : s ≤ -η) :
    min η (max (-η) s) / η = -1 := by
  rw [max_eq_left hs, min_eq_right (by linarith : -η ≤ η), neg_div, div_self hη.ne']

private theorem absBridge_clamped_right {η s : ℝ} (hη : 0 < η) (hs : η ≤ s) :
    min η (max (-η) s) / η = 1 := by
  rw [max_eq_right (by linarith : -η ≤ s), min_eq_left hs, div_self hη.ne']

/-- The derivative of the scalar bridge is the clamped linear function.
The two joining points are included in this derivative statement. -/
theorem whitneyAbsBridge_hasDerivAt {η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (whitneyAbsBridge η) (min η (max (-η) s) / η) s := by
  have hOutside {u : Set ℝ} (hc : IsClosed u) (hs : s ∉ u) :
      HasDerivWithinAt (whitneyAbsBridge η) (min η (max (-η) s) / η) u s :=
    HasFDerivWithinAt.of_notMem_closure (by simpa only [hc.closure_eq] using hs)
  have hLeft : HasDerivWithinAt (whitneyAbsBridge η) (min η (max (-η) s) / η) (Iic (-η)) s := by
    by_cases hs : s ∈ Iic (-η)
    · rw [absBridge_clamped_left hη hs]
      exact ((hasDerivAt_id s).neg.hasDerivWithinAt).congr_of_mem
        (fun _ ht => whitneyAbsBridge_eq_neg hη ht) hs
    · exact hOutside isClosed_Iic hs
  have hMid : HasDerivWithinAt (whitneyAbsBridge η) (min η (max (-η) s) / η) (Icc (-η) η) s := by
    by_cases hs : s ∈ Icc (-η) η
    · rw [max_eq_right hs.1, min_eq_right hs.2]
      have hPoly : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * η) + η / 2) (s / η) s := by
        convert (((hasDerivAt_id s).pow 2).div_const (2 * η)).add_const (η / 2) using 1
        norm_num
        field_simp [hη.ne']
      exact hPoly.hasDerivWithinAt.congr_of_mem (fun _ ht => whitneyAbsBridge_eq_quadratic hη ht) hs
    · exact hOutside isClosed_Icc hs
  have hRight : HasDerivWithinAt (whitneyAbsBridge η) (min η (max (-η) s) / η) (Ici η) s := by
    by_cases hs : s ∈ Ici η
    · rw [absBridge_clamped_right hη hs]
      exact (hasDerivAt_id s).hasDerivWithinAt.congr_of_mem
        (fun _ ht => whitneyAbsBridge_eq_pos hη ht) hs
    · exact hOutside isClosed_Ici hs
  have hCover : Iic (-η) ∪ Icc (-η) η ∪ Ici η = univ := by
    refine eq_univ_of_forall fun t => ?_
    by_cases h : t ≤ -η
    · exact Or.inl (Or.inl h)
    by_cases h' : η ≤ t
    · exact Or.inr h'
    · exact Or.inl (Or.inr ⟨(lt_of_not_ge h).le, (lt_of_not_ge h').le⟩)
  rw [← hasDerivWithinAt_univ, ← hCover]
  exact (hLeft.union hMid).union hRight

theorem whitneyAbsBridge_contDiff {η : ℝ} (hη : 0 < η) : ContDiff ℝ 1 (whitneyAbsBridge η) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (whitneyAbsBridge_hasDerivAt hη s).differentiableAt, ?_⟩
  have hDeriv : deriv (whitneyAbsBridge η) = fun s => min η (max (-η) s) / η :=
    funext fun s => (whitneyAbsBridge_hasDerivAt hη s).deriv
  rw [hDeriv]
  exact (continuous_const.min (continuous_const.max continuous_id)).div_const η

private theorem whitneyAbsBridge_hasDerivAt_of_le_abs {η s : ℝ} (hη : 0 < η) (hs : η ≤ |s|) :
    HasDerivAt (whitneyAbsBridge η) (SignType.sign s : ℝ) s := by
  have h := whitneyAbsBridge_hasDerivAt hη s
  by_cases hPos : 0 < s
  · rw [abs_of_pos hPos] at hs
    simpa only [absBridge_clamped_right hη hs, sign_pos hPos, SignType.coe_one] using h
  · have hNeg : s < 0 := by
      have hNonzero : s ≠ 0 := fun he => by rw [he, abs_zero] at hs; exact hη.not_ge hs
      exact lt_of_le_of_ne (le_of_not_gt hPos) hNonzero
    rw [abs_of_neg hNeg] at hs
    have hLeft : s ≤ -η := by linarith
    simpa only [absBridge_clamped_left hη hLeft, sign_neg hNeg, SignType.coe_neg_one] using h

/-- Apply the scalar bridge to the first coordinate of the Euclidean vector. -/
noncomputable def whitneyAbsStrip {n : ℕ} [NeZero n] (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  whitneyAbsBridge η (x 0)

theorem whitneyAbsStrip_contDiff {n : ℕ} [NeZero n] {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ 1 (whitneyAbsStrip (n := n) η) :=
  (whitneyAbsBridge_contDiff hη).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff

/-- The bridge and the original absolute coordinate agree in value and in
their actual Fréchet derivative throughout the closed retained region. -/
theorem whitneyAbsStrip_agrees {n : ℕ} [NeZero n] {η : ℝ} (hη : 0 < η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : η ≤ |x 0|) :
    whitneyAbsStrip η x = |x 0| ∧
      HasFDerivAt (whitneyAbsStrip η) ((SignType.sign (x 0) : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x ∧
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => |y 0|)
        ((SignType.sign (x 0) : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
  have hx₀ : x 0 ≠ 0 := fun he => by rw [he, abs_zero] at hx; exact hη.not_ge hx
  have hProj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt (x := x)
  refine ⟨if_pos hx, (whitneyAbsBridge_hasDerivAt_of_le_abs hη hx).comp_hasFDerivAt x hProj, ?_⟩
  have hAbs : HasDerivAt (fun s : ℝ => |s|) (SignType.sign (x 0) : ℝ) (x 0) := hasDerivAt_abs hx₀
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hAbs.comp_hasFDerivAt x hProj

/-- The unit cube `[-1,1]^n` in the Euclidean coordinate space. -/
def whitneyAbsUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

private theorem volume_whitney_coordinate_box {n : ℕ} (S : Fin n → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ S i} = ∏ i, volume (S i) := by
  have hBox : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ S i} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' univ.pi S := by
    ext x
    simp [Set.mem_pi]
  rw [hBox, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi hS).nullMeasurableSet, volume_pi_pi]

/-- The complement of the retained region in the cube is a strict strip of
Lebesgue volume `2 ^ n * η`. -/
theorem whitneyAbsStrip_volume_removed {n : ℕ} [NeZero n] {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    volume (whitneyAbsUnitCube n \ (whitneyAbsUnitCube n ∩ {x | η ≤ |x 0|})) =
      ENNReal.ofReal ((2 : ℝ) ^ n * η) := by
  let S (i : Fin n) := if i = 0 then Ioo (-η) η else Icc (-1 : ℝ) 1
  have hBox : whitneyAbsUnitCube n \ (whitneyAbsUnitCube n ∩ {x | η ≤ |x 0|}) =
      {x | ∀ i, x i ∈ S i} := by
    ext x
    constructor
    · intro hx i
      by_cases hi : i = 0
      · subst i
        have hLt : |x 0| < η := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
        simpa only [S, if_pos rfl] using abs_lt.mp hLt
      · simpa only [S, if_neg hi] using hx.1 i
    · intro hx
      have hx₀ : x 0 ∈ Ioo (-η) η := by simpa only [S, if_pos rfl] using hx 0
      have hLt : |x 0| < η := abs_lt.mpr hx₀
      refine ⟨fun i => ?_, fun h => hLt.not_ge h.2⟩
      by_cases hi : i = 0
      · subst i
        exact abs_le.mp (hLt.le.trans hη₁.le)
      · simpa only [S, if_neg hi] using hx i
  have hS (i : Fin n) : MeasurableSet (S i) := by
    by_cases hi : i = 0
    · simpa only [S, if_pos hi] using (measurableSet_Ioo : MeasurableSet (Ioo (-η) η))
    · simpa only [S, if_neg hi] using (measurableSet_Icc : MeasurableSet (Icc (-1 : ℝ) 1))
  rw [hBox, volume_whitney_coordinate_box S hS]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : Fin n))]
  have hCard : ((Finset.univ : Finset (Fin n)).erase 0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hRest : (∏ i ∈ Finset.univ.erase (0 : Fin n), volume (S i)) = (2 : ℝ≥0∞) ^ (n - 1) := by
    calc
      _ = ∏ i ∈ Finset.univ.erase (0 : Fin n), (2 : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [S, if_neg (Finset.mem_erase.mp hi).1, Real.volume_Icc]
        norm_num
      _ = _ := by rw [Finset.prod_const, hCard]
  have hFirst : volume (S 0) = ENNReal.ofReal (2 * η) := by
    simp only [S, if_pos rfl, Real.volume_Ioo]
    congr 1
    ring
  have hPow : (2 : ℝ≥0∞) ^ (n - 1) = ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) := by
    rw [ENNReal.ofReal_pow (by positivity)]
    norm_num
  rw [hRest, hFirst, hPow, ← ENNReal.ofReal_mul' (mul_nonneg (by norm_num) hη.le)]
  congr 1
  calc
    (2 : ℝ) ^ (n - 1) * (2 * η) = 2 ^ (n - 1 + 1) * η := by rw [pow_succ]; ring
    _ = 2 ^ n * η := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))]

private theorem volume_whitney_first_coordinate_eq {n : ℕ} [NeZero n] (s : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | x 0 = s} = 0 := by
  have hPi : volume {p : Fin n → ℝ | p 0 = s} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) 0 s
  exact (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.preimage_null hPi

/-- Replacing the strict strip by its closed version adds only a Lebesgue
null set on the two coordinate levels. -/
theorem whitneyAbsStrip_boundary_volume_zero {n : ℕ} [NeZero n] (η : ℝ) :
    volume ((whitneyAbsUnitCube n ∩ {x | |x 0| ≤ η}) \
      (whitneyAbsUnitCube n \ (whitneyAbsUnitCube n ∩ {x | η ≤ |x 0|}))) = 0 := by
  refine measure_mono_null (t := {x : EuclideanSpace ℝ (Fin n) | x 0 = η} ∪ {x | x 0 = -η})
    ?_ (measure_union_null (volume_whitney_first_coordinate_eq η) (volume_whitney_first_coordinate_eq (-η)))
  intro x hx
  have hGe : η ≤ |x 0| := by
    by_contra! hLt
    exact hx.2 ⟨hx.1.1, fun h => hLt.not_ge h.2⟩
  have he : |x 0| = η := le_antisymm hx.1.2 hGe
  by_cases hs : 0 ≤ x 0
  · exact Or.inl ((abs_of_nonneg hs).symm.trans he)
  · right
    change x 0 = -η
    rw [abs_of_neg (lt_of_not_ge hs)] at he
    linarith

theorem whitneyAbsStrip_volume_closed {n : ℕ} [NeZero n] {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    volume (whitneyAbsUnitCube n ∩ {x | |x 0| ≤ η}) = ENNReal.ofReal ((2 : ℝ) ^ n * η) := by
  let K := whitneyAbsUnitCube n
  let O := K \ (K ∩ {x | η ≤ |x 0|})
  let C := K ∩ {x | |x 0| ≤ η}
  have hSub : O ⊆ C := by
    intro x hx
    have hLt : |x 0| < η := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
    exact ⟨hx.1, hLt.le⟩
  have hRecover : C \ (C \ O) = O := by
    ext x
    constructor
    · intro hx
      by_contra h
      exact hx.2 ⟨hx.1, h⟩
    · exact fun hx => ⟨hSub hx, fun h => h.2 hx⟩
  have hSame : volume (C \ (C \ O)) = volume C :=
    measure_diff_null (whitneyAbsStrip_boundary_volume_zero (n := n) η)
  rw [hRecover] at hSame
  exact hSame.symm.trans (whitneyAbsStrip_volume_removed hη hη₁)

end MathLibrary.Analysis
