import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.EMetricSpace.BoundedVariation

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem variation_lineMap_unit (x y : E) :
    eVariationOn (AffineMap.lineMap x y : ℝ → E) (Icc 0 1) = edist y x := by
  have hvar : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≤ 1 := by
    have h := (monotone_id.monotoneOn (univ : Set ℝ)).eVariationOn_le
      (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    simpa only [univ_inter, id_eq, sub_zero, ENNReal.ofReal_one] using h
  apply le_antisymm
  · calc
      _ ≤ (nndist x y : ℝ≥0∞) * eVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
        (lipschitzWith_lineMap x y).lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ ≤ (nndist x y : ℝ≥0∞) * 1 := mul_le_mul_right hvar _
      _ = _ := by rw [mul_one, ← edist_nndist, edist_comm]
  · have h := eVariationOn.edist_le (AffineMap.lineMap x y : ℝ → E)
      (right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
      (left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
    simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using h

private theorem variation_affineMap (F : ℝ →ᵃ[ℝ] E) {u v : ℝ} (huv : u < v) :
    eVariationOn F (Icc u v) = edist (F v) (F u) := by
  let q (s : ℝ) := (s - u) / (v - u)
  have hd : 0 < v - u := sub_pos.mpr huv
  have hmono : Monotone q := fun _ _ h =>
    div_le_div_of_nonneg_right (sub_le_sub_right h u) hd.le
  have himage : q '' Icc u v = Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨div_nonneg (sub_nonneg.mpr hs.1) hd.le, (div_le_one hd).2 (sub_le_sub_right hs.2 u)⟩
    · intro hx
      have h₀ : 0 ≤ x * (v - u) := mul_nonneg hx.1 hd.le
      have h₁ : x * (v - u) ≤ v - u := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 hd.le
      refine ⟨x * (v - u) + u, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [q, add_sub_cancel_right, mul_div_cancel_right₀ _ hd.ne']
  have heq : EqOn F (AffineMap.lineMap (F u) (F v) ∘ q) (Icc u v) := by
    intro s _
    have hp : AffineMap.lineMap u v (q s) = s := by
      rw [AffineMap.lineMap_apply_ring', show q s * (v - u) = s - u from div_mul_cancel₀ _ hd.ne']
      ring
    rw [Function.comp_apply, ← F.apply_lineMap, hp]
  rw [eVariationOn.congr heq, eVariationOn.comp_eq_of_monotoneOn _ _ (hmono.monotoneOn _), himage]
  exact variation_lineMap_unit _ _

/-- A curve that agrees with an affine map on each node interval has parameter
variation equal to the sum of the consecutive node distances.

Math Workspace anchor: h-b4036a41dc60f2a2
-/
theorem eVariationOn_Icc_eq_sum_of_piecewise_affine (γ : ℝ → E) {n : ℕ} {t : ℕ → ℝ}
    (ht : StrictMonoOn t (Iic n))
    (haff : ∀ i ∈ Finset.range n, ∃ F : ℝ →ᵃ[ℝ] E, EqOn γ F (Icc (t i) (t (i + 1)))) :
    eVariationOn γ (Icc (t 0) (t n)) =
      ∑ i ∈ Finset.range n, edist (γ (t (i + 1))) (γ (t i)) := by
  let w (i : ℕ) := t (min i n)
  have hw : Monotone w := by
    intro i j hij
    exact ht.monotoneOn (show min i n ≤ n from min_le_right i n)
      (show min j n ≤ n from min_le_right j n) (min_le_min_right n hij)
  calc
    eVariationOn γ (Icc (t 0) (t n)) = eVariationOn γ (Icc (w 0) (w n)) := by simp [w]
    _ = ∑ i ∈ Finset.range n, eVariationOn γ (Icc (w i) (w (i + 1))) :=
      (eVariationOn.sum' γ hw).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hlt := ht (i.le_succ.trans hin) hin i.lt_succ_self
      obtain ⟨F, hF⟩ := haff i hi
      simpa only [w, min_eq_left (i.le_succ.trans hin), min_eq_left hin, eVariationOn.congr hF,
        hF (left_mem_Icc.mpr hlt.le), hF (right_mem_Icc.mpr hlt.le)] using variation_affineMap F hlt

end MathLibrary.GeometricMeasureTheory
