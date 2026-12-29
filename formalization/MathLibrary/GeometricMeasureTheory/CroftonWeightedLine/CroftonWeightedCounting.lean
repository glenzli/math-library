import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem crofton_weighted_count_indicator (E s : Set Plane) (u : Plane) (t : ℝ) (c : ℝ≥0∞) :
    crofton_weighted_count E (s.indicator fun _ => c) u t = crofton_count (E ∩ s) u t * c := by
  let F := crofton_line_fiber E u t
  let S : Set F := Subtype.val ⁻¹' s
  let e : S ≃ crofton_line_fiber (E ∩ s) u t := {
    toFun := fun x => ⟨x.val.val, ⟨x.val.property.1, x.property⟩, x.val.property.2⟩
    invFun := fun x => ⟨⟨x.val, x.property.1.1, x.property.2⟩, x.property.1.2⟩
    left_inv := fun x => rfl
    right_inv := fun x => rfl
  }
  change (∑' x : F, (s.indicator fun _ => c) x.val) =
    (crofton_line_fiber (E ∩ s) u t).encard.toENNReal * c
  have hIndicator (x : F) : (s.indicator fun _ => c) x.val = (S.indicator fun _ => c) x := by
    by_cases hx : x.val ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ S from hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ S from hx)]
  simp_rw [hIndicator]
  rw [← tsum_subtype S (fun _ => c)]
  exact (e.tsum_eq (fun _ => c)).trans (ENNReal.tsum_set_const (crofton_line_fiber (E ∩ s) u t) c)

theorem crofton_weighted_count_mono {E : Set Plane} {u : Plane} {t : ℝ}
    {f g : Plane → ℝ≥0∞} (h : f ≤ g) :
    crofton_weighted_count E f u t ≤ crofton_weighted_count E g u t :=
  ENNReal.tsum_le_tsum fun x => h x

theorem crofton_weighted_count_add (E : Set Plane) (u : Plane) (t : ℝ)
    (f g : Plane → ℝ≥0∞) :
    crofton_weighted_count E (f + g) u t =
      crofton_weighted_count E f u t + crofton_weighted_count E g u t :=
  ENNReal.tsum_add

/-- Monotone convergence for the arbitrary nonnegative sum on an actual line
fibre. Finite subsets witness the supremum even when the fibre is uncountable. -/
theorem crofton_weighted_count_iSup (E : Set Plane) (u : Plane) (t : ℝ)
    {f : ℕ → Plane → ℝ≥0∞} (hf : Monotone f) :
    crofton_weighted_count E (fun x => ⨆ n, f n x) u t =
      ⨆ n, crofton_weighted_count E (f n) u t := by
  let F := crofton_line_fiber E u t
  calc
    _ = ⨆ S : Finset F, ⨆ n, ∑ x ∈ S, f n x.val := by
      rw [crofton_weighted_count, ENNReal.tsum_eq_iSup_sum]
      congr with S
      exact ENNReal.finsetSum_iSup_of_monotone (fun a i j hij => hf hij a.val)
    _ = ⨆ n, crofton_weighted_count E (f n) u t := by
      rw [iSup_comm]
      simp only [crofton_weighted_count, ENNReal.tsum_eq_iSup_sum, F]

/-- Extend joint unweighted measurability on Borel subsets to Borel weights. -/
theorem aemeasurable_crofton_weighted_of_indicators (E : Set Plane) (ν : Measure (ℝ × ℝ))
    (hCount : ∀ s : Set Plane, MeasurableSet s →
      AEMeasurable (fun p : ℝ × ℝ => crofton_count (E ∩ s) (crofton_normal p.1) p.2) ν)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun p : ℝ × ℝ => crofton_weighted_count E g (crofton_normal p.1) p.2) ν := by
  refine Measurable.ennreal_induction
    (motive := fun w => AEMeasurable (fun p : ℝ × ℝ =>
      crofton_weighted_count E w (crofton_normal p.1) p.2) ν) ?_ ?_ ?_ hg
  · intro c s hs
    simpa only [crofton_weighted_count_indicator] using (hCount s hs).mul_const c
  · intro f w _ _ _ hLf hLw
    simpa only [crofton_weighted_count_add] using hLf.add hLw
  · intro f _ hfMono hLf
    simpa only [crofton_weighted_count_iSup E _ _ hfMono] using AEMeasurable.iSup hLf

end MathLibrary.GeometricMeasureTheory
