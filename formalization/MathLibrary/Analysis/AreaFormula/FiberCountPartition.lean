import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal Function

/-- A fiber of a map that is injective on pairwise disjoint pieces is in bijection
with the indices of the pieces whose images contain the given target point. -/
theorem encard_fiber_iUnion_toENNReal_eq_tsum_indicator {α β : Type*}
    (f : α → β) (P : ℕ → Set α) (hDisj : Pairwise (Disjoint on P))
    (hInj : ∀ i, InjOn f (P i)) (y : β) :
    ({x ∈ (⋃ i, P i) | f x = y}).encard.toENNReal =
      ∑' i, (f '' P i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let X : Set α := {x ∈ (⋃ i, P i) | f x = y}
  let I : Set ℕ := {i | y ∈ f '' P i}
  have hCover (x : X) : ∃ i, x.val ∈ P i := mem_iUnion.mp x.property.1
  let index (x : X) : ℕ := (hCover x).choose
  have hIndex (x : X) : x.val ∈ P (index x) := (hCover x).choose_spec
  let pick : X → I := fun x => ⟨index x, ⟨x.val, hIndex x, x.property.2⟩⟩
  have hInjective : Function.Injective pick := by
    intro x z heq
    have hSame : index x = index z := congrArg Subtype.val heq
    have hz : z.val ∈ P (index x) := by
      rw [hSame]
      exact hIndex z
    exact Subtype.ext (hInj (index x) (hIndex x) hz (x.property.2.trans z.property.2.symm))
  have hSurjective : Function.Surjective pick := by
    rintro ⟨i, x, hxi, hxf⟩
    let z : X := ⟨x, mem_iUnion.mpr ⟨i, hxi⟩, hxf⟩
    use z
    apply Subtype.ext
    change index z = i
    by_contra hne
    exact disjoint_left.mp (hDisj hne) (hIndex z) hxi
  have hCard : X.encard = I.encard := Set.encard_congr
    (Equiv.ofBijective pick ⟨hInjective, hSurjective⟩)
  have hMeas : MeasurableSet I := (Set.to_countable I).measurableSet
  change X.encard.toENNReal = _
  calc
    X.encard.toENNReal = I.encard.toENNReal := congrArg ENat.toENNReal hCard
    _ = (Measure.count : Measure ℕ) I := (Measure.count_apply hMeas).symm
    _ = ∑' i, I.indicator (fun _ => (1 : ℝ≥0∞)) i := by
      rw [← lintegral_count, lintegral_indicator_const hMeas, one_mul]

/-- The actual fiber count of a countably partitioned map is measurable whenever
the piece images are measurable. -/
theorem measurable_encard_fiber_iUnion {α β : Type*} [MeasurableSpace β]
    (f : α → β) (P : ℕ → Set α) (hDisj : Pairwise (Disjoint on P))
    (hInj : ∀ i, InjOn f (P i)) (hImages : ∀ i, MeasurableSet (f '' P i)) :
    Measurable (fun y => ({x ∈ (⋃ i, P i) | f x = y}).encard.toENNReal) := by
  simp_rw [encard_fiber_iUnion_toENNReal_eq_tsum_indicator f P hDisj hInj]
  exact Measurable.ennreal_tsum fun i => measurable_const.indicator (hImages i)

/-- Integrating the fiber count over a target measure sums the measured images
of the pieces, counting all pieces even when infinitely many images overlap. -/
theorem lintegral_encard_fiber_iUnion {α β : Type*} [MeasurableSpace β]
    (f : α → β) (P : ℕ → Set α) (hDisj : Pairwise (Disjoint on P))
    (hInj : ∀ i, InjOn f (P i)) (hImages : ∀ i, MeasurableSet (f '' P i)) (ν : Measure β) :
    (∫⁻ y, ({x ∈ (⋃ i, P i) | f x = y}).encard.toENNReal ∂ν) = ∑' i, ν (f '' P i) := by
  simp_rw [encard_fiber_iUnion_toENNReal_eq_tsum_indicator f P hDisj hInj]
  rw [lintegral_tsum (fun i => (measurable_const.indicator (hImages i)).aemeasurable)]
  simp_rw [lintegral_indicator_const (hImages _), one_mul]

/-- For Borel pieces of a Polish domain, continuity and injectivity on each
piece give Borel images by Lusin–Souslin. The fiber counts are measurable, and
their integral is the sum of the image measures. -/
theorem lintegral_encard_fiber_iUnion_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (f : α → β) (P : ℕ → Set α) (hDisj : Pairwise (Disjoint on P))
    (hBorel : ∀ i, MeasurableSet (P i)) (hCont : ∀ i, ContinuousOn f (P i))
    (hInj : ∀ i, InjOn f (P i)) (ν : Measure β) :
    Measurable (fun y => ({x ∈ (⋃ i, P i) | f x = y}).encard.toENNReal) ∧
      (∫⁻ y, ({x ∈ (⋃ i, P i) | f x = y}).encard.toENNReal ∂ν) = ∑' i, ν (f '' P i) := by
  have hImages (i : ℕ) : MeasurableSet (f '' P i) :=
    (hBorel i).image_of_continuousOn_injOn (hCont i) (hInj i)
  exact ⟨measurable_encard_fiber_iUnion f P hDisj hInj hImages,
    lintegral_encard_fiber_iUnion f P hDisj hInj hImages ν⟩

end MathLibrary.Analysis
