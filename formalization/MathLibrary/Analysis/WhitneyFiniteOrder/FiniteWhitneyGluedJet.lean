import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyGapGeometry
import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapBlendDef

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set MathLibrary.Analysis.Whitney
open scoped ContDiff Topology

/-- The derivative candidate uses the data on the compact set, the derivatives of
the blend on bounded gaps, and Taylor expressions on the exterior rays. -/
noncomputable def gluedJet (m j : ℕ) (E : Set ℝ) (f : ℕ → ℝ → ℝ) (χ : ℝ → ℝ)
    (a b x : ℝ) : ℝ := by
  classical
  exact if x ∈ E then f j x
    else if hGap : ∃ g : Gap E, x ∈ Ioo g.left g.right then
      iteratedDeriv j (gapSmoothBlend m f χ hGap.choose.left hGap.choose.right) x
    else if x < a then jetTaylor m j f a x else jetTaylor m j f b x

/-- Each candidate restricts to the specified jet on the closed set. -/
theorem gluedJet_eqOn_set {E : Set ℝ} (m j : ℕ) (f : ℕ → ℝ → ℝ)
    (χ : ℝ → ℝ) (a b : ℝ) : EqOn (gluedJet m j E f χ a b) (f j) E := by
  intro x hx
  simp only [gluedJet, if_pos hx]

/-- On each bounded gap the candidates are the derivatives of a single blend. -/
theorem gluedJet_eqOn_gap {E : Set ℝ} (m j : ℕ) (f : ℕ → ℝ → ℝ)
    (χ : ℝ → ℝ) (a b : ℝ) (g : Gap E) :
    EqOn (gluedJet m j E f χ a b)
      (iteratedDeriv j (gapSmoothBlend m f χ g.left g.right)) (Ioo g.left g.right) := by
  intro x hx
  let hGap : ∃ h : Gap E, x ∈ Ioo h.left h.right := ⟨g, hx⟩
  have hOutside : x ∉ E := fun h => Set.disjoint_left.mp g.disjoint hx h
  have hChosen : hGap.choose = g := Gap.eq_of_mem_inter hGap.choose_spec hx
  simp only [gluedJet, if_neg hOutside, dif_pos hGap, hChosen]

/-- The entire left exterior interval uses the same Taylor expression. -/
theorem gluedJet_eqOn_left {E : Set ℝ} (m j : ℕ) (f : ℕ → ℝ → ℝ)
    (χ : ℝ → ℝ) {a b : ℝ} (ha : IsLeast E a) :
    EqOn (gluedJet m j E f χ a b) (jetTaylor m j f a) (Iio a) := by
  intro x hx
  have hOutside : x ∉ E := fun h => (not_lt_of_ge (ha.2 h)) hx
  have hNoGap : ¬ ∃ h : Gap E, x ∈ Ioo h.left h.right := by
    rintro ⟨h, hxGap⟩
    exact (not_lt_of_ge (ha.2 h.left_mem)) (hxGap.1.trans hx)
  simp only [gluedJet, if_neg hOutside, dif_neg hNoGap, if_pos (show x < a from hx)]

/-- The entire right exterior interval uses the same Taylor expression. -/
theorem gluedJet_eqOn_right {E : Set ℝ} (m j : ℕ) (f : ℕ → ℝ → ℝ)
    (χ : ℝ → ℝ) {a b : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) :
    EqOn (gluedJet m j E f χ a b) (jetTaylor m j f b) (Ioi b) := by
  intro x hx
  have hOutside : x ∉ E := fun h => (not_lt_of_ge (hb.2 h)) hx
  have hNoGap : ¬ ∃ h : Gap E, x ∈ Ioo h.left h.right := by
    rintro ⟨h, hxGap⟩
    exact (not_lt_of_ge (hb.2 h.right_mem)) (hx.trans hxGap.2)
  have hNotLeft : ¬ x < a := not_lt_of_ge ((ha.2 hb.1).trans hx.le)
  simp only [gluedJet, if_neg hOutside, dif_neg hNoGap, if_neg hNotLeft]

end MathLibrary.Analysis.WhitneyFiniteOrder
