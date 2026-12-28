import MathLibrary.Analysis.MonotoneComposition.MonotoneACComposition

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped Interval

/-- Two absolutely continuous restrictions at an adjacent cut glue using the same ordinary derivative. -/
theorem absolutelyContinuousOnInterval_of_adjacent {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf₁ : AbsolutelyContinuousOnInterval f a b) (hf₂ : AbsolutelyContinuousOnInterval f b c) :
    AbsolutelyContinuousOnInterval f a c := by
  refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_integral_increment
    (hab.trans hbc) (hf₁.intervalIntegrable_deriv.trans hf₂.intervalIntegrable_deriv) ?_).1
  intro x hx
  by_cases hxb : x ≤ b
  · have hxAC := hf₁.mono (by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right hxb : uIcc a x ⊆ uIcc a b)
    exact hxAC.integral_deriv_eq_sub.symm
  · have hbx := le_of_not_ge hxb
    have hxAC := hf₂.mono (by
      rw [uIcc_of_le hbx, uIcc_of_le hbc]
      exact Icc_subset_Icc_right hx.2 : uIcc b x ⊆ uIcc b c)
    rw [← intervalIntegral.integral_add_adjacent_intervals hf₁.intervalIntegrable_deriv
      hxAC.intervalIntegrable_deriv, hf₁.integral_deriv_eq_sub, hxAC.integral_deriv_eq_sub]
    ring

/-- Reflecting the argument of an absolutely continuous real function reflects its interval. -/
theorem absolutelyContinuousOnInterval_comp_neg_arg {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => g (-t)) (-b) (-a) := by
  have hInt : IntervalIntegrable (fun t => -deriv g (-t)) volume (-b) (-a) :=
    ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp hg.intervalIntegrable_deriv).symm.neg
  refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_integral_increment
    (neg_le_neg hab) hInt ?_).1
  intro x hx
  have hax : a ≤ -x := by linarith [hx.2]
  have hxb : -x ≤ b := by linarith [hx.1]
  have hxAC := hg.mono (by
    rw [uIcc_of_le hxb, uIcc_of_le hab]
    exact Icc_subset_Icc_left hax : uIcc (-x) b ⊆ uIcc a b)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg,
    hxAC.integral_deriv_eq_sub]
  ring

/-- Absolute continuity of the outer map is preserved by an antitone absolutely continuous inner map. -/
theorem absolutelyContinuousOnInterval_comp_of_antitone {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) (hAnti : AntitoneOn f (Icc a b))
    (hg : AbsolutelyContinuousOnInterval g (f b) (f a)) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  have hEndpoints : f b ≤ f a := hAnti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hReflect := absolutelyContinuousOnInterval_comp_neg_arg hEndpoints hg
  have hMon : MonotoneOn (-f) (Icc a b) := fun _ hx _ hy hxy => neg_le_neg (hAnti hx hy hxy)
  have hComp := (absolutelyContinuousOnInterval_comp_hasDerivAt_ae_of_monotone hab hf.neg hMon hReflect).1
  simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using hComp

/-- Composition with a finitely piecewise monotone, piecewise absolutely continuous inner map.

Math Workspace anchor: h-c2b207850dc03078
-/
theorem absolutelyContinuousOnInterval_comp_of_finite_monotone_pieces
    {f g : ℝ → ℝ} {t : ℕ → ℝ} {n : ℕ} {c d : ℝ} (ht : Monotone t)
    (hRange : MapsTo f (Icc (t 0) (t n)) (Icc c d))
    (hg : AbsolutelyContinuousOnInterval g c d)
    (hPiece : ∀ k < n, AbsolutelyContinuousOnInterval f (t k) (t (k + 1)) ∧
      (MonotoneOn f (Icc (t k) (t (k + 1))) ∨ AntitoneOn f (Icc (t k) (t (k + 1))))) :
    AbsolutelyContinuousOnInterval (g ∘ f) (t 0) (t n) := by
  have hStep : ∀ k < n, AbsolutelyContinuousOnInterval (g ∘ f) (t k) (t (k + 1)) := by
    intro k hk
    have hcd : c ≤ d := (hRange ⟨le_rfl, ht (Nat.zero_le n)⟩).1.trans
      (hRange ⟨le_rfl, ht (Nat.zero_le n)⟩).2
    have hkMem : f (t k) ∈ Icc c d := hRange ⟨ht (Nat.zero_le k), ht hk.le⟩
    have hsMem : f (t (k + 1)) ∈ Icc c d := hRange ⟨ht (Nat.zero_le _), ht hk⟩
    have hG : uIcc (f (t k)) (f (t (k + 1))) ⊆ uIcc c d :=
      (uIcc_of_le hcd) ▸ uIcc_subset_Icc hkMem hsMem
    have hgLocal := hg.mono hG
    rcases hPiece k hk with ⟨hf, hMono | hAnti⟩
    · exact (absolutelyContinuousOnInterval_comp_hasDerivAt_ae_of_monotone
        (ht (Nat.le_succ k)) hf hMono hgLocal).1
    · exact absolutelyContinuousOnInterval_comp_of_antitone
        (ht (Nat.le_succ k)) hf hAnti hgLocal.symm
  have hGlue : ∀ m ≤ n, AbsolutelyContinuousOnInterval (g ∘ f) (t 0) (t m) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_integral_increment
          (f := g ∘ f) (w := 0) le_rfl IntervalIntegrable.refl ?_).1
        intro x hx
        have heq : x = t 0 := le_antisymm hx.2 hx.1
        simp [heq]
    | succ k ih =>
        intro hk
        exact absolutelyContinuousOnInterval_of_adjacent (ht (Nat.zero_le k))
          (ht (Nat.le_succ k)) (ih (Nat.le_of_succ_le hk)) (hStep k hk)
  exact hGlue n le_rfl

end MathLibrary.Analysis
