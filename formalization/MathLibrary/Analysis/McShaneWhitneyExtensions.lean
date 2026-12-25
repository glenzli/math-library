import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Extremal real Lipschitz extensions

The usual real extension theorem applies after adjoining one point whose
prescribed value satisfies every cone constraint. This identifies the full
interval of attainable values and gives the extremal extensions.
-/

namespace MathLibrary.Analysis

open Set
open scoped NNReal

variable {M : Type*} [PseudoMetricSpace M]

/-- The lower extension candidate is the real supremum of the lower cones. -/
noncomputable def mcShaneWhitneyLower (A : Set M) (L : ℝ≥0) (f : M → ℝ) (x : M) : ℝ :=
  sSup (range fun a : A => f a - (L : ℝ) * dist (a : M) x)

/-- The upper extension candidate is the real infimum of the upper cones. -/
noncomputable def mcShaneWhitneyUpper (A : Set M) (L : ℝ≥0) (f : M → ℝ) (x : M) : ℝ :=
  sInf (range fun a : A => f a + (L : ℝ) * dist (a : M) x)

private theorem lipschitz_extension_cone_bounds {A : Set M} {L : ℝ≥0} {f F : M → ℝ}
    (hF : LipschitzWith L F) (he : EqOn F f A) (x : M) :
    ∀ a ∈ A, f a - (L : ℝ) * dist a x ≤ F x ∧ F x ≤ f a + (L : ℝ) * dist a x := by
  intro a ha
  have h := hF.dist_le_mul a x
  rw [he ha, Real.dist_eq] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

/-- The two cone ranges really have these finite extremal bounds in `ℝ`. -/
theorem mcShaneWhitney_isLUB_isGLB {A : Set M} {L : ℝ≥0} {f : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (x : M) :
    IsLUB (range fun a : A => f a - (L : ℝ) * dist (a : M) x) (mcShaneWhitneyLower A L f x) ∧
      IsGLB (range fun a : A => f a + (L : ℝ) * dist (a : M) x) (mcShaneWhitneyUpper A L f x) := by
  obtain ⟨F, hF, he⟩ := hf.extend_real
  have hBound := lipschitz_extension_cone_bounds hF he.symm x
  letI : Nonempty A := hA.to_subtype
  refine ⟨isLUB_csSup (range_nonempty _) ⟨F x, ?_⟩, isGLB_csInf (range_nonempty _) ⟨F x, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact (hBound a a.2).1
  · rintro _ ⟨a, rfl⟩
    exact (hBound a a.2).2

private theorem mcShaneWhitney_mem_interval_iff {A : Set M} {L : ℝ≥0} {f : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (x : M) (t : ℝ) :
    t ∈ Icc (mcShaneWhitneyLower A L f x) (mcShaneWhitneyUpper A L f x) ↔
      ∀ a ∈ A, f a - (L : ℝ) * dist a x ≤ t ∧ t ≤ f a + (L : ℝ) * dist a x := by
  obtain ⟨hLower, hUpper⟩ := mcShaneWhitney_isLUB_isGLB hA hf x
  constructor
  · intro ht a ha
    exact ⟨(hLower.1 ⟨⟨a, ha⟩, rfl⟩).trans ht.1, ht.2.trans (hUpper.1 ⟨⟨a, ha⟩, rfl⟩)⟩
  · intro ht
    refine ⟨hLower.2 ?_, hUpper.2 ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (ht a a.2).1
    · rintro _ ⟨a, rfl⟩
      exact (ht a a.2).2

private theorem exists_lipschitz_extension_of_cone_bounds {A : Set M} {L : ℝ≥0} {f : M → ℝ}
    (hf : LipschitzOnWith L f A) {x : M} {t : ℝ}
    (ht : ∀ a ∈ A, f a - (L : ℝ) * dist a x ≤ t ∧ t ≤ f a + (L : ℝ) * dist a x) :
    ∃ F : M → ℝ, LipschitzWith L F ∧ EqOn F f A ∧ F x = t := by
  classical
  let g (y : M) := if y = x then t else f y
  have hx : g x = t := if_pos rfl
  have he : EqOn g f A := by
    intro a ha
    by_cases hax : a = x
    · subst a
      obtain ⟨hl, hu⟩ := ht x ha
      simp only [dist_self, mul_zero, sub_zero, add_zero] at hl hu
      exact hx.trans (le_antisymm hu hl)
    · exact if_neg hax
  have hCross (a : M) (ha : a ∈ A) : dist (g a) (g x) ≤ L * dist a x := by
    rw [he ha, hx, Real.dist_eq]
    obtain ⟨hl, hu⟩ := ht a ha
    exact abs_le.mpr ⟨by linarith only [hu], by linarith only [hl]⟩
  have hg : LipschitzOnWith L g (insert x A) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rcases mem_insert_iff.mp ha with hax | haA
    · subst a
      rcases mem_insert_iff.mp hb with hbx | hbA
      · subst b
        simp
      · simpa only [dist_comm] using hCross b hbA
    · rcases mem_insert_iff.mp hb with hbx | hbA
      · subst b
        exact hCross a haA
      · rw [he haA, he hbA]
        exact hf.dist_le_mul a haA b hbA
  obtain ⟨F, hF, hgF⟩ := hg.extend_real
  exact ⟨F, hF, fun a ha => (hgF (mem_insert_of_mem x ha)).symm.trans (he ha),
    (hgF (mem_insert x A)).symm.trans hx⟩

/-- At a fixed point, the values of all global extensions with the original
Lipschitz bound are exactly the closed interval between the envelopes. -/
theorem mcShaneWhitney_extensionValues {A : Set M} {L : ℝ≥0} {f : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (x : M) :
    {t | ∃ F : M → ℝ, LipschitzWith L F ∧ EqOn F f A ∧ F x = t} =
      Icc (mcShaneWhitneyLower A L f x) (mcShaneWhitneyUpper A L f x) := by
  ext t
  constructor
  · rintro ⟨F, hF, he, rfl⟩
    exact (mcShaneWhitney_mem_interval_iff hA hf x (F x)).mpr (lipschitz_extension_cone_bounds hF he x)
  · intro ht
    exact exists_lipschitz_extension_of_cone_bounds hf ((mcShaneWhitney_mem_interval_iff hA hf x t).mp ht)

private theorem mcShaneWhitney_lower_le_upper {A : Set M} {L : ℝ≥0} {f : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (x : M) :
    mcShaneWhitneyLower A L f x ≤ mcShaneWhitneyUpper A L f x := by
  obtain ⟨F, hF, he⟩ := hf.extend_real
  have h := (mcShaneWhitney_mem_interval_iff hA hf x (F x)).mpr
    (lipschitz_extension_cone_bounds hF he.symm x)
  exact h.1.trans h.2

/-- Both envelopes are global extensions with the original constant, and
they bound every other such extension pointwise. -/
theorem mcShaneWhitney_extremal_extensions {A : Set M} {L : ℝ≥0} {f : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) :
    LipschitzWith L (mcShaneWhitneyLower A L f) ∧ EqOn (mcShaneWhitneyLower A L f) f A ∧
      LipschitzWith L (mcShaneWhitneyUpper A L f) ∧ EqOn (mcShaneWhitneyUpper A L f) f A ∧
      ∀ F : M → ℝ, LipschitzWith L F → EqOn F f A →
        mcShaneWhitneyLower A L f ≤ F ∧ F ≤ mcShaneWhitneyUpper A L f := by
  have hBounds (F : M → ℝ) (hF : LipschitzWith L F) (he : EqOn F f A) (x : M) :=
    (mcShaneWhitney_mem_interval_iff hA hf x (F x)).mpr (lipschitz_extension_cone_bounds hF he x)
  have hAttain {x : M} {t : ℝ}
      (ht : t ∈ Icc (mcShaneWhitneyLower A L f x) (mcShaneWhitneyUpper A L f x)) :
      ∃ F : M → ℝ, LipschitzWith L F ∧ EqOn F f A ∧ F x = t := by
    simpa only [← mcShaneWhitney_extensionValues hA hf x, mem_setOf_eq] using ht
  have hLower (x : M) := hAttain ⟨le_rfl, mcShaneWhitney_lower_le_upper hA hf x⟩
  have hUpper (x : M) := hAttain ⟨mcShaneWhitney_lower_le_upper hA hf x, le_rfl⟩
  refine ⟨LipschitzWith.of_le_add_mul L ?_, ?_, LipschitzWith.of_le_add_mul L ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨F, hF, he, hy⟩ := hLower y
    exact (hBounds F hF he x).1.trans (hy ▸ hF.le_add_mul x y)
  · intro x hx
    obtain ⟨F, _, he, hy⟩ := hLower x
    exact hy.symm.trans (he hx)
  · intro x y
    obtain ⟨F, hF, he, hx⟩ := hUpper x
    rw [← hx]
    exact (hF.le_add_mul x y).trans (add_le_add_left (hBounds F hF he y).2 _)
  · intro x hx
    obtain ⟨F, _, he, hy⟩ := hUpper x
    exact hy.symm.trans (he hx)
  · exact fun F hF he => ⟨fun x => (hBounds F hF he x).1, fun x => (hBounds F hF he x).2⟩

/-- A point has exactly one possible extension value precisely when the
envelopes agree there. -/
theorem mcShaneWhitney_uniqueValue_iff {A : Set M} {L : ℝ≥0} {f : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (x : M) :
    (∃! t, ∃ F : M → ℝ, LipschitzWith L F ∧ EqOn F f A ∧ F x = t) ↔
      mcShaneWhitneyLower A L f x = mcShaneWhitneyUpper A L f x := by
  have hOrder := mcShaneWhitney_lower_le_upper hA hf x
  have hMem (t : ℝ) :
      (∃ F : M → ℝ, LipschitzWith L F ∧ EqOn F f A ∧ F x = t) ↔
        t ∈ Icc (mcShaneWhitneyLower A L f x) (mcShaneWhitneyUpper A L f x) :=
    congrArg (fun S : Set ℝ => t ∈ S) (mcShaneWhitney_extensionValues hA hf x) |>.to_iff
  constructor
  · rintro ⟨t, _, hUnique⟩
    exact (hUnique _ ((hMem _).mpr ⟨le_rfl, hOrder⟩)).trans
      (hUnique _ ((hMem _).mpr ⟨hOrder, le_rfl⟩)).symm
  · intro hEq
    refine ⟨_, (hMem _).mpr ⟨le_rfl, hOrder⟩, fun t ht => ?_⟩
    have hIn := (hMem t).mp ht
    exact le_antisymm (hIn.2.trans_eq hEq.symm) hIn.1

private theorem mcShaneWhitney_le_add_of_pointwise_le_add {A : Set M} {L : ℝ≥0} {f g : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (hg : LipschitzOnWith L g A)
    {ε : ℝ} (hfg : ∀ a ∈ A, f a ≤ g a + ε) (x : M) :
    mcShaneWhitneyLower A L f x ≤ mcShaneWhitneyLower A L g x + ε ∧
      mcShaneWhitneyUpper A L f x ≤ mcShaneWhitneyUpper A L g x + ε := by
  obtain ⟨hfLower, hfUpper⟩ := mcShaneWhitney_isLUB_isGLB hA hf x
  obtain ⟨hgLower, hgUpper⟩ := mcShaneWhitney_isLUB_isGLB hA hg x
  constructor
  · apply hfLower.2
    rintro _ ⟨a, rfl⟩
    have h := hgLower.1 (mem_range_self a)
    linarith only [h, hfg a a.2]
  · rw [← sub_le_iff_le_add]
    apply hgUpper.2
    rintro _ ⟨a, rfl⟩
    have h := hfUpper.1 (mem_range_self a)
    linarith only [h, hfg a a.2]

/-- Uniform perturbation of the data on one fixed set changes each extremal
extension by at most the same tolerance throughout the space. -/
theorem mcShaneWhitney_stable {A : Set M} {L : ℝ≥0} {f g : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (hg : LipschitzOnWith L g A)
    {ε : ℝ} (hfg : ∀ a ∈ A, |f a - g a| ≤ ε) (x : M) :
    |mcShaneWhitneyLower A L f x - mcShaneWhitneyLower A L g x| ≤ ε ∧
      |mcShaneWhitneyUpper A L f x - mcShaneWhitneyUpper A L g x| ≤ ε := by
  have hFor := mcShaneWhitney_le_add_of_pointwise_le_add hA hf hg
    (fun a ha => by linarith only [(abs_le.mp (hfg a ha)).2]) x
  have hBack := mcShaneWhitney_le_add_of_pointwise_le_add hA hg hf
    (fun a ha => by linarith only [(abs_le.mp (hfg a ha)).1]) x
  exact ⟨abs_le.mpr ⟨by linarith only [hBack.1], by linarith only [hFor.1]⟩,
    abs_le.mpr ⟨by linarith only [hBack.2], by linarith only [hFor.2]⟩⟩

end MathLibrary.Analysis
