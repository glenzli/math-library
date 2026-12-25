import MathLibrary.InformationTheory.BernoulliRelativeEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Differentiation in the interior and the strict quadratic lower bound of Exercise 4.2. -/

namespace MathLibrary.InformationTheory

open Set Filter
open scoped Topology

noncomputable section

/-- The log-odds ratio of two probability parameters. -/
def bernoulliLogRatioSlope (q p : ℝ) : ℝ :=
  Real.log (q * (1 - p) / (p * (1 - q)))

private theorem bernoulliSlope_split {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    bernoulliLogRatioSlope q p = Real.log q - Real.log p - (Real.log (1 - q) - Real.log (1 - p)) := by
  have hqc := sub_pos.mpr hq.2
  have hpc := sub_pos.mpr hp.2
  rw [bernoulliLogRatioSlope, Real.log_div (mul_ne_zero hq.1.ne' hpc.ne') (mul_ne_zero hp.1.ne' hqc.ne'),
    Real.log_mul hq.1.ne' hpc.ne', Real.log_mul hp.1.ne' hqc.ne']
  ring

private theorem one_sub_hasDerivAt (q : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
  simpa using (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)

/-- Both log derivatives in the Bernoulli divergence combine into the log-odds ratio. -/
theorem bernoulliLogRatio_hasDerivAt {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => bernoulliLogRatio x p) (bernoulliLogRatioSlope q p) q := by
  have h₁ := (Real.hasDerivAt_log hq.1.ne').sub_const (Real.log p)
  have h₂ := ((one_sub_hasDerivAt q).log (sub_pos.mpr hq.2).ne').sub_const (Real.log (1 - p))
  have hd := ((hasDerivAt_id q).mul h₁).add ((one_sub_hasDerivAt q).mul h₂)
  have he : (fun x => bernoulliLogRatio x p) =ᶠ[𝓝 q]
      (fun x => x * (Real.log x - Real.log p) + (1 - x) * (Real.log (1 - x) - Real.log (1 - p))) := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx
    rw [bernoulliLogRatio, Real.log_div hx.1.ne' hp.1.ne',
      Real.log_div (sub_pos.mpr hx.2).ne' (sub_pos.mpr hp.2).ne']
  convert hd.congr_of_eventuallyEq he using 1
  rw [bernoulliSlope_split hq hp]
  simp only [id_eq]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
  ring

/-- The derivative of the log-odds ratio with respect to the first parameter. -/
theorem bernoulliLogRatioSlope_hasDerivAt {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => bernoulliLogRatioSlope x p) (1 / (q * (1 - q))) q := by
  have h₁ := (Real.hasDerivAt_log hq.1.ne').sub_const (Real.log p)
  have h₂ := ((one_sub_hasDerivAt q).log (sub_pos.mpr hq.2).ne').sub_const (Real.log (1 - p))
  have he : (fun x => bernoulliLogRatioSlope x p) =ᶠ[𝓝 q]
      (fun x => Real.log x - Real.log p - (Real.log (1 - x) - Real.log (1 - p))) := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx using bernoulliSlope_split hx hp
  convert (h₁.sub h₂).congr_of_eventuallyEq he using 1
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
  ring

/-- The first and second derivatives of the interior Bernoulli divergence. -/
theorem bernoulliLogRatio_derivatives {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    deriv (fun x => bernoulliLogRatio x p) q = bernoulliLogRatioSlope q p ∧
      deriv (deriv (fun x => bernoulliLogRatio x p)) q = 1 / (q * (1 - q)) := by
  refine ⟨(bernoulliLogRatio_hasDerivAt hq hp).deriv, ?_⟩
  have he : deriv (fun x => bernoulliLogRatio x p) =ᶠ[𝓝 q] fun x => bernoulliLogRatioSlope x p := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx using (bernoulliLogRatio_hasDerivAt hx hp).deriv
  exact ((bernoulliLogRatioSlope_hasDerivAt hq hp).congr_of_eventuallyEq he).deriv

/-- With fixed interior reference, the divergence strictly increases above the reference rate. -/
theorem bernoulliLogRatio_strictMonoOn_above {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun q => bernoulliLogRatio q p) (Ioo p 1) := by
  have hq {x} (h : x ∈ Ioo p 1) : x ∈ Ioo 0 1 := ⟨hp.1.trans h.1, h.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo p 1)
    (fun _ h => (bernoulliLogRatio_hasDerivAt (hq h) hp).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro q hy
  have hpos := mul_pos hp.1 (sub_pos.mpr hy.2)
  rw [(bernoulliLogRatio_hasDerivAt (hq hy) hp).deriv, bernoulliLogRatioSlope]
  exact Real.log_pos ((lt_div_iff₀ hpos).2 (by nlinarith [hy.1]))

private def quadraticGap (q p : ℝ) : ℝ := bernoulliLogRatio q p - 2 * (q - p) ^ 2

private def quadraticGapSlope (q p : ℝ) : ℝ := bernoulliLogRatioSlope q p - 4 * (q - p)

private theorem quadraticGap_hasDerivAt {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => quadraticGap x p) (quadraticGapSlope q p) q := by
  have hq₂ := (((hasDerivAt_id q).sub_const p).pow 2).const_mul (2 : ℝ)
  convert (bernoulliLogRatio_hasDerivAt hq hp).sub hq₂ using 1
  simp only [quadraticGapSlope, id_eq]
  ring

private theorem quadraticGapSlope_hasDerivAt {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => quadraticGapSlope x p) ((1 - 2 * q) ^ 2 / (q * (1 - q))) q := by
  have hq₁ := ((hasDerivAt_id q).sub_const p).const_mul (4 : ℝ)
  convert (bernoulliLogRatioSlope_hasDerivAt hq hp).sub hq₁ using 1
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
  ring

private theorem quadraticGapSlope_strictMonoOn {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun q => quadraticGapSlope q p) (Ioo (0 : ℝ) 1) := by
  have hsegment {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
      (hab : a < b) (hmid : (1 / 2 : ℝ) ∉ Ioo a b) : quadraticGapSlope a p < quadraticGapSlope b p := by
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    have hmono : StrictMonoOn (fun q => quadraticGapSlope q p) (Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun _ hx => (quadraticGapSlope_hasDerivAt (hsub hx) hp).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro x hx
      have hx' := hsub (Ioo_subset_Icc_self hx)
      have hn : x ≠ 1 / 2 := fun he => hmid (he ▸ hx)
      have hz : 1 - 2 * x ≠ 0 := fun he => hn (by linarith)
      rw [(quadraticGapSlope_hasDerivAt hx' hp).deriv]
      exact div_pos (sq_pos_of_ne_zero hz) (mul_pos hx'.1 (sub_pos.mpr hx'.2))
    exact hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  intro a ha b hb hab
  by_cases h : (1 / 2 : ℝ) ∈ Ioo a b
  · have hh : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    exact (hsegment ha hh h.1 (by simp)).trans (hsegment hh hb h.2 (by simp))
  · exact hsegment ha hb hab h

private theorem quadraticGap_positive {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hne : q ≠ p) : 0 < quadraticGap q p := by
  have hm := quadraticGapSlope_strictMonoOn hp
  have hzero : quadraticGap p p = 0 := by simp [quadraticGap, bernoulliLogRatio]
  have hs : quadraticGapSlope p p = 0 := by simp [quadraticGapSlope, bernoulliLogRatioSlope]
  rcases lt_or_gt_of_ne hne with h | h
  · have hsub : Icc q p ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨hq.1.trans_le hx.1, hx.2.trans_lt hp.2⟩
    have ha : StrictAntiOn (fun x => quadraticGap x p) (Icc q p) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc q p)
        (fun _ hx => (quadraticGap_hasDerivAt (hsub hx) hp).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro x hx
      have hx' := hsub (Ioo_subset_Icc_self hx)
      rw [(quadraticGap_hasDerivAt hx' hp).deriv, ← hs]
      exact hm hx' hp hx.2
    exact hzero ▸ ha ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
  · have hsub : Icc p q ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
    have hm' : StrictMonoOn (fun x => quadraticGap x p) (Icc p q) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc p q)
        (fun _ hx => (quadraticGap_hasDerivAt (hsub hx) hp).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro x hx
      have hx' := hsub (Ioo_subset_Icc_self hx)
      rw [(quadraticGap_hasDerivAt hx' hp).deriv, ← hs]
      exact hm hp hx' hx.1
    exact hzero ▸ hm' ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h

/-- The sharp quadratic lower bound in the exercise, with equality precisely at the reference
parameter. The isolated zero of the gap's second derivative does not spoil strictness. -/
theorem bernoulliLogRatio_quadratic_lower_bound {q p : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    2 * (q - p) ^ 2 ≤ bernoulliLogRatio q p ∧
      (bernoulliLogRatio q p = 2 * (q - p) ^ 2 ↔ q = p) := by
  by_cases h : q = p
  · subst q
    simp [bernoulliLogRatio]
  · have hs := quadraticGap_positive hq hp h
    change 0 < bernoulliLogRatio q p - 2 * (q - p) ^ 2 at hs
    exact ⟨(sub_pos.1 hs).le, ⟨fun he => False.elim ((sub_pos.1 hs).ne' he), fun he => False.elim (h he)⟩⟩

end

end MathLibrary.InformationTheory
