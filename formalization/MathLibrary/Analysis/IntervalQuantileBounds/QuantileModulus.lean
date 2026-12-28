import MathLibrary.Analysis.IntervalQuantileBounds.IntervalQuantile
import MathLibrary.Analysis.MonotoneInverse.MonotoneInverseLipschitz
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter Set
open scoped NNReal Topology

namespace MathLibrary.Analysis

/-- The usual modulus of a function on the probability interval, as a supremum
of actual differences between inputs at distance at most `δ`. -/
noncomputable def unitIntervalModulus (Q : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {e | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ ∧ e = |Q s - Q t|}

private theorem unitIntervalModulus_values_bddAbove {Q : ℝ → ℝ} {a b δ : ℝ}
    (hMap : MapsTo Q (Icc (0 : ℝ) 1) (Icc a b)) :
    BddAbove {e | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ ∧ e = |Q s - Q t|} := by
  refine ⟨b - a, ?_⟩
  rintro e ⟨s, hs, t, ht, _, rfl⟩
  have hsQ := hMap hs
  have htQ := hMap ht
  rw [abs_le]
  constructor <;> linarith [hsQ.1, hsQ.2, htQ.1, htQ.2]

private theorem zero_mem_unitIntervalModulus_values {Q : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : ℝ) ∈ {e | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ ∧ e = |Q s - Q t|} := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨0, h0, 0, h0, by simpa using hδ, by simp⟩

/-- The supremum modulus of a continuous function with bounded range tends to zero
from the feasible side of its radius. -/
theorem tendsto_unitIntervalModulus_zero {Q : ℝ → ℝ} {a b : ℝ}
    (hCont : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hMap : MapsTo Q (Icc (0 : ℝ) 1) (Icc a b)) :
    Tendsto (unitIntervalModulus Q) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, hUniform⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hCont)
      (ε / 2) (by linarith)
  filter_upwards [Ico_mem_nhdsGE hr] with δ hδ
  have hZero := zero_mem_unitIntervalModulus_values (Q := Q) hδ.1
  have hNonneg : 0 ≤ unitIntervalModulus Q δ :=
    le_csSup (unitIntervalModulus_values_bddAbove hMap) hZero
  have hSmall : unitIntervalModulus Q δ ≤ ε / 2 := by
    apply csSup_le ⟨0, hZero⟩
    rintro e ⟨s, hs, t, ht, hDist, rfl⟩
    have h := hUniform s hs t ht (by rw [Real.dist_eq]; exact hDist.trans_lt hδ.2)
    exact (show |Q s - Q t| < ε / 2 by simpa only [Real.dist_eq] using h).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
  exact hSmall.trans_lt (by linarith)

/-- The two clipped levels move by at most `δ`, so the continuous reference quantile's
actual modulus bounds the error in the perturbed infimum quantile.

Math Workspace anchor: h-5e887d19805a4f7e
-/
theorem intervalQuantile_error_le_modulus {F G : ℝ → ℝ} {a b δ p : ℝ}
    (hab : a ≤ b) (hF : StrictMonoOn F (Icc a b)) (hCont : ContinuousOn F (Icc a b))
    (hZero : F a = 0) (hOne : F b = 1) (hGb : G b = 1)
    (hGMono : MonotoneOn G (Icc a b))
    (hGRight : ∀ x ∈ Icc a b, ContinuousWithinAt G (Icc x b) x)
    (hp : p ∈ Icc (0 : ℝ) 1) (hClose : ∀ x ∈ Icc a b, |G x - F x| ≤ δ) :
    |intervalQuantile G a b p - intervalQuantile F a b p| ≤
      unitIntervalModulus (intervalQuantile F a b) δ := by
  let Q := intervalQuantile F a b
  let q := intervalQuantile G a b p
  let lo := max 0 (p - δ)
  let hi := min 1 (p + δ)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hClose a ⟨le_rfl, hab⟩)
  have hMap : MapsTo Q (Icc (0 : ℝ) 1) (Icc a b) := by
    simpa only [hZero, hOne] using (intervalQuantile_inverse_data hab hF hCont).1
  have hlo : lo ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hp.2])⟩
  have hhi : hi ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [hp.1]), min_le_left _ _⟩
  have hLdist : |lo - p| ≤ δ := by
    have h₁ : p - δ ≤ lo := le_max_right _ _
    have h₂ : lo ≤ p := max_le hp.1 (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hRdist : |hi - p| ≤ δ := by
    have h₁ : hi ≤ p + δ := min_le_right _ _
    have h₂ : p ≤ hi := le_min hp.2 (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hBdd := unitIntervalModulus_values_bddAbove (δ := δ) hMap
  have hLmod : |Q lo - Q p| ≤ unitIntervalModulus Q δ :=
    le_csSup hBdd ⟨lo, hlo, p, hp, hLdist, rfl⟩
  have hRmod : |Q hi - Q p| ≤ unitIntervalModulus Q δ :=
    le_csSup hBdd ⟨hi, hhi, p, hp, hRdist, rfl⟩
  obtain ⟨(hL : Q lo ≤ q), (hR : q ≤ Q hi)⟩ :=
    intervalQuantile_clip_bracket hab hF hCont hZero hOne hGb hGMono hGRight hp hClose
  change |q - Q p| ≤ unitIntervalModulus Q δ
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Q lo - Q p)]
  · linarith [le_abs_self (Q hi - Q p)]

/-- A positive lower increment slope of the reference distribution gives the
explicit quantile bound `δ / μ`.

Math Workspace anchor: h-5e887d19805a4f7e
-/
theorem intervalQuantile_error_le_div_of_lowerSlope {F G : ℝ → ℝ} {a b δ p μ : ℝ}
    (hab : a ≤ b) (hF : StrictMonoOn F (Icc a b)) (hCont : ContinuousOn F (Icc a b))
    (hZero : F a = 0) (hOne : F b = 1) (hGb : G b = 1)
    (hGMono : MonotoneOn G (Icc a b))
    (hGRight : ∀ x ∈ Icc a b, ContinuousWithinAt G (Icc x b) x)
    (hp : p ∈ Icc (0 : ℝ) 1) (hClose : ∀ x ∈ Icc a b, |G x - F x| ≤ δ)
    (hμ : 0 < μ) (hSlope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → μ * (y - x) ≤ F y - F x) :
    |intervalQuantile G a b p - intervalQuantile F a b p| ≤ δ / μ := by
  let Q := intervalQuantile F a b
  let m : ℝ≥0 := ⟨μ, hμ.le⟩
  have hm : 0 < m := hμ
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hClose a ⟨le_rfl, hab⟩)
  have hImage : F '' Icc a b = Icc (0 : ℝ) 1 := by
    rw [hCont.image_Icc_of_monotoneOn hab hF.monotoneOn, hZero, hOne]
  have hLip : LipschitzOnWith m⁻¹ Q (Icc (0 : ℝ) 1) := by
    rw [← hImage]
    apply (lipschitzOnWith_inverse_image_iff_mul_sub_le_sub hF.monotoneOn
      (intervalQuantile_inverse_data hab hF hCont).2.1 hm).mpr
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy'
    · simp
    · exact hSlope x hx y hy hxy'
  apply (intervalQuantile_error_le_modulus hab hF hCont hZero hOne hGb hGMono hGRight hp hClose).trans
  apply csSup_le ⟨0, zero_mem_unitIntervalModulus_values hδ⟩
  rintro e ⟨x, hx, y, hy, hDist, rfl⟩
  have h := hLip.dist_le_mul x hx y hy
  simp only [Real.dist_eq, NNReal.coe_inv] at h
  change |Q x - Q y| ≤ μ⁻¹ * |x - y| at h
  calc
    |Q x - Q y| ≤ μ⁻¹ * |x - y| := h
    _ ≤ μ⁻¹ * δ := mul_le_mul_of_nonneg_left hDist (inv_nonneg.mpr hμ.le)
    _ = δ / μ := by rw [div_eq_mul_inv, mul_comm]

end MathLibrary.Analysis
