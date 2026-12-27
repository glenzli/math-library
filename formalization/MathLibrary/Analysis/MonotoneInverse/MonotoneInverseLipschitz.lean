import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.Order.Compact

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace MathLibrary.Analysis

/-- An almost-everywhere lower bound on the derivative of a monotone function
bounds every ordered increment on its closed interval.

Math Workspace anchor: h-96abd4a30ae7b76e
-/
theorem mul_sub_le_sub_of_monotoneOn_of_ae_le_deriv {f : ℝ → ℝ} {a b m : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hDeriv : ∀ᵐ x ∂volume.restrict (Icc a b), m ≤ deriv f x)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    m * (t - s) ≤ f t - f s := by
  have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hMono : MonotoneOn f (uIcc s t) := by
    rw [uIcc_of_le hst]
    exact hf.mono hSub
  have hAlong : (fun _ : ℝ => m) ≤ᵐ[volume.restrict (Icc s t)] deriv f :=
    hDeriv.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl))
  have hIntegrated := hMono.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hf hs ht hst))] at hIntegrated
  calc
    m * (t - s) = ∫ _ in s..t, m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in s..t, deriv f x :=
      intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const
        hMono.intervalIntegrable_deriv hAlong
    _ ≤ f t - f s := hIntegrated.2

private theorem dist_eq_sub_of_ordered {s t : ℝ} (hst : s ≤ t) : dist t s = t - s := by
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- On the actual image, the inverse Lipschitz bound is equivalent to the
ordered incremental bound for the monotone forward map. -/
theorem lipschitzOnWith_inverse_image_iff_mul_sub_le_sub {S : Set ℝ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f S) (hg : LeftInvOn g f S) {m : ℝ≥0} (hm : 0 < m) :
    LipschitzOnWith m⁻¹ g (f '' S) ↔
      ∀ s ∈ S, ∀ t ∈ S, s ≤ t → (m : ℝ) * (t - s) ≤ f t - f s := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t) :
      (dist t s ≤ ((m⁻¹ : ℝ≥0) : ℝ) * dist (f t) (f s)) ↔
        (m : ℝ) * (t - s) ≤ f t - f s := by
    rw [dist_eq_sub_of_ordered hst, dist_eq_sub_of_ordered (hf hs ht hst),
      NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀ hmR, mul_comm (t - s)]
  constructor
  · intro h s hs t ht hst
    apply (hd s t hs ht hst).mp
    simpa only [hg ht, hg hs] using
      h.dist_le_mul (f t) (mem_image_of_mem _ ht) (f s) (mem_image_of_mem _ hs)
  · intro h
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hg hs, hg ht]
    rcases le_total s t with hst | hts
    · rw [dist_comm s t, dist_comm (f s) (f t)]
      exact (hd s t hs ht hst).mpr (h s hs t ht hst)
    · exact (hd t s ht hs hts).mpr (h t ht s hs hts)

/-- At an interior point of differentiability, an ordered lower increment
bound passes to the actual derivative. -/
theorem le_deriv_of_mul_sub_le_sub_on_Icc {f : ℝ → ℝ} {a b m x : ℝ}
    (hx : x ∈ Ioo a b) (hd : DifferentiableAt ℝ f x)
    (hLower : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → m * (t - s) ≤ f t - f s) :
    m ≤ deriv f x := by
  apply ge_of_tendsto (hd.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  change x < y ∧ y < b at hy
  rw [slope_def_field]
  exact (le_div_iff₀ (sub_pos.mpr hy.1)).mpr
    (hLower x ⟨hx.1.le, hx.2.le⟩ y ⟨hx.1.le.trans hy.1.le, hy.2.le⟩ hy.1.le)

/-- For a continuous strictly increasing function on a closed interval, the
inverse has Lipschitz constant at most the reciprocal of `m` exactly when
`m` is an almost-everywhere lower bound on the forward derivative.

Math Workspace anchor: h-96abd4a30ae7b76e
-/
theorem lipschitzOnWith_monotone_inverse_iff_ae_le_deriv {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hCont : ContinuousOn f (Icc a b)) (hMono : StrictMonoOn f (Icc a b))
    (hg : LeftInvOn g f (Icc a b)) {m : ℝ≥0} (hm : 0 < m) :
    LipschitzOnWith m⁻¹ g (Icc (f a) (f b)) ↔
      ∀ᵐ x ∂volume.restrict (Icc a b), (m : ℝ) ≤ deriv f x := by
  have hf := hMono.monotoneOn
  rw [← hCont.image_Icc_of_monotoneOn hab hf, lipschitzOnWith_inverse_image_iff_mul_sub_le_sub hf hg hm]
  constructor
  · intro hLower
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hMonoOpen := hf.mono Ioo_subset_Icc_self
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b)),
      hMonoOpen.ae_differentiableWithinAt measurableSet_Ioo] with x hx hd
    exact le_deriv_of_mul_sub_le_sub_on_Icc hx (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)) hLower
  · intro hDeriv s hs t ht hst
    exact mul_sub_le_sub_of_monotoneOn_of_ae_le_deriv hf hDeriv hs ht hst

end MathLibrary.Analysis
