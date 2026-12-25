import MathLibrary.Analysis.UniformImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Parameter differentiation of Darboux improper integrals

Joint continuity controls differentiation on a compact cutoff rectangle.
Uniform small tails for the derivative integrals and a single convergent
value for the original integral then give the improper parameter derivative.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

private theorem parameter_slice_continuousOn {u : ℝ → ℝ → ℝ} {J : Set ℝ} {a R t : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (J ×ˢ Ici a)) (hR : a ≤ R) (ht : t ∈ J) :
    ContinuousOn (u t) (uIcc a R) := by
  rw [uIcc_of_le hR]
  exact hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx.1⟩)

private theorem darboux_cutoff_error_bound {f g : ℝ → ℝ} {a b C : ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b))
    (hbound : ∀ x ∈ uIcc a b, |f x - g x| ≤ C) :
    |orientedIntegral f a b - orientedIntegral g a b| ≤ C * |b - a| := by
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hf,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hg,
    ← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun x => f x - g x)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x (uIoc_subset_uIcc hx))

private theorem parameter_cutoff_continuousOn {u : ℝ → ℝ → ℝ} {J : Set ℝ} {a R : ℝ}
    (hJ : IsCompact J) (hu : ContinuousOn (Function.uncurry u) (J ×ˢ Ici a))
    (hR : a ≤ R) : ContinuousOn (fun t => orientedIntegral (u t) a R) J := by
  have hrect : J ×ˢ Icc a R ⊆ J ×ˢ Ici a := fun _ h => ⟨h.1, h.2.1⟩
  have hUc := (hJ.prod isCompact_Icc).uniformContinuousOn_of_continuous (hu.mono hrect)
  have hlen : 0 ≤ R - a := sub_nonneg.mpr hR
  have hden : 0 < R - a + 1 := by linarith
  refine (Metric.uniformContinuousOn_iff.mpr (fun ε hε => ?_)).continuousOn
  let C := ε / (R - a + 1)
  have hC : 0 < C := div_pos hε hden
  obtain ⟨δ, hδ, hlocal⟩ := Metric.uniformContinuousOn_iff.mp hUc C hC
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  have hbound (x : ℝ) (hx : x ∈ uIcc a R) : |u s x - u t x| ≤ C := by
    rw [uIcc_of_le hR] at hx
    have hd : dist (s, x) (t, x) < δ := by
      simpa [Prod.dist_eq] using hst
    exact (hlocal (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩ hd).le
  have hI := darboux_cutoff_error_bound (parameter_slice_continuousOn hu hR hs)
    (parameter_slice_continuousOn hu hR ht) hbound
  have hEq : C * (R - a + 1) = ε := div_mul_cancel₀ _ hden.ne'
  rw [Real.dist_eq]
  exact hI.trans_lt (by rw [abs_of_nonneg hlen]; linarith only [mul_add C (R - a) 1, mul_one C, hEq, hC])

/-- On a finite cutoff, jointly continuous parameter derivatives
differentiate the actual Darboux integral at interior parameter points. -/
theorem hasDerivAt_darboux_parameter_cutoff {u d : ℝ → ℝ → ℝ} {p q a R t : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc p q ×ˢ Ici a))
    (hd : ContinuousOn (Function.uncurry d) (Icc p q ×ˢ Ici a))
    (hdu : ∀ x ∈ Ici a, ∀ s ∈ Icc p q, HasDerivWithinAt (fun v => u v x) (d s x) (Icc p q) s)
    (hR : a ≤ R) (ht : t ∈ Ioo p q) :
    HasDerivAt (fun s => orientedIntegral (u s) a R) (orientedIntegral (d t) a R) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hDrect := hd.norm.mono (show Icc p q ×ˢ Icc a R ⊆ Icc p q ×ˢ Ici a from
    fun _ hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hDrect).bddAbove
  have hxi : uIoc a R ⊆ Icc a R :=
    uIoc_subset_uIcc.trans (uIcc_of_le hR).subset
  have hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (u s) (volume.restrict (uIoc a R)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (parameter_slice_continuousOn hu hR (Ioo_subset_Icc_self hs)).intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  have hI := (parameter_slice_continuousOn hu hR ht').intervalIntegrable (μ := volume)
  have hDI := (parameter_slice_continuousOn hd hR ht').intervalIntegrable (μ := volume)
  have hB : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc a R → ∀ s ∈ Ioo p q, ‖d s x‖ ≤ C :=
    Eventually.of_forall fun x hx s hs =>
      hC (mem_image_of_mem (fun z => ‖Function.uncurry d z‖)
        (show (s, x) ∈ Icc p q ×ˢ Icc a R from ⟨Ioo_subset_Icc_self hs, hxi hx⟩))
  have hdiff : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc a R →
      ∀ s ∈ Ioo p q, HasDerivAt (fun v => u v x) (d s x) s :=
    Eventually.of_forall fun x hx s hs =>
      (hdu x (hxi hx).1 s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hder := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ht) hMeas hI hDI.aestronglyMeasurable_restrict_uIoc hB
    (intervalIntegrable_const (c := C)) hdiff).2
  have he : (fun s => orientedIntegral (u s) a R) =ᶠ[𝓝 t] (fun s => ∫ x in a..R, u s x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact orientedIntegral_eq_intervalIntegral_of_continuousOn
      (parameter_slice_continuousOn hu hR (Ioo_subset_Icc_self hs))
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (parameter_slice_continuousOn hd hR ht')]
  exact hder.congr_of_eventuallyEq he

/-- A single convergent parameter value and uniformly small derivative tails
give both improper integrals throughout the closed parameter interval, and
the derivative formula in its interior. -/
theorem darboux_improper_parameter_derivative {u d : ℝ → ℝ → ℝ} {p q a t₀ L₀ : ℝ}
    (ht₀ : t₀ ∈ Icc p q)
    (hu : ContinuousOn (Function.uncurry u) (Icc p q ×ˢ Ici a))
    (hd : ContinuousOn (Function.uncurry d) (Icc p q ×ˢ Ici a))
    (hdu : ∀ x ∈ Ici a, ∀ t ∈ Icc p q, HasDerivWithinAt (fun s => u s x) (d t x) (Icc p q) t)
    (hanchor : HasTailImproperIntegral (u t₀) a L₀)
    (htail : ∀ ε > (0 : ℝ), ∃ A₀ ≥ a, ∀ t ∈ Icc p q, ∀ A ≥ A₀, ∀ B ≥ A,
      |orientedIntegral (d t) A B| < ε) :
    ∃ F G : ℝ → ℝ,
      (∀ t ∈ Icc p q, HasTailImproperIntegral (u t) a (F t) ∧
        HasTailImproperIntegral (d t) a (G t)) ∧
      TendstoUniformlyOn (fun R t => orientedIntegral (u t) a R) F atTop (Icc p q) ∧
      TendstoUniformlyOn (fun R t => orientedIntegral (d t) a R) G atTop (Icc p q) ∧
      ContinuousOn F (Icc p q) ∧ ContinuousOn G (Icc p q) ∧
      F t₀ = L₀ ∧
      (∀ t ∈ Icc p q, F t = F t₀ + orientedIntegral G t₀ t) ∧
      ∀ t ∈ Ioo p q, HasDerivAt F (G t) t := by
  obtain ⟨G, hGI, hGlim, hGc⟩ := uniform_darboux_tail_continuity hd htail
  let F (t : ℝ) := L₀ + orientedIntegral G t₀ t
  let Fcut (R t : ℝ) := orientedIntegral (u t) a R
  let Gcut (R t : ℝ) := orientedIntegral (d t) a R
  have hGJ : Darboux.IntegrableOn G p q :=
    Darboux.integrableOn_of_continuousOn (ht₀.1.trans ht₀.2) hGc
  have hFTC (R : ℝ) (hR : a ≤ R) (t : ℝ) (ht : t ∈ Icc p q) :
      Fcut R t = Fcut R t₀ + orientedIntegral (Gcut R) t₀ t := by
    have hs := uIcc_subset_Icc ht₀ ht
    have hFc := (parameter_cutoff_continuousOn isCompact_Icc hu hR).mono hs
    have hGcR := (parameter_cutoff_continuousOn isCompact_Icc hd hR).mono hs
    have hder (s : ℝ) (hs' : s ∈ uIoo t₀ t) : HasDerivAt (Fcut R) (Gcut R s) s :=
      hasDerivAt_darboux_parameter_cutoff hu hd hdu hR (uIoo_subset_Ioo ht₀ ht hs')
    have he := (Darboux.orientedIntegral_eq_sub_of_continuousOn hGcR hFc hder).2
    linarith
  have hFlim : TendstoUniformlyOn Fcut F atTop (Icc p q) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hdlen : 0 < q - p + 1 := by linarith [ht₀.1, ht₀.2]
    let δ := (ε / 2) / (q - p + 1)
    have hδ : 0 < δ := div_pos (half_pos hε) hdlen
    have hδeq : δ * (q - p + 1) = ε / 2 := div_mul_cancel₀ _ hdlen.ne'
    have hGnear := Metric.tendstoUniformlyOn_iff.mp hGlim δ hδ
    have hAnchorNear := hanchor.2.eventually (Metric.ball_mem_nhds L₀ (half_pos hε))
    filter_upwards [eventually_ge_atTop a, hGnear, hAnchorNear] with R hR hnear hAnchor t ht
    have hs := uIcc_subset_Icc ht₀ ht
    have hbound (s : ℝ) (hs' : s ∈ uIcc t₀ t) : |G s - Gcut R s| ≤ δ := by
      simpa only [Real.dist_eq, Gcut] using (hnear s (hs hs')).le
    have hdarb := darboux_cutoff_error_bound (hGc.mono hs)
      ((parameter_cutoff_continuousOn isCompact_Icc hd hR).mono hs) hbound
    have hlen : |t - t₀| ≤ q - p :=
      abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
    have hBound : δ * |t - t₀| ≤ ε / 2 := calc
      _ ≤ δ * (q - p) := mul_le_mul_of_nonneg_left hlen hδ.le
      _ ≤ _ := by linarith only [mul_add δ (q - p) 1, mul_one δ, hδeq, hδ.le]
    have hA : |L₀ - Fcut R t₀| < ε / 2 := by
      simpa only [Fcut, Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hAnchor
    rw [Real.dist_eq, show F t = L₀ + orientedIntegral G t₀ t from rfl, hFTC R hR t ht, add_sub_add_comm]
    have hsum := add_lt_add_of_lt_of_le hA (hdarb.trans hBound)
    exact (abs_add_le _ _).trans_lt (hsum.trans_le (by linarith))
  refine ⟨F, G, ?_, hFlim, hGlim, (Darboux.continuousOn_primitive hGJ ht₀).const_add L₀, hGc, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨fun R hR => ?_, hFlim.tendsto_at ht⟩, hGI t ht⟩
    exact Darboux.integrableOn_of_continuousOn hR.le
      (by simpa only [uIcc_of_le hR.le] using parameter_slice_continuousOn hu hR.le ht)
  · simp [F]
  · intro t _
    simp [F]
  · intro t ht
    exact (Darboux.hasDerivAt_primitive_of_mem_Ioo hGJ ht₀ ht (hGc t (Ioo_subset_Icc_self ht))).const_add L₀

end MathLibrary.Analysis
