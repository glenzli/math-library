import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.DifferentialGeometry.WeightedBishopAverage
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- All averages below use genuine Lebesgue integrals, allowing H
to be unbounded near the basepoint; only Hs and s need be integrable. -/
def acc (f : ℝ→ℝ) (a b : ℝ) : ℝ := ∫ t in Ioc a b,f t

theorem acc_split (f : ℝ→ℝ) {a b c : ℝ} (hab : a≤b) (hbc : b≤c)
    (hf : IntegrableOn f (Ioc a c)) :
    acc f a c=acc f a b+acc f b c := by
  have h1 : IntegrableOn f (Ioc a b) := hf.mono_set (Ioc_subset_Ioc_right hbc)
  have h2 : IntegrableOn f (Ioc b c) := hf.mono_set (Ioc_subset_Ioc_left hab)
  have H := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr h2)
  simpa only [acc,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_of_le (hab.trans hbc)] using H.symm

/-- A strict integral inequality is certified by a true interval of
positive Lebesgue measure, not an unspecified pointwise strictness. -/
theorem acc_positive_on_interval (f : ℝ→ℝ) {a b c d : ℝ} (hcd : c<d)
    (hsub : Ioc c d⊆Ioc a b) (hI : IntegrableOn f (Ioc a b))
    (hn : ∀ t∈Ioc a b,0≤f t) (hp : ∀ t∈Ioc c d,0<f t) :
    0<acc f a b := by
  have hnon : 0≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hn t ht
  unfold acc
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnon hI).mpr
  have H : Ioc c d⊆Function.support f∩Ioc a b := by
    intro t ht
    exact ⟨(hp t ht).ne',hsub ht⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd))
    (measure_mono H)

theorem acc_positive (s : ℝ→ℝ) {a b : ℝ} (hab : a<b)
    (hI : IntegrableOn s (Ioc a b)) (hp : ∀ t∈Ioc a b,0<s t) :
    0<acc s a b :=
  acc_positive_on_interval s hab Subset.rfl hI (fun t ht=>(hp t ht).le) hp

/-- The weighted average Q of the source. -/
def average (H s : ℝ→ℝ) (r : ℝ) : ℝ :=
  acc (fun t=>H t*s t) 0 r/acc s 0 r

theorem early_average (H s : ℝ→ℝ) {r R : ℝ} (hr : 0<r) (hR : r<R)
    (hs : IntegrableOn s (Ioc 0 R))
    (hHs : IntegrableOn (fun t=>H t*s t) (Ioc 0 R))
    (hpos : ∀ t∈Ioc 0 R,0<s t) (hanti : AntitoneOn H (Ioc 0 R)) :
    H r≤average H s r := by
  have hsub : Ioc (0:ℝ) r⊆Ioc 0 R := Ioc_subset_Ioc_right hR.le
  have hB : 0<acc s 0 r := acc_positive s hr (hs.mono_set hsub) (fun t ht=>hpos t (hsub ht))
  unfold average
  apply (le_div_iff₀ hB).mpr
  have HI := setIntegral_mono_on ((hs.mono_set hsub).const_mul (H r))
    (hHs.mono_set hsub) measurableSet_Ioc
    (fun t ht=>mul_le_mul_of_nonneg_right (hanti (hsub ht) ⟨hr,hR.le⟩ ht.2) (hpos t (hsub ht)).le)
  rw [integral_const_mul] at HI
  exact HI

/-- The strict decrease on any initial positive subinterval provides
a strictly positive excess over H(r) on a genuine interval of positive
measure, even if H develops jumps or is unbounded at zero. -/
theorem early_average_strict (H s : ℝ→ℝ) {r R δ : ℝ} (hr : 0<r) (hR : r<R) (hδ : 0<δ)
    (hs : IntegrableOn s (Ioc 0 R))
    (hHs : IntegrableOn (fun t=>H t*s t) (Ioc 0 R))
    (hpos : ∀ t∈Ioc 0 R,0<s t) (hanti : AntitoneOn H (Ioc 0 R))
    (hstrict : StrictAntiOn H (Ioo 0 δ)) :
    H r<average H s r := by
  let d := min r δ/2
  let c := d/2
  have hd : 0<d := div_pos (lt_min hr hδ) (by norm_num)
  have hc : 0<c := div_pos hd (by norm_num)
  have hdr : d<r := by unfold d; linarith [min_le_left r δ]
  have hdδ : d<δ := by unfold d; linarith [min_le_right r δ]
  have hcd : c<d := by unfold c; linarith
  have hsub : Ioc (0:ℝ) r⊆Ioc 0 R := Ioc_subset_Ioc_right hR.le
  have hcsub : Ioc (0:ℝ) c⊆Ioc 0 r := Ioc_subset_Ioc_right (hcd.trans hdr).le
  have hB : 0<acc s 0 r := acc_positive s hr (hs.mono_set hsub) (fun t ht=>hpos t (hsub ht))
  let F : ℝ→ℝ := fun t=>H t*s t-H r*s t
  have hF : IntegrableOn F (Ioc 0 r) :=
    (hHs.mono_set hsub).sub ((hs.mono_set hsub).const_mul _)
  have HP : 0<acc F 0 r := by
    refine acc_positive_on_interval F hc hcsub hF ?_ ?_
    · intro t ht
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (hanti (hsub ht) ⟨hr,hR.le⟩ ht.2) (hpos t (hsub ht)).le)
    · intro t ht
      have htd : t<d := ht.2.trans_lt hcd
      have HH : H d<H t := hstrict ⟨ht.1,htd.trans hdδ⟩ ⟨hd,hdδ⟩ htd
      have HH' : H r≤H d := hanti ⟨hd,(hdr.trans hR).le⟩ ⟨hr,hR.le⟩ hdr.le
      exact sub_pos.mpr (mul_lt_mul_of_pos_right (HH'.trans_lt HH) (hpos t (hsub (hcsub ht))))
  unfold acc F at HP
  rw [integral_sub (hHs.mono_set hsub) ((hs.mono_set hsub).const_mul _),integral_const_mul] at HP
  unfold average
  apply (lt_div_iff₀ hB).mpr
  unfold acc
  linarith

theorem late_bound (H s : ℝ→ℝ) {r R : ℝ} (hr : 0<r) (hR : r<R)
    (hs : IntegrableOn s (Ioc 0 R))
    (hHs : IntegrableOn (fun t=>H t*s t) (Ioc 0 R))
    (hpos : ∀ t∈Ioc 0 R,0<s t) (hanti : AntitoneOn H (Ioc 0 R)) :
    acc (fun t=>H t*s t) r R≤H r*acc s r R := by
  have hsub : Ioc r R⊆Ioc (0:ℝ) R := Ioc_subset_Ioc_left hr.le
  have HI := setIntegral_mono_on (hHs.mono_set hsub) ((hs.mono_set hsub).const_mul (H r))
    measurableSet_Ioc (fun t ht=>mul_le_mul_of_nonneg_right
      (hanti ⟨hr,hR.le⟩ (hsub ht) ht.1.le) (hpos t (hsub ht)).le)
  rw [integral_const_mul] at HI
  exact HI

/-- A direct weighted average proof of (50.9). Comparing with H(r)
rather than H(r-) is sufficient for monotone H, including jumps. -/
theorem average_nonincreasing (H s : ℝ→ℝ) {r R : ℝ} (hr : 0<r) (hR : r<R)
    (hs : IntegrableOn s (Ioc 0 R))
    (hHs : IntegrableOn (fun t=>H t*s t) (Ioc 0 R))
    (hpos : ∀ t∈Ioc 0 R,0<s t) (hanti : AntitoneOn H (Ioc 0 R)) :
    average H s R≤average H s r := by
  have hsub : Ioc (0:ℝ) r⊆Ioc 0 R := Ioc_subset_Ioc_right hR.le
  have hsub2 : Ioc r R⊆Ioc (0:ℝ) R := Ioc_subset_Ioc_left hr.le
  have hB : 0<acc s 0 r := acc_positive s hr (hs.mono_set hsub) (fun t ht=>hpos t (hsub ht))
  have hD : 0<acc s r R := acc_positive s hR (hs.mono_set hsub2) (fun t ht=>hpos t (hsub2 ht))
  have hQ := early_average H s hr hR hs hHs hpos hanti
  have HL := (late_bound H s hr hR hs hHs hpos hanti).trans
    (mul_le_mul_of_nonneg_right hQ hD.le)
  have HE : acc (fun t=>H t*s t) 0 r=average H s r*acc s 0 r := by
    unfold average
    rw [div_mul_cancel₀ _ hB.ne']
  unfold average at ⊢
  rw [acc_split _ hr.le hR.le hHs,acc_split _ hr.le hR.le hs]
  apply (div_le_iff₀ (add_pos hB hD)).mpr
  change acc (fun t=>H t*s t) 0 r+acc (fun t=>H t*s t) r R ≤
    average H s r*(acc s 0 r+acc s r R)
  rw [HE,mul_add]
  linarith

theorem average_strict (H s : ℝ→ℝ) {r R δ : ℝ} (hr : 0<r) (hR : r<R) (hδ : 0<δ)
    (hs : IntegrableOn s (Ioc 0 R))
    (hHs : IntegrableOn (fun t=>H t*s t) (Ioc 0 R))
    (hpos : ∀ t∈Ioc 0 R,0<s t) (hanti : AntitoneOn H (Ioc 0 R))
    (hstrict : StrictAntiOn H (Ioo 0 δ)) :
    average H s R<average H s r := by
  have hsub : Ioc (0:ℝ) r⊆Ioc 0 R := Ioc_subset_Ioc_right hR.le
  have hsub2 : Ioc r R⊆Ioc (0:ℝ) R := Ioc_subset_Ioc_left hr.le
  have hB : 0<acc s 0 r := acc_positive s hr (hs.mono_set hsub) (fun t ht=>hpos t (hsub ht))
  have hD : 0<acc s r R := acc_positive s hR (hs.mono_set hsub2) (fun t ht=>hpos t (hsub2 ht))
  have hQ := early_average_strict H s hr hR hδ hs hHs hpos hanti hstrict
  have HL := (late_bound H s hr hR hs hHs hpos hanti).trans_lt
    (mul_lt_mul_of_pos_right hQ hD)
  have HE : acc (fun t=>H t*s t) 0 r=average H s r*acc s 0 r := by
    unfold average
    rw [div_mul_cancel₀ _ hB.ne']
  unfold average at ⊢
  rw [acc_split _ hr.le hR.le hHs,acc_split _ hr.le hR.le hs]
  apply (div_lt_iff₀ (add_pos hB hD)).mpr
  change acc (fun t=>H t*s t) 0 r+acc (fun t=>H t*s t) r R <
    average H s r*(acc s 0 r+acc s r R)
  rw [HE,mul_add]
  linarith

/-- The actual model in §50.3, all curvature signs and real N. -/
def modelS (κ t : ℝ) : ℝ :=
  if 0<κ then Real.sin (Real.sqrt κ*t)/Real.sqrt κ
  else if κ=0 then t else Real.sinh (Real.sqrt (-κ)*t)/Real.sqrt (-κ)

def modelWeight (N κ t : ℝ) : ℝ := modelS κ t^(N-1)

theorem modelS_pos {κ t : ℝ} (ht : 0<t) (hcut : 0<κ→t<Real.pi/Real.sqrt κ) :
    0<modelS κ t := by
  unfold modelS
  split_ifs with hk h0
  · have hs := Real.sqrt_pos.2 hk
    have hπ := (lt_div_iff₀ hs).mp (hcut hk)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs ht) (by nlinarith)) hs
  · exact ht
  · have hκ : κ<0 := lt_of_le_of_ne (le_of_not_gt hk) h0
    have hs : 0<Real.sqrt (-κ) := Real.sqrt_pos.2 (neg_pos.mpr hκ)
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hs ht)) hs

theorem modelS_continuous (κ : ℝ) : Continuous (modelS κ) := by
  unfold modelS
  split_ifs <;> fun_prop

theorem model_weight_integrable {N κ R : ℝ} (hN : 1<N) (hR : 0≤R) :
    IntegrableOn (modelWeight N κ) (Ioc 0 R) := by
  have H : Continuous (modelWeight N κ) :=
    (modelS_continuous κ).rpow_const (fun _=>Or.inr (by linarith))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (H.intervalIntegrable _ _)

section ActualVolume
variable {U M : Type*} [MeasurableSpace U] [PseudoMetricSpace M] [MeasurableSpace M]
variable (ν : Measure U) (μ : Measure M)

/-- J is the actual already cut-truncated polar density in the source.
Its angular integration and the subsequent true model-weighted integral
are explicit; we use the source's established polar volume formula. -/
def angularArea (J : ℝ→U→ℝ) (t : ℝ) : ℝ := ∫ u,J t u ∂ν
def profile (N κ : ℝ) (J : ℝ→U→ℝ) (t : ℝ) : ℝ :=
  angularArea ν J t/modelWeight N κ t

def modelVolume (N κ r : ℝ) : ℝ := acc (modelWeight N κ) 0 r

theorem profile_read (N κ : ℝ) (J : ℝ→U→ℝ) {t : ℝ} (ht : 0<t)
    (hcut : 0<κ→t<Real.pi/Real.sqrt κ) :
    profile ν N κ J t*modelWeight N κ t=angularArea ν J t := by
  unfold profile
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (modelS_pos ht hcut) _).ne'

/-- Math Workspace anchor: h-06ecd199aef24d70
Original exercise 50.5: the angular integral of actual truncated
Jacobians, actual real-dimensional model volume, and the true ball
volume formula from the preceding section imply the (strict) ratio. -/
theorem original_exercise {N κ r R : ℝ} (hN : 1<N) (hr : 0<r) (hR : r<R)
    (hcut : 0<κ→R<Real.pi/Real.sqrt κ) (o : M) (J : ℝ→U→ℝ)
    (hA : IntegrableOn (angularArea ν J) (Ioc 0 R))
    (hpolar : ∀ t∈Ioc (0:ℝ) R, μ.real (Metric.ball o t)=acc (angularArea ν J) 0 t)
    (hanti : AntitoneOn (profile ν N κ J) (Ioc 0 R)) :
    0<modelVolume N κ r ∧ 0<modelVolume N κ R ∧
    μ.real (Metric.ball o R)/modelVolume N κ R≤
      μ.real (Metric.ball o r)/modelVolume N κ r ∧
    (∀ δ>0,StrictAntiOn (profile ν N κ J) (Ioo 0 δ)→
      μ.real (Metric.ball o R)/modelVolume N κ R<
      μ.real (Metric.ball o r)/modelVolume N κ r) := by
  let H := profile ν N κ J
  let s := modelWeight N κ
  have hpos : ∀ t∈Ioc 0 R,0<s t := fun t ht=>Real.rpow_pos_of_pos
    (modelS_pos ht.1 (fun hk=>ht.2.trans_lt (hcut hk))) _
  have hs : IntegrableOn s (Ioc 0 R) := model_weight_integrable hN (hr.trans hR).le
  have hread : ∀ t∈Ioc 0 R,H t*s t=angularArea ν J t :=
    fun t ht=>profile_read ν N κ J ht.1 (fun hk=>ht.2.trans_lt (hcut hk))
  have hHs : IntegrableOn (fun t=>H t*s t) (Ioc 0 R) := by
    apply hA.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hread t ht).symm
  have hsub : Ioc (0:ℝ) r⊆Ioc 0 R := Ioc_subset_Ioc_right hR.le
  have HE : ∀ t∈Ioc 0 R,average H s t=μ.real (Metric.ball o t)/modelVolume N κ t := by
    intro t ht
    unfold average modelVolume
    rw [hpolar t ht]
    congr 1
    unfold acc
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact hread u ⟨hu.1,hu.2.trans ht.2⟩
  have hBr := acc_positive s hr (hs.mono_set hsub) (fun t ht=>hpos t (hsub ht))
  have hBR := acc_positive s (hr.trans hR) hs hpos
  have Hr := HE r ⟨hr,hR.le⟩
  have HR := HE R ⟨hr.trans hR,le_rfl⟩
  refine ⟨hBr,hBR,?_,?_⟩
  · rw [←HR,←Hr]
    exact average_nonincreasing H s hr hR hs hHs hpos hanti
  · intro δ hd hstrict
    rw [←HR,←Hr]
    exact average_strict H s hr hR hd hs hHs hpos hanti hstrict

end ActualVolume
end
end MathLibrary.DifferentialGeometry.WeightedBishopAverage
