import MathLibrary.InformationTheory.GaussianHeatFlow.Normal.ScalarGaussian

/-!
# Entropy and gradient Fisher information for independent Gaussian coordinates
-/

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory ProbabilityTheory Set Filter
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

def pairNormalDensity (m v : ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  normalDensity m.1 v.1 x.1 * normalDensity m.2 v.2 x.2

def pairScore (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun a => Real.log (f (a,z.2))) z.1, deriv (fun b => Real.log (f (z.1,b))) z.2)

def pairFisher (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z, f z * ((pairScore f z).1^2 + (pairScore f z).2^2)

theorem pairNormal_score (m v : ℝ × ℝ) (h₁ : 0 < v.1) (h₂ : 0 < v.2) (z : ℝ × ℝ) :
    pairScore (pairNormalDensity m v) z = (-(z.1-m.1)/v.1, -(z.2-m.2)/v.2) := by
  have hlog (x : ℝ × ℝ) : Real.log (pairNormalDensity m v x) =
      Real.log (normalDensity m.1 v.1 x.1) + Real.log (normalDensity m.2 v.2 x.2) :=
    Real.log_mul (normalDensity_pos m.1 h₁ x.1).ne' (normalDensity_pos m.2 h₂ x.2).ne'
  let f := pairNormalDensity m v
  have hA : HasDerivAt (fun a => Real.log (f (a,z.2))) (-(z.1-m.1)/v.1) z.1 :=
    ((normalDensity_log_hasDerivAt m.1 h₁ z.1).add_const (Real.log (normalDensity m.2 v.2 z.2))).congr_of_eventuallyEq
      (.of_forall fun a => hlog (a,z.2))
  have hB : HasDerivAt (fun b => Real.log (f (z.1,b))) (-(z.2-m.2)/v.2) z.2 :=
    ((normalDensity_log_hasDerivAt m.2 h₂ z.2).const_add (Real.log (normalDensity m.1 v.1 z.1))).congr_of_eventuallyEq
      (.of_forall fun b => hlog (z.1,b))
  exact Prod.ext hA.deriv hB.deriv

theorem pairNormalLaw_withDensity (m v : ℝ × ℝ) (h₁ : 0 < v.1) (h₂ : 0 < v.2) :
    (gaussianReal m.1 ⟨v.1,h₁.le⟩).prod (gaussianReal m.2 ⟨v.2,h₂.le⟩) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun z => ENNReal.ofReal (pairNormalDensity m v z)) := by
  have hf : Measurable (fun x => ENNReal.ofReal (normalDensity m.1 v.1 x)) :=
    ENNReal.measurable_ofReal.comp (continuous_normalDensity m.1 v.1).measurable
  have hg : Measurable (fun x => ENNReal.ofReal (normalDensity m.2 v.2 x)) :=
    ENNReal.measurable_ofReal.comp (continuous_normalDensity m.2 v.2).measurable
  rw [normalDensity_gaussianLaw m.1 h₁, normalDensity_gaussianLaw m.2 h₂, prod_withDensity hf hg,
    Measure.volume_eq_prod ℝ ℝ]
  congr 1
  funext z
  unfold pairNormalDensity
  exact (ENNReal.ofReal_mul (normalDensity_pos m.1 h₁ z.1).le).symm

theorem integral_pairNormalLaw_eq_density (m v : ℝ × ℝ) (h₁ : 0 < v.1) (h₂ : 0 < v.2) (g : ℝ × ℝ → ℝ) :
    (∫ z, g z ∂(gaussianReal m.1 ⟨v.1,h₁.le⟩).prod (gaussianReal m.2 ⟨v.2,h₂.le⟩)) =
    ∫ z, pairNormalDensity m v z * g z := by
  have hm : Measurable (fun x => ENNReal.ofReal (pairNormalDensity m v x)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_normalDensity m.1 v.1).measurable.comp measurable_fst).mul
        ((continuous_normalDensity m.2 v.2).measurable.comp measurable_snd))
  rw [pairNormalLaw_withDensity m v h₁ h₂, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  have hp (z : ℝ × ℝ) : 0 ≤ pairNormalDensity m v z :=
    mul_nonneg (normalDensity_pos m.1 h₁ z.1).le (normalDensity_pos m.2 h₂ z.2).le
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem pairNormal_entropy (m v : ℝ × ℝ) (h₁ : 0 < v.1) (h₂ : 0 < v.2) :
    densityEntropy (pairNormalDensity m v) =
      densityEntropy (normalDensity m.1 v.1) + densityEntropy (normalDensity m.2 v.2) := by
  let P := gaussianReal m.1 ⟨v.1,h₁.le⟩
  let Q := gaussianReal m.2 ⟨v.2,h₂.le⟩
  have hLog (a d : ℝ) (hd : 0 < d) :
      Integrable (fun x => Real.log (normalDensity a d x)) (gaussianReal a ⟨d,hd.le⟩) := by
    simp_rw [normalDensity_log a hd]
    exact (integrable_const _).sub ((gaussian_integrable_sq_sub a ⟨d,hd.le⟩ a).div_const _)
  have ha : Integrable (fun x => Real.log (normalDensity m.1 v.1 x)) P := hLog _ _ h₁
  have hb : Integrable (fun x => Real.log (normalDensity m.2 v.2 x)) Q := hLog _ _ h₂
  have hlog (z : ℝ × ℝ) : Real.log (pairNormalDensity m v z) =
      Real.log (normalDensity m.1 v.1 z.1) + Real.log (normalDensity m.2 v.2 z.2) :=
    Real.log_mul (normalDensity_pos m.1 h₁ z.1).ne' (normalDensity_pos m.2 h₂ z.2).ne'
  unfold densityEntropy
  rw [← integral_pairNormalLaw_eq_density m v h₁ h₂, ← integral_normalLaw_eq_density m.1 h₁,
    ← integral_normalLaw_eq_density m.2 h₂]
  simp_rw [hlog]
  change -(∫ z, _ + _ ∂P.prod Q) = _
  rw [integral_add (ha.comp_fst Q) (hb.comp_snd P),
    integral_fun_fst (μ := P) (ν := Q) (fun x => Real.log (normalDensity m.1 v.1 x)),
    integral_fun_snd (μ := P) (ν := Q) (fun x => Real.log (normalDensity m.2 v.2 x))]
  simp only [probReal_univ, one_smul]
  dsimp only [P,Q]
  ring

theorem pairNormal_fisher (m v : ℝ × ℝ) (h₁ : 0 < v.1) (h₂ : 0 < v.2) :
    pairFisher (pairNormalDensity m v) = 1/v.1 + 1/v.2 := by
  let P := gaussianReal m.1 ⟨v.1,h₁.le⟩
  let Q := gaussianReal m.2 ⟨v.2,h₂.le⟩
  have ha : Integrable (fun x => (-(x-m.1)/v.1)^2) P := by
    simp_rw [div_pow, neg_sq]
    exact (gaussian_integrable_sq_sub m.1 ⟨v.1,h₁.le⟩ m.1).div_const _
  have hb : Integrable (fun x => (-(x-m.2)/v.2)^2) Q := by
    simp_rw [div_pow, neg_sq]
    exact (gaussian_integrable_sq_sub m.2 ⟨v.2,h₂.le⟩ m.2).div_const _
  have hInt (a d : ℝ) (hd : 0 < d) :
      (∫ x, (-(x-a)/d)^2 ∂gaussianReal a ⟨d,hd.le⟩) = 1/d := by
    have h := normalDensity_fisher a hd
    rw [scalarFisher, ← integral_normalLaw_eq_density a hd] at h
    simpa only [normalDensity_score a hd] using h
  unfold pairFisher
  rw [← integral_pairNormalLaw_eq_density m v h₁ h₂]
  simp_rw [pairNormal_score m v h₁ h₂]
  change (∫ z, _ + _ ∂P.prod Q) = _
  rw [integral_add (ha.comp_fst Q) (hb.comp_snd P),
    integral_fun_fst (μ := P) (ν := Q) (fun x => (-(x-m.1)/v.1)^2),
    integral_fun_snd (μ := P) (ν := Q) (fun x => (-(x-m.2)/v.2)^2)]
  simp only [probReal_univ, one_smul]
  change (∫ x, (-(x-m.1)/v.1)^2 ∂gaussianReal m.1 ⟨v.1,h₁.le⟩) +
    (∫ x, (-(x-m.2)/v.2)^2 ∂gaussianReal m.2 ⟨v.2,h₂.le⟩) = _
  rw [hInt _ _ h₁, hInt _ _ h₂]

def pairHeatLaw (P Q : Measure ℝ) (t : ℝ) : Measure (ℝ × ℝ) :=
  ((P.prod Q).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).map
    (fun w => (w.1.1 + Real.sqrt t*w.2.1, w.1.2 + Real.sqrt t*w.2.2))

theorem scalarHeatLaw_independent (P : Measure ℝ) (t : ℝ) [IsProbabilityMeasure P] :
    scalarHeatLaw P t = (P.prod (gaussianReal 0 1)).map (fun w => w.1 + Real.sqrt t*w.2) := by
  let N := gaussianReal 0 1
  let A (u : ℝ) := Real.sqrt t*u
  have hA : Measurable A := measurable_const.mul measurable_id
  change ((P.prod (N.map A)).map (fun w : ℝ × ℝ => w.1 + w.2)) = _
  have hMap := Measure.map_prod_map P N measurable_id hA
  rw [Measure.map_id] at hMap
  rw [hMap, Measure.map_map (measurable_fst.add measurable_snd) (measurable_id.prodMap hA)]
  rfl

theorem pairHeatLaw_independent (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ) :
    pairHeatLaw P Q t = (scalarHeatLaw P t).prod (scalarHeatLaw Q t) := by
  rw [scalarHeatLaw_independent P, scalarHeatLaw_independent Q]
  let N := gaussianReal 0 1
  let addScaled (w : ℝ × ℝ) := w.1 + Real.sqrt t*w.2
  let addScaledPair (w : (ℝ × ℝ) × (ℝ × ℝ)) := (addScaled (w.1.1,w.2.1), addScaled (w.1.2,w.2.2))
  have hA : Measurable addScaled := measurable_fst.add (measurable_const.mul measurable_snd)
  have hB : Measurable addScaledPair :=
    (hA.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hA.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  change ((P.prod Q).prod (N.prod N)).map addScaledPair =
    ((P.prod N).map addScaled).prod ((Q.prod N).map addScaled)
  refine (Measure.prod_eq (fun s u hs hu => ?_)).symm
  rw [Measure.map_apply hB (hs.prod hu), Measure.prod_apply (hB (hs.prod hu)),
    Measure.map_apply hA hs, Measure.map_apply hA hu, Measure.prod_apply (hA hs), Measure.prod_apply (hA hu)]
  have hPre (x : ℝ × ℝ) :
      Prod.mk x ⁻¹' (addScaledPair ⁻¹' (s ×ˢ u)) =
        (Prod.mk x.1 ⁻¹' (addScaled ⁻¹' s)) ×ˢ (Prod.mk x.2 ⁻¹' (addScaled ⁻¹' u)) := rfl
  simp_rw [hPre, Measure.prod_prod]
  exact lintegral_prod_mul (measurable_measure_prodMk_left (hA hs)).aemeasurable
    (measurable_measure_prodMk_left (hA hu)).aemeasurable

private theorem pairNormal_centered_energy (m : ℝ × ℝ) (v₁ v₂ : ℝ≥0) :
    (∫ z : ℝ × ℝ, (z.1 - m.1)^2 + (z.2 - m.2)^2
      ∂(gaussianReal m.1 v₁).prod (gaussianReal m.2 v₂)) = (v₁ : ℝ) + v₂ := by
  let P := gaussianReal m.1 v₁
  let Q := gaussianReal m.2 v₂
  rw [integral_add ((gaussian_integrable_sq_sub m.1 v₁ m.1).comp_fst Q)
    ((gaussian_integrable_sq_sub m.2 v₂ m.2).comp_snd P),
    integral_fun_fst (μ := P) (ν := Q) (fun x => (x-m.1)^2),
    integral_fun_snd (μ := P) (ν := Q) (fun x => (x-m.2)^2)]
  simp [P,Q,gaussian_square_about_constant]

theorem diagonal_unequal_score_not_radial (m : ℝ × ℝ) :
    ¬ ∃ c : ℝ, ∀ z, pairScore (pairNormalDensity m (1,4)) z = c • (z-m) := by
  rintro ⟨c,h⟩
  have h₁ := congrArg Prod.fst (h (m.1+1,m.2))
  have h₂ := congrArg Prod.snd (h (m.1,m.2+1))
  rw [pairNormal_score m (1,4) (by norm_num) (by norm_num)] at h₁ h₂
  change -(m.1+1-m.1)/1 = c*(m.1+1-m.1) at h₁
  change -(m.2+1-m.2)/4 = c*(m.2+1-m.2) at h₂
  simp only [add_sub_cancel_left, div_one, mul_one] at h₁
  simp only [add_sub_cancel_left, mul_one] at h₂
  linarith

/-- Math Workspace anchor: #h-49d08dd4271770a9

For arbitrary means and initial variances 1 and 4, the actual independent
Gaussian heat flow has the stated entropy, Fisher information and strict
Fisher lower bound at time zero. -/
theorem diagonal_heat_exercise_19_2 (m : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let f := pairNormalDensity m (1+t,4+t)
    pairHeatLaw (gaussianReal m.1 1) (gaussianReal m.2 4) t =
      (volume : Measure (ℝ × ℝ)).withDensity (fun z => ENNReal.ofReal (f z)) ∧
    densityEntropy f = Real.log (2 * Real.pi * Real.exp 1) + Real.log ((1+t)*(4+t))/2 ∧
    pairFisher f = 1/(1+t) + 1/(4+t) ∧
    pairFisher (pairNormalDensity m (1,4)) = 5/4 ∧
    (∫ z : ℝ × ℝ, (z.1 - m.1)^2 + (z.2 - m.2)^2
      ∂(gaussianReal m.1 1).prod (gaussianReal m.2 4)) = 5 ∧
    (4/5 : ℝ) < pairFisher (pairNormalDensity m (1,4)) := by
  have h₁ : 0 < 1+t := by linarith
  have h₂ : 0 < 4+t := by linarith
  have h0 : pairFisher (pairNormalDensity m (1,4)) = 5/4 := by
    rw [pairNormal_fisher _ _ (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, ?_, pairNormal_fisher m (1+t,4+t) h₁ h₂, h0, ?_, by rw [h0]; norm_num⟩
  · dsimp only
    rw [pairHeatLaw_independent, gaussian_scalarHeatLaw _ _ ht, gaussian_scalarHeatLaw _ _ ht,
      ← pairNormalLaw_withDensity m (1+t,4+t) h₁ h₂]
    have ha : (1 + t.toNNReal : ℝ≥0) = ⟨1+t,h₁.le⟩ := NNReal.eq (by simp [Real.coe_toNNReal _ ht])
    have hb : (4 + t.toNNReal : ℝ≥0) = ⟨4+t,h₂.le⟩ := NNReal.eq (by simp [Real.coe_toNNReal _ ht])
    rw [ha,hb]
  · dsimp only
    have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    rw [pairNormal_entropy m (1+t,4+t) h₁ h₂, normalDensity_entropy m.1 h₁, normalDensity_entropy m.2 h₂]
    simp only [Real.log_mul hc.ne' h₁.ne', Real.log_mul hc.ne' h₂.ne', Real.log_mul h₁.ne' h₂.ne']
    ring
  · rw [pairNormal_centered_energy]
    norm_num

end

end MathLibrary.InformationTheory.GaussianHeatFlow
