import MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi

namespace MathLibrary.ApproximationTheory.RankOneLatticeRandomRepeat
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MeasureTheory ProbabilityTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-72900561a93086bb -/
abbrev lRepeatMeasure (d R : ℕ) : Measure (Fin R → lTorus d) :=
  Measure.pi (fun _ : Fin R => lMeasure d)

/-- Math Workspace anchor: h-72900561a93086bb -/
def lRepeatRule {d R : ℕ} (N : ℕ) (z : lFrequency d) (θ : Fin R → lTorus d)
    (f : C(lTorus d,ℂ)) : ℂ := (1/(R : ℂ))*∑ r : Fin R,lRule N z (θ r) f

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_probability (d R : ℕ) : IsProbabilityMeasure (lRepeatMeasure d R) := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin R => lMeasure d))

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_error {d R : ℕ} (hR : 0 < R) (N : ℕ) (z : lFrequency d)
    (θ : Fin R → lTorus d) (f : C(lTorus d,ℂ)) :
    lRepeatRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)=
      (1/(R : ℂ))*∑ r : Fin R,(lRule N z (θ r) f-(∫ x : lTorus d,f x ∂lMeasure d)) := by
  have hn : (R : ℂ)≠0 := by exact_mod_cast hR.ne'
  rw [lRepeatRule,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hn]

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_shifts_independent {d R : ℕ} :
    iIndepFun (fun (i : Fin R) (θ : Fin R → lTorus d) => θ i) (lRepeatMeasure d R) := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  exact iIndepFun_pi (X:=fun _ : Fin R => id) (fun _ => aemeasurable_id)

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_integral_eval {d R : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : lTorus d → F) (hg : AEStronglyMeasurable g (lMeasure d)) (i : Fin R) :
    (∫ θ : Fin R → lTorus d,g (θ i) ∂lRepeatMeasure d R)=∫ x : lTorus d,g x ∂lMeasure d := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  exact integral_comp_eval hg

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_cross_moment {d R : ℕ} (g : C(lTorus d,ℂ))
    (hg : (∫ x : lTorus d,g x ∂lMeasure d)=0) (a b : Fin R) :
    (∫ θ : Fin R → lTorus d,conj (g (θ a))*g (θ b) ∂lRepeatMeasure d R) =
      if a=b then (((∫ x : lTorus d,‖g x‖^2 ∂lMeasure d) : ℝ) : ℂ) else 0 := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  letI : IsProbabilityMeasure (lRepeatMeasure d R) := l_repeat_probability d R
  by_cases hab : a=b
  · subst b
    rw [if_pos rfl,l_repeat_integral_eval (fun x => conj (g x)*g x)
      ((Complex.continuous_conj.comp g.continuous).mul g.continuous).aestronglyMeasurable a]
    simp_rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    exact integral_complex_ofReal
  · rw [if_neg hab]
    have hi := (l_repeat_shifts_independent (d:=d) (R:=R)).indepFun hab
    have ha : AEMeasurable (fun θ : Fin R → lTorus d => θ a) (lRepeatMeasure d R) :=
      (measurable_pi_apply a).aemeasurable
    have hb : AEMeasurable (fun θ : Fin R → lTorus d => θ b) (lRepeatMeasure d R) :=
      (measurable_pi_apply b).aemeasurable
    have H := hi.integral_fun_comp_mul_comp (f:=fun x => conj (g x)) (g:=g)
      ha hb (Complex.continuous_conj.comp g.continuous).aestronglyMeasurable g.continuous.aestronglyMeasurable
    have H0 : (∫ θ : Fin R → lTorus d,g (θ b) ∂lRepeatMeasure d R)=0 :=
      (l_repeat_integral_eval (fun x => g x) g.continuous.aestronglyMeasurable b).trans hg
    calc
      _ = (∫ θ : Fin R → lTorus d,conj (g (θ a)) ∂lRepeatMeasure d R) *
          (∫ θ : Fin R → lTorus d,g (θ b) ∂lRepeatMeasure d R) := H
      _ = 0 := by rw [H0,mul_zero]

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_sum_mse {d R : ℕ} (g : C(lTorus d,ℂ))
    (hg : (∫ x : lTorus d,g x ∂lMeasure d)=0) :
    (∫ θ : Fin R → lTorus d,‖∑ r : Fin R,g (θ r)‖^2 ∂lRepeatMeasure d R)=
      (R : ℝ)*(∫ x : lTorus d,‖g x‖^2 ∂lMeasure d) := by
  letI : IsProbabilityMeasure (lRepeatMeasure d R) := l_repeat_probability d R
  let v := ∫ x : lTorus d,‖g x‖^2 ∂lMeasure d
  have hc (r : Fin R) : Continuous (fun θ : Fin R → lTorus d => g (θ r)) :=
    g.continuous.comp (continuous_apply r)
  have hpair (a b : Fin R) : Integrable
      (fun θ : Fin R → lTorus d => conj (g (θ a))*g (θ b)) (lRepeatMeasure d R) :=
    ((Complex.continuous_conj.comp (hc a)).mul (hc b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum (a : Fin R) : Integrable
      (fun θ : Fin R → lTorus d => ∑ b : Fin R,conj (g (θ a))*g (θ b)) (lRepeatMeasure d R) :=
    integrable_finset_sum _ (fun b _ => hpair a b)
  have hprod : (∫ θ : Fin R → lTorus d,conj (∑ r : Fin R,g (θ r))*(∑ r : Fin R,g (θ r)) ∂lRepeatMeasure d R)
      = (R : ℂ)*(v : ℂ) := by
    simp_rw [map_sum,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finset_sum _ (fun a _ => hsum a)]
    simp_rw [integral_finset_sum _ (fun b _ => hpair _ b),l_repeat_cross_moment g hg]
    simp [v]
  have hI : Integrable (fun θ : Fin R → lTorus d => conj (∑ r : Fin R,g (θ r))*(∑ r : Fin R,g (θ r)))
      (lRepeatMeasure d R) := by
    have H : Continuous (fun θ : Fin R → lTorus d => ∑ r : Fin R,g (θ r)) :=
      continuous_finset_sum _ (fun r _ => hc r)
    exact ((Complex.continuous_conj.comp H).mul H).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H := (integral_re hI).trans (congrArg RCLike.re hprod)
  simpa only [←Complex.normSq_eq_conj_mul_self,RCLike.ofReal_re,Complex.normSq_eq_norm_sq,←Complex.ofReal_natCast,←Complex.ofReal_mul] using H

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_mean_zero {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : Fin R → lTorus d,lRepeatRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d) ∂lRepeatMeasure d R)=0 := by
  letI : IsProbabilityMeasure (lRepeatMeasure d R) := l_repeat_probability d R
  let g := lSeries (lShiftCoeff N z (mFourierCoeff f))
  have hg : (∫ x : lTorus d,g x ∂lMeasure d)=0 := by
    exact (l_integral_coeff_zero hs (l_shift_coeff_weighted s N z hc)).trans (l_shift_coeff_zero N z (mFourierCoeff f))
  simp_rw [l_repeat_error hR N z,l_shift_series_pointwise hs hN z f hc]
  change (∫ θ : Fin R → lTorus d,(1/(R : ℂ))*∑ r : Fin R,g (θ r) ∂lRepeatMeasure d R)=0
  have hint (r : Fin R) : Integrable (fun θ : Fin R → lTorus d => g (θ r)) (lRepeatMeasure d R) :=
    (g.continuous.comp (continuous_apply r)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heval (r : Fin R) : (∫ θ : Fin R → lTorus d,g (θ r) ∂lRepeatMeasure d R)=0 :=
    (l_repeat_integral_eval (fun x => g x) g.continuous.aestronglyMeasurable r).trans hg
  calc
    _ = (1/(R : ℂ))*(∫ θ : Fin R → lTorus d,∑ r : Fin R,g (θ r) ∂lRepeatMeasure d R) :=
      integral_const_mul (μ:=lRepeatMeasure d R) (1/(R : ℂ)) (fun θ : Fin R → lTorus d => ∑ r : Fin R,g (θ r))
    _ = (1/(R : ℂ))*∑ r : Fin R,(∫ θ : Fin R → lTorus d,g (θ r) ∂lRepeatMeasure d R) :=
      congrArg (fun x : ℂ => (1/(R : ℂ))*x) (integral_finset_sum Finset.univ
        (f:=fun (r : Fin R) (θ : Fin R → lTorus d) => g (θ r)) (fun r _ => hint r))
    _ = 0 := by simp only [heval,Finset.sum_const_zero,mul_zero]

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_unbiased {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : Fin R → lTorus d,lRepeatRule N z θ f ∂lRepeatMeasure d R)=∫ x : lTorus d,f x ∂lMeasure d := by
  letI : IsProbabilityMeasure (lRepeatMeasure d R) := l_repeat_probability d R
  let I := ∫ x : lTorus d,f x ∂lMeasure d
  have hcont : Continuous (fun θ : Fin R → lTorus d => lRepeatRule N z θ f) := by
    have he : (fun θ : Fin R → lTorus d => lRepeatRule N z θ f) =
        fun θ => (1/(R : ℂ))*∑ r : Fin R,lSeries (lShiftCoeff N z (mFourierCoeff f)) (θ r)+I := by
      funext θ
      have H := l_repeat_error hR N z θ f
      simp_rw [l_shift_series_pointwise hs hN z f hc] at H
      exact (sub_eq_iff_eq_add.mp H)
    rw [he]
    exact (continuous_const.mul (continuous_finset_sum _ (fun r _ => (lSeries _).continuous.comp (continuous_apply r)))).add continuous_const
  have H := l_repeat_mean_zero hs hR hN z f hc
  rw [integral_sub (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _),
    integral_const,probReal_univ,one_smul] at H
  exact sub_eq_zero.mp H

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_mse {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : Fin R → lTorus d,‖lRepeatRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖^2 ∂lRepeatMeasure d R)=
      (∫ x : lTorus d,‖lRule N z x f-(∫ y : lTorus d,f y ∂lMeasure d)‖^2 ∂lMeasure d)/(R : ℝ) := by
  let g := lSeries (lShiftCoeff N z (mFourierCoeff f))
  have hg : (∫ x : lTorus d,g x ∂lMeasure d)=0 :=
    (l_integral_coeff_zero hs (l_shift_coeff_weighted s N z hc)).trans (l_shift_coeff_zero N z (mFourierCoeff f))
  have hn : (R : ℝ)≠0 := by exact_mod_cast hR.ne'
  simp_rw [l_repeat_error hR N z,l_shift_series_pointwise hs hN z f hc]
  change (∫ θ : Fin R → lTorus d,‖(1/(R : ℂ))*∑ r : Fin R,g (θ r)‖^2 ∂lRepeatMeasure d R)
      =(∫ x : lTorus d,‖g x‖^2 ∂lMeasure d)/(R : ℝ)
  simp_rw [norm_mul,mul_pow]
  rw [integral_const_mul,l_repeat_sum_mse g hg,norm_div,norm_one,Complex.norm_natCast]
  field_simp [hn]

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_pair_sum {d R : ℕ} (N : ℕ) (z : lFrequency d) (θ : Fin R → lTorus d)
    (f : C(lTorus d,ℂ)) :
    lRepeatRule N z θ f =
      ((1/(R : ℂ))*(1/(N : ℂ)))*∑ p : Fin R × Fin N,f (lNode N z (θ p.1) p.2.val) := by
  unfold lRepeatRule
  simp_rw [l_rule_fin_sum]
  rw [←Finset.mul_sum,←mul_assoc,Fintype.sum_prod_type]

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_evaluation_count (R N : ℕ) :
    Fintype.card (Fin R × Fin N)=R*N := by simp

/-- Math Workspace anchor: h-72900561a93086bb -/
def lRepeatSampleNodes {d R N : ℕ} (z : lFrequency d) (θ : Fin R → lTorus d) : Finset (lTorus d) :=
  Finset.univ.image (fun p : Fin R × Fin N => lNode N z (θ p.1) p.2.val)

/-- Math Workspace anchor: h-72900561a93086bb -/
theorem l_repeat_sample_budget {d R N : ℕ} (z : lFrequency d) (θ : Fin R → lTorus d) :
    (lRepeatSampleNodes (N:=N) z θ).card ≤ R*N := by
  unfold lRepeatSampleNodes
  exact Finset.card_image_le.trans_eq (by simp)

end
end MathLibrary.ApproximationTheory.RankOneLatticeRandomRepeat
