import MathLibrary.ApproximationTheory.RankOneLatticeRandomRepeat
import MathLibrary.ApproximationTheory.RankOneLatticeRMS
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace MathLibrary.ApproximationTheory.RankOneLatticeRepeatTail
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MathLibrary.ApproximationTheory.RankOneLatticeRandomRepeat
open MathLibrary.ApproximationTheory.RankOneLatticeRMS
open MeasureTheory ProbabilityTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-20cc40a91694b679 -/
def lRepeatError {d R : ℕ} (N : ℕ) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (θ : Fin R → lTorus d) : ℂ :=
  lRepeatRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)

/-- Math Workspace anchor: h-20cc40a91694b679 -/
def lRepeatTailEvent {d R : ℕ} (N : ℕ) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (τ : ℝ) : Set (Fin R → lTorus d) :=
  {θ | τ≤‖lRepeatError N z f θ‖}

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_whole_error_independent {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    iIndepFun (fun (r : Fin R) (θ : Fin R → lTorus d) =>
      lRule N z (θ r) f-(∫ x : lTorus d,f x ∂lMeasure d)) (lRepeatMeasure d R) := by
  exact (l_repeat_shifts_independent (d:=d) (R:=R)).comp
    (fun _ (θ : lTorus d)=>lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d))
    (fun _ => (l_shift_error_continuous hs hN z f hc).measurable)

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_whole_error_mean_zero {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) (r : Fin R) :
    (∫ θ : Fin R → lTorus d,lRule N z (θ r) f-(∫ x : lTorus d,f x ∂lMeasure d) ∂lRepeatMeasure d R)=0 := by
  rw [l_repeat_integral_eval (fun x : lTorus d => lRule N z x f-(∫ y : lTorus d,f y ∂lMeasure d))
    (l_shift_error_continuous hs hN z f hc).aestronglyMeasurable r]
  exact l_shift_error_mean_zero hs hN z f hc

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_within_shift_covariance {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) (k : ↥(lDualNonzero N z)) (a b : ℕ) :
    (∫ θ : lTorus d,conj (mFourier k.val (lNode N z θ a))*mFourier k.val (lNode N z θ b) ∂lMeasure d)=1 ∧
    (∫ θ : lTorus d,conj (mFourier k.val (lNode N z θ a))*mFourier k.val (lNode N z θ b) ∂lMeasure d)≠
      conj (∫ θ : lTorus d,mFourier k.val (lNode N z θ a) ∂lMeasure d)*
        (∫ θ : lTorus d,mFourier k.val (lNode N z θ b) ∂lMeasure d) := by
  obtain ⟨ha,hb,hab⟩:=l_shift_dual_mode_covariance hs hN z k a b
  refine ⟨hab,?_⟩
  rw [hab,ha,hb]
  simp

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_error_continuous {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hR : 0<R) {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    Continuous (lRepeatError (R:=R) N z f) := by
  have H : lRepeatError (R:=R) N z f=fun θ=>(1/(R:ℂ))*
    ∑ r : Fin R,(lRule N z (θ r) f-(∫ x : lTorus d,f x ∂lMeasure d)) :=
    funext (fun θ=>l_repeat_error hR N z θ f)
  rw [H]
  exact continuous_const.mul (continuous_finset_sum _ (fun r _=>
    (l_shift_error_continuous hs hN z f hc).comp (continuous_apply r)))

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_tail_measurable {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hR : 0<R) {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) (τ : ℝ) :
    MeasurableSet (lRepeatTailEvent (R:=R) N z f τ) :=
  measurableSet_le measurable_const (l_repeat_error_continuous hs hR hN z f hc).norm.measurable

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_actual_mean_zero {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hR : 0<R) {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : Fin R → lTorus d,lRepeatError N z f θ ∂lRepeatMeasure d R)=0 :=
  l_repeat_mean_zero hs hR hN z f hc

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_actual_fourier_mse {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hR : 0<R) {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : Fin R → lTorus d,‖lRepeatError N z f θ‖^2 ∂lRepeatMeasure d R)=
      (∑' k : ↥(lDualNonzero N z),‖mFourierCoeff f k‖^2)/(R:ℝ) := by
  unfold lRepeatError
  rw [l_repeat_mse hs hR hN z f hc,l_shift_mse hs hN z f hc]

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_actual_markov {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hR : 0<R) {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) {τ : ℝ} (hτ : 0<τ) :
    (lRepeatMeasure d R).real (lRepeatTailEvent (R:=R) N z f τ)≤
      (∫ θ : Fin R → lTorus d,‖lRepeatError N z f θ‖^2 ∂lRepeatMeasure d R)/τ^2 := by
  letI : IsProbabilityMeasure (lRepeatMeasure d R) := l_repeat_probability d R
  have hcont := (l_repeat_error_continuous hs hR hN z f hc).norm.pow 2
  have hint : Integrable (fun θ : Fin R → lTorus d => ‖lRepeatError N z f θ‖^2) (lRepeatMeasure d R) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H := mul_meas_ge_le_integral_of_nonneg
    (μ:=lRepeatMeasure d R) (ae_of_all _ (fun θ : Fin R → lTorus d => sq_nonneg ‖lRepeatError N z f θ‖))
    hint (τ^2)
  have he : {θ : Fin R → lTorus d | τ^2≤‖lRepeatError N z f θ‖^2}=
      lRepeatTailEvent (R:=R) N z f τ := by
    ext θ
    exact sq_le_sq₀ hτ.le (norm_nonneg _)
  rw [he] at H
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).mpr
  simpa only [mul_comm] using H

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_actual_tail_fourier {d R : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hR : 0<R) {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) {τ : ℝ} (hτ : 0<τ) :
    (lRepeatMeasure d R).real (lRepeatTailEvent (R:=R) N z f τ)≤
      (∑' k : ↥(lDualNonzero N z),‖mFourierCoeff f k‖^2)/((R:ℝ)*τ^2) := by
  have H:=l_repeat_actual_markov hs hR hN z f hc hτ
  rw [l_repeat_actual_fourier_mse hs hR hN z f hc,div_div] at H
  exact H

/-- Math Workspace anchor: h-20cc40a91694b679 -/
theorem l_repeat_tail_hilbert_upper {d R : ℕ} (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hR : 0<R) {N : ℕ} (hN : 0<N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) {τ : ℝ} (hτ : 0<τ) :
    (lRepeatMeasure d R).real (lRepeatTailEvent (R:=R) N z f τ)≤
      (∑' k : ↥(lDualNonzero N z),‖mFourierCoeff f k‖^2)/((R:ℝ)*τ^2) ∧
    (∑' k : ↥(lDualNonzero N z),‖mFourierCoeff f k‖^2)/((R:ℝ)*τ^2)≤
      (lERms s N z)^2*lNormSq s (mFourierCoeff f)/((R:ℝ)*τ^2) := by
  refine ⟨l_repeat_actual_tail_fourier hs hR hN z f hc hτ,?_⟩
  obtain ⟨k,hk,hgreat,hvalue,_⟩:=l_rms_exact hd hs hN z
  have hm : ∀ j∈lDualNonzero N z,(lWeight s j)⁻¹≤(lERms s N z)^2 := by
    intro j hj
    rw [hvalue]
    exact hgreat.2 ⟨j,hj,rfl⟩
  have H:=l_shift_risk_upper hs hN z f hc (sq_nonneg (lERms s N z)) hm
  rw [lShiftRisk,l_shift_mse hs hN z f hc] at H
  exact div_le_div_of_nonneg_right H (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg τ))

end
end MathLibrary.ApproximationTheory.RankOneLatticeRepeatTail
