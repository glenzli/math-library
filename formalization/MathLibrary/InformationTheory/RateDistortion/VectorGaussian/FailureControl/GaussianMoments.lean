import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exact second moments of empirical Gaussian energy
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

private def gaussianExp (v : ℝ) (x : ℝ) : ℝ := Real.exp (v*x^2/2)

private theorem gaussianExp_hasDerivAt (v x : ℝ) :
    HasDerivAt (gaussianExp v) ((v*x)*gaussianExp v x) x := by
  have h : HasDerivAt (fun t : ℝ => v*t^2/2) (v*x) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul v).div_const 2 using 1
    simp only [id_eq]
    ring
  convert h.exp using 1
  simp only [gaussianExp]
  ring

private theorem deriv_gaussianExp_mul (v x : ℝ) {f : ℝ → ℝ} {z : ℝ} (hf : HasDerivAt f z x) :
    deriv (fun t => f t*gaussianExp v t) x = (z+v*x*f x)*gaussianExp v x := by
  change deriv (f * gaussianExp v) x = _
  rw [(hf.mul (gaussianExp_hasDerivAt v x)).deriv]
  ring

theorem gaussian_integral_square (v : ℝ≥0) : (∫ x, x^2 ∂gaussianReal 0 v) = (v:ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

theorem gaussian_integral_fourth (v : ℝ≥0) : (∫ x, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  let c : ℝ := v
  have h0 : deriv (gaussianExp c) = fun x => (c*x)*gaussianExp c x :=
    funext fun x => (gaussianExp_hasDerivAt c x).deriv
  have h1 : deriv (fun x => (c*x)*gaussianExp c x) =
      fun x => (c+c^2*x^2)*gaussianExp c x := by
    funext x
    have hf : HasDerivAt (fun x : ℝ => c*x) c x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul c
    rw [deriv_gaussianExp_mul c x hf]
    ring
  have h2 : deriv (fun x => (c+c^2*x^2)*gaussianExp c x) =
      fun x => (3*c^2*x+c^3*x^3)*gaussianExp c x := by
    funext x
    have h : HasDerivAt (fun t : ℝ => c+c^2*t^2) (2*c^2*x) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul (c^2)).const_add c using 1
      simp only [id_eq]
      ring
    rw [deriv_gaussianExp_mul c x h]
    ring
  have h3 : deriv (fun x => (3*c^2*x+c^3*x^3)*gaussianExp c x) =
      fun x => (3*c^2+6*c^3*x^2+c^4*x^4)*gaussianExp c x := by
    funext x
    have h : HasDerivAt (fun t : ℝ => 3*c^2*t+c^3*t^3)
        (3*c^2+3*c^3*x^2) x := by
      convert ((hasDerivAt_id x).const_mul (3*c^2)).add
        (((hasDerivAt_id x).pow 3).const_mul (c^3)) using 1
      simp only [id_eq]
      ring
    rw [deriv_gaussianExp_mul c x h]
    ring
  have hm : iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal 0 v)) 0 =
      ∫ x, x^4 ∂gaussianReal 0 v := iteratedDeriv_mgf_zero (by simp) 4
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  change iteratedDeriv 4 (gaussianExp c) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, h0,h1,h2,h3]
  simp [gaussianExp, c]

theorem gaussian_square_memLp (v : ℝ≥0) :
    MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 v) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have h4 := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow
    (p := 4) (by decide)
  convert h4 using 1
  ext x
  rw [Real.norm_eq_abs, id_eq, show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]

theorem gaussian_variance_square (v : ℝ≥0) :
    Var[fun x : ℝ => x^2; gaussianReal 0 v] = 2*(v:ℝ)^2 := by
  rw [variance_eq_sub (gaussian_square_memLp v), gaussian_integral_square]
  have h : (fun x : ℝ => (x^2)^2) = fun x => x^4 := by
    funext x
    ring
  change (∫ x : ℝ, (x^2)^2 ∂gaussianReal 0 v) - (v:ℝ)^2 = _
  rw [h, gaussian_integral_fourth]
  ring

def empiricalEnergy {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (w : Ω) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i, (X i w)^2

theorem empiricalEnergy_nonneg {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (w : Ω) :
    0 ≤ empiricalEnergy X w := by
  unfold empiricalEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg (X i w))

private theorem squareLaw_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    MemLp (fun w => (X w)^2) 2 μ :=
  (hX.map_eq.symm ▸ gaussian_square_memLp v).comp_of_map hX.aemeasurable

theorem empiricalEnergy_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (X : Fin n → Ω → ℝ) (v : ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ) :
    MemLp (empiricalEnergy X) 2 μ := by
  have hs : MemLp (fun w => ∑ i, (X i w)^2) 2 μ :=
    memLp_finset_sum Finset.univ fun i _ => squareLaw_memLp (hX i)
  exact hs.const_mul ((n:ℝ)⁻¹)

theorem iid_gaussian_empiricalEnergy_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (v : ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ)
    (hInd : iIndepFun X μ) :
    (∫ w, (empiricalEnergy X w)^2 ∂μ) = (v:ℝ)^2*(1+2/(n:ℝ)) := by
  let S : Fin n → Ω → ℝ := fun i w => (X i w)^2
  have hm (i : Fin n) : MemLp (S i) 2 μ := squareLaw_memLp (hX i)
  have hE (i : Fin n) : (∫ w, S i w ∂μ) = (v:ℝ) := by
    calc
      _ = ∫ x : ℝ, x^2 ∂μ.map (X i) := (integral_map (hX i).aemeasurable (by fun_prop)).symm
      _ = _ := by rw [(hX i).map_eq, gaussian_integral_square]
  have hV (i : Fin n) : Var[S i; μ] = 2*(v:ℝ)^2 := by
    calc
      _ = Var[fun x : ℝ => x^2; μ.map (X i)] := (variance_map (by fun_prop) (hX i).aemeasurable).symm
      _ = _ := by rw [(hX i).map_eq, gaussian_variance_square]
  have hIndS : iIndepFun S μ := hInd.comp (fun _ (x : ℝ) => x^2) (fun _ => by fun_prop)
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hES : (∫ w, ∑ i, S i w ∂μ) = (n:ℝ)*(v:ℝ) := by
    rw [integral_finset_sum _ (fun i _ => (hm i).integrable (by norm_num))]
    simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMean : (∫ w, empiricalEnergy X w ∂μ) = (v:ℝ) := by
    change (∫ w, (n:ℝ)⁻¹ * ∑ i, S i w ∂μ) = _
    rw [integral_const_mul, hES, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  have hVS : Var[∑ i, S i; μ] = (n:ℝ)*(2*(v:ℝ)^2) := by
    rw [IndepFun.variance_sum]
    · simp only [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact fun i _ => hm i
    · exact fun i _ j _ hij => hIndS.indepFun hij
  have hVar : Var[empiricalEnergy X; μ] = (n:ℝ)⁻¹^2 * ((n:ℝ)*(2*(v:ℝ)^2)) := by
    rw [show empiricalEnergy X = (fun w => (n:ℝ)⁻¹ * (∑ i, S i) w) by
      funext w
      simp only [empiricalEnergy, Finset.sum_apply, S], variance_const_mul, hVS]
  rw [variance_eq_sub (empiricalEnergy_memLp X v hX), hMean] at hVar
  change (∫ w, (empiricalEnergy X w)^2 ∂μ) - (v:ℝ)^2 = _ at hVar
  calc
    _ = (v:ℝ)^2 + (n:ℝ)⁻¹^2 * ((n:ℝ)*(2*(v:ℝ)^2)) := by linarith only [hVar]
    _ = _ := by field_simp

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
