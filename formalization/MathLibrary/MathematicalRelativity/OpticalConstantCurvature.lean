import MathLibrary.MathematicalRelativity.OpticalJacobiArea
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The normalized Jacobi profiles and first caustic in a constant scalar screen curvature. -/

open Set
open scoped Matrix.Norms.Frobenius

namespace MathLibrary.MathematicalRelativity

/-- The scalar Jacobi solution with initial value zero and initial speed one.
Math Workspace anchor: h-d1f8f44554339f14 -/
noncomputable def opticalCurvatureSine (K : ℝ) : ℝ → ℝ :=
  if 0 < K then fun t => Real.sin (Real.sqrt K * t) / Real.sqrt K
  else if K = 0 then id
  else fun t => Real.sinh (Real.sqrt (-K) * t) / Real.sqrt (-K)

/-- The companion Jacobi solution with initial value one and initial speed zero.
Math Workspace anchor: h-d1f8f44554339f14 -/
noncomputable def opticalCurvatureCosine (K : ℝ) : ℝ → ℝ :=
  if 0 < K then fun t => Real.cos (Real.sqrt K * t)
  else if K = 0 then fun _ => 1
  else fun t => Real.cosh (Real.sqrt (-K) * t)

private theorem optical_curvature_initial (K : ℝ) :
    opticalCurvatureSine K 0 = 0 ∧ opticalCurvatureCosine K 0 = 1 := by
  by_cases hp : 0 < K <;> by_cases hz : K = 0 <;> simp [opticalCurvatureSine, opticalCurvatureCosine, hp, hz]

/-- The actual sine and cosine profiles solve the paired first-order Jacobi system.
Math Workspace anchor: h-d1f8f44554339f14 -/
theorem optical_curvature_profile_derivatives (K t : ℝ) :
    HasDerivAt (opticalCurvatureSine K) (opticalCurvatureCosine K t) t ∧
    HasDerivAt (opticalCurvatureCosine K) (-K * opticalCurvatureSine K t) t := by
  have hId : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  by_cases hK : 0 < K
  · simp only [opticalCurvatureSine, opticalCurvatureCosine, if_pos hK]
    let k := Real.sqrt K
    have hk : 0 < k := Real.sqrt_pos.mpr hK
    have hk2 : k ^ 2 = K := Real.sq_sqrt hK.le
    have hkt : HasDerivAt (fun u => k*u) k t := by simpa using hId.const_mul k
    constructor
    · have hd := HasDerivAt.div_const ((Real.hasDerivAt_sin (k*t)).comp t hkt) k
      simpa [k, Function.comp_apply, mul_div_cancel_right₀ _ hk.ne'] using hd
    · convert (Real.hasDerivAt_cos (k*t)).comp t hkt using 1
      change -K * (Real.sin (k*t) / k) = -Real.sin (k*t)*k
      rw [← hk2]
      field_simp
  · by_cases hz : K = 0
    · subst K
      simp only [opticalCurvatureSine, opticalCurvatureCosine, lt_irrefl, ↓reduceIte, neg_zero, zero_mul]
      exact ⟨hId, hasDerivAt_const t (1 : ℝ)⟩
    · simp only [opticalCurvatureSine, opticalCurvatureCosine, if_neg hK, if_neg hz]
      let k := Real.sqrt (-K)
      have hn : K < 0 := lt_of_le_of_ne (le_of_not_gt hK) hz
      have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hn)
      have hk2 : k^2 = -K := Real.sq_sqrt (neg_nonneg.mpr hn.le)
      have hkt : HasDerivAt (fun u => k*u) k t := by simpa using hId.const_mul k
      constructor
      · have hd := HasDerivAt.div_const ((Real.hasDerivAt_sinh (k*t)).comp t hkt) k
        simpa [k, Function.comp_apply, mul_div_cancel_right₀ _ hk.ne'] using hd
      · convert (Real.hasDerivAt_cosh (k*t)).comp t hkt using 1
        change -K * (Real.sinh (k*t) / k) = Real.sinh (k*t)*k
        rw [← hk2]
        field_simp

private theorem optical_curvature_energy (K t : ℝ) :
    K * (opticalCurvatureSine K t)^2 + (opticalCurvatureCosine K t)^2 = 1 := by
  let f : ℝ → ℝ := fun u => K * (opticalCurvatureSine K u)^2 + (opticalCurvatureCosine K u)^2
  have hf (u : ℝ) : HasDerivAt f 0 u := by
    obtain ⟨hs, hc⟩ := optical_curvature_profile_derivatives K u
    convert ((hs.pow 2).const_mul K).add (hc.pow 2) using 1
    ring
  have heq := is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt) (fun u => (hf u).deriv) t 0
  rw [show f 0 = 1 by simp [f, (optical_curvature_initial K).1, (optical_curvature_initial K).2]] at heq
  exact heq

/-- The normalized matrix profile is an actual global Jacobi solution with the common-vertex data.
Math Workspace anchor: h-d1f8f44554339f14 -/
theorem optical_constant_curvature_model (K : ℝ) :
    IsOpticalJacobiOn (fun t => opticalCurvatureSine K t • (1 : OpticalScreenMatrix))
      (fun _ => K • (1 : OpticalScreenMatrix)) univ ∧
    opticalCurvatureSine K 0 • (1 : OpticalScreenMatrix) = 0 ∧
    deriv (fun t => opticalCurvatureSine K t • (1 : OpticalScreenMatrix)) 0 = 1 := by
  have hD (t : ℝ) := (optical_curvature_profile_derivatives K t).1.smul_const (1 : OpticalScreenMatrix)
  refine ⟨?_, by simp [(optical_curvature_initial K).1], ?_⟩
  · intro t _
    refine ⟨(hD t).differentiableAt, ?_⟩
    rw [show deriv (fun t => opticalCurvatureSine K t • (1 : OpticalScreenMatrix)) =
      fun t => opticalCurvatureCosine K t • (1 : OpticalScreenMatrix) from funext fun u => (hD u).deriv]
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul, mul_comm] using
      (optical_curvature_profile_derivatives K t).2.smul_const (1 : OpticalScreenMatrix)
  · rw [(hD 0).deriv, (optical_curvature_initial K).2, one_smul]

private theorem optical_matrix_constant {A : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hs : Convex ℝ s) (hA : ∀ t ∈ s, HasDerivAt A 0 t) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : A y = A x := by
  have hn := hs.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun t ht => (hA t ht).differentiableAt) (fun t ht => by simp [(hA t ht).deriv]) hx hy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hn))

/-- Actual common-vertex matrix Jacobi data uniquely force the scalar multiple of the identity.
Math Workspace anchor: h-d1f8f44554339f14 -/
theorem optical_constant_curvature_unique {A : ℝ → OpticalScreenMatrix} {s : Set ℝ} {K : ℝ}
    (hs : Convex ℝ s) (hA : IsOpticalJacobiOn A (fun _ => K • (1 : OpticalScreenMatrix)) s)
    (h0 : (0 : ℝ) ∈ s) (hvertex : A 0 = 0) (hvelocity : deriv A 0 = 1) {t : ℝ} (ht : t ∈ s) :
    A t = opticalCurvatureSine K t • (1 : OpticalScreenMatrix) := by
  let f := opticalCurvatureSine K
  let g := opticalCurvatureCosine K
  let W₁ : ℝ → OpticalScreenMatrix := fun u => f u • deriv A u - g u • A u
  let W₂ : ℝ → OpticalScreenMatrix := fun u => g u • deriv A u + (K*f u) • A u
  have hD₂ (u : ℝ) (hu : u ∈ s) : HasDerivAt (deriv A) ((-K) • A u) u := by
    simpa [Matrix.smul_mul, neg_smul] using (hA u hu).2
  have hW₁ (u : ℝ) (hu : u ∈ s) : HasDerivAt W₁ 0 u := by
    have hf : HasDerivAt f (g u) u := (optical_curvature_profile_derivatives K u).1
    have hg : HasDerivAt g (-K*f u) u := (optical_curvature_profile_derivatives K u).2
    have hd := (hf.smul (hD₂ u hu)).sub (hg.smul (hA u hu).1.hasDerivAt)
    convert hd using 1
    module
  have hW₂ (u : ℝ) (hu : u ∈ s) : HasDerivAt W₂ 0 u := by
    have hf : HasDerivAt f (g u) u := (optical_curvature_profile_derivatives K u).1
    have hg : HasDerivAt g (-K*f u) u := (optical_curvature_profile_derivatives K u).2
    have hd := (hg.smul (hD₂ u hu)).add ((hf.const_mul K).smul (hA u hu).1.hasDerivAt)
    convert hd using 1
    module
  have hW1t := optical_matrix_constant hs hW₁ h0 ht
  have hW2t := optical_matrix_constant hs hW₂ h0 ht
  have hf0 : f 0 = 0 := (optical_curvature_initial K).1
  have hg0 : g 0 = 1 := (optical_curvature_initial K).2
  have hW1zero : W₁ t = 0 := by rw [hW1t]; simp [W₁, hf0, hvertex]
  have hW2one : W₂ t = 1 := by rw [hW2t]; simp [W₂, hg0, hvertex, hvelocity]
  have heq : f t • W₂ t - g t • W₁ t = (K * f t ^ 2 + g t ^ 2) • A t := by
    dsimp only [W₁, W₂]
    module
  have hnorm : K * f t ^ 2 + g t ^ 2 = 1 := optical_curvature_energy K t
  rw [hW1zero, hW2one, hnorm, smul_zero, sub_zero, one_smul] at heq
  exact heq.symm

/-- The actual determinant is the square of the scalar profile and the radius its absolute value.
Math Workspace anchor: h-d1f8f44554339f14 -/
theorem optical_constant_curvature_readouts {A : ℝ → OpticalScreenMatrix} {s : Set ℝ} {K : ℝ}
    (hs : Convex ℝ s) (hA : IsOpticalJacobiOn A (fun _ => K • (1 : OpticalScreenMatrix)) s)
    (h0 : (0 : ℝ) ∈ s) (hvertex : A 0 = 0) (hvelocity : deriv A 0 = 1) {t : ℝ} (ht : t ∈ s) :
    (A t).det = (opticalCurvatureSine K t)^2 ∧ opticalAreaRadius A t = |opticalCurvatureSine K t| := by
  have hdet : (A t).det = (opticalCurvatureSine K t)^2 := by
    rw [optical_constant_curvature_unique hs hA h0 hvertex hvelocity ht, Matrix.det_smul, Matrix.det_one]
    norm_num
  refine ⟨hdet, ?_⟩
  rw [opticalAreaRadius, hdet, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- With positive curvature the sine profile first vanishes at `π / √K` after its vertex.
Math Workspace anchor: h-d1f8f44554339f14 -/
theorem optical_positive_curvature_first_zero {K : ℝ} (hK : 0 < K) :
    0 < Real.pi / Real.sqrt K ∧ opticalCurvatureSine K (Real.pi / Real.sqrt K) = 0 ∧
    ∀ t ∈ Ioo 0 (Real.pi / Real.sqrt K), 0 < opticalCurvatureSine K t := by
  have hr := Real.sqrt_pos.mpr hK
  refine ⟨div_pos Real.pi_pos hr, ?_, ?_⟩
  · simp only [opticalCurvatureSine, if_pos hK]
    have harg : Real.sqrt K * (Real.pi / Real.sqrt K) = Real.pi := by field_simp
    rw [harg, Real.sin_pi, zero_div]
  · intro t ht
    simp only [opticalCurvatureSine, if_pos hK]
    have hlow := mul_pos hr ht.1
    have hu : Real.sqrt K * t < Real.pi := by
      rw [mul_comm]
      exact (lt_div_iff₀ hr).mp ht.2
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hlow hu) hr

/-- A nonpositive scalar curvature leaves every positive-time scalar profile strictly positive.
Math Workspace anchor: h-d1f8f44554339f14 -/
theorem optical_nonpositive_curvature_no_zero {K t : ℝ} (hK : K ≤ 0) (ht : 0 < t) :
    0 < opticalCurvatureSine K t := by
  simp only [opticalCurvatureSine, if_neg (not_lt_of_ge hK)]
  by_cases hz : K = 0
  · simpa [hz] using ht
  · have hr := Real.sqrt_pos.mpr (neg_pos.mpr (lt_of_le_of_ne hK hz))
    simp only [if_neg hz]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hr ht)) hr

/-- The focal coordinate and positive-time alternatives for an actual constant-curvature matrix
beam with common-vertex initial data. A positive-curvature endpoint is required to be in the domain.
Math Workspace anchor: h-d1f8f44554339f14 -/
theorem optical_constant_curvature_caustics {A : ℝ → OpticalScreenMatrix} {s : Set ℝ} {K : ℝ}
    (hs : Convex ℝ s) (hA : IsOpticalJacobiOn A (fun _ => K • (1 : OpticalScreenMatrix)) s)
    (h0 : (0 : ℝ) ∈ s) (hvertex : A 0 = 0) (hvelocity : deriv A 0 = 1) :
    (0 < K → Real.pi / Real.sqrt K ∈ s →
      (A (Real.pi / Real.sqrt K)).det = 0 ∧
      (∀ t ∈ Ioo 0 (Real.pi / Real.sqrt K), 0 < (A t).det)) ∧
    (K ≤ 0 → ∀ t ∈ s, 0 < t → 0 < (A t).det) := by
  have hdet (t : ℝ) (ht : t ∈ s) := (optical_constant_curvature_readouts hs hA h0 hvertex hvelocity ht).1
  constructor
  · intro hK hT
    obtain ⟨_, hzero, hpos⟩ := optical_positive_curvature_first_zero hK
    refine ⟨by simp [hdet _ hT, hzero], ?_⟩
    intro t ht
    have hts := hs.ordConnected.out h0 hT (Ioo_subset_Icc_self ht)
    rw [hdet t hts]
    exact sq_pos_of_pos (hpos t ht)
  · intro hK t ht htpos
    rw [hdet t ht]
    exact sq_pos_of_pos (optical_nonpositive_curvature_no_zero hK htpos)

end MathLibrary.MathematicalRelativity
