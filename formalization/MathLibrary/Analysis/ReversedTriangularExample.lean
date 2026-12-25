import MathLibrary.Analysis.TriangularJordanSubstitution
import MathLibrary.Analysis.DarbouxProperties
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A triangular map that reverses the horizontal coordinate -/

open Set BoxIntegral
open scoped Interval

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_const orientedIntegral_eq_intervalIntegral_of_continuousOn)

private abbrev unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private def reversedTriangle (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - p.1, (1 + p.1) * p.2)

private noncomputable def triangleVerticalDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 + p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem triangleSecond_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (1 + q.1) * q.2) (triangleVerticalDerivative p) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hd := (hx.const_add 1).mul hy
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro q
  simp [triangleVerticalDerivative, smul_eq_mul, mul_comm, add_comm]

private theorem reversedTriangle_det (p : ℝ × ℝ) :
    (fderiv ℝ reversedTriangle p).det = -(1 + p.1) := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hd : HasFDerivAt reversedTriangle (triangularPlaneDifferential (-1) (triangleVerticalDerivative p)) p := by
    let X := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hlinear : (-X).prod (triangleVerticalDerivative p) =
        triangularPlaneDifferential (-1) (triangleVerticalDerivative p) := by
      apply ContinuousLinearMap.ext
      intro q
      apply Prod.ext
      · simp [X, triangularPlaneDifferential]
      · rfl
    rw [← hlinear]
    exact (hx.const_sub 1).prodMk (triangleSecond_hasFDerivAt p)
  rw [hd.fderiv, triangularPlaneDifferential_det]
  simp [triangleVerticalDerivative]

private theorem reversedTriangle_image :
    reversedTriangle '' unitSquare = {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (2 - p.1)} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hs : 0 ≤ 1 + p.1 := by linarith [hp.1.1]
    change 1 - p.1 ∈ Icc 0 1 ∧ (1 + p.1) * p.2 ∈ Icc 0 (2 - (1 - p.1))
    refine ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨mul_nonneg hs hp.2.1, ?_⟩⟩
    change (1 + p.1) * p.2 ≤ 2 - (1 - p.1)
    calc
      _ ≤ (1 + p.1) * 1 := mul_le_mul_of_nonneg_left hp.2.2 hs
      _ = _ := by ring
  · intro h
    let s := 1 - q.1
    let t := q.2 / (2 - q.1)
    have hden : 0 < 2 - q.1 := by linarith [h.1.2]
    refine ⟨(s, t), ⟨⟨by dsimp [s]; linarith [h.1.2], by dsimp [s]; linarith [h.1.1]⟩,
      ⟨div_nonneg h.2.1 hden.le, (div_le_iff₀ hden).mpr (by simpa only [one_mul] using h.2.2)⟩⟩, ?_⟩
    apply Prod.ext
    · dsimp [reversedTriangle, s]; ring
    · dsimp [reversedTriangle, s, t]
      rw [show 1 + (1 - q.1) = 2 - q.1 by ring]
      field_simp

private theorem reversed_triangle_integral {g : ℝ → ℝ} (hg : Continuous g) :
    let K := reversedTriangle '' unitSquare
    IsCompact K ∧ HasJordanZeroArea (frontier K) ∧
    (∃ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc) ∧
    ∀ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc →
      jordanIntegralOnBox J K (g ∘ Prod.fst) =
        orientedIntegral (fun s ↦ g (1 - s) * (1 + s)) 0 1 := by
  intro K
  let φ (s : ℝ) := 1 - s
  let ψ (p : ℝ × ℝ) := (1 + p.1) * p.2
  have hφ (x : ℝ) : HasDerivAt φ (-1) x := by simpa [φ] using (hasDerivAt_id' x).const_sub 1
  have hψc : Continuous triangleVerticalDerivative := by
    change Continuous (fun p : ℝ × ℝ ↦
      p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 + p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (continuous_snd.smul continuous_const).add ((continuous_const.add continuous_fst).smul continuous_const)
  have hψpos (p : ℝ × ℝ) (hp : p ∈ unitSquare) : 0 < triangleVerticalDerivative p (0, 1) := by
    simpa [triangleVerticalDerivative] using (by linarith [hp.1.1] : 0 < 1 + p.1)
  obtain ⟨_, _, _, _, _, _, hK, hbd, hbox, hsub⟩ :=
    triangular_structure_jordan_substitution (φ := φ) (ψ := ψ) zero_le_one zero_le_one
      (fun x _ ↦ (hφ x).hasDerivWithinAt) continuousOn_const (fun _ _ ↦ by norm_num)
      (fun p _ ↦ (triangleSecond_hasFDerivAt p).hasFDerivWithinAt) hψc.continuousOn
      (fun p hp ↦ (hψpos p hp).ne') (hg.comp continuous_fst).continuousOn
  refine ⟨hK, hbd, hbox, fun J hJ ↦ ?_⟩
  have heq : triangularPlaneMap φ ψ = reversedTriangle := rfl
  have hf' (s t : ℝ) :
      (g ∘ Prod.fst) (reversedTriangle (s, t)) * |(-1 : ℝ) * triangleVerticalDerivative (s, t) (0, 1)| =
        g (1 - s) * |1 + s| := by
    change g (1 - s) * |(-1 : ℝ) * triangleVerticalDerivative (s, t) (0, 1)| = _
    have hd : triangleVerticalDerivative (s, t) (0, 1) = 1 + s := by simp [triangleVerticalDerivative]
    rw [hd, neg_one_mul, abs_neg]
  have hcalc := hsub J hJ
  simp only [heq] at hcalc
  simp_rw [hf', orientedIntegral_const, sub_zero, mul_one] at hcalc
  rw [hcalc]
  have hu : Continuous (fun s : ℝ ↦ g (1 - s) * |1 + s|) :=
    (hg.comp (by fun_prop)).mul (by fun_prop)
  have hv : Continuous (fun s : ℝ ↦ g (1 - s) * (1 + s)) :=
    (hg.comp (by fun_prop)).mul (by fun_prop)
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hu.continuousOn,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hv.continuousOn]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hs
  exact congrArg (g (1 - s) * ·) (abs_of_nonneg (by linarith [hs'.1] : 0 ≤ 1 + s))

private theorem descending_unit_darboux_integrals :
    orientedIntegral (fun s : ℝ ↦ 1 + s) 0 1 = 3 / 2 ∧
      orientedIntegral (fun s : ℝ ↦ (1 - s) * (1 + s)) 0 1 = 2 / 3 := by
  let P (s : ℝ) := s + s ^ 2 / 2
  let W (s : ℝ) := s - s ^ 3 / 3
  have hP (s : ℝ) : HasDerivAt P (1 + s) s := by
    have hd := (hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)
    convert hd using 1
    ring
  have hW (s : ℝ) : HasDerivAt W ((1 - s) * (1 + s)) s := by
    have hd := (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 3)
    convert hd using 1
    ring
  constructor
  · have h := (Darboux.orientedIntegral_eq_sub_of_continuousOn
      (a := (0 : ℝ)) (b := 1) (f := fun s ↦ 1 + s) (G := P)
      (by fun_prop) (by dsimp [P]; fun_prop) (fun s _ ↦ hP s)).2
    rw [h]
    norm_num [P]
  · have h := (Darboux.orientedIntegral_eq_sub_of_continuousOn
      (a := (0 : ℝ)) (b := 1) (f := fun s ↦ (1 - s) * (1 + s)) (G := W)
      (by fun_prop) (by dsimp [W]; fun_prop) (fun s _ ↦ hW s)).2
    rw [h]
    norm_num [W]

/-- The reversed triangular map sends the unit square to the region
with vertical endpoints zero and `2-x`. Its signed Jacobian is negative.
The image has Jordan area `3/2` and horizontal moment `2/3`. -/
theorem reversed_triangle_jordan_integrals :
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let T (p : ℝ × ℝ) := (1 - p.1, (1 + p.1) * p.2)
    let K := T '' Q
    K = {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (2 - p.1)} ∧
    (∀ p ∈ Q, (fderiv ℝ T p).det = -(1 + p.1) ∧ (fderiv ℝ T p).det < 0) ∧
    IsCompact K ∧ HasJordanZeroArea (frontier K) ∧
    (∃ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc) ∧
    ∀ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc →
      jordanAreaOnBox J K = 3 / 2 ∧ jordanIntegralOnBox J K Prod.fst = 2 / 3 := by
  intro Q T K
  obtain ⟨hK, hbd, hb, ha⟩ := reversed_triangle_integral (g := fun _ ↦ 1) continuous_const
  have hx := (reversed_triangle_integral (g := id) continuous_id).2.2.2
  refine ⟨reversedTriangle_image, ?_, hK, hbd, hb, fun J hJ ↦ ⟨?_, ?_⟩⟩
  · intro p hp
    refine ⟨reversedTriangle_det p, ?_⟩
    change (fderiv ℝ reversedTriangle p).det < 0
    rw [reversedTriangle_det]
    linarith [hp.1.1]
  · change jordanIntegralOnBox J (reversedTriangle '' unitSquare) (fun _ ↦ 1) = 3 / 2
    simpa only [Function.comp_def, one_mul] using (ha J hJ).trans
      (show orientedIntegral (fun s : ℝ ↦ 1 * (1 + s)) 0 1 = 3 / 2 by
        simpa only [one_mul] using descending_unit_darboux_integrals.1)
  · change jordanIntegralOnBox J (reversedTriangle '' unitSquare) (id ∘ Prod.fst) = 2 / 3
    rw [hx J hJ]
    exact descending_unit_darboux_integrals.2

end MathLibrary.Analysis
