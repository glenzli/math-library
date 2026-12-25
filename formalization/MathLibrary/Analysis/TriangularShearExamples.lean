import MathLibrary.Analysis.TriangularJordanSubstitution
import MathLibrary.Analysis.DarbouxProperties

/-! # The triangular shear of the unit square -/

open Set BoxIntegral
open scoped Interval

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_const)

private abbrev shearSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private def shearForward (p : ℝ × ℝ) : ℝ × ℝ := (2 * p.1, p.1 + 3 * p.2)

private def shearReverse (p : ℝ × ℝ) : ℝ × ℝ := (2 * (1 - p.1), 1 - p.1 + 3 * p.2)

private noncomputable def shearVertical (a : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem shearForward_derivative (p : ℝ × ℝ) :
    HasFDerivAt shearForward (triangularPlaneDifferential 2 (shearVertical 1)) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  simpa [shearForward, triangularPlaneDifferential, shearVertical] using
    (hx.const_mul 2).prodMk (hx.add (hy.const_mul 3))

private theorem shearReverse_derivative (p : ℝ × ℝ) :
    HasFDerivAt shearReverse (triangularPlaneDifferential (-2) (shearVertical (-1))) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hlinear : ((2 : ℝ) • (-X)).prod (-X + (3 : ℝ) • Y) =
      triangularPlaneDifferential (-2) (shearVertical (-1)) := by
    apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · simp [X, triangularPlaneDifferential, smul_eq_mul]
    · simp [X, Y, triangularPlaneDifferential, shearVertical, smul_eq_mul]
  rw [← hlinear]
  have hrev := hx.const_sub 1
  exact (hrev.const_mul 2).prodMk (hrev.add (hy.const_mul 3))

private theorem shear_reflection_mem {p : ℝ × ℝ} (hp : p ∈ shearSquare) :
    (1 - p.1, p.2) ∈ shearSquare :=
  ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

private theorem shear_image_eq : shearReverse '' shearSquare = shearForward '' shearSquare := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(1 - p.1, p.2), shear_reflection_mem hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(1 - p.1, p.2), shear_reflection_mem hp, ?_⟩
    simp [shearReverse, shearForward]

private theorem shear_horizontal_projection : Prod.fst '' (shearForward '' shearSquare) = Icc 0 2 := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
    have h : 2 * p.1 = x := hx
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  · intro hx
    have hp : (x / 2, (0 : ℝ)) ∈ shearSquare :=
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, left_mem_Icc.mpr zero_le_one⟩
    exact ⟨shearForward (x / 2, 0), ⟨(x / 2, 0), hp, rfl⟩, by dsimp [shearForward]; ring⟩

private theorem shear_vertical_slice {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    {y : ℝ | (x, y) ∈ shearForward '' shearSquare} = Icc (x / 2) (x / 2 + 3) := by
  ext y
  constructor
  · rintro ⟨⟨s, t⟩, hp, he⟩
    have h₁ : 2 * s = x := congrArg Prod.fst he
    have h₂ : s + 3 * t = y := congrArg Prod.snd he
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · intro hy
    refine ⟨(x / 2, (y - x / 2) / 3), ?_, ?_⟩
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    · exact Prod.ext (by dsimp [shearForward]; ring) (by dsimp [shearForward]; ring)

private theorem unit_darboux_affine (a b : ℝ) :
    orientedIntegral (fun t : ℝ ↦ a * t + b) 0 1 = a / 2 + b := by
  let P (t : ℝ) := a * t ^ 2 / 2 + b * t
  have hP (t : ℝ) : HasDerivAt P (a * t + b) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul a).div_const 2).add ((hasDerivAt_id' t).const_mul b)
    convert h using 1
    ring
  have he := (Darboux.orientedIntegral_eq_sub_of_continuousOn
    (f := fun t : ℝ ↦ a * t + b) (G := P) (a := 0) (b := 1)
    (by fun_prop) (by dsimp [P]; fun_prop) (fun t _ ↦ hP t)).2
  rw [he]
  simp [P]

private theorem shear_integral {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    let K := shearForward '' shearSquare
    IsCompact K ∧ HasJordanZeroArea (frontier K) ∧
    (∃ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc) ∧
    ∀ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc →
      jordanIntegralOnBox J K f =
        orientedIntegral (fun s ↦ orientedIntegral (fun t ↦ 6 * f (shearForward (s, t))) 0 1) 0 1 := by
  intro K
  let φ (x : ℝ) := 2 * x
  let ψ (p : ℝ × ℝ) := p.1 + 3 * p.2
  have hφ (x : ℝ) : HasDerivAt φ 2 x := by
    simpa [φ] using (hasDerivAt_id' x).const_mul 2
  have hψ (p : ℝ × ℝ) : HasFDerivAt ψ (shearVertical 1) p := by
    have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    simpa [ψ, shearVertical] using hx.add (hy.const_mul 3)
  have hφne : (2 : ℝ) ≠ 0 := by norm_num
  have hψne : shearVertical 1 (0, 1) ≠ 0 := by norm_num [shearVertical]
  obtain ⟨_, _, _, _, _, _, hK, hbd, hbox, hI⟩ := triangular_structure_jordan_substitution
    zero_le_one zero_le_one (fun x _ ↦ (hφ x).hasDerivWithinAt) continuousOn_const
    (fun _ _ ↦ hφne) (fun p _ ↦ (hψ p).hasFDerivWithinAt) continuousOn_const
    (fun _ _ ↦ hψne) hf.continuousOn
  refine ⟨hK, hbd, hbox, fun J hJ ↦ ?_⟩
  have hmap : triangularPlaneMap φ ψ = shearForward := rfl
  have hscale : |2 * shearVertical 1 (0, 1)| = 6 := by norm_num [shearVertical]
  simpa only [hmap, hscale, mul_comm] using hI J hJ

/-- The forward shear has signed Jacobian six and reverses sign when the
first parameter is reversed. Each vertical section has endpoints
`x/2` and `x/2+3`, so its length is three. -/
theorem triangular_shear_geometry :
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let F (p : ℝ × ℝ) := (2 * p.1, p.1 + 3 * p.2)
    let G (p : ℝ × ℝ) := (2 * (1 - p.1), 1 - p.1 + 3 * p.2)
    (∀ p, (fderiv ℝ F p).det = 6 ∧ (fderiv ℝ G p).det = -6) ∧
    G '' Q = F '' Q ∧ Prod.fst '' (F '' Q) = Icc 0 2 ∧
    ∀ x ∈ Icc (0 : ℝ) 2, {y : ℝ | (x, y) ∈ F '' Q} = Icc (x / 2) (x / 2 + 3) := by
  intro Q F G
  refine ⟨fun p ↦ ⟨?_, ?_⟩, shear_image_eq, shear_horizontal_projection, fun x hx ↦ shear_vertical_slice hx⟩
  · change (fderiv ℝ shearForward p).det = _
    rw [(shearForward_derivative p).fderiv, triangularPlaneDifferential_det]
    norm_num [shearVertical]
  · change (fderiv ℝ shearReverse p).det = _
    rw [(shearReverse_derivative p).fderiv, triangularPlaneDifferential_det]
    norm_num [shearVertical]

/-- The shear image is a compact Jordan region of area six. Its
rectangular Riemann integral of the vertical coordinate is twelve. -/
theorem triangular_shear_jordan_integrals :
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let F (p : ℝ × ℝ) := (2 * p.1, p.1 + 3 * p.2)
    let K := F '' Q
    IsCompact K ∧ HasJordanZeroArea (frontier K) ∧
    (∃ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc) ∧
    ∀ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc →
      jordanAreaOnBox J K = 6 ∧ jordanIntegralOnBox J K Prod.snd = 12 := by
  intro Q F K
  obtain ⟨hK, hbd, hb, hac⟩ := shear_integral (f := fun _ ↦ (1 : ℝ)) continuous_const
  have hy := (shear_integral continuous_snd).2.2.2
  refine ⟨hK, hbd, hb, fun J hJ ↦ ⟨?_, ?_⟩⟩
  · change jordanIntegralOnBox J (shearForward '' shearSquare) (fun _ ↦ (1 : ℝ)) = 6
    rw [hac J hJ]
    norm_num [orientedIntegral_const]
  · change jordanIntegralOnBox J (shearForward '' shearSquare) Prod.snd = 12
    rw [hy J hJ]
    have hi (s : ℝ) :
        orientedIntegral (fun t ↦ 6 * (shearForward (s, t)).2) 0 1 = 6 * s + 9 := by
      have hw (t : ℝ) : 6 * (shearForward (s, t)).2 = 18 * t + 6 * s := by dsimp [shearForward]; ring
      simp_rw [hw, unit_darboux_affine]
      ring
    simp_rw [hi]
    norm_num [unit_darboux_affine]

end MathLibrary.Analysis
