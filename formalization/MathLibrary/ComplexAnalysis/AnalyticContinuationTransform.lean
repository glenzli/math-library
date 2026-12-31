import MathLibrary.ComplexAnalysis.AnalyticContinuationGerms
import Mathlib.Algebra.MvPolynomial.Eval

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
noncomputable def transformComplexGerm (T : (ℂ→ℂ)→ℂ→ℂ)
    (hT : ∀ x (f g : ℂ→ℂ), f =ᶠ[𝓝 x] g → T f =ᶠ[𝓝 x] T g)
    (x : ℂ) (g : Germ (𝓝 x) ℂ) : Germ (𝓝 x) ℂ :=
  g.liftOn (fun f=>(T f : Germ (𝓝 x) ℂ))
    (fun f g h=>Germ.coe_eq.mpr (hT x f g h))

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
theorem transformComplexGerm_coe (T : (ℂ→ℂ)→ℂ→ℂ)
    (hT : ∀ x (f g : ℂ→ℂ), f =ᶠ[𝓝 x] g → T f =ᶠ[𝓝 x] T g)
    (x : ℂ) (f : ℂ→ℂ) :
    transformComplexGerm T hT x (f : Germ (𝓝 x) ℂ)=(T f : Germ (𝓝 x) ℂ) := rfl

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
theorem transform_analytic_continuation {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I,Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G)
    (T : (ℂ→ℂ)→ℂ→ℂ)
    (hT : ∀ x (f g : ℂ→ℂ), f =ᶠ[𝓝 x] g → T f =ᶠ[𝓝 x] T g)
    (hHol : ∀ c : ℂ, ∀ r : ℝ, ∀ f : ℂ→ℂ,
      DifferentiableOn ℂ f (ball c r) → DifferentiableOn ℂ (T f) (ball c r)) :
    IsAnalyticContinuationAlong U γ (transformComplexGerm T hT (γ 0) g₀)
      (fun t=>transformComplexGerm T hT (γ t) (G t)) := by
  refine ⟨hG.1,hG.2.1,?_,?_⟩
  · change transformComplexGerm T hT (γ 0) (G 0)=_
    rw [hG.2.2.1]
  · intro t
    obtain ⟨c,r,f,J,hr,hsub,hd,hJo,ht,hmap,hrep⟩ := hG.2.2.2 t
    refine ⟨c,r,T f,J,hr,hsub,hHol c r f hd,hJo,ht,hmap,?_⟩
    intro s hs
    change transformComplexGerm T hT (γ s) (G s)=_
    rw [hrep s hs,transformComplexGerm_coe]

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
noncomputable def bivariatePolynomialComposition (P : MvPolynomial (Fin 2) ℂ) (f : ℂ→ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (fun i=>if i=0 then z else f z) P

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
theorem bivariatePolynomialComposition_holomorphic (P : MvPolynomial (Fin 2) ℂ)
    {f : ℂ→ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (bivariatePolynomialComposition P f) U := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have he : bivariatePolynomialComposition (MvPolynomial.C a) f=(fun _=>a) := by
      funext z
      simp [bivariatePolynomialComposition]
    rw [he]
    exact differentiableOn_const a
  | add P Q hP hQ =>
    have he : bivariatePolynomialComposition (P+Q) f=
        (fun z=>bivariatePolynomialComposition P f z+bivariatePolynomialComposition Q f z) := by
      funext z
      simp only [bivariatePolynomialComposition,MvPolynomial.eval_add]
    rw [he]
    exact hP.add hQ
  | mul_X P i hP =>
    have hi : DifferentiableOn ℂ (fun z : ℂ=>if i=0 then z else f z) U := by
      by_cases h : i=0
      · simpa only [h,if_true] using (differentiableOn_id : DifferentiableOn ℂ id U)
      · simpa only [h,if_false] using hf
    have he : bivariatePolynomialComposition (P*MvPolynomial.X i) f=
        (fun z=>bivariatePolynomialComposition P f z*(if i=0 then z else f z)) := by
      funext z
      simp only [bivariatePolynomialComposition,MvPolynomial.eval_mul,MvPolynomial.eval_X]
    rw [he]
    exact hP.mul hi

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
theorem bivariatePolynomialComposition_eventuallyEq (P : MvPolynomial (Fin 2) ℂ)
    (x : ℂ) (f g : ℂ→ℂ) (he : f =ᶠ[𝓝 x] g) :
    bivariatePolynomialComposition P f =ᶠ[𝓝 x] bivariatePolynomialComposition P g := by
  filter_upwards [he] with z hz
  simp only [bivariatePolynomialComposition,hz]

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
theorem zero_analytic_continuation {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I,Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G) :
    IsAnalyticContinuationAlong U γ ((fun _ : ℂ=>(0:ℂ)) : Germ (𝓝 (γ 0)) ℂ)
      (fun t=>((fun _ : ℂ=>(0:ℂ)) : Germ (𝓝 (γ t)) ℂ)) := by
  refine ⟨hG.1,hG.2.1,rfl,?_⟩
  intro t
  obtain ⟨c,r,f,J,hr,hsub,_,hJo,ht,hmap,_⟩ := hG.2.2.2 t
  exact ⟨c,r,fun _=>0,J,hr,hsub,differentiableOn_const _,hJo,ht,hmap,fun _ _=>rfl⟩

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
theorem polynomial_relation_along_continuation {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I,Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G)
    (P : MvPolynomial (Fin 2) ℂ) {f₀ : ℂ→ℂ}
    (hf₀ : g₀=(f₀ : Germ (𝓝 (γ 0)) ℂ))
    (hzero : bivariatePolynomialComposition P f₀ =ᶠ[𝓝 (γ 0)] (fun _=>0)) :
    ∀ t : I, ∀ f : ℂ→ℂ, G t=(f : Germ (𝓝 (γ t)) ℂ) →
      bivariatePolynomialComposition P f =ᶠ[𝓝 (γ t)] (fun _=>0) := by
  let T := bivariatePolynomialComposition P
  let hT := bivariatePolynomialComposition_eventuallyEq P
  have hcont := transform_analytic_continuation hG T hT
    (fun _ _ f hf=>bivariatePolynomialComposition_holomorphic P hf)
  have h0 : transformComplexGerm T hT (γ 0) g₀=
      ((fun _ : ℂ=>(0:ℂ)) : Germ (𝓝 (γ 0)) ℂ) := by
    rw [hf₀,transformComplexGerm_coe]
    exact Germ.coe_eq.mpr hzero
  rw [h0] at hcont
  have he := analytic_continuation_fixed_path_unique hcont (zero_analytic_continuation hG)
  intro t f hf
  have he' := congrFun he t
  rw [hf,transformComplexGerm_coe] at he'
  exact Germ.coe_eq.mp he'

/-- Math Workspace anchor: h-a2de7c60cacbca69 -/
theorem derivative_germ_analytic_continuation {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I,Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G) :
    let T := fun f : ℂ→ℂ=>deriv f
    let hT : ∀ x (f g : ℂ→ℂ), f =ᶠ[𝓝 x] g → T f =ᶠ[𝓝 x] T g :=
      fun _ _ _ h=>h.deriv
    let D := fun t : I=>transformComplexGerm T hT (γ t) (G t)
    let D₀ := transformComplexGerm T hT (γ 0) g₀
    IsAnalyticContinuationAlong U γ D₀ D ∧
      (∀ H, IsAnalyticContinuationAlong U γ D₀ H → H=D) := by
  dsimp only
  have he := transform_analytic_continuation hG (fun f=>deriv f)
    (fun _ _ _ h=>h.deriv) (fun _ _ f hf=>hf.deriv isOpen_ball)
  exact ⟨he,fun H hH=>analytic_continuation_fixed_path_unique hH he⟩

end MathLibrary.ComplexAnalysis
