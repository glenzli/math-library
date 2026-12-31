import MathLibrary.OpticalCoherence.DisplacedGaussianIntensity
import MathLibrary.OpticalCoherence.HilbertGaussianModes

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped ComplexConjugate ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
private theorem projected_real_coordinates_gaussian {A : Ω → H} (hA : ProperHilbertGaussian μ A) (v w : H) :
    HasGaussianLaw (fun ω => (fun j => fieldScalarCoord A v j ω, fun j => fieldScalarCoord A w j ω)) μ := by
  let I : Finset (Fin 2 × Fin 2) := Finset.univ
  let index (p : Fin 2 × Fin 2) : H × Fin 2 := (if p.1 = 0 then v else w, p.2)
  have hGaussian := hA.jointlyGaussian.comp_right index
  let L (i : Fin 2) : (↑I → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ⟨(i, j), Finset.mem_univ _⟩
  exact (hGaussian.hasGaussianLaw I).map ((L 0).prod (L 1))

private def complexOfCoordinates : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))

omit [MeasurableSpace Ω] [CompleteSpace H] in
private theorem complexOfCoordinates_projected (A : Ω → H) (u : H) (ω : Ω) :
    complexOfCoordinates (fun j => fieldScalarCoord A u j ω) = inner ℂ u (A ω) := by
  change Complex.equivRealProdCLM.symm (fieldScalarCoord A u 0 ω, fieldScalarCoord A u 1 ω) = _
  rw [show (fieldScalarCoord A u 0 ω, fieldScalarCoord A u 1 ω) =
    Complex.equivRealProdCLM (inner ℂ u (A ω)) by simp [fieldScalarCoord]]
  exact Complex.equivRealProdCLM.symm_apply_apply _

/-- Math Workspace anchor: h-6f16eb88b7fbe8d7.
Math Workspace anchor: h-4d53cd0067e2f433.
Exercise 15.5. For two actual projected displaced fields, both the signed
covariance formula and independence at zero cross covariance hold. -/
theorem displaced_projection_intensity_exercise {A : Ω → H} (hA : ProperHilbertGaussian μ A) (v w m : H) :
    let a := inner ℂ v m
    let b := inner ℂ w m
    let c := inner ℂ v (covariance μ A w)
    let Q₁ := fun ω => ‖inner ℂ v (m + A ω)‖ ^ 2
    let Q₂ := fun ω => ‖inner ℂ w (m + A ω)‖ ^ 2
    cov[Q₁, Q₂; μ] = ‖c‖ ^ 2 + 2 * (conj a * c * b).re ∧ (c = 0 → IndepFun Q₁ Q₂ μ) := by
  let X := fun ω => inner ℂ v (A ω)
  let Y := fun ω => inner ℂ w (A ω)
  let a := inner ℂ v m
  let b := inner ℂ w m
  let c := inner ℂ v (covariance μ A w)
  have hXY := projected_real_coordinates_gaussian hA v w
  have hComplex : HasGaussianLaw (fun ω => (X ω, Y ω)) μ := by
    exact hXY.map (complexOfCoordinates.prodMap complexOfCoordinates)
  have hOrdinary : (∫ ω, X ω * conj (Y ω) ∂μ) = c := by
    calc
      _ = ∫ ω, inner ℂ v (A ω) * inner ℂ (A ω) w ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => congrArg (fun z => X ω * z) (inner_conj_symm (A ω) w)
      _ = c := (covariance_weak_form hA.memLp w v).symm
  have hCross : cross μ X Y = conj c := by
    calc
      _ = ∫ ω, conj (X ω * conj (Y ω)) ∂μ := by
        exact integral_congr_ae (Eventually.of_forall fun ω => by simp)
      _ = conj (∫ ω, X ω * conj (Y ω) ∂μ) := integral_conj
      _ = conj c := congrArg conj hOrdinary
  have hProper : opticalPseudoCorrelation μ X Y = 0 := hA.proper v w
  have hReal : (a * conj b * conj c).re = (conj a * c * b).re := by
    calc
      _ = (conj (a * conj b * conj c)).re := (Complex.conj_re _).symm
      _ = _ := by simp only [map_mul, starRingEnd_self_apply]; congr 1; ring
  simp only [inner_add_right]
  change cov[fun ω => ‖a + X ω‖ ^ 2, fun ω => ‖b + Y ω‖ ^ 2; μ] = ‖c‖ ^ 2 + 2 * (conj a * c * b).re ∧
    (c = 0 → IndepFun (fun ω => ‖a + X ω‖ ^ 2) (fun ω => ‖b + Y ω‖ ^ 2) μ)
  constructor
  · rw [displacedProperGaussian_intensity_covariance hComplex (field_inner_centered hA v)
      (field_inner_centered hA w) hProper a b, hCross, Complex.norm_conj, hReal]
  · intro hc
    have hRaw : (∫ ω, X ω * conj (Y ω) ∂μ) = ((0 : ℝ) : ℂ) := by rw [hOrdinary, hc]; simp
    obtain ⟨hrr, hri, hir, hii⟩ := proper_complex_pair_real_moments
      (field_inner_memLp hA.memLp v) (field_inner_memLp hA.memLp w) 0 (hA.proper v w) hRaw
    have hRealIndep := hXY.indepFun_of_covariance_eval (fun i j => by
      unfold ProbabilityTheory.covariance
      rw [field_scalar_centered hA v i, field_scalar_centered hA w j]
      fin_cases i <;> fin_cases j <;> simp [fieldScalarCoord, hrr, hri, hir, hii])
    have hIndep : IndepFun X Y μ := by
      have hX : (complexOfCoordinates ∘ fun ω j => fieldScalarCoord A v j ω) = X :=
        funext (complexOfCoordinates_projected A v)
      have hY : (complexOfCoordinates ∘ fun ω j => fieldScalarCoord A w j ω) = Y :=
        funext (complexOfCoordinates_projected A w)
      simpa only [hX, hY] using
        hRealIndep.comp complexOfCoordinates.continuous.measurable complexOfCoordinates.continuous.measurable
    exact hIndep.comp (φ := fun z : ℂ => ‖a + z‖ ^ 2) (ψ := fun z : ℂ => ‖b + z‖ ^ 2) (by fun_prop) (by fun_prop)

end MathLibrary.OpticalCoherence
