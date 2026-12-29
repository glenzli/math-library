import MathLibrary.MathematicalRelativity.OpticalJacobiAffineParameter
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The quotient screen, projected tidal operator and Jacobi evolution in a parallel null frame. -/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace MathLibrary.MathematicalRelativity

abbrev OpticalNullCoordinates := Fin 4 → ℝ
abbrev OpticalScreenCoordinates := Fin 2 → ℝ

/-- The Lorentz metric in the ordered null frame `(k, ℓ, E₁, E₂)` with `⟨k, ℓ⟩ = -1`.
Math Workspace anchor: h-99d1e8b89684238c -/
def opticalNullFrameMetric (v w : OpticalNullCoordinates) : ℝ :=
  -(v 0 * w 1 + v 1 * w 0) + v 2 * w 2 + v 3 * w 3

/-- The original ray's distinguished null direction in the parallel frame.
Math Workspace anchor: h-99d1e8b89684238c -/
def opticalNullRay : OpticalNullCoordinates := Pi.single 0 1

/-- The orthogonal complement of the null ray. Equivalently, its second coordinate vanishes.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalNullOrthogonal : Submodule ℝ OpticalNullCoordinates :=
  LinearMap.ker (LinearMap.proj (1 : Fin 4))

/-- The two genuine orthonormal screen coordinates.
Math Workspace anchor: h-99d1e8b89684238c -/
def opticalProjectScreen : OpticalNullCoordinates →ₗ[ℝ] OpticalScreenCoordinates where
  toFun v i := v i.succ.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The representative orthogonal to both null-frame light-cone basis vectors.
Math Workspace anchor: h-99d1e8b89684238c -/
def opticalEmbedScreen : OpticalScreenCoordinates →ₗ[ℝ] OpticalNullCoordinates where
  toFun w := ![0, 0, w 0, w 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' a x := by
    ext i
    fin_cases i <;> simp

/-- Orthogonality to the null tangent is exactly membership in the indicated hyperplane.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_mem_null_orthogonal (v : OpticalNullCoordinates) :
    v ∈ opticalNullOrthogonal ↔ opticalNullFrameMetric v opticalNullRay = 0 := by
  change v 1 = 0 ↔ opticalNullFrameMetric v opticalNullRay = 0
  simp [opticalNullFrameMetric, opticalNullRay]

private theorem optical_project_ray : opticalProjectScreen opticalNullRay = 0 := by
  ext i
  fin_cases i <;> simp [opticalProjectScreen, opticalNullRay]

private theorem optical_project_embed (x : OpticalScreenCoordinates) :
    opticalProjectScreen (opticalEmbedScreen x) = x := by
  ext i
  fin_cases i <;> simp [opticalProjectScreen, opticalEmbedScreen]

private theorem optical_embed_mem (x : OpticalScreenCoordinates) :
    opticalEmbedScreen x ∈ opticalNullOrthogonal := by
  change opticalEmbedScreen x 1 = 0
  rfl

private theorem optical_decompose_perp {v : OpticalNullCoordinates} (hv : v ∈ opticalNullOrthogonal) :
    v = v 0 • opticalNullRay + opticalEmbedScreen (opticalProjectScreen v) := by
  change v 1 = 0 at hv
  ext i
  fin_cases i <;> simp [opticalNullRay, opticalEmbedScreen, opticalProjectScreen, hv]

/-- The projection on the null orthogonal complement has precisely the null line as its kernel.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_screen_projection_kernel :
    (opticalProjectScreen.domRestrict opticalNullOrthogonal).ker =
      ℝ ∙ (⟨opticalNullRay, by
        change opticalNullRay 1 = 0
        simp [opticalNullRay]⟩ :
        opticalNullOrthogonal) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v.val 0, Subtype.ext ?_⟩
    have hdec := optical_decompose_perp v.property
    rw [hv, map_zero, add_zero] at hdec
    exact hdec.symm
  · rintro ⟨a, ha⟩
    have hEq : a • opticalNullRay = v.val := congrArg Subtype.val ha
    rw [← hEq, map_smul, optical_project_ray, smul_zero]

private theorem optical_screen_projection_surjective :
    Function.Surjective (opticalProjectScreen.domRestrict opticalNullOrthogonal) := by
  intro x
  exact ⟨⟨opticalEmbedScreen x, optical_embed_mem x⟩, optical_project_embed x⟩

/-- The actual quotient by the projection kernel, identified above with the null line.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalScreenQuotientEquiv :
    (opticalNullOrthogonal ⧸ (opticalProjectScreen.domRestrict opticalNullOrthogonal).ker) ≃ₗ[ℝ]
      OpticalScreenCoordinates :=
  LinearMap.quotKerEquivOfSurjective _ optical_screen_projection_surjective

/-- Changing a representative by the null ray leaves its screen coordinates and screen metric.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_screen_representative (x : OpticalNullCoordinates) (a : ℝ) :
    opticalProjectScreen (x + a • opticalNullRay) = opticalProjectScreen x := by
  simp [optical_project_ray]

/-- The induced quotient metric is the Euclidean dot product on the actual screen coordinates.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_null_quotient_metric {x y : OpticalNullCoordinates}
    (hx : x ∈ opticalNullOrthogonal) (hy : y ∈ opticalNullOrthogonal) :
    opticalNullFrameMetric x y = dotProduct (opticalProjectScreen x) (opticalProjectScreen y) := by
  change x 1 = 0 at hx
  change y 1 = 0 at hy
  simp [opticalNullFrameMetric, opticalProjectScreen, dotProduct, Fin.sum_univ_two, hx, hy]

/-- The projected tidal matrix, in the same oriented orthonormal screen as the quotient.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalScreenTidalMatrix (T : OpticalNullCoordinates →ₗ[ℝ] OpticalNullCoordinates) :
    OpticalScreenMatrix := Matrix.of fun i j => opticalProjectScreen (T (opticalEmbedScreen (Pi.single j 1))) i

private theorem optical_metric_screen_basis (x : OpticalNullCoordinates) (i : Fin 2) :
    opticalNullFrameMetric x (opticalEmbedScreen (Pi.single i 1)) = opticalProjectScreen x i := by
  fin_cases i <;> simp [opticalNullFrameMetric, opticalEmbedScreen, opticalProjectScreen]

private theorem optical_metric_symm (x y : OpticalNullCoordinates) :
    opticalNullFrameMetric x y = opticalNullFrameMetric y x := by
  unfold opticalNullFrameMetric
  ring

/-- The tidal curvature projects to a symmetric screen matrix with exactly the ambient trace.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_tidal_screen_symmetric_trace (T : OpticalNullCoordinates →ₗ[ℝ] OpticalNullCoordinates)
    (hTk : T opticalNullRay = 0)
    (hT : ∀ x y, opticalNullFrameMetric (T x) y = opticalNullFrameMetric x (T y)) :
    (opticalScreenTidalMatrix T)ᵀ = opticalScreenTidalMatrix T ∧
    (opticalScreenTidalMatrix T).trace = LinearMap.trace ℝ OpticalNullCoordinates T := by
  constructor
  · ext i j
    let ei := opticalEmbedScreen (Pi.single i 1)
    let ej := opticalEmbedScreen (Pi.single j 1)
    change opticalProjectScreen (T ei) j = opticalProjectScreen (T ej) i
    rw [← optical_metric_screen_basis, ← optical_metric_screen_basis, hT, optical_metric_symm]
  · have hcolumn₁ : T (Pi.single 1 1) 1 = 0 := by
      have ht := hT (Pi.single 1 1) opticalNullRay
      rw [hTk] at ht
      simpa [opticalNullFrameMetric, opticalNullRay] using ht
    have hcolumn₀ : T (Pi.single 0 1) 0 = 0 := by
      exact congrArg (fun v : OpticalNullCoordinates => v 0) hTk
    have hbasis (i : Fin 2) : opticalEmbedScreen (Pi.single i 1) = Pi.single i.succ.succ 1 := by
      fin_cases i <;> ext j <;> fin_cases j <;> simp [opticalEmbedScreen]
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
    simp [Matrix.trace, Fin.sum_univ_succ, opticalScreenTidalMatrix, opticalProjectScreen,
      hbasis, hcolumn₀, hcolumn₁]

/-- Projection commutes with the tidal action on null-orthogonal vectors once the tangent is killed.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_tidal_projection (T : OpticalNullCoordinates →ₗ[ℝ] OpticalNullCoordinates)
    (hTk : T opticalNullRay = 0) {v : OpticalNullCoordinates} (hv : v ∈ opticalNullOrthogonal) :
    opticalProjectScreen (T v) = (opticalScreenTidalMatrix T).mulVec (opticalProjectScreen v) := by
  let x : OpticalScreenCoordinates := opticalProjectScreen v
  let e₀ : OpticalScreenCoordinates := Pi.single 0 1
  let e₁ : OpticalScreenCoordinates := Pi.single 1 1
  have hx : x = x 0 • e₀ + x 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have h0 : opticalProjectScreen (T v) = opticalProjectScreen (T (opticalEmbedScreen x)) := by
    nth_rewrite 1 [optical_decompose_perp hv]
    simp [hTk, x]
  rw [h0]
  nth_rewrite 1 [hx]
  ext i
  simp [opticalScreenTidalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul, x, e₀, e₁]
  ring

private theorem optical_screen_derivative {J : ℝ → OpticalNullCoordinates}
    {v : OpticalNullCoordinates} {t : ℝ} (hJ : HasDerivAt J v t) :
    HasDerivAt (fun u => opticalProjectScreen (J u)) (opticalProjectScreen v) t := by
  let P := opticalProjectScreen.toContinuousLinearMap
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (P.hasFDerivAt.comp t hJ.hasFDerivAt).hasDerivAt

/-- The actual ambient Jacobi equation projects to the screen Jacobi equation in a parallel frame.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_project_ambient_jacobi {J : ℝ → OpticalNullCoordinates}
    {T : ℝ → OpticalNullCoordinates →ₗ[ℝ] OpticalNullCoordinates} {s : Set ℝ}
    (hs : IsOpen s) (hJ : ∀ u ∈ s, DifferentiableAt ℝ J u ∧
      HasDerivAt (deriv J) (-(T u (J u))) u)
    (hperp : ∀ u ∈ s, J u ∈ opticalNullOrthogonal) (hTk : ∀ u ∈ s, T u opticalNullRay = 0)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (deriv (fun u => opticalProjectScreen (J u)))
      (-((opticalScreenTidalMatrix (T t)).mulVec (opticalProjectScreen (J t)))) t := by
  have hv : deriv (fun u => opticalProjectScreen (J u)) =ᶠ[𝓝 t]
      (fun u => opticalProjectScreen (deriv J u)) := by
    filter_upwards [hs.mem_nhds ht] with u hu
    exact (optical_screen_derivative (hJ u hu).1.hasDerivAt).deriv
  have hd := (optical_screen_derivative (hJ t ht).2).congr_of_eventuallyEq hv
  simpa only [map_neg, optical_tidal_projection _ (hTk t ht) (hperp t ht)] using hd

end MathLibrary.MathematicalRelativity
