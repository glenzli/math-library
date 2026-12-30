import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-! # Holomorphic functions with the prescribed real parts in Exercise 1.3 -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Set
open scoped Topology

/-- Assemble a complex function from its two real coordinate functions. -/
def complexWithComponents (u v : ℝ → ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨u z.re z.im, v z.re z.im⟩

private theorem component_axis_derivatives {u v : ℝ → ℝ → ℝ} {x y : ℝ} {L : ℂ}
    (h : HasDerivAt (complexWithComponents u v) L (⟨x, y⟩ : ℂ)) :
    HasDerivAt (fun t : ℝ => u t y) L.re x ∧
      HasDerivAt (fun t : ℝ => u x t) (-L.im) y ∧
      HasDerivAt (fun t : ℝ => v t y) L.im x ∧
      HasDerivAt (fun t : ℝ => v x t) L.re y := by
  have hxy : (x : ℂ) + (y : ℂ) * I = ⟨x, y⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hbase : HasDerivAt (complexWithComponents u v) L ((x : ℂ) + (y : ℂ) * I) := by
    rwa [hxy]
  have hxArg : HasDerivAt (fun t : ℂ => t + (y : ℂ) * I) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).add_const _
  have hyArg : HasDerivAt (fun t : ℂ => (x : ℂ) + t * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
  have hx : HasDerivAt (fun t : ℂ => complexWithComponents u v (t + (y : ℂ) * I)) L (x : ℂ) := by
    simpa [Function.comp_def] using hbase.comp (x : ℂ) hxArg
  have hy : HasDerivAt (fun t : ℂ => complexWithComponents u v ((x : ℂ) + t * I))
      (L * I) (y : ℂ) := by
    simpa [Function.comp_def] using hbase.comp (y : ℂ) hyArg
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [complexWithComponents, Complex.mul_re, Complex.mul_im] using hx.real_of_complex
  · simpa [complexWithComponents, Complex.mul_re, Complex.mul_im] using hy.real_of_complex
  · simpa [complexWithComponents, Complex.mul_re, Complex.mul_im, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx.comp_ofReal
  · simpa [complexWithComponents, Complex.mul_re, Complex.mul_im, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hy.comp_ofReal

/-- The real part in the first half of Exercise 1.3. -/
noncomputable def quadraticRealPart (x y : ℝ) : ℝ := x ^ 2 - y ^ 2 + 2 * x

private theorem quadraticRealPart_hasDerivAt_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ => quadraticRealPart t y) (2 * x + 2) x := by
  convert (((hasDerivAt_id x).pow 2).sub_const (y ^ 2)).add ((hasDerivAt_id x).const_mul 2) using 1
  simp

private theorem quadraticRealPart_hasDerivAt_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ => quadraticRealPart x t) (-(2 * y)) y := by
  convert ((hasDerivAt_const y (x ^ 2)).sub ((hasDerivAt_id y).pow 2)).add_const (2 * x) using 1
  simp

/-- Math Workspace anchor: h-f5314d1245f62042
Each proposed imaginary part gives the polynomial in the first half of the answer. -/
theorem hasDerivAt_withQuadraticRealPart {v : ℝ → ℝ → ℝ} {C : ℝ}
    (hv : ∀ x y, v x y = 2 * x * y + 2 * y + C) (z : ℂ) :
    HasDerivAt (complexWithComponents quadraticRealPart v) (2 * z + 2) z := by
  have hpoly : complexWithComponents quadraticRealPart v = fun w => w ^ 2 + 2 * w + (C : ℂ) * I := by
    funext w
    apply Complex.ext
    · simp [complexWithComponents, quadraticRealPart, pow_two, Complex.mul_re]
    · simp [complexWithComponents, hv, pow_two, Complex.mul_im]
      ring
  rw [hpoly]
  convert (((hasDerivAt_id z).pow 2).add ((hasDerivAt_id z).const_mul 2)).add_const ((C : ℂ) * I) using 1
  simp

/-- Math Workspace anchor: h-f5314d1245f62042
The classification of all admissible imaginary parts is an equivalence. -/
theorem differentiable_withQuadraticRealPart_iff (v : ℝ → ℝ → ℝ) :
    Differentiable ℂ (complexWithComponents quadraticRealPart v) ↔
      ∃ C : ℝ, ∀ x y, v x y = 2 * x * y + 2 * y + C := by
  constructor
  · intro hdiff
    have hpartials (x y : ℝ) : HasDerivAt (fun t => v t y) (2 * y) x ∧
        HasDerivAt (fun t => v x t) (2 * x + 2) y := by
      obtain ⟨ux, uy, vx, vy⟩ := component_axis_derivatives (hdiff (⟨x, y⟩ : ℂ)).hasDerivAt
      have hre := ux.unique (quadraticRealPart_hasDerivAt_x x y)
      have him := uy.unique (quadraticRealPart_hasDerivAt_y x y)
      refine ⟨?_, ?_⟩
      · convert vx using 1
        linarith
      · simpa only [hre] using vy
    let q (x y : ℝ) := v x y - 2 * x * y - 2 * y
    have hqx (x y : ℝ) : HasDerivAt (fun t => q t y) 0 x := by
      convert (((hpartials x y).1.sub (((hasDerivAt_id x).const_mul 2).mul_const y)).sub_const (2 * y))
        using 1
      simp
    have hqy (x y : ℝ) : HasDerivAt (fun t => q x t) 0 y := by
      convert (((hpartials x y).2.sub ((hasDerivAt_id y).const_mul (2 * x))).sub
        ((hasDerivAt_id y).const_mul 2)) using 1
      simp
    refine ⟨v 0 0, fun x y => ?_⟩
    have hx := is_const_of_deriv_eq_zero (fun t => (hqx t y).differentiableAt)
      (fun t => (hqx t y).deriv) x 0
    have hy := is_const_of_deriv_eq_zero (fun t => (hqy 0 t).differentiableAt)
      (fun t => (hqy 0 t).deriv) y 0
    have heq := hx.trans hy
    dsimp [q] at heq
    linarith
  · rintro ⟨C, hC⟩ z
    exact (hasDerivAt_withQuadraticRealPart hC z).differentiableAt

/-- The real part in the second half of Exercise 1.3. -/
noncomputable def radialRealPart (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

private theorem radialRealPart_hasDerivAt_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ => radialRealPart t y) (2 * x) x := by
  convert ((hasDerivAt_id x).pow 2).add_const (y ^ 2) using 1
  simp

private theorem radialRealPart_hasDerivAt_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ => radialRealPart x t) (2 * y) y := by
  convert ((hasDerivAt_id y).pow 2).const_add (x ^ 2) using 1
  simp

/-- Math Workspace anchor: h-f5314d1245f62042
No imaginary part makes `x² + y²` the real part of a holomorphic function on a nonempty open set. -/
theorem not_differentiableOn_withRadialRealPart (v : ℝ → ℝ → ℝ) {s : Set ℂ}
    (hs : IsOpen s) (hne : s.Nonempty) :
    ¬ DifferentiableOn ℂ (complexWithComponents radialRealPart v) s := by
  intro hdiff
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs z hz
  let horizontal := Ioo (z.re - r / 2) (z.re + r / 2)
  let vertical := Ioo (z.im - r / 2) (z.im + r / 2)
  have hrectangle {x y : ℝ} (hx : x ∈ horizontal) (hy : y ∈ vertical) : (⟨x, y⟩ : ℂ) ∈ s := by
    have hx' : z.re - r / 2 < x ∧ x < z.re + r / 2 := hx
    have hy' : z.im - r / 2 < y ∧ y < z.im + r / 2 := hy
    have hax : |x - z.re| < r / 2 := abs_lt.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hay : |y - z.im| < r / 2 := abs_lt.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    change |x - z.re| + |y - z.im| < r
    linarith
  have hpartials {x y : ℝ} (hx : x ∈ horizontal) (hy : y ∈ vertical) :
      HasDerivAt (fun t => v t y) (-2 * y) x ∧ HasDerivAt (fun t => v x t) (2 * x) y := by
    have hpt := hrectangle hx hy
    have hd := (hdiff _ hpt).differentiableAt (hs.mem_nhds hpt)
    obtain ⟨ux, uy, vx, vy⟩ := component_axis_derivatives hd.hasDerivAt
    have hre := ux.unique (radialRealPart_hasDerivAt_x x y)
    have him := uy.unique (radialRealPart_hasDerivAt_y x y)
    refine ⟨?_, ?_⟩
    · convert vx using 1
      linarith
    · simpa only [hre] using vy
  let y₀ := z.im
  have hy₀ : y₀ ∈ vertical := by
    change z.im - r / 2 < z.im ∧ z.im < z.im + r / 2
    constructor <;> linarith
  have hvertical {x y : ℝ} (hx : x ∈ horizontal) (hy : y ∈ vertical) :
      v x y = v x y₀ + 2 * x * (y - y₀) := by
    let g (t : ℝ) := v x t - 2 * x * t
    have hd (t : ℝ) (ht : t ∈ vertical) : HasDerivAt g 0 t := by
      convert ((hpartials hx ht).2.sub ((hasDerivAt_id t).const_mul (2 * x))) using 1
      simp
    have hopen : IsOpen vertical := isOpen_Ioo
    have hconv : Convex ℝ vertical := convex_Ioo _ _
    have heq := hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hy hy₀
    dsimp [g] at heq
    linarith
  let y₁ := z.im + r / 4
  have hy₁ : y₁ ∈ vertical := by
    change z.im - r / 2 < z.im + r / 4 ∧ z.im + r / 4 < z.im + r / 2
    constructor <;> linarith
  have hx₀ : z.re ∈ horizontal := by
    change z.re - r / 2 < z.re ∧ z.re < z.re + r / 2
    constructor <;> linarith
  have hopen : IsOpen horizontal := isOpen_Ioo
  have hloc : (fun x : ℝ => v x y₁) =ᶠ[𝓝 z.re] fun x => v x y₀ + 2 * x * (y₁ - y₀) := by
    filter_upwards [hopen.mem_nhds hx₀] with x hx
    exact hvertical hx hy₁
  have hright : HasDerivAt (fun x : ℝ => v x y₀ + 2 * x * (y₁ - y₀))
      (-2 * y₀ + 2 * (y₁ - y₀)) z.re := by
    convert ((hpartials hx₀ hy₀).1.add (((hasDerivAt_id z.re).const_mul 2).mul_const (y₁ - y₀))) using 1
    simp
  have heq := (hpartials hx₀ hy₁).1.unique (hright.congr_of_eventuallyEq hloc)
  dsimp [y₀, y₁] at heq
  linarith

end MathLibrary.ComplexAnalysis
