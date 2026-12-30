import MathLibrary.DifferentialGeometry.HyperNormal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace MathLibrary.DifferentialGeometry.SphericalTubeReadout
open Set MeasureTheory
open scoped Topology
noncomputable section

def sPlus (t : ℝ) : ℝ := Real.sin (Real.sqrt 1*t)/Real.sqrt 1
def kPlus : ℝ→ℝ := deriv sPlus

theorem sPlus_eq : sPlus=Real.sin := by
  funext t
  simp [sPlus]

theorem kPlus_eq : kPlus=Real.cos := by
  rw [kPlus,sPlus_eq]
  funext t
  exact (Real.hasDerivAt_sin t).deriv

/-- The actual positive-curvature coefficients of the previously given
normal tube formula (36.5), including its true interval integral. -/
def a (x : ℝ) : ℝ := 2*sPlus x*kPlus x
def b (x : ℝ) : ℝ := 4*Real.pi*(∫ t in (0:ℝ)..x,(sPlus t)^2)

theorem a_eq (x : ℝ) : a x=2*Real.sin x*Real.cos x := by
  rw [a,sPlus_eq,kPlus_eq]

theorem b_eq (x : ℝ) : b x=2*Real.pi*(x-Real.sin x*Real.cos x) := by
  rw [b,sPlus_eq,integral_sin_sq]
  simp only [Real.sin_zero,zero_mul,zero_sub,sub_zero]
  ring

theorem sin_positive {x : ℝ} (hx : x∈Ioo (0:ℝ) (Real.pi/2)) : 0<Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])

theorem cos_positive {x : ℝ} (hx : x∈Ioo (0:ℝ) (Real.pi/2)) : 0<Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩

theorem a_positive {x : ℝ} (hx : x∈Ioo (0:ℝ) (Real.pi/2)) : 0<a x := by
  rw [a_eq]
  exact mul_pos (mul_pos (by norm_num) (sin_positive hx)) (cos_positive hx)

def numerator (y : ℝ) : ℝ := Real.sin y-y*Real.cos y

theorem numerator_zero : numerator 0=0 := by simp [numerator]

theorem numerator_deriv (y : ℝ) : HasDerivAt numerator (y*Real.sin y) y := by
  have H := (Real.hasDerivAt_sin y).sub
    ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y))
  convert H using 1
  simp only [id_eq]
  ring

theorem numerator_strict : StrictMonoOn numerator (Icc 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold numerator
    fun_prop
  · intro y hy
    rw [interior_Icc] at hy
    rw [(numerator_deriv y).deriv]
    exact mul_pos hy.1 (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)

theorem numerator_positive {y : ℝ} (hy : y∈Ioo (0:ℝ) Real.pi) : 0<numerator y := by
  have H := numerator_strict (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show y∈Icc 0 Real.pi from ⟨hy.1.le,hy.2.le⟩) hy.1
  rwa [numerator_zero] at H

def doubleRatio (y : ℝ) : ℝ := y/Real.sin y

theorem doubleRatio_deriv {y : ℝ} (hy : y∈Ioo (0:ℝ) Real.pi) :
    HasDerivAt doubleRatio (numerator y/(Real.sin y)^2) y := by
  have H := (hasDerivAt_id y).div (Real.hasDerivAt_sin y)
    (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  convert H using 1
  simp [numerator]

theorem doubleRatio_strict : StrictMonoOn doubleRatio (Ioo 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact continuous_id.continuousOn.div Real.continuous_sin.continuousOn
      (fun y hy=>(Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne')
  · intro y hy
    rw [interior_Ioo] at hy
    rw [(doubleRatio_deriv hy).deriv]
    exact div_pos (numerator_positive hy)
      (pow_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) _)

theorem ratio_formula {x : ℝ} (hx : x∈Ioo (0:ℝ) (Real.pi/2)) :
    b x/a x=Real.pi*(doubleRatio (2*x)-1) := by
  rw [b_eq,a_eq,doubleRatio,Real.sin_two_mul]
  field_simp [(sin_positive hx).ne',(cos_positive hx).ne']

/-- The gain ratio is strictly increasing throughout every allowed pair
of positive radii, using actual trigonometric functions. -/
theorem ratio_strict : StrictMonoOn (fun x=>b x/a x) (Ioo 0 (Real.pi/2)) := by
  intro x hx y hy hxy
  change b x/a x<b y/a y
  rw [ratio_formula hx,ratio_formula hy]
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  apply sub_lt_sub_right _ 1
  apply doubleRatio_strict
  · exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · linarith

def Δ (x y : ℝ) : ℝ := a x*b y-a y*b x

theorem determinant_positive {x y : ℝ} (h₀ : 0<x) (hxy : x<y)
    (h₁ : y<Real.pi/2) : 0<Δ x y := by
  have hx : x∈Ioo (0:ℝ) (Real.pi/2) := ⟨h₀,hxy.trans h₁⟩
  have hy : y∈Ioo (0:ℝ) (Real.pi/2) := ⟨h₀.trans hxy,h₁⟩
  have H := (div_lt_div_iff₀ (a_positive hx) (a_positive hy)).mp
    (ratio_strict hx hy hxy)
  unfold Δ
  nlinarith

/-- Given the original normal tube formula (36.5), actual readings
determine area and Euler characteristic through the true coefficients. -/
def read (A χ ε : ℝ) : ℝ := a ε*A+b ε*χ
def recoverArea (x y V₁ V₂ : ℝ) : ℝ := (V₁*b y-V₂*b x)/Δ x y
def recoverEuler (x y V₁ V₂ : ℝ) : ℝ := (a x*V₂-a y*V₁)/Δ x y

/-- Math Workspace anchor: h-ebf63ba5c9d42ec1
The exact two-measurement inverse and nonvanishing determinant. The source
already presupposes its preceding tube formula in the normal injectivity
range; the theorem here does not assert that global geometric formula. -/
theorem recovery {x y : ℝ} (h₀ : 0<x) (hxy : x<y) (h₁ : y<Real.pi/2)
    (A χ V₁ V₂ : ℝ) (H₁ : V₁=read A χ x) (H₂ : V₂=read A χ y) :
    0<Δ x y ∧ A=recoverArea x y V₁ V₂ ∧ χ=recoverEuler x y V₁ V₂ := by
  have hd := determinant_positive h₀ hxy h₁
  refine ⟨hd,?_,?_⟩
  · have HA : V₁*b y-V₂*b x=A*Δ x y := by
      rw [H₁,H₂,read,read,Δ]
      ring
    rw [recoverArea,HA,mul_div_cancel_right₀ _ hd.ne']
  · have HC : a x*V₂-a y*V₁=χ*Δ x y := by
      rw [H₁,H₂,read,read,Δ]
      ring
    rw [recoverEuler,HC,mul_div_cancel_right₀ _ hd.ne']

theorem readings_injective {x y : ℝ} (h₀ : 0<x) (hxy : x<y) (h₁ : y<Real.pi/2)
    {A χ A' χ' : ℝ} (H₁ : read A χ x=read A' χ' x)
    (H₂ : read A χ y=read A' χ' y) : A=A' ∧ χ=χ' := by
  have H := recovery h₀ hxy h₁ A χ (read A χ x) (read A χ y) rfl rfl
  have H' := recovery h₀ hxy h₁ A' χ' (read A χ x) (read A χ y) H₁ H₂
  exact ⟨H.2.1.trans H'.2.1.symm,H.2.2.trans H'.2.2.symm⟩

/-- Surface area can be the actual total area measure and χ the integer
Euler characteristic. The two equations from (36.5) on the allowed
radii are the given hypothesis; no global tube theorem is hidden here. -/
theorem actual_measure_readout {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : ℤ) (V : ℝ→ℝ)
    {x y : ℝ} (h₀ : 0<x) (hxy : x<y) (h₁ : y<Real.pi/2)
    (H₁ : V x=2*μ.real univ*sPlus x*kPlus x+
      4*Real.pi*(χ:ℝ)*(∫ t in (0:ℝ)..x,(sPlus t)^2))
    (H₂ : V y=2*μ.real univ*sPlus y*kPlus y+
      4*Real.pi*(χ:ℝ)*(∫ t in (0:ℝ)..y,(sPlus t)^2)) :
    0<Δ x y ∧ μ.real univ=recoverArea x y (V x) (V y) ∧
      (χ:ℝ)=recoverEuler x y (V x) (V y) := by
  apply recovery h₀ hxy h₁
  · rw [H₁,read,a,b]
    ring
  · rw [H₂,read,a,b]
    ring

end
end MathLibrary.DifferentialGeometry.SphericalTubeReadout
