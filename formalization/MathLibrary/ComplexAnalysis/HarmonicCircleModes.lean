import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set InnerProductSpace Real
noncomputable section

private theorem boundary_angles_eqOn {u v : ℂ → ℝ}
    (h : ∀ t : ℝ, u (circleMap 0 1 t) = v (circleMap 0 1 t)) :
    EqOn u v (sphere (0:ℂ) (1:ℝ)) := by
  intro z hz
  have h' : z ∈ range (circleMap 0 1) := by
    rw [range_circleMap,abs_one]; exact hz
  rcases h' with ⟨t,rfl⟩
  exact h t

private theorem harmonic_disk_unique {u v : ℂ → ℝ}
    (hu : HarmonicContOnCl u (ball 0 1)) (hv : HarmonicContOnCl v (ball 0 1))
    (he : EqOn u v (sphere 0 1)) : EqOn u v (closedBall 0 1) := by
  intro z hz
  by_cases hi : z ∈ ball (0:ℂ) 1
  · calc
      u z = Real.circleAverage (poissonKernel 0 z • u) 0 1 :=
        (hu.circleAverage_poissonKernel_smul hi).symm
      _ = Real.circleAverage (poissonKernel 0 z • v) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro w hw
        have hw' : w ∈ sphere (0:ℂ) 1 := by simpa only [abs_one] using hw
        change poissonKernel 0 z w * u w = poissonKernel 0 z w * v w
        rw [he hw']
      _ = v z := hv.circleAverage_poissonKernel_smul hi
  · apply he
    rw [mem_closedBall] at hz
    rw [mem_ball,not_lt] at hi
    exact mem_sphere.mpr (le_antisymm hz hi)

private theorem re_harmonicContOnCl {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) :
    HarmonicContOnCl (fun z => (f z).re) (ball 0 1) :=
  ⟨fun z _ => (hf z).harmonicAt_re,
    (Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt)).continuousOn⟩

/-- Math Workspace anchor: h-7621127f7993ea14 -/
def harmonicMode (n : ℕ) (z : ℂ) : ℝ := (z^n).re

/-- Math Workspace anchor: h-7621127f7993ea14 -/
theorem harmonicMode_harmonic (n : ℕ) :
    HarmonicContOnCl (harmonicMode n) (ball 0 1) := by
  apply re_harmonicContOnCl
  intro z
  exact analyticAt_id.pow n

/-- Math Workspace anchor: h-7621127f7993ea14 -/
theorem harmonicMode_polar (n : ℕ) (r t : ℝ) :
    harmonicMode n (circleMap 0 r t) = r^n*Real.cos (n*t) := by
  rw [harmonicMode,circleMap_zero,mul_pow,← Complex.exp_nat_mul]
  have hc : (n:ℂ)*((t:ℂ)*I) = (((n:ℝ)*t:ℝ):ℂ)*I := by push_cast; ring
  rw [hc,← Complex.ofReal_pow]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]

/-- Math Workspace anchor: h-7621127f7993ea14 -/
def quadraticCosineSolution (z : ℂ) : ℝ := 2+harmonicMode 2 z

/-- Math Workspace anchor: h-7621127f7993ea14 -/
theorem quadraticCosineSolution_polar (r t : ℝ) :
    quadraticCosineSolution (circleMap 0 r t)=2+r^2*Real.cos (2*t) := by
  rw [quadraticCosineSolution,harmonicMode_polar]
  norm_num

/-- Math Workspace anchor: h-7621127f7993ea14 -/
theorem quadraticCosineSolution_dirichlet :
    HarmonicContOnCl quadraticCosineSolution (ball 0 1) ∧
      (∀ t : ℝ, quadraticCosineSolution (circleMap 0 1 t)=2+Real.cos (2*t)) ∧
      (∀ u : ℂ → ℝ, HarmonicContOnCl u (ball 0 1) →
        (∀ t : ℝ, u (circleMap 0 1 t)=2+Real.cos (2*t)) →
        EqOn u quadraticCosineSolution (closedBall 0 1)) ∧ quadraticCosineSolution 0=2 := by
  have hh : HarmonicContOnCl quadraticCosineSolution (ball 0 1) :=
    (harmonicMode_harmonic 2).const_add 2
  have hp (t : ℝ) : quadraticCosineSolution (circleMap 0 1 t)=2+Real.cos (2*t) := by
    rw [quadraticCosineSolution_polar]; ring
  refine ⟨hh,hp,?_,by norm_num [quadraticCosineSolution,harmonicMode]⟩
  intro u hu hb
  exact harmonic_disk_unique hu hh (boundary_angles_eqOn fun t => (hb t).trans (hp t).symm)

/-- Math Workspace anchor: h-03011950bab943cc -/
def mixedHarmonicSolution (z : ℂ) : ℝ := ((-1:ℂ)+2*z-I*z^2).re

/-- Math Workspace anchor: h-03011950bab943cc -/
theorem mixedHarmonicSolution_cartesian (z : ℂ) :
    mixedHarmonicSolution z = -1+2*z.re+2*z.re*z.im := by
  unfold mixedHarmonicSolution
  simp only [pow_two,sub_re,add_re,neg_re,one_re,mul_re,mul_im,I_re,I_im,re_ofNat,im_ofNat]
  ring

/-- Math Workspace anchor: h-03011950bab943cc -/
theorem mixedHarmonicSolution_polar (r t : ℝ) :
    mixedHarmonicSolution (circleMap 0 r t) =
      -1+2*r*Real.cos t+r^2*Real.sin (2*t) := by
  rw [mixedHarmonicSolution_cartesian,circleMap_zero]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.sin_two_mul]
  ring

/-- Math Workspace anchor: h-03011950bab943cc -/
theorem mixedHarmonicSolution_dirichlet :
    HarmonicContOnCl mixedHarmonicSolution (ball 0 1) ∧
      (∀ t : ℝ, mixedHarmonicSolution (circleMap 0 1 t)=-1+2*Real.cos t+Real.sin (2*t)) ∧
      (∀ u : ℂ → ℝ, HarmonicContOnCl u (ball 0 1) →
        (∀ t : ℝ, u (circleMap 0 1 t)=-1+2*Real.cos t+Real.sin (2*t)) →
        EqOn u mixedHarmonicSolution (closedBall 0 1)) := by
  have hh : HarmonicContOnCl mixedHarmonicSolution (ball 0 1) := by
    apply re_harmonicContOnCl
    intro z
    fun_prop
  have hp (t : ℝ) : mixedHarmonicSolution (circleMap 0 1 t)=-1+2*Real.cos t+Real.sin (2*t) := by
    rw [mixedHarmonicSolution_polar]; ring
  refine ⟨hh,hp,?_⟩
  intro u hu hb
  exact harmonic_disk_unique hu hh (boundary_angles_eqOn fun t => (hb t).trans (hp t).symm)

/-- Math Workspace anchor: h-03011950bab943cc -/
theorem mixedHarmonicSolution_center :
    mixedHarmonicSolution 0 = -1 ∧
    deriv (fun x : ℝ => mixedHarmonicSolution (x:ℂ)) 0 = 2 ∧
    deriv (fun y : ℝ => mixedHarmonicSolution ((y:ℂ)*I)) 0 = 0 := by
  have hx : (fun x : ℝ => mixedHarmonicSolution (x:ℂ)) = fun x => -1+2*x := by
    funext x
    simp [mixedHarmonicSolution_cartesian]
  have hy : (fun y : ℝ => mixedHarmonicSolution ((y:ℂ)*I)) = fun _ => -1 := by
    funext y
    simp [mixedHarmonicSolution_cartesian]
  refine ⟨by rw [mixedHarmonicSolution_cartesian]; norm_num,?_,?_⟩
  · rw [hx]
    have h : HasDerivAt (fun x : ℝ => -1+2*x) 2 0 := by
      convert (hasDerivAt_const (0:ℝ) (-1:ℝ)).add ((hasDerivAt_id (0:ℝ)).const_mul 2) using 1
      norm_num
    exact h.deriv
  · rw [hy]; simp

end
end MathLibrary.ComplexAnalysis
