import MathLibrary.Dynamics.NonlinearSink
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Set Filter Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology
namespace MathLibrary.Dynamics
noncomputable section
private abbrev V := EuclideanSpace ℝ (Fin 2)
private abbrev op := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin 2)

def cubicSinkA : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,-1]
def cubicSink (x : V) : V := op cubicSinkA x + (x 0)^3 • EuclideanSpace.single 1 (1:ℝ)

theorem cubicSink_coordinates (x : V) :
    cubicSink x 0 = x 1 ∧ cubicSink x 1 = -x 0-x 1+(x 0)^3 := by
  constructor <;>
    simp [cubicSink,cubicSinkA,Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem cubicSink_contDiff : ContDiff ℝ 1 cubicSink := by
  exact (op cubicSinkA).contDiff.add (((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff.pow 3).smul contDiff_const)

theorem cubicSink_derivative : HasFDerivAt cubicSink (op cubicSinkA) 0 := by
  have h := ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt (x:=0)).pow 3
  have h' := h.smul_const (EuclideanSpace.single (1:Fin 2) (1:ℝ))
  simpa [cubicSink] using (op cubicSinkA).hasFDerivAt.add h'

theorem cubicSink_charpoly :
    (complexifyMatrix cubicSinkA).charpoly = X^2+X+1 := by
  have h : complexifyMatrix cubicSinkA = !![(0:ℂ),1;-1,-1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [complexifyMatrix,cubicSinkA]
  rw [h, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  norm_num

theorem cubicSink_roots_real_part (z : ℂ)
    (hz : z∈spectrum ℂ (complexifyMatrix cubicSinkA)) : z.re = -(1/2) := by
  have h := (complexifyMatrix_eigenvalue_iff_root cubicSinkA z).mp hz
  rw [cubicSink_charpoly, Polynomial.IsRoot.def] at h
  simp at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hr hi
  have him : z.im ≠ 0 := by intro h0; rw [h0] at hr; nlinarith [sq_nonneg (z.re+1/2)]
  have hh : (2*z.re+1)*z.im = 0 := by nlinarith
  rcases mul_eq_zero.mp hh with h1|h2
  · linarith
  · exact (him h2).elim

theorem cubicSink_roots_exact (z : ℂ) :
    z∈spectrum ℂ (complexifyMatrix cubicSinkA) ↔
      z = ⟨-(1/2), Real.sqrt 3 / 2⟩ ∨ z = ⟨-(1/2), -(Real.sqrt 3 / 2)⟩ := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hz
    have hre := cubicSink_roots_real_part z hz
    have h := (complexifyMatrix_eigenvalue_iff_root cubicSinkA z).mp hz
    rw [cubicSink_charpoly, Polynomial.IsRoot.def] at h
    simp at h
    have hr := congrArg Complex.re h
    simp [pow_two,Complex.mul_re,hre] at hr
    have hf : (z.im-Real.sqrt 3/2)*(z.im+Real.sqrt 3/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with hp|hm
    · left; apply Complex.ext <;> simp [hre]; linarith
    · right; apply Complex.ext <;> simp [hre]; linarith
  · intro h
    apply (complexifyMatrix_eigenvalue_iff_root cubicSinkA z).mpr
    rw [cubicSink_charpoly, Polynomial.IsRoot.def]
    rcases h with rfl|rfl <;> simp <;> apply Complex.ext <;>
      simp [pow_two,Complex.mul_re,Complex.mul_im, Complex.add_re,Complex.add_im] <;> nlinarith

theorem cubicSink_equilibrium (a : ℝ) (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    cubicSink (EuclideanSpace.single 0 a) = 0 := by
  ext i
  fin_cases i
  · change cubicSink (EuclideanSpace.single 0 a) 0 = 0
    rw [(cubicSink_coordinates _).1]; simp
  · change cubicSink (EuclideanSpace.single 0 a) 1 = 0
    rw [(cubicSink_coordinates _).2]; simp
    rcases ha with rfl|rfl|rfl <;> norm_num

theorem cubicSink_constant_orbit (a : ℝ) (ha : a=1 ∨ a= -1) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => EuclideanSpace.single (0:Fin 2) a)
      (cubicSink (EuclideanSpace.single 0 a)) t) ∧
    ¬ Tendsto (fun _ : ℝ => EuclideanSpace.single (0:Fin 2) a) atTop (𝓝 0) := by
  constructor
  · intro t
    rw [cubicSink_equilibrium a (Or.inr ha)]
    exact hasDerivAt_const t _
  · intro ht
    have h := tendsto_nhds_unique ht tendsto_const_nhds
    have h0 := congrArg (fun x : V => x 0) h
    have ha0 : a = 0 := by simpa using h0.symm
    rcases ha with rfl|rfl <;> norm_num at ha0

/-- Math Workspace anchor: h-66acf4dcc1d7cec9
The actual polynomial vector field has a locally exponential sink but
two distinct nonzero constant solutions. -/
theorem cubicSink_example (Φ : C1LocalFlow (univ : Set V) cubicSink) :
    FlowExponentiallyStable Φ 0 ∧
    ∀ a : ℝ, a=1 ∨ a= -1 →
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => EuclideanSpace.single (0:Fin 2) a)
        (cubicSink (EuclideanSpace.single 0 a)) t) ∧
      ¬ Tendsto (fun _ : ℝ => EuclideanSpace.single (0:Fin 2) a) atTop (𝓝 0) := by
  constructor
  · apply hyperbolic_sink_exponential Φ isOpen_univ cubicSink_contDiff.contDiffOn 0 (mem_univ 0)
    · simpa using cubicSink_equilibrium 0 (Or.inl rfl)
    · rw [cubicSink_derivative.fderiv, op.symm_apply_apply]
      intro z hz
      rw [cubicSink_roots_real_part z hz]
      norm_num
  · exact cubicSink_constant_orbit

end
end MathLibrary.Dynamics
