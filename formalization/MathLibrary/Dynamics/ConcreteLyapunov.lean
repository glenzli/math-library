import MathLibrary.Dynamics.ConcreteSink

open Matrix Set Metric Filter Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology
namespace MathLibrary.Dynamics
noncomputable section
private abbrev V := EuclideanSpace ℝ (Fin 2)
private abbrev op := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin 2)

def concreteLyapA : Matrix (Fin 2) (Fin 2) ℝ := !![-1,2;0,-2]
def concreteLyapP : Matrix (Fin 2) (Fin 2) ℝ := !![1/2,1/3;1/3,7/12]
def concreteLyapField (x : V) : V := op concreteLyapA x+(x 0)^2 • EuclideanSpace.single 1 (1:ℝ)

theorem concreteLyap_coordinates (x : V) :
    concreteLyapField x 0= -x 0+2*x 1 ∧ concreteLyapField x 1= -2*x 1+(x 0)^2 := by
  constructor <;> simp [concreteLyapField,concreteLyapA,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem concreteLyap_derivative : HasFDerivAt concreteLyapField (op concreteLyapA) 0 := by
  have h := ((EuclideanSpace.proj 0 : V→L[ℝ] ℝ).hasFDerivAt (x:=0)).pow 2
  simpa [concreteLyapField] using (op concreteLyapA).hasFDerivAt.add (h.smul_const (EuclideanSpace.single (1:Fin 2) (1:ℝ)))

theorem concreteLyap_symmetric : concreteLyapPᵀ=concreteLyapP := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [concreteLyapP]

theorem concreteLyap_equation : concreteLyapAᵀ*concreteLyapP+concreteLyapP*concreteLyapA= -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [concreteLyapA,concreteLyapP,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem concreteLyap_spectrum (z : ℂ) :
    z∈spectrum ℂ (complexifyMatrix concreteLyapA) ↔ z=(-1:ℂ) ∨ z=(-2:ℂ) := by
  have h : complexifyMatrix concreteLyapA = !![(-1:ℂ),2;0,-2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [complexifyMatrix,concreteLyapA]
  rw [complexifyMatrix_eigenvalue_iff_root,h,Matrix.charpoly_fin_two,Matrix.trace_fin_two_of,Matrix.det_fin_two_of,Polynomial.IsRoot.def]
  simp
  have he : z^2-(-1+-2)*z+2=(z+1)*(z+2) := by ring
  rw [he,mul_eq_zero]
  constructor
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl|rfl) <;> norm_num

theorem concreteLyap_unique (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : concreteLyapAᵀ*P+P*concreteLyapA= -1) : P=concreteLyapP := by
  have hstable : ∀ z∈spectrum ℂ (complexifyMatrix concreteLyapA), z.re<0 := by
    intro z hz
    rcases (concreteLyap_spectrum z).mp hz with rfl|rfl <;> norm_num
  obtain ⟨Q,hQ,hu⟩ := lyapunov_equation_unique concreteLyapA hstable
  exact (hu P hP).trans (hu concreteLyapP concreteLyap_equation).symm

theorem concreteLyap_posDef : concreteLyapP.PosDef := by
  have hstable : ∀ z∈spectrum ℂ (complexifyMatrix concreteLyapA), z.re<0 := by
    intro z hz
    rcases (concreteLyap_spectrum z).mp hz with rfl|rfl <;> norm_num
  obtain ⟨_,hp,_,he,_⟩ := lyapunov_integral_stable_spectrum concreteLyapA hstable
  rw [← concreteLyap_unique _ he]
  exact hp

theorem concreteLyap_norm_square (x : V) : ‖x‖^2=(x 0)^2+(x 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem concreteLyap_energy_formula (x : V) :
    lyapunovEnergy concreteLyapP x=(1/2:ℝ)*(x 0)^2+(2/3:ℝ)*x 0*x 1+(7/12:ℝ)*(x 1)^2 := by
  rw [lyapunovEnergy_eq_quadratic,lyapunovQuadraticEval_apply]
  simp [concreteLyapP,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem concreteLyap_energy_bounds (x : V) :
    (1/6:ℝ)*(x 0)^2+(1/4:ℝ)*(x 1)^2≤lyapunovEnergy concreteLyapP x ∧
    lyapunovEnergy concreteLyapP x≤(5/6:ℝ)*(x 0)^2+(11/12:ℝ)*(x 1)^2 := by
  rw [concreteLyap_energy_formula]
  constructor <;> nlinarith [sq_nonneg (x 0+x 1),sq_nonneg (x 0-x 1)]

theorem concreteLyap_energy_norm_bounds (x : V) :
    (1/6:ℝ)*‖x‖^2≤lyapunovEnergy concreteLyapP x ∧ lyapunovEnergy concreteLyapP x≤1*‖x‖^2 := by
  have h := concreteLyap_energy_bounds x
  rw [concreteLyap_norm_square]
  constructor <;> nlinarith [h.1,h.2,sq_nonneg (x 0),sq_nonneg (x 1)]

theorem concreteLyap_Pnorm : ‖concreteLyapP‖≤(1:ℝ) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [concreteLyap_norm_square,concreteLyap_norm_square]
  change ((op concreteLyapP x).ofLp 0)^2+((op concreteLyapP x).ofLp 1)^2≤_
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [concreteLyapP,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 0+x 1),sq_nonneg (x 0),sq_nonneg (x 1)]

theorem concreteLyap_residual (x : V) (hx : x∈closedBall (0:V) (1/4)) :
    ‖concreteLyapField x-op concreteLyapA (x-0)‖≤(1/(4*(1:ℝ)))*‖x-0‖ := by
  simp only [concreteLyapField,sub_zero,add_sub_cancel_left,norm_smul]
  simp
  have hxn : ‖x‖≤1/4 := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hcoord : (x 0)^2≤‖x‖^2 := by rw [concreteLyap_norm_square]; nlinarith [sq_nonneg (x 1)]
  nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hxn)]

theorem concreteLyap_init (x : V) (hx : ‖x‖<1/(8*Real.sqrt 6)) :
    ‖x‖<(1/4:ℝ)/2 ∧ lyapunovEnergy concreteLyapP x<(1/6:ℝ)*((1/4:ℝ)/2)^2 := by
  have hs : 0<Real.sqrt (6:ℝ) := by positivity
  have hss : Real.sqrt (6:ℝ)^2=6 := Real.sq_sqrt (by norm_num)
  have h1 : 1≤Real.sqrt (6:ℝ) := by nlinarith
  have hρ : 0<(1/(8*Real.sqrt 6):ℝ) := by positivity
  have hρ2 : (1/(8*Real.sqrt 6):ℝ)^2=1/384 := by
    rw [div_pow,mul_pow,hss]
    norm_num
  have hxsq := (sq_lt_sq₀ (norm_nonneg _) hρ.le).mpr hx
  rw [hρ2] at hxsq
  constructor
  · nlinarith [norm_nonneg x]
  · have h := (concreteLyap_energy_norm_bounds x).2
    nlinarith

/-- Math Workspace anchor: h-8da969ebe1419eb0
The exact source constants for the actual nonlinear vector field on
real Euclidean two-space, with quantitative trapping and continuation. -/
theorem concreteLyap_exercise (Φ : C1LocalFlow (univ : Set V) concreteLyapField) :
    HasFDerivAt concreteLyapField (op concreteLyapA) 0 ∧
    concreteLyapPᵀ=concreteLyapP ∧ concreteLyapAᵀ*concreteLyapP+concreteLyapP*concreteLyapA= -1 ∧
    ∀ x : V, ‖x‖<1/(8*Real.sqrt 6) → ∀ t : ℝ, 0≤t →
      (x,t)∈Φ.domain ∧ ‖Φ.curve (x,t)‖≤Real.sqrt 6*Real.exp (-t/4)*‖x‖ := by
  refine ⟨concreteLyap_derivative,concreteLyap_symmetric,concreteLyap_equation,?_⟩
  intro x hx
  have hi := concreteLyap_init x hx
  have htrap : ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain →
      ‖Φ.curve (x,t)‖<(1/4:ℝ)/2 ∧ lyapunovEnergy concreteLyapP (Φ.curve (x,t))≤
        Real.exp (-t/(2*1))*lyapunovEnergy concreteLyapP x := by
    intro t ht hd
    simpa only [sub_zero] using sink_trapping_and_energy Φ concreteLyapA concreteLyapP
      concreteLyap_symmetric concreteLyap_equation (m:=1/6) (L:=1) (R:=1/4)
      (by norm_num) (by norm_num) concreteLyap_Pnorm (by norm_num)
      concreteLyap_energy_norm_bounds 0 x (mem_univ x) (by simpa using hi.1) (by simpa using hi.2)
      concreteLyap_residual ht hd
  have hK : ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain → Φ.curve (x,t)∈closedBall 0 ((1/4:ℝ)/2) := by
    intro t ht hd
    simpa [mem_closedBall,dist_eq_norm] using (htrap t ht hd).1.le
  intro t ht
  have hd := compact_flow_continues Φ (isCompact_closedBall 0 ((1/4:ℝ)/2)) (subset_univ _) x (mem_univ x) hK t ht
  refine ⟨hd,?_⟩
  have hlo := (concreteLyap_energy_norm_bounds (Φ.curve (x,t))).1
  have hup := (concreteLyap_energy_norm_bounds x).2
  have he := (htrap t ht hd).2
  have h := hlo.trans (he.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : 0≤(6:ℝ)),pow_two (Real.exp _),←Real.exp_add]
  rw [show -t/4 + -t/4 = -t/(2*1) by ring]
  linarith

end
end MathLibrary.Dynamics
