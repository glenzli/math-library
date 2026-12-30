import MathLibrary.DifferentialGeometry.RiccatiConstant

namespace MathLibrary.DifferentialGeometry.HyperNormal
open Set
open scoped Topology ContDiff
noncomputable section

open MathLibrary.DifferentialGeometry.RiccatiConstant
  (Solution fundC fundD family family_solution family_initial solution_explicit)

def sMinus (t : ℝ) : ℝ := Real.sinh (Real.sqrt 1*t)/Real.sqrt 1
def kMinus : ℝ→ℝ := deriv sMinus

theorem sMinus_eq : sMinus=Real.sinh := by
  funext t
  simp [sMinus]

theorem kMinus_eq : kMinus=Real.cosh := by
  rw [kMinus,sMinus_eq]
  funext t
  exact (Real.hasDerivAt_sinh t).deriv

/-- The actual scalar transverse normal Jacobi factor for environment c=-1
and initial principal curvature κ. -/
def h (κ : ℝ) : ℝ→ℝ := fun t=>kMinus t-κ*sMinus t

theorem h_eq (κ t : ℝ) : h κ t=Real.cosh t-κ*Real.sinh t := by
  rw [h,kMinus_eq,sMinus_eq]

theorem h_family (κ : ℝ) : h κ=family 1 1 (-κ) := by
  funext t
  rw [h_eq]
  simp [family,fundC,fundD]
  ring

/-- Reuse the already verified true constant-coefficient Jacobi equation,
rather than proving existence or uniqueness a second time. -/
theorem h_solution (κ : ℝ) : Solution 1 (h κ) := by
  rw [h_family]
  exact family_solution one_ne_zero 1 (-κ)

theorem h_initial (κ : ℝ) : h κ 0=1 ∧ deriv (h κ) 0= -κ := by
  rw [h_family]
  exact family_initial one_ne_zero 1 (-κ)

theorem h_unique (κ : ℝ) (f : ℝ→ℝ) (hf : Solution 1 f)
    (h₀ : f 0=1) (h₁ : deriv f 0= -κ) : f=h κ := by
  rw [solution_explicit one_ne_zero f hf,h₀,h₁,h_family]

theorem h_deriv (κ t : ℝ) :
    HasDerivAt (h κ) (Real.sinh t-κ*Real.cosh t) t := by
  have H : h κ=fun x=>Real.cosh x-κ*Real.sinh x := funext (h_eq κ)
  rw [H]
  exact (Real.hasDerivAt_cosh t).sub ((Real.hasDerivAt_sinh t).const_mul κ)

theorem h_deriv_fun (κ : ℝ) :
    deriv (h κ)=fun t=>Real.sinh t-κ*Real.cosh t :=
  funext fun t=>(h_deriv κ t).deriv

theorem h_second (κ t : ℝ) :
    HasDerivAt (deriv (h κ)) (h κ t) t := by
  rw [h_deriv_fun,h_eq]
  exact (Real.hasDerivAt_sinh t).sub ((Real.hasDerivAt_cosh t).const_mul κ)

/-- Signed shape coefficient as in (36.3), using the ordinary derivative of
the actual transverse Jacobi function, not a separately assumed solution. -/
def shape (κ : ℝ) : ℝ→ℝ := fun t=> -deriv (h κ) t/h κ t

theorem shape_hasDeriv (κ t : ℝ) (ht : h κ t≠0) :
    HasDerivAt (shape κ) (-1+(shape κ t)^2) t := by
  have H := ((h_second κ t).neg).div (h_deriv κ t) ht
  convert H using 1
  simp only [Pi.neg_apply]
  rw [shape,(h_deriv κ t).deriv]
  field_simp [ht]
  ring

theorem shape_riccati (κ t : ℝ) (ht : h κ t≠0) :
    deriv (shape κ) t= -1+(shape κ t)^2 :=
  (shape_hasDeriv κ t ht).deriv

theorem h_zero (t : ℝ) : h 0 t=Real.cosh t := by simp [h_eq]

theorem h_one (t : ℝ) : h 1 t=Real.exp (-t) := by
  rw [h_eq,one_mul,Real.cosh_sub_sinh]

theorem h_zero_pos (t : ℝ) : 0<h 0 t := by
  rw [h_zero]
  exact Real.cosh_pos t

theorem h_one_pos (t : ℝ) : 0<h 1 t := by
  rw [h_one]
  exact Real.exp_pos (-t)

theorem shape_zero (t : ℝ) : shape 0 t= -Real.tanh t := by
  rw [shape,h_zero,(h_deriv 0 t).deriv,zero_mul,sub_zero,
    Real.tanh_eq_sinh_div_cosh,neg_div]

theorem shape_one (t : ℝ) : shape 1 t=1 := by
  rw [shape,h_one,(h_deriv 1 t).deriv,one_mul,Real.sinh_sub_cosh,neg_neg]
  exact div_self (Real.exp_pos (-t)).ne'

/-- Math Workspace anchor: h-30d94d5b9b8d1e95
The two exact scalar principal-direction evolutions, their signs and
Riccati equations with c=-1. -/
theorem zero_curvature_exact (t : ℝ) :
    h 0 t=Real.cosh t ∧ shape 0 t= -Real.tanh t ∧
    deriv (shape 0) t= -(1/(Real.cosh t)^2) ∧
    deriv (shape 0) t= -1+(Real.tanh t)^2 := by
  refine ⟨h_zero t,shape_zero t,?_,?_⟩
  · rw [shape_riccati 0 t (h_zero_pos t).ne',shape_zero,neg_sq,
      Real.tanh_eq_sinh_div_cosh]
    have H := Real.cosh_sq_sub_sinh_sq t
    field_simp [(Real.cosh_pos t).ne']
    nlinarith
  · rw [shape_riccati 0 t (h_zero_pos t).ne',shape_zero,neg_sq]

theorem one_curvature_exact (t : ℝ) :
    h 1 t=Real.exp (-t) ∧ shape 1 t=1 ∧ deriv (shape 1) t=0 ∧
      deriv (shape 1) t= -1+(shape 1 t)^2 := by
  refine ⟨h_one t,shape_one t,?_,shape_riccati 1 t (h_one_pos t).ne'⟩
  rw [shape_riccati 1 t (h_one_pos t).ne',shape_one]
  norm_num

theorem zero_expand : StrictMonoOn (h 0) (Ici 0) := by
  intro x hx y hy hxy
  rw [h_zero,h_zero]
  exact Real.cosh_strictMonoOn hx hy hxy

theorem one_contract : StrictAnti (h 1) := by
  intro x y hxy
  rw [h_one,h_one]
  exact Real.exp_strictMono (neg_lt_neg hxy)

/-- Positivity of these factors proves no local scalar degeneracy, with
no assertion of global injectivity of the hypersurface normal map. -/
theorem nondegenerate_but_local (t : ℝ) : h 0 t≠0 ∧ h 1 t≠0 :=
  ⟨(h_zero_pos t).ne',(h_one_pos t).ne'⟩

end
end MathLibrary.DifferentialGeometry.HyperNormal
