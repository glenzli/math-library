import MathLibrary.DifferentialGeometry.GenusTube

namespace MathLibrary.DifferentialGeometry.RotatingNormal

open Set Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix

noncomputable section
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The genuine normal-coordinate tube map in an actual real Euclidean
three-space. No choice of a global frame is needed. -/
def tubeMap (γ N₁ N₂ : ℝ→V) (a b s : ℝ) : V :=
  γ s+a • N₁ s+b • N₂ s

def rotateFirst (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (s : ℝ) : V :=
  Real.cos (φ s) • N₁ s+Real.sin (φ s) • N₂ s

def rotateSecond (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (s : ℝ) : V :=
  (-Real.sin (φ s)) • N₁ s+Real.cos (φ s) • N₂ s

def coordA (φ : ℝ→ℝ) (a b s : ℝ) : ℝ :=
  a*Real.cos (φ s)-b*Real.sin (φ s)

def coordB (φ : ℝ→ℝ) (a b s : ℝ) : ℝ :=
  a*Real.sin (φ s)+b*Real.cos (φ s)

def rotatedMap (γ N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ) : V :=
  tubeMap γ (rotateFirst N₁ N₂ φ) (rotateSecond N₁ N₂ φ) a b s

/-- The rotated frame and transformed transverse coordinates represent
the same actual Euclidean point. -/
theorem same_point (γ N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ) :
    rotatedMap γ N₁ N₂ φ a b s=
      tubeMap γ N₁ N₂ (coordA φ a b s) (coordB φ a b s) s := by
  unfold rotatedMap tubeMap rotateFirst rotateSecond coordA coordB
  module

theorem transverse_radius (φ : ℝ→ℝ) (a b s : ℝ) :
    (coordA φ a b s)^2+(coordB φ a b s)^2=a^2+b^2 := by
  unfold coordA coordB
  calc
    _ = (a^2+b^2)*(Real.sin (φ s)^2+Real.cos (φ s)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem coordA_deriv {φ : ℝ→ℝ} (a b s : ℝ) (hφ : DifferentiableAt ℝ φ s) :
    HasDerivAt (coordA φ a b) (-deriv φ s*coordB φ a b s) s := by
  have H := (hφ.hasDerivAt.cos.const_mul a).sub (hφ.hasDerivAt.sin.const_mul b)
  convert H using 1
  unfold coordB
  ring

theorem coordB_deriv {φ : ℝ→ℝ} (a b s : ℝ) (hφ : DifferentiableAt ℝ φ s) :
    HasDerivAt (coordB φ a b) (deriv φ s*coordA φ a b s) s := by
  have H := (hφ.hasDerivAt.sin.const_mul a).add (hφ.hasDerivAt.cos.const_mul b)
  convert H using 1
  unfold coordA
  ring

theorem tubeMap_deriv {γ N₁ N₂ : ℝ→V} (a b s : ℝ)
    (hγ : DifferentiableAt ℝ γ s) (h₁ : DifferentiableAt ℝ N₁ s) (h₂ : DifferentiableAt ℝ N₂ s) :
    HasDerivAt (tubeMap γ N₁ N₂ a b)
      (deriv γ s+a • deriv N₁ s+b • deriv N₂ s) s :=
  (hγ.hasDerivAt.add (h₁.hasDerivAt.const_smul a)).add (h₂.hasDerivAt.const_smul b)

theorem partial_A (γ N₁ N₂ : ℝ→V) (a b s : ℝ) :
    HasDerivAt (fun x=>tubeMap γ N₁ N₂ x b s) (N₁ s) a := by
  have H := ((hasDerivAt_const a (γ s)).add ((hasDerivAt_id' a).smul_const (N₁ s))).add
    (hasDerivAt_const a (b • N₂ s))
  convert H using 1
  simp

theorem partial_B (γ N₁ N₂ : ℝ→V) (a b s : ℝ) :
    HasDerivAt (fun y=>tubeMap γ N₁ N₂ a y s) (N₂ s) b := by
  have H := (hasDerivAt_const b (γ s+a • N₁ s)).add ((hasDerivAt_id' b).smul_const (N₂ s))
  convert H using 1
  simp

/-- Math Workspace anchor: h-150f76304168b924
The extra term from the time-dependent rotation is precisely the actual
normal-plane vector caused by the rotating transverse coordinates. -/
def extra (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ) : V :=
  (-deriv φ s*coordB φ a b s) • N₁ s +(deriv φ s*coordA φ a b s) • N₂ s

theorem variable_coordinate_deriv {γ N₁ N₂ : ℝ→V} {φ : ℝ→ℝ} (a b s : ℝ)
    (hγ : DifferentiableAt ℝ γ s)
    (h₁ : DifferentiableAt ℝ N₁ s) (h₂ : DifferentiableAt ℝ N₂ s)
    (hφ : DifferentiableAt ℝ φ s) :
    HasDerivAt (rotatedMap γ N₁ N₂ φ a b)
      (deriv γ s+coordA φ a b s • deriv N₁ s+coordB φ a b s • deriv N₂ s+
        extra N₁ N₂ φ a b s) s := by
  have Hfun : rotatedMap γ N₁ N₂ φ a b=
      (fun r=>γ r+coordA φ a b r • N₁ r+coordB φ a b r • N₂ r) :=
    funext (fun r=>same_point γ N₁ N₂ φ a b r)
  rw [Hfun]
  have H := (hγ.hasDerivAt.add ((coordA_deriv a b s hφ).smul h₁.hasDerivAt)).add
    ((coordB_deriv a b s hφ).smul h₂.hasDerivAt)
  convert H using 1
  unfold extra
  module

theorem derivative_split {γ N₁ N₂ : ℝ→V} {φ : ℝ→ℝ} (a b s : ℝ)
    (hγ : DifferentiableAt ℝ γ s)
    (h₁ : DifferentiableAt ℝ N₁ s) (h₂ : DifferentiableAt ℝ N₂ s)
    (hφ : DifferentiableAt ℝ φ s) :
    deriv (rotatedMap γ N₁ N₂ φ a b) s=
      deriv (tubeMap γ N₁ N₂ (coordA φ a b s) (coordB φ a b s)) s+
        extra N₁ N₂ φ a b s := by
  rw [(variable_coordinate_deriv a b s hγ h₁ h₂ hφ).deriv,
    (tubeMap_deriv (coordA φ a b s) (coordB φ a b s) s hγ h₁ h₂).deriv]

def normalPlane (N₁ N₂ : V) : Submodule ℝ V := Submodule.span ℝ ({N₁,N₂}:Set V)

theorem extra_in_normal (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ) :
    extra N₁ N₂ φ a b s∈normalPlane (N₁ s) (N₂ s) := by
  have h₁ : N₁ s∈normalPlane (N₁ s) (N₂ s) :=
    Submodule.subset_span (by simp)
  have h₂ : N₂ s∈normalPlane (N₁ s) (N₂ s) :=
    Submodule.subset_span (by simp)
  exact (normalPlane _ _).add_mem ((normalPlane _ _).smul_mem _ h₁)
    ((normalPlane _ _).smul_mem _ h₂)

theorem extra_perp_tangent (T : V) (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ)
    (h₁ : ⟪T,N₁ s⟫_ℝ=0) (h₂ : ⟪T,N₂ s⟫_ℝ=0) :
    ⟪T,extra N₁ N₂ φ a b s⟫_ℝ=0 := by
  rw [extra,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    h₁,h₂,mul_zero,mul_zero,add_zero]

theorem rotated_perp (T : V) (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (s : ℝ)
    (h₁ : ⟪T,N₁ s⟫_ℝ=0) (h₂ : ⟪T,N₂ s⟫_ℝ=0) :
    ⟪T,rotateFirst N₁ N₂ φ s⟫_ℝ=0 ∧ ⟪T,rotateSecond N₁ N₂ φ s⟫_ℝ=0 := by
  constructor
  · rw [rotateFirst,inner_add_right,real_inner_smul_right,real_inner_smul_right,h₁,h₂,
      mul_zero,mul_zero,add_zero]
  · rw [rotateSecond,inner_add_right,real_inner_smul_right,real_inner_smul_right,h₁,h₂,
      mul_zero,mul_zero,add_zero]

theorem rotated_orthonormal (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (s : ℝ)
    (h₁ : ⟪N₁ s,N₁ s⟫_ℝ=1) (h₂ : ⟪N₂ s,N₂ s⟫_ℝ=1) (h₁₂ : ⟪N₁ s,N₂ s⟫_ℝ=0) :
    ⟪rotateFirst N₁ N₂ φ s,rotateFirst N₁ N₂ φ s⟫_ℝ=1 ∧
    ⟪rotateSecond N₁ N₂ φ s,rotateSecond N₁ N₂ φ s⟫_ℝ=1 ∧
    ⟪rotateFirst N₁ N₂ φ s,rotateSecond N₁ N₂ φ s⟫_ℝ=0 := by
  have h₂₁ : ⟪N₂ s,N₁ s⟫_ℝ=0 := (real_inner_comm _ _).trans h₁₂
  simp only [rotateFirst,rotateSecond,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,h₁,h₂,h₁₂,h₂₁,mul_one,mul_zero,add_zero,zero_add]
  have H := Real.sin_sq_add_cos_sq (φ s)
  constructor
  · nlinarith
  · constructor
    · nlinarith
    · ring

/-- In the source oriented tangent/normal frame, the actual signed
ambient Jacobian is the determinant of these three derivative columns.
The determinant of the row representation is equal to the transpose. -/
def triple (u v w : V) : ℝ :=
  Matrix.det !![u 0,u 1,u 2;v 0,v 1,v 2;w 0,w 1,w 2]

theorem triple_shear_rotate (u v w : V) (c d a b : ℝ) (h : c^2+d^2=1) :
    triple (u+a • v+b • w) (c • v+d • w) ((-d) • v+c • w)=triple u v w := by
  have H : triple (u+a • v+b • w) (c • v+d • w) ((-d) • v+c • w)=
      (c^2+d^2)*triple u v w := by
    simp [triple,Matrix.det_fin_three,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rwa [h,one_mul] at H

def signedJac (γ N₁ N₂ : ℝ→V) (a b s : ℝ) : ℝ :=
  triple (deriv (tubeMap γ N₁ N₂ a b) s) (N₁ s) (N₂ s)

def rotatedJac (γ N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ) : ℝ :=
  triple (deriv (rotatedMap γ N₁ N₂ φ a b) s) (rotateFirst N₁ N₂ φ s) (rotateSecond N₁ N₂ φ s)

theorem signedJac_actual_partials (γ N₁ N₂ : ℝ→V) (a b s : ℝ) :
    signedJac γ N₁ N₂ a b s=
      triple (deriv (tubeMap γ N₁ N₂ a b) s)
        (deriv (fun x=>tubeMap γ N₁ N₂ x b s) a)
        (deriv (fun y=>tubeMap γ N₁ N₂ a y s) b) := by
  rw [signedJac,(partial_A γ N₁ N₂ a b s).deriv,(partial_B γ N₁ N₂ a b s).deriv]

/-- True determinant comparison, not just an assertion that the
normal-plane perturbation should cancel. Rotation changes the original
point's transverse coordinates and the derivative matrix's normal rows,
and the shear/rotation determinant is exactly one. -/
theorem jac_invariant {γ N₁ N₂ : ℝ→V} {φ : ℝ→ℝ} (a b s : ℝ)
    (hγ : DifferentiableAt ℝ γ s)
    (h₁ : DifferentiableAt ℝ N₁ s) (h₂ : DifferentiableAt ℝ N₂ s)
    (hφ : DifferentiableAt ℝ φ s) :
    rotatedJac γ N₁ N₂ φ a b s=
      signedJac γ N₁ N₂ (coordA φ a b s) (coordB φ a b s) s := by
  rw [rotatedJac,signedJac,derivative_split a b s hγ h₁ h₂ hφ]
  unfold extra rotateFirst rotateSecond
  rw [← add_assoc]
  apply triple_shear_rotate
  linarith [Real.sin_sq_add_cos_sq (φ s)]

theorem abs_jac_invariant {γ N₁ N₂ : ℝ→V} {φ : ℝ→ℝ} (a b s : ℝ)
    (hγ : DifferentiableAt ℝ γ s)
    (h₁ : DifferentiableAt ℝ N₁ s) (h₂ : DifferentiableAt ℝ N₂ s)
    (hφ : DifferentiableAt ℝ φ s) :
    |rotatedJac γ N₁ N₂ φ a b s|=
      |signedJac γ N₁ N₂ (coordA φ a b s) (coordB φ a b s) s| := by
  rw [jac_invariant a b s hγ h₁ h₂ hφ]

/-- The explicitly computed source curvature pairing, simultaneously
changing the normal-frame coordinates and the transverse position. -/
theorem curvature_pairing (κ : V) (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ) :
    a*⟪κ,rotateFirst N₁ N₂ φ s⟫_ℝ+b*⟪κ,rotateSecond N₁ N₂ φ s⟫_ℝ=
      coordA φ a b s*⟪κ,N₁ s⟫_ℝ+coordB φ a b s*⟪κ,N₂ s⟫_ℝ := by
  simp only [rotateFirst,rotateSecond,coordA,coordB,inner_add_right,real_inner_smul_right]
  ring

theorem source_factor_invariant (κ : V) (N₁ N₂ : ℝ→V) (φ : ℝ→ℝ) (a b s : ℝ) :
    1-(a*⟪κ,rotateFirst N₁ N₂ φ s⟫_ℝ+b*⟪κ,rotateSecond N₁ N₂ φ s⟫_ℝ)=
      1-(coordA φ a b s*⟪κ,N₁ s⟫_ℝ+coordB φ a b s*⟪κ,N₂ s⟫_ℝ) := by
  rw [curvature_pairing]

end
end MathLibrary.DifferentialGeometry.RotatingNormal
