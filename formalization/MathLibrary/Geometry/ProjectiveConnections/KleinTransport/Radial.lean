import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# Parallel transport on a Klein diameter

This file specializes the Klein connection and metric formulas to a single unit direction.
It computes the radial and perpendicular derivatives, solves the two equations with initial
data at the origin, and verifies the squared length directly.
-/

namespace MathLibrary.Geometry.ProjectiveConnections.KleinTransport

open Set
open scoped RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The affine coordinate domain of the open diameter. -/
def diameter : Set ℝ := Ioo (-1) 1

/-- The denominator in the Klein coordinate formulas along the diameter. -/
noncomputable def rho (t : ℝ) : ℝ := 1 - t ^ 2

theorem rho_pos {t : ℝ} (ht : t ∈ diameter) : 0 < rho t := by
  have hlo : -1 < t := ht.1
  have hhi : t < 1 := ht.2
  calc
    0 < (1 - t) * (1 + t) := mul_pos (sub_pos.mpr hhi) (by linarith)
    _ = rho t := by
      unfold rho
      ring

/-- The Klein coordinate one-form at the point `t • e`. -/
noncomputable def beta (e : V) (t : ℝ) (w : V) : ℝ :=
  (t / rho t) * ⟪e, w⟫

/-- The covariant derivative along the diameter, with `w'` the ordinary derivative. -/
noncomputable def covariantDerivative (e : V) (t : ℝ) (w w' : V) : V :=
  w' + beta e t e • w + beta e t w • e

/-- Squared length for the Klein metric at the point `t • e`. -/
noncomputable def kleinLengthSq (e : V) (t : ℝ) (w : V) : ℝ :=
  ‖w‖ ^ 2 / rho t + (t * ⟪e, w⟫) ^ 2 / (rho t) ^ 2

private theorem inner_split {e b : V} (he : ‖e‖ = 1) (hb : ⟪e, b⟫ = 0) (a : ℝ) :
    ⟪e, a • e + b⟫ = a := by
  simp [inner_add_right, real_inner_smul_right, he, hb]

theorem beta_radial {e : V} (he : ‖e‖ = 1) (t : ℝ) :
    beta e t e = t / rho t := by
  simp [beta, he]

theorem beta_split {e b : V} (he : ‖e‖ = 1) (hb : ⟪e, b⟫ = 0) (t a : ℝ) :
    beta e t (a • e + b) = (t / rho t) * a := by
  rw [beta, inner_split he hb]

/-- In the radial and perpendicular split the covariant derivative is diagonal. -/
theorem covariantDerivative_split {e b : V} (he : ‖e‖ = 1) (hb : ⟪e, b⟫ = 0)
    (t a a' : ℝ) (b' : V) :
    covariantDerivative e t (a • e + b) (a' • e + b') =
      (a' + 2 * (t / rho t) * a) • e + (b' + (t / rho t) • b) := by
  rw [covariantDerivative, beta_radial he, beta_split he hb]
  module

/-- The length formula on radial and perpendicular components. -/
theorem kleinLengthSq_split {e b : V} (he : ‖e‖ = 1) (hb : ⟪e, b⟫ = 0)
    {t : ℝ} (ht : t ∈ diameter) (a : ℝ) :
    kleinLengthSq e t (a • e + b) = a ^ 2 / (rho t) ^ 2 + ‖b‖ ^ 2 / rho t := by
  have hnorm : ‖a • e + b‖ ^ 2 = a ^ 2 + ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, hb, norm_smul, he, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  rw [kleinLengthSq, hnorm, inner_split he hb]
  field_simp [(rho_pos ht).ne']
  unfold rho
  ring

/-- The radial coefficient with initial value `a₀`. -/
noncomputable def radialComponent (a₀ t : ℝ) : ℝ := rho t * a₀

/-- The perpendicular component with initial value `b₀`. -/
noncomputable def transverseComponent (b₀ : V) (t : ℝ) : V := Real.sqrt (rho t) • b₀

/-- The vector obtained from the two explicit components. -/
noncomputable def transported (e : V) (a₀ : ℝ) (b₀ : V) (t : ℝ) : V :=
  radialComponent a₀ t • e + transverseComponent b₀ t

/-- The split fields are perpendicular in the second component and have zero coordinate
covariant derivative throughout the open diameter. -/
def IsParallelAlongDiameter (e : V) (a : ℝ → ℝ) (b : ℝ → V) : Prop :=
  ∀ t ∈ diameter, ⟪e, b t⟫ = 0 ∧
    ∃ (a' : ℝ) (b' : V), HasDerivAt a a' t ∧ HasDerivAt b b' t ∧
      covariantDerivative e t (a t • e + b t) (a' • e + b') = 0

private theorem hasDerivAt_rho (t : ℝ) : HasDerivAt rho (-(2 * t)) t := by
  unfold rho
  simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)

private theorem hasDerivAt_radial_scale {t : ℝ} (ht : t ∈ diameter) :
    HasDerivAt rho (-(2 * (t / rho t)) * rho t) t := by
  rw [neg_mul, mul_assoc, div_mul_cancel₀ _ (rho_pos ht).ne']
  exact hasDerivAt_rho t

private theorem hasDerivAt_transverse_scale {t : ℝ} (ht : t ∈ diameter) :
    HasDerivAt (fun s => Real.sqrt (rho s)) (-(t / rho t) * Real.sqrt (rho t)) t := by
  have hr := rho_pos ht
  have hs := (Real.sqrt_pos.2 hr).ne'
  have hsq := Real.mul_self_sqrt hr.le
  have hc : -(2 * t) / (2 * Real.sqrt (rho t)) = -(t / rho t) * Real.sqrt (rho t) := by
    field_simp [hr.ne', hs]
    nlinarith [congrArg (fun z : ℝ => t * z) hsq]
  simpa only [hc] using (hasDerivAt_rho t).sqrt hr.ne'

private theorem transverse_orthogonal {e b : V} (hb : ⟪e, b⟫ = 0) (t : ℝ) :
    ⟪e, transverseComponent b t⟫ = 0 := by
  simp [transverseComponent, real_inner_smul_right, hb]

/-- The explicit components solve the coordinate parallel-transport equation. -/
theorem explicit_components_parallel {e b₀ : V} (he : ‖e‖ = 1) (hb₀ : ⟪e, b₀⟫ = 0)
    (a₀ : ℝ) : IsParallelAlongDiameter e (radialComponent a₀) (transverseComponent b₀) := by
  intro t ht
  have hb := transverse_orthogonal hb₀ t
  have hda : HasDerivAt (radialComponent a₀)
      (-(2 * (t / rho t)) * radialComponent a₀ t) t := by
    unfold radialComponent
    simpa only [mul_assoc] using (hasDerivAt_radial_scale ht).mul_const a₀
  have hdb : HasDerivAt (transverseComponent b₀)
      (-(t / rho t) • transverseComponent b₀ t) t := by
    unfold transverseComponent
    simpa only [mul_smul] using (hasDerivAt_transverse_scale ht).smul_const b₀
  refine ⟨hb, _, _, hda, hdb, ?_⟩
  rw [covariantDerivative_split he hb]
  simp [neg_smul]

/-- Differentiating the two components gives the ordinary derivative of the actual
vector field, which then has zero coordinate covariant derivative. -/
theorem IsParallelAlongDiameter.hasDerivAt_field {e : V} {a : ℝ → ℝ} {b : ℝ → V}
    (h : IsParallelAlongDiameter e a b) {t : ℝ} (ht : t ∈ diameter) :
    ∃ w' : V, HasDerivAt (fun s => a s • e + b s) w' t ∧
      covariantDerivative e t (a t • e + b t) w' = 0 := by
  obtain ⟨_, a', b', ha, hb, hcov⟩ := h t ht
  exact ⟨a' • e + b', (ha.smul_const e).add hb, hcov⟩

/-- For a differentiable parallel vector field, the orthogonal projection onto the unit
diameter and its perpendicular remainder give parallel split components. -/
theorem split_parallel_field {e : V} (he : ‖e‖ = 1) {W : ℝ → V}
    (hW : ∀ t ∈ diameter, ∃ w' : V, HasDerivAt W w' t ∧
      covariantDerivative e t (W t) w' = 0) :
    IsParallelAlongDiameter e (fun t => ⟪e, W t⟫)
      (fun t => W t - ⟪e, W t⟫ • e) := by
  let a : ℝ → ℝ := fun t => ⟪e, W t⟫
  let b : ℝ → V := fun t => W t - a t • e
  change IsParallelAlongDiameter e a b
  intro t ht
  obtain ⟨w', hw', hcov⟩ := hW t ht
  have ha : HasDerivAt a ⟪e, w'⟫ t := by
    simpa [a] using HasDerivAt.inner ℝ (hasDerivAt_const t e) hw'
  have hb : HasDerivAt b (w' - ⟪e, w'⟫ • e) t := hw'.sub (ha.smul_const e)
  have hborth : ⟪e, b t⟫ = 0 := by
    simp [b, a, inner_sub_right, real_inner_smul_right, he]
  have hsum : a t • e + b t = W t := by
    change a t • e + (W t - a t • e) = W t
    rw [add_comm, sub_add_cancel]
  refine ⟨hborth, ⟪e, w'⟫, w' - ⟪e, w'⟫ • e, ha, hb, ?_⟩
  rw [hsum, add_comm (⟪e, w'⟫ • e), sub_add_cancel]
  exact hcov

private theorem derivative_is_orthogonal {e : V} {b : ℝ → V} {b' : V}
    {t : ℝ} (ht : t ∈ diameter) (hb : HasDerivAt b b' t)
    (horth : ∀ s ∈ diameter, ⟪e, b s⟫ = 0) :
    ⟪e, b'⟫ = 0 := by
  have hderiv : HasDerivAt (fun s => ⟪e, b s⟫) ⟪e, b'⟫ t := by
    simpa using HasDerivAt.inner ℝ (hasDerivAt_const t e) hb
  have hzero : HasDerivAt (fun s => ⟪e, b s⟫) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) horth)
  exact hderiv.unique hzero

private theorem eqOn_scaled_initial {f : ℝ → V} {g z : ℝ → ℝ}
    (hz : ∀ t ∈ diameter, HasDerivAt z (g t * z t) t)
    (hne : ∀ t ∈ diameter, z t ≠ 0) (hinit : z 0 = 1)
    (hf : ∀ t ∈ diameter, HasDerivAt f (g t • f t) t) :
    EqOn f (fun t => z t • f 0) diameter := by
  let F : ℝ → V := fun t => (z t)⁻¹ • f t
  have hF (t : ℝ) (ht : t ∈ diameter) : HasDerivAt F 0 t := by
    have hc : (z t)⁻¹ * g t + -(g t * z t) / (z t) ^ 2 = 0 := by
      field_simp [hne t ht]
      ring
    simpa only [F, Pi.inv_apply, smul_smul, ← add_smul, hc, zero_smul] using
      ((hz t ht).inv (hne t ht)).smul (hf t ht)
  have hopen : IsOpen diameter := isOpen_Ioo
  have hconnected : IsPreconnected diameter := (convex_Ioo (-1 : ℝ) 1).isPreconnected
  have h0 : (0 : ℝ) ∈ diameter := by norm_num [diameter]
  intro t ht
  have hconst : F t = F 0 := hopen.is_const_of_deriv_eq_zero hconnected
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hF z hz).deriv) ht h0
  calc
    f t = z t • F t := by
      change f t = z t • ((z t)⁻¹ • f t)
      rw [smul_smul, mul_inv_cancel₀ (hne t ht), one_smul]
    _ = z t • f 0 := by simp [hconst, F, hinit]

/-- The radial coefficient and perpendicular component of every parallel split field
are the stated functions of their values at the origin. -/
theorem parallel_components_unique {e : V} (he : ‖e‖ = 1) {a : ℝ → ℝ} {b : ℝ → V}
    (hparallel : IsParallelAlongDiameter e a b) :
    EqOn a (radialComponent (a 0)) diameter ∧
      EqOn b (transverseComponent (b 0)) diameter := by
  have horth (t : ℝ) (ht : t ∈ diameter) : ⟪e, b t⟫ = 0 := (hparallel t ht).1
  have hode (t : ℝ) (ht : t ∈ diameter) :
      HasDerivAt a (-(2 * (t / rho t)) * a t) t ∧
        HasDerivAt b (-(t / rho t) • b t) t := by
    obtain ⟨hb, a', b', ha', hb', hcov⟩ := hparallel t ht
    have hb'orth := derivative_is_orthogonal ht hb' horth
    rw [covariantDerivative_split he hb] at hcov
    have hbpart : ⟪e, b' + (t / rho t) • b t⟫ = 0 := by
      simp [inner_add_right, real_inner_smul_right, hb'orth, hb]
    have hradial : a' + 2 * (t / rho t) * a t = 0 := by
      calc
        _ = ⟪e, (a' + 2 * (t / rho t) * a t) • e + (b' + (t / rho t) • b t)⟫ :=
          (inner_split he hbpart _).symm
        _ = 0 := by rw [hcov, inner_zero_right]
    have hae : a' = -(2 * (t / rho t)) * a t := by linarith
    have htransverse : b' + (t / rho t) • b t = 0 := by
      simpa only [hradial, zero_smul, zero_add] using hcov
    have hbe : b' = -(t / rho t) • b t := by
      simpa only [neg_smul] using eq_neg_of_add_eq_zero_left htransverse
    exact ⟨hae ▸ ha', hbe ▸ hb'⟩
  constructor
  · have haa := eqOn_scaled_initial (V := ℝ) (z := rho) (g := fun t => -(2 * (t / rho t)))
      (fun _ ht => hasDerivAt_radial_scale ht) (fun _ ht => (rho_pos ht).ne')
      (by simp [rho]) (fun t ht => (hode t ht).1)
    simpa only [radialComponent, smul_eq_mul] using haa
  · exact eqOn_scaled_initial (z := fun t => Real.sqrt (rho t)) (g := fun t => -(t / rho t))
      (fun _ ht => hasDerivAt_transverse_scale ht) (fun _ ht => (Real.sqrt_pos.2 (rho_pos ht)).ne')
      (by simp [rho]) (fun t ht => (hode t ht).2)

/-- The explicit transport has constant Klein squared length, by direct substitution. -/
theorem transported_kleinLengthSq {e b₀ : V} (he : ‖e‖ = 1) (hb₀ : ⟪e, b₀⟫ = 0)
    (a₀ : ℝ) {t : ℝ} (ht : t ∈ diameter) :
    kleinLengthSq e t (transported e a₀ b₀ t) = a₀ ^ 2 + ‖b₀‖ ^ 2 := by
  have hr := rho_pos ht
  rw [transported, kleinLengthSq_split he (transverse_orthogonal hb₀ t) ht]
  simp only [radialComponent, transverseComponent, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg (rho t)), mul_pow, Real.sq_sqrt hr.le]
  field_simp [hr.ne']

/-- Math Workspace anchor: #h-3f94766ce070e930 The explicit components give the prescribed
initial data, parallel transport, and constant Klein length on the open diameter. -/
theorem radial_parallel_transport {e b₀ : V} (he : ‖e‖ = 1) (hb₀ : ⟪e, b₀⟫ = 0)
    (a₀ : ℝ) :
    radialComponent a₀ 0 = a₀ ∧ transverseComponent b₀ 0 = b₀ ∧
      IsParallelAlongDiameter e (radialComponent a₀) (transverseComponent b₀) ∧
      (∀ t ∈ diameter,
        Real.sqrt (kleinLengthSq e t (transported e a₀ b₀ t)) =
          Real.sqrt (a₀ ^ 2 + ‖b₀‖ ^ 2)) := by
  exact ⟨by simp [radialComponent, rho], by simp [transverseComponent, rho],
    explicit_components_parallel he hb₀ a₀,
    fun _ ht => congrArg Real.sqrt (transported_kleinLengthSq he hb₀ a₀ ht)⟩

end MathLibrary.Geometry.ProjectiveConnections.KleinTransport
