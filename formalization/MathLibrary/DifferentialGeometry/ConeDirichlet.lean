import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.DifferentialGeometry.ConeDirichlet
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

/-- Actual iterated integral of the source cone's volume density r^m dr dV_h.
The input measure is the slice's Riemannian volume; the preceding (43.4)
identifies this integral with the actual volume. -/
def coneVolume {N : Type*} [MeasurableSpace N] (μ : Measure N)
    (m : ℕ) (a b : ℝ) : ℝ :=
  ∫ r in Icc a b, ∫ _ : N, r^m ∂μ

/-- Math Workspace anchor: h-1c2049fce297726a
Evaluate the genuine volume integral, with arbitrary finite slice volume. -/
theorem cone_volume {N : Type*} [MeasurableSpace N] (μ : Measure N)
    (m : ℕ) {a b : ℝ} (hab : a≤b) :
    coneVolume μ m a b=μ.real univ*(b^(m+1)-a^(m+1))/((m:ℝ)+1) := by
  unfold coneVolume
  simp_rw [integral_const,smul_eq_mul]
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    integral_pow]
  ring

def power (m : ℕ) (r : ℝ) : ℝ := r^(1-(m:ℤ))

theorem power_descends {m : ℕ} (hm : 2≤m) {a b : ℝ} (ha : 0<a) (hab : a<b) :
    power m b<power m a := by
  have he : 1-(m:ℤ)=-((m:ℤ)-1) := by ring
  unfold power
  rw [he,zpow_neg,zpow_neg]
  have hepos : 0<(m:ℤ)-1 := by omega
  exact (inv_lt_inv₀ (zpow_pos (ha.trans hab) _) (zpow_pos ha _)).mpr
    (zpow_lt_zpow_left₀ hepos ha.le hab)

theorem power_difference_ne {m : ℕ} (hm : 2≤m) {a b : ℝ} (ha : 0<a) (hab : a<b) :
    power m b-power m a≠0 :=
  sub_ne_zero.mpr (ne_of_lt (power_descends hm ha hab))

theorem power_hasDeriv (m : ℕ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (power m) ((1-(m:ℝ))*r^(-(m:ℤ))) r := by
  have H := hasDerivAt_zpow (1-(m:ℤ)) r (Or.inl hr.ne')
  change HasDerivAt (power m) _ r at H
  rw [show 1-(m:ℤ)-1= -(m:ℤ) by ring] at H
  push_cast at H
  exact H

theorem radial_power_integral {m : ℕ} (hm : 2≤m) {a r : ℝ} (ha : 0<a) (hr : 0<r) :
    (∫ t in a..r, t^(-(m:ℤ)))=(power m r-power m a)/(1-(m:ℝ)) := by
  have h0 : (0:ℝ)∉uIcc a r := by
    rw [uIcc]
    intro H
    exact (not_le_of_gt (lt_min ha hr)) H.1
  rw [integral_zpow (Or.inr ⟨by omega,h0⟩)]
  unfold power
  rw [show -(m:ℤ)+1=1-(m:ℤ) by ring]
  push_cast
  congr 1
  ring

/-- True solution of the two boundary values. -/
def boundarySolution (m : ℕ) (a b r : ℝ) : ℝ :=
  (power m r-power m a)/(power m b-power m a)

theorem boundary_values {m : ℕ} (hm : 2≤m) {a b : ℝ} (ha : 0<a) (hab : a<b) :
    boundarySolution m a b a=0 ∧ boundarySolution m a b b=1 := by
  constructor
  · simp [boundarySolution]
  · exact div_self (power_difference_ne hm ha hab)

theorem boundary_hasDeriv (m : ℕ) (a b : ℝ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (boundarySolution m a b)
      (((1-(m:ℝ))*r^(-(m:ℤ)))/(power m b-power m a)) r :=
  ((power_hasDeriv m hr).sub_const (power m a)).div_const _

/-- Exactly the flux in the preceding source derivation of (43.5)-(43.6). -/
def flux (m : ℕ) (u : ℝ→ℝ) (r : ℝ) : ℝ := r^m*deriv u r

theorem positive_power_cancel (m : ℕ) {r : ℝ} (hr : 0<r) :
    r^m*r^(-(m:ℤ))=1 := by
  rw [zpow_neg,zpow_natCast,mul_inv_cancel₀ (pow_ne_zero _ hr.ne')]

theorem boundary_flux (m : ℕ) (a b : ℝ) {r : ℝ} (hr : 0<r) :
    flux m (boundarySolution m a b) r=(1-(m:ℝ))/(power m b-power m a) := by
  unfold flux
  rw [(boundary_hasDeriv m a b hr).deriv]
  calc
    _=((1-(m:ℝ))/(power m b-power m a))*(r^m*r^(-(m:ℤ))) := by ring
    _=_ := by rw [positive_power_cancel m hr,mul_one]

/-- Radial specialization of the actual divergence formula (43.5).
Its real derivatives are used, not an algebraically stipulated harmonic flag. -/
def radialLaplace (m : ℕ) (u : ℝ→ℝ) (r : ℝ) : ℝ :=
  (r^m)⁻¹*deriv (flux m u) r

/-- Math Workspace anchor: h-1c2049fce297726a
The explicit boundary solution has genuine vanishing radial Laplace. -/
theorem boundary_harmonic (m : ℕ) (a b : ℝ) {r : ℝ} (hr : 0<r) :
    radialLaplace m (boundarySolution m a b) r=0 := by
  have H : flux m (boundarySolution m a b) =ᶠ[𝓝 r]
      (fun _ => (1-(m:ℝ))/(power m b-power m a)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) (fun _ ht=>boundary_flux m a b ht)
  have Hd := H.deriv_eq
  unfold radialLaplace
  rw [Hd,deriv_const,mul_zero]

theorem flux_differentiableOn (m : ℕ) {s : Set ℝ} {u : ℝ→ℝ}
    (hu : DifferentiableOn ℝ (deriv u) s) : DifferentiableOn ℝ (flux m u) s :=
  (differentiable_id.pow m).differentiableOn.mul hu

/-- General radial harmonic solution on any actual connected open interval of
positive radii, requiring the usual C²-strength differentiability, not a prior
assumption that it already has the desired power form. -/
theorem harmonic_general {m : ℕ} (hm : 2≤m) {s : Set ℝ} (hs : IsOpen s)
    (hc : IsPreconnected s) (hp : s⊆Ioi 0) {a : ℝ} (ha : a∈s) {u : ℝ→ℝ}
    (hu : DifferentiableOn ℝ u s) (hu' : DifferentiableOn ℝ (deriv u) s)
    (hh : ∀ r∈s, radialLaplace m u r=0) :
    ∃ A B : ℝ, ∀ r∈s, u r=A+B*power m r := by
  have hf : EqOn (deriv (flux m u)) 0 s := by
    intro r hr
    have H := hh r hr
    unfold radialLaplace at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (pow_ne_zero m (ne_of_gt (hp hr))))
  obtain ⟨C,hC⟩ := hs.exists_is_const_of_deriv_eq_zero hc (flux_differentiableOn m hu') hf
  have hn : (1-(m:ℝ))≠0 := by
    have H : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    linarith
  let B : ℝ := C/(1-(m:ℝ))
  have hB : B*(1-(m:ℝ))=C := div_mul_cancel₀ C hn
  let A : ℝ := u a-B*power m a
  let g : ℝ→ℝ := fun r=>A+B*power m r
  have hg (r : ℝ) (hr : r∈s) : HasDerivAt g (C*r^(-(m:ℤ))) r := by
    have H := ((power_hasDeriv m (hp hr)).const_mul B).const_add A
    change HasDerivAt g _ r at H
    convert H using 1
    rw [←mul_assoc,hB]
  have hgd : DifferentiableOn ℝ g s :=
    fun r hr=>(hg r hr).differentiableAt.differentiableWithinAt
  have he : EqOn (deriv u) (deriv g) s := by
    intro r hr
    rw [(hg r hr).deriv]
    have H := hC r hr
    unfold flux at H
    calc
      deriv u r=(r^m*deriv u r)*r^(-(m:ℤ)) := by
        calc
          _=deriv u r*1 := by ring
          _=deriv u r*(r^m*r^(-(m:ℤ))) := by rw [positive_power_cancel m (hp hr)]
          _=_ := by ring
      _=_ := by rw [H]
  have hga : u a=g a := by dsimp [g,A]; ring
  exact ⟨A,B,fun r hr=>hs.eqOn_of_deriv_eq hc hu hgd he ha hga hr⟩

/-- Math Workspace anchor: h-1c2049fce297726a
The boundary conditions determine the unique radial harmonic function on
any connected positive radial domain containing both endpoints. -/
theorem boundary_unique {m : ℕ} (hm : 2≤m) {s : Set ℝ} (hs : IsOpen s)
    (hc : IsPreconnected s) (hp : s⊆Ioi 0) {a b : ℝ} (ha : a∈s) (hb : b∈s)
    (hab : a<b) {u : ℝ→ℝ} (hu : DifferentiableOn ℝ u s)
    (hu' : DifferentiableOn ℝ (deriv u) s) (hh : ∀ r∈s, radialLaplace m u r=0)
    (hua : u a=0) (hub : u b=1) :
    EqOn u (boundarySolution m a b) s := by
  obtain ⟨A,B,H⟩ := harmonic_general hm hs hc hp ha hu hu' hh
  have H₁ := (H a ha).symm.trans hua
  have H₂ := (H b hb).symm.trans hub
  have hden := power_difference_ne hm (hp ha) hab
  intro r hr
  rw [H r hr]
  unfold boundarySolution
  apply (eq_div_iff hden).mpr
  calc
    (A+B*power m r)*(power m b-power m a)=
        (A+B*power m b)*(power m r-power m a)-
          (A+B*power m a)*(power m r-power m b) := by ring
    _=_ := by rw [H₂,H₁]; ring

end
end MathLibrary.DifferentialGeometry.ConeDirichlet
