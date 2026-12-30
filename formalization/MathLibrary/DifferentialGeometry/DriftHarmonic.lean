import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.DifferentialGeometry.DriftHarmonic
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The actual weighted radial volume density in the source (44.8). -/
def density (m : ℕ) (f u : ℝ→ℝ) (r : ℝ) : ℝ := Real.exp (-u r)*(f r)^m

/-- Exactly the source inverse density in the primitive, with integer
negative power and genuine real exponential. -/
def integrand (m : ℕ) (f u : ℝ→ℝ) (r : ℝ) : ℝ :=
  Real.exp (u r)*(f r)^(-(m:ℤ))

theorem density_pos (m : ℕ) (f u : ℝ→ℝ) {r : ℝ} (hf : 0<f r) :
    0<density m f u r := mul_pos (Real.exp_pos _) (pow_pos hf _)

theorem integrand_pos (m : ℕ) (f u : ℝ→ℝ) {r : ℝ} (hf : 0<f r) :
    0 < integrand m f u r := mul_pos (Real.exp_pos _) (zpow_pos hf _)

theorem integrand_inverse (m : ℕ) (f u : ℝ→ℝ) (r : ℝ) :
    integrand m f u r=(density m f u r)⁻¹ := by
  rw [integrand,density,Real.exp_neg,zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_comm]

theorem density_inv_mul (m : ℕ) (f u : ℝ→ℝ) {r : ℝ} (hf : 0<f r) :
    density m f u r*integrand m f u r=1 := by
  rw [integrand_inverse,mul_inv_cancel₀ (density_pos m f u hf).ne']

theorem density_continuousOn (m : ℕ) {f u : ℝ→ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hu : ContinuousOn u s) :
    ContinuousOn (density m f u) s := hu.neg.rexp.mul (hf.pow m)

theorem integrand_continuousOn (m : ℕ) {f u : ℝ→ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hu : ContinuousOn u s) (hp : ∀ r∈s,0<f r) :
    ContinuousOn (integrand m f u) s := by
  have H : integrand m f u=fun r=>(density m f u r)⁻¹ :=
    funext (integrand_inverse m f u)
  rw [H]
  exact (density_continuousOn m hf hu).inv₀
    (fun r hr=>(density_pos m f u (hp r hr)).ne')

/-- Actual divergence scalar in (44.8), with true ordinary derivative. -/
def flux (m : ℕ) (f u w : ℝ→ℝ) (r : ℝ) : ℝ :=
  density m f u r*deriv w r

def drift (m : ℕ) (f u w : ℝ→ℝ) (r : ℝ) : ℝ :=
  integrand m f u r*deriv (flux m f u w) r

theorem drift_zero_iff_flux (m : ℕ) (f u w : ℝ→ℝ) {r : ℝ} (hf : 0<f r) :
    drift m f u w r=0 ↔ deriv (flux m f u w) r=0 := by
  unfold drift
  constructor
  · intro H
    exact (mul_eq_zero.mp H).resolve_left (integrand_pos m f u hf).ne'
  · intro H
    rw [H,mul_zero]

/-- Density logarithmic derivative from actual differentiability, at every
positive scale radius (including m=0). -/
theorem density_hasDeriv (m : ℕ) {f u : ℝ→ℝ} {r : ℝ} (hp : 0<f r)
    (hf : DifferentiableAt ℝ f r) (hu : DifferentiableAt ℝ u r) :
    HasDerivAt (density m f u)
      (density m f u r*((m:ℝ)*deriv f r/f r-deriv u r)) r := by
  have HD := ((hu.hasDerivAt.neg).exp).mul (hf.hasDerivAt.pow m)
  change HasDerivAt (density m f u) _ r at HD
  convert HD using 1
  unfold density
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ,Pi.neg_apply,Pi.pow_apply]
    field_simp [hp.ne']
    ring

/-- Exactly the first reading of the source weighted radial Laplace,
derived from the divergence-form reading on true test functions. -/
theorem drift_expanded (m : ℕ) {f u w : ℝ→ℝ} {r : ℝ} (hp : 0<f r)
    (hf : DifferentiableAt ℝ f r) (hu : DifferentiableAt ℝ u r)
    (hw : DifferentiableAt ℝ (deriv w) r) :
    drift m f u w r=deriv (deriv w) r+((m:ℝ)*deriv f r/f r-deriv u r)*deriv w r := by
  have H := (density_hasDeriv m hp hf hu).mul hw.hasDerivAt
  change HasDerivAt (flux m f u w) _ r at H
  rw [drift,H.deriv]
  have Hcancel : integrand m f u r*density m f u r=1 := by
    rw [mul_comm,density_inv_mul m f u hp]
  calc
    _=(integrand m f u r*density m f u r)*
      (deriv (deriv w) r+((m:ℝ)*deriv f r/f r-deriv u r)*deriv w r) := by ring
    _=_ := by rw [Hcancel,one_mul]

/-- Literal interval integral in the source answer, allowing an arbitrary
connected open radial interval, not a globally positive extension of f. -/
def primitive (m : ℕ) (f u : ℝ→ℝ) (r₀ r : ℝ) : ℝ :=
  ∫ t in r₀..r,integrand m f u t

theorem primitive_hasDeriv (m : ℕ) {f u : ℝ→ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContinuousOn f s) (hu : ContinuousOn u s)
    (hp : ∀ r∈s,0<f r) {a r : ℝ} (ha : a∈s) (hr : r∈s) :
    HasDerivAt (primitive m f u a) (integrand m f u r) r := by
  have Hc := integrand_continuousOn m hf hu hp
  have Hi : IntervalIntegrable (integrand m f u) volume a r :=
    (Hc.mono (hc.ordConnected.uIcc_subset ha hr)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right Hi
    (ContinuousOn.stronglyMeasurableAtFilter hs Hc r hr)
    (Hc.continuousAt (hs.mem_nhds hr))

theorem flux_differentiableOn (m : ℕ) {s : Set ℝ} {f u w : ℝ→ℝ}
    (hf : DifferentiableOn ℝ f s) (hu : DifferentiableOn ℝ u s)
    (hw' : DifferentiableOn ℝ (deriv w) s) :
    DifferentiableOn ℝ (flux m f u w) s := by
  have H : DifferentiableOn ℝ (density m f u) s := hu.neg.exp.mul (hf.pow m)
  exact H.mul hw'

/-- Math Workspace anchor: h-5e9264a7a0350d2e
Every C²-strength radial drift harmonic function has exactly the source
primitive form on each actual connected open radial interval; its proof
integrates the actual flux, without assuming the purported solution. -/
theorem drift_general (m : ℕ) {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    {f u w : ℝ→ℝ} (hf : DifferentiableOn ℝ f s) (hu : DifferentiableOn ℝ u s)
    (hp : ∀ r∈s,0<f r) {a : ℝ} (ha : a∈s)
    (hw : DifferentiableOn ℝ w s) (hw' : DifferentiableOn ℝ (deriv w) s)
    (hh : ∀ r∈s,drift m f u w r=0) :
    ∃ A B : ℝ,∀ r∈s,w r=A+B*primitive m f u a r := by
  have Hd : EqOn (deriv (flux m f u w)) 0 s :=
    fun r hr=>(drift_zero_iff_flux m f u w (hp r hr)).mp (hh r hr)
  obtain ⟨B,hB⟩ := hs.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (flux_differentiableOn m hf hu hw') Hd
  let A := w a
  let z := fun r=>A+B*primitive m f u a r
  have HZ (r : ℝ) (hr : r∈s) : HasDerivAt z (B*integrand m f u r) r := by
    have H := ((primitive_hasDeriv m hs hc hf.continuousOn hu.continuousOn hp ha hr).const_mul B).const_add A
    exact H
  have hz : DifferentiableOn ℝ z s := fun r hr=>(HZ r hr).differentiableAt.differentiableWithinAt
  have HE : EqOn (deriv w) (deriv z) s := by
    intro r hr
    have H := hB r hr
    unfold flux at H
    rw [(HZ r hr).deriv,←H]
    calc
      _=deriv w r*1 := by ring
      _=deriv w r*(density m f u r*integrand m f u r) := by rw [density_inv_mul m f u (hp r hr)]
      _=_ := by ring
  have hza : w a=z a := by simp [z,A,primitive]
  exact ⟨A,B,fun r hr=>hs.eqOn_of_deriv_eq hc.isPreconnected hw hz HE ha hza hr⟩

/-- The literal solution really has constant flux and actual vanishing
drift operator, with no constraint on integration constants. -/
theorem drift_of_primitive (m : ℕ) {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    {f u : ℝ→ℝ} (hf : ContinuousOn f s) (hu : ContinuousOn u s)
    (hp : ∀ r∈s,0<f r) {a : ℝ} (ha : a∈s) (A B : ℝ) {r : ℝ} (hr : r∈s) :
    drift m f u (fun t=>A+B*primitive m f u a t) r=0 := by
  have Hconst (t : ℝ) (ht : t∈s) :
      flux m f u (fun t=>A+B*primitive m f u a t) t=B := by
    have H := ((primitive_hasDeriv m hs hc hf hu hp ha ht).const_mul B).const_add A
    rw [flux,H.deriv]
    calc
      _=B*(density m f u t*integrand m f u t) := by ring
      _=_ := by rw [density_inv_mul m f u (hp t ht),mul_one]
  have HE : flux m f u (fun t=>A+B*primitive m f u a t) =ᶠ[𝓝 r] (fun _=>B) :=
    Filter.eventually_of_mem (hs.mem_nhds hr) (fun t ht=>Hconst t ht)
  rw [drift,HE.deriv_eq,deriv_const,mul_zero]

/-- Math Workspace anchor: h-5e9264a7a0350d2e
True ODE solution set equals the literal two-constant expression, even
if proposed solutions are only given locally on the open interval. -/
theorem drift_iff_primitive (m : ℕ) {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    {f u w : ℝ→ℝ} (hf : DifferentiableOn ℝ f s) (hu : DifferentiableOn ℝ u s)
    (hp : ∀ r∈s,0<f r) {a : ℝ} (ha : a∈s)
    (hw : DifferentiableOn ℝ w s) (hw' : DifferentiableOn ℝ (deriv w) s) :
    (∀ r∈s,drift m f u w r=0) ↔ ∃ A B : ℝ,∀ r∈s,w r=A+B*primitive m f u a r := by
  constructor
  · exact drift_general m hs hc hf hu hp ha hw hw'
  · rintro ⟨A,B,HE⟩ r hr
    let z := fun t=>A+B*primitive m f u a t
    have HZ (t : ℝ) (ht : t∈s) : deriv w t=deriv z t := by
      have HH : w =ᶠ[𝓝 t] z := Filter.eventually_of_mem (hs.mem_nhds ht) (fun v hv=>HE v hv)
      exact HH.deriv_eq
    have HFlux : flux m f u w =ᶠ[𝓝 r] flux m f u z :=
      Filter.eventually_of_mem (hs.mem_nhds hr) (fun t ht=>by rw [flux,flux,HZ t ht])
    rw [drift,HFlux.deriv_eq]
    exact drift_of_primitive m hs hc hf.continuousOn hu.continuousOn hp ha A B hr

/-- Ordinary primitive, with no exponential weight. -/
def ordinaryPrimitive (m : ℕ) (f : ℝ→ℝ) (a r : ℝ) : ℝ :=
  ∫ t in a..r,(f t)^(-(m:ℤ))

theorem ordinary_zero_weight (m : ℕ) (f : ℝ→ℝ) (a r : ℝ) :
    ordinaryPrimitive m f a r=primitive m f (fun _=>0) a r := by
  simp [ordinaryPrimitive,primitive,integrand]

/-- The source constant-potential exception: the weight may be absorbed
in B exactly when it is constant. -/
theorem constant_weight (m : ℕ) (f : ℝ→ℝ) (c a r : ℝ) :
    primitive m f (fun _=>c) a r=Real.exp c*ordinaryPrimitive m f a r := by
  simp only [primitive,integrand,ordinaryPrimitive,intervalIntegral.integral_const_mul]

theorem ordinary_hasDeriv (m : ℕ) {f : ℝ→ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContinuousOn f s)
    (hp : ∀ r∈s,0<f r) {a r : ℝ} (ha : a∈s) (hr : r∈s) :
    HasDerivAt (ordinaryPrimitive m f a) ((f r)^(-(m:ℤ))) r := by
  have H := primitive_hasDeriv m hs hc hf (u:=fun _=>0) continuousOn_const hp ha hr
  have HE : ordinaryPrimitive m f a=primitive m f (fun _=>0) a :=
    funext (ordinary_zero_weight m f a)
  rw [HE]
  simpa [integrand] using H

/-- In fact a nonconstant potential cannot be absorbed into the ordinary
integration constant: proportional actual primitives force u constant
by local differentiation and strict positivity of f. -/
theorem proportional_implies_constant (m : ℕ) {f u : ℝ→ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContinuousOn f s) (hu : ContinuousOn u s)
    (hp : ∀ r∈s,0<f r) {a : ℝ} (ha : a∈s) (K : ℝ)
    (H : ∀ r∈s,primitive m f u a r=K*ordinaryPrimitive m f a r) :
    ∀ r∈s,u r=u a := by
  have HE (r : ℝ) (hr : r∈s) : Real.exp (u r)=K := by
    have HEq : primitive m f u a=ᶠ[𝓝 r] (fun t=>K*ordinaryPrimitive m f a t) :=
      Filter.eventually_of_mem (hs.mem_nhds hr) (fun t ht=>H t ht)
    have HD := HEq.deriv_eq
    rw [(primitive_hasDeriv m hs hc hf hu hp ha hr).deriv,
      ((ordinary_hasDeriv m hs hc hf hp ha hr).const_mul K).deriv] at HD
    unfold integrand at HD
    exact mul_right_cancel₀ (zpow_pos (hp r hr) _).ne' HD
  intro r hr
  exact Real.exp_injective ((HE r hr).trans (HE a ha).symm)

end
end MathLibrary.DifferentialGeometry.DriftHarmonic
