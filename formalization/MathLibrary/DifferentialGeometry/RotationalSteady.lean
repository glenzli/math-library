import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.DifferentialGeometry.RotationalSteady
open Set Filter
open scoped Topology
noncomputable section

/-- From the actual two radial/tangential scalar equations of (45.2).
The curvature term uses the genuine second derivative of the radius scale.
No nonzero assumption on f' is used. -/
theorem quotient_zero {f u : ℝ→ℝ} {r : ℝ} (hp : 0<f r)
    (hf : DifferentiableAt ℝ f r)
    (hu' : DifferentiableAt ℝ (deriv u) r)
    (Hrad : -(deriv (deriv f) r)/f r+deriv (deriv u) r=0)
    (Hang : -(deriv (deriv f) r)/f r+deriv u r*deriv f r/f r=0) :
    HasDerivAt (fun x=>deriv u x/f x) 0 r := by
  have H := hu'.hasDerivAt.div hf.hasDerivAt hp.ne'
  convert H using 1
  have Hdiff : deriv (deriv u) r=deriv u r*deriv f r/f r := by linarith
  rw [Hdiff]
  field_simp [hp.ne']; ring

/-- Integration on an arbitrary connected open positive radial interval;
the equation holds on all of it, not only at regular points of f. -/
theorem potential_linear_scale {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (f u : ℝ→ℝ) (hp : ∀ r∈s,0<f r)
    (hf : DifferentiableOn ℝ f s) (hu' : DifferentiableOn ℝ (deriv u) s)
    (Hrad : ∀ r∈s,-(deriv (deriv f) r)/f r+deriv (deriv u) r=0)
    (Hang : ∀ r∈s,-(deriv (deriv f) r)/f r+deriv u r*deriv f r/f r=0) :
    ∃ C : ℝ,∀ r∈s,deriv u r=C*f r := by
  have HD (r : ℝ) (hr : r∈s) := quotient_zero (hp r hr)
    ((hf r hr).differentiableAt (hs.mem_nhds hr))
    ((hu' r hr).differentiableAt (hs.mem_nhds hr)) (Hrad r hr) (Hang r hr)
  obtain ⟨C,hC⟩ := hs.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (f := fun x=>deriv u x/f x)
    (fun r hr=>(HD r hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>(HD r hr).deriv)
  exact ⟨C,fun r hr=>(div_eq_iff (hp r hr).ne').mp (hC r hr)⟩

/-- The scale flux derivative vanishes. The only division cleared is
the positive scale f, and this explicitly permits stationary f'. -/
theorem scale_flux_zero {f u : ℝ→ℝ} {r C : ℝ}
    (hp : 0<f r) (hf : DifferentiableAt ℝ f r)
    (hf' : DifferentiableAt ℝ (deriv f) r)
    (Hpot : deriv u r=C*f r)
    (Hang : -(deriv (deriv f) r)/f r+deriv u r*deriv f r/f r=0) :
    HasDerivAt (fun x=>deriv f x-(C/2)*(f x)^2) 0 r := by
  have Hf := hf'.hasDerivAt.sub ((hf.hasDerivAt.pow 2).const_mul (C/2))
  convert Hf using 1
  rw [Hpot] at Hang
  have Hb : -(deriv (deriv f) r)+C*f r*deriv f r=0 := by
    have HH := congrArg (fun z : ℝ=>z*f r) Hang
    change (-(deriv (deriv f) r)/f r+C*f r*deriv f r/f r)*f r=0*f r at HH
    rw [add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne',zero_mul] at HH
    exact HH
  nlinarith [Hb]

/-- The pole limits in (45.1), supplied by smooth attachment at rho=0,
select the actual integration constant. Both are one-sided, no assumption
about an arbitrary extension across the pole. A nontrivial interior
interval having zero in its closure is precisely the source radial domain. -/
theorem pole_normalizes_flux {s : Set ℝ} (h0 : 0∈closure s)
    {f : ℝ→ℝ} {C B : ℝ}
    (hf0 : Tendsto f (𝓝[s] 0) (𝓝 0))
    (hf1 : Tendsto (deriv f) (𝓝[s] 0) (𝓝 1))
    (HB : ∀ r∈s,deriv f r-(C/2)*(f r)^2=B) : B=1 := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp h0
  have HX : Tendsto (fun r=>deriv f r-(C/2)*(f r)^2) (𝓝[s] 0) (𝓝 1) := by
    simpa using hf1.sub (tendsto_const_nhds.mul (hf0.pow 2) :
      Tendsto (fun r=>C/2*(f r)^2) (𝓝[s] 0) (𝓝 (C/2*0^2)))
  have HE : (fun r=>deriv f r-(C/2)*(f r)^2) =ᶠ[𝓝[s] 0] (fun _=>B) :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun r hr=>HB r hr)
  exact tendsto_nhds_unique tendsto_const_nhds (HX.congr' HE)

/-- Math Workspace anchor: h-2406ed6c76b91b84
Ex45.1: integrate precisely the source equations (45.2) with genuine
derivatives on any open connected radial interval abutting a smooth
pole. Positive f may have arbitrary stationary points; the one-sided
pole data are explicit. The formulas apply to the entire non-pole
domain and retain the source initial data by inclusion as conclusions.
The global geometric connection/curvature equations are the prior
textbook formulas, not claimed proved here. -/
theorem rotational_steady_first_integrals {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (h0 : 0∈closure s) (f u : ℝ→ℝ)
    (hp : ∀ r∈s,0<f r)
    (hf : DifferentiableOn ℝ f s) (hf' : DifferentiableOn ℝ (deriv f) s)
    (_hu : DifferentiableOn ℝ u s) (hu' : DifferentiableOn ℝ (deriv u) s)
    (fzero : f 0=0)
    (hf0 : Tendsto f (𝓝[s] 0) (𝓝 0))
    (hf1 : Tendsto (deriv f) (𝓝[s] 0) (𝓝 1))
    (Hrad : ∀ r∈s,-(deriv (deriv f) r)/f r+deriv (deriv u) r=0)
    (Hang : ∀ r∈s,-(deriv (deriv f) r)/f r+deriv u r*deriv f r/f r=0) :
    ∃ C : ℝ,f 0=0 ∧ ∀ r∈s,deriv f r=1+(C/2)*(f r)^2 ∧ deriv u r=C*f r := by
  obtain ⟨C,hC⟩ := potential_linear_scale hs hc f u hp hf hu' Hrad Hang
  have HD (r : ℝ) (hr : r∈s) := scale_flux_zero (hp r hr)
    ((hf r hr).differentiableAt (hs.mem_nhds hr))
    ((hf' r hr).differentiableAt (hs.mem_nhds hr)) (hC r hr) (Hang r hr)
  obtain ⟨B,hB⟩ := hs.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (f := fun x=>deriv f x-(C/2)*(f x)^2)
    (fun r hr=>(HD r hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>(HD r hr).deriv)
  have HB := pole_normalizes_flux h0 hf0 hf1 hB
  exact ⟨C,fzero,fun r hr=>⟨by have H := hB r hr; rw [HB] at H; linarith,hC r hr⟩⟩

end
end MathLibrary.DifferentialGeometry.RotationalSteady
