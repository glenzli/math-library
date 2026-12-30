import MathLibrary.ComplexAnalysis.SimplyConnectedAndBiholomorphic
import MathLibrary.ComplexAnalysis.MaximumModulusAndSchwarz

namespace MathLibrary.ComplexAnalysis
open Set Complex Filter Metric
open scoped Topology

/-- Math Workspace anchor: h-b2ef2dadcfd946be -/
theorem normalized_biholomorphic_disk_extremal {Ω : Set ℂ} {F G H : ℂ→ℂ} {a : ℂ} {t : ℝ}
    (hΩ : IsOpen Ω) (ha : a∈Ω) (hFG : BiholomorphicBetween F G Ω (ball 0 1))
    (hFa : F a=0) (ht : 0<t) (hFt : deriv F a=(t:ℂ))
    (hH : DifferentiableOn ℂ H Ω) (hmap : MapsTo H Ω (ball 0 1)) (hHa : H a=0) :
    ‖deriv H a‖≤t ∧
      (‖deriv H a‖=t ↔ ∃ l : ℂ, ‖l‖=1 ∧ EqOn H (fun z=>l*F z) Ω) := by
  rcases hFG with ⟨hbij,hGmaps,hinv,hFd,hGd⟩
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hGa : G 0=a := by rw [←hFa]; exact hinv.1 ha
  have hG0 := (hGd.differentiableAt (ball_mem_nhds _ zero_lt_one)).hasDerivAt
  have hF0 := (hFd.differentiableAt (hΩ.mem_nhds ha)).hasDerivAt
  have hF0' : HasDerivAt F (deriv F a) (G 0) := by rwa [hGa]
  have hcomp := hF0'.comp 0 hG0
  have heq : (fun z : ℂ=>z) =ᶠ[𝓝 0] F ∘ G := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
    exact (hinv.2 hw).symm
  have hone := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id (0:ℂ))
  have hnorm : t*‖deriv G 0‖=1 := by
    have he := congrArg norm hone
    simpa [norm_mul,hFt,Complex.norm_real,abs_of_pos ht] using he
  let A := H ∘ G
  have hAd : DifferentiableOn ℂ A (ball 0 1) := hH.comp hGd hGmaps
  have hAm : MapsTo A (ball 0 1) (ball 0 1) := hmap.comp hGmaps
  have hA0 : A 0=0 := by simp [A,hGa,hHa]
  have hH0 := (hH.differentiableAt (hΩ.mem_nhds ha)).hasDerivAt
  have hH0' : HasDerivAt H (deriv H a) (G 0) := by rwa [hGa]
  have hAder : deriv A 0 = deriv H a * deriv G 0 := (hH0'.comp 0 hG0).deriv
  have hAs := (schwarz_unit_bounds hAd hAm hA0).2
  have hscale : t*‖deriv A 0‖=‖deriv H a‖ := by
    rw [hAder,norm_mul,←mul_assoc,mul_comm t ‖deriv H a‖,mul_assoc,hnorm,mul_one]
  have hbound : ‖deriv H a‖≤t := by
    rw [←hscale]
    simpa using mul_le_mul_of_nonneg_left hAs ht.le
  refine ⟨hbound,?_⟩
  constructor
  · intro hEq
    have hAeq : ‖deriv A 0‖=1 := by
      rw [hEq] at hscale
      nlinarith
    obtain ⟨l,hl,hrot⟩ := schwarz_unit_rigidity hAd hAm hA0 (.inr hAeq)
    refine ⟨l,hl,?_⟩
    intro z hz
    have hh := hrot (hbij.mapsTo hz)
    change H (G (F z)) = l*F z at hh
    rwa [hinv.1 hz] at hh
  · rintro ⟨l,hl,hrot⟩
    have he : H =ᶠ[𝓝 a] fun z=>l*F z := by
      filter_upwards [hΩ.mem_nhds ha] with z hz
      exact hrot hz
    rw [he.deriv_eq,(hF0.const_mul l).deriv,norm_mul,hl,one_mul,hFt,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

end MathLibrary.ComplexAnalysis
