import MathLibrary.ComplexAnalysis.NormalizedDiskExtremal

namespace MathLibrary.ComplexAnalysis
open Set Complex Filter Metric
open scoped Topology

/-- Math Workspace anchor: h-064b93fecd412f74 -/
noncomputable def normalizedConformalRadius (F : ℂ→ℂ) (a : ℂ) : ℝ := (‖deriv F a‖)⁻¹

/-- Math Workspace anchor: h-064b93fecd412f74 -/
theorem normalized_conformal_radius_inverse_derivative {Ω : Set ℂ} {F G : ℂ→ℂ}
    {a : ℂ} {t : ℝ} (hΩ : IsOpen Ω) (ha : a∈Ω)
    (hFG : BiholomorphicBetween F G Ω (ball 0 1)) (hFa : F a=0)
    (ht : 0<t) (hFt : deriv F a=(t:ℂ)) :
    normalizedConformalRadius F a=t⁻¹ ∧ 0<normalizedConformalRadius F a ∧
      deriv G 0=(normalizedConformalRadius F a:ℂ) := by
  rcases hFG with ⟨_,_,hinv,hFd,hGd⟩
  have hGa : G 0=a := by rw [←hFa]; exact hinv.1 ha
  have hG0 := (hGd.differentiableAt (ball_mem_nhds _ zero_lt_one)).hasDerivAt
  have hF0 := (hFd.differentiableAt (hΩ.mem_nhds ha)).hasDerivAt
  have hF0' : HasDerivAt F (deriv F a) (G 0) := by rwa [hGa]
  have hcomp := hF0'.comp 0 hG0
  have heq : (fun z : ℂ=>z) =ᶠ[𝓝 0] F ∘ G := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
    exact (hinv.2 hw).symm
  have hone := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id (0:ℂ))
  have hr : normalizedConformalRadius F a=t⁻¹ := by
    simp [normalizedConformalRadius,hFt,Complex.norm_real,abs_of_pos ht]
  refine ⟨hr,by rw [hr]; exact inv_pos.mpr ht,?_⟩
  have htC : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  rw [hr,Complex.ofReal_inv]
  rw [hFt] at hone
  calc
    deriv G 0 = (t:ℂ)⁻¹*((t:ℂ)*deriv G 0) := by field_simp
    _ = (t:ℂ)⁻¹ := by rw [hone,mul_one]

/-- Math Workspace anchor: h-064b93fecd412f74 -/
theorem normalized_conformal_radius_independent {Ω : Set ℂ} {F G H K : ℂ→ℂ}
    {a : ℂ} {s t : ℝ} (hΩ : IsOpen Ω) (ha : a∈Ω)
    (hFG : BiholomorphicBetween F G Ω (ball 0 1))
    (hHK : BiholomorphicBetween H K Ω (ball 0 1))
    (hFa : F a=0) (hHa : H a=0) (hs : 0<s) (ht : 0<t)
    (hFs : deriv F a=(s:ℂ)) (hHt : deriv H a=(t:ℂ)) :
    normalizedConformalRadius F a=normalizedConformalRadius H a := by
  have h₁ := (normalized_biholomorphic_disk_extremal hΩ ha hFG hFa hs hFs
    hHK.2.2.2.1 hHK.1.mapsTo hHa).1
  have h₂ := (normalized_biholomorphic_disk_extremal hΩ ha hHK hHa ht hHt
    hFG.2.2.2.1 hFG.1.mapsTo hFa).1
  have hts : t≤s := by simpa [hHt,Complex.norm_real,abs_of_pos ht] using h₁
  have hst : s≤t := by simpa [hFs,Complex.norm_real,abs_of_pos hs] using h₂
  have he := le_antisymm hst hts
  rw [(normalized_conformal_radius_inverse_derivative hΩ ha hFG hFa hs hFs).1,
      (normalized_conformal_radius_inverse_derivative hΩ ha hHK hHa ht hHt).1, he]

end MathLibrary.ComplexAnalysis
