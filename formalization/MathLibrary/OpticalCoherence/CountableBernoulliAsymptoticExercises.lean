import MathLibrary.OpticalCoherence.CountableBernoulliLocalCLT

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-12fab45b56f23731。真实谱计数最大点质量与Bennett尺度。 -/
def bernoulliMaxIntegerMass {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ) : ℝ :=
    sSup (Set.range (bernoulliIntegerMass μ X))

/-- Math Workspace anchor: h-12fab45b56f23731。真实谱计数最大点质量与Bennett尺度。 -/
theorem bernoulli_integer_mass_le_one {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsProbabilityMeasure μ] (X:ℕ→Ω→ℝ) (m:ℤ) : bernoulliIntegerMass μ X m≤1 := by
  unfold bernoulliIntegerMass
  exact measureReal_le_one

/-- Math Workspace anchor: h-12fab45b56f23731。真实谱计数最大点质量与Bennett尺度。 -/
theorem bernoulli_scaled_max_mass_eq {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsProbabilityMeasure μ] (X:ℕ→Ω→ℝ) (d:ℝ) (hd:0<d) :
    sSup (Set.range (fun m:ℤ=>d*bernoulliIntegerMass μ X m))=
      d*bernoulliMaxIntegerMass μ X := by
  unfold bernoulliMaxIntegerMass
  let f:ℤ→ℝ:=bernoulliIntegerMass μ X
  let g:ℤ→ℝ:=fun m=>d*f m
  have hf:BddAbove (Set.range f):=⟨1,fun z ⟨m,hm⟩=>hm ▸ bernoulli_integer_mass_le_one μ X m⟩
  have hg:BddAbove (Set.range g):=⟨d,fun z ⟨m,hm⟩=>hm ▸ (by
    dsimp [g,f]; simpa using mul_le_mul_of_nonneg_left (bernoulli_integer_mass_le_one μ X m) hd.le)⟩
  change sSup (Set.range g)=d*sSup (Set.range f)
  apply le_antisymm
  · apply csSup_le (s:=Set.range g) ⟨g 0,⟨0,rfl⟩⟩
    intro z hz
    obtain ⟨m,rfl⟩:=hz
    exact mul_le_mul_of_nonneg_left (le_csSup hf ⟨m,rfl⟩) hd.le
  · rw [mul_comm]
    apply (le_div_iff₀ hd).mp
    apply csSup_le (s:=Set.range f) ⟨f 0,⟨0,rfl⟩⟩
    intro z hz
    obtain ⟨m,rfl⟩:=hz
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact le_csSup hg ⟨m,rfl⟩

/-- Math Workspace anchor: h-12fab45b56f23731。真实谱计数最大点质量与Bennett尺度。 -/
theorem gaussian_height_times_pi :
    Real.pi*(Real.sqrt (2*Real.pi))⁻¹=Real.sqrt (Real.pi/2) := by
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
variable (C:ℝ) (hb:∀ᶠ c:ℝ in atTop,
      |(∑' j,bernoulliSpectralVariance (p c) j)-(Real.pi⁻¹)^2*Real.log (2*c)|≤C)
include h hp hb

/-- Math Workspace anchor: h-12fab45b56f23731。真实谱计数最大点质量与Bennett尺度。 -/
theorem sinc_bernoulli_max_mass_scaled_log :
    Tendsto (fun c=>Real.sqrt (Real.log (2*c))*bernoulliMaxIntegerMass (μ c) (X c))
      atTop (𝓝 (Real.sqrt (Real.pi/2))) := by
  let D:ℝ→ℝ:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let d:ℝ→ℝ:=fun c=>Real.sqrt (D c)
  let L:ℝ→ℝ:=fun c=>Real.sqrt (Real.log (2*c))
  let M:ℝ→ℝ:=fun c=>bernoulliMaxIntegerMass (μ c) (X c)
  have hscale:=sinc_variance_asymptotic_consequences D C hb
  have hS:=bernoulli_maximum_scaled_mass μ X p h hp hscale.1
  have hdf:Tendsto d atTop atTop:=Real.tendsto_sqrt_atTop.comp hscale.1
  have hLf:Tendsto L atTop atTop:=Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp ((tendsto_const_mul_atTop_of_pos (show (0:ℝ)<2 by norm_num)).mpr tendsto_id))
  have hSM:Tendsto (fun c=>d c*M c) atTop (𝓝 ((Real.sqrt (2*Real.pi))⁻¹)):=by
    apply hS.congr'
    filter_upwards [hdf.eventually_ge_atTop 1] with c hc
    exact bernoulli_scaled_max_mass_eq (μ c) (X c) (d c) (by linarith)
  have hT:=(hSM.const_mul Real.pi).div hscale.2 (by norm_num : (1:ℝ)≠0)
  rw [div_one,gaussian_height_times_pi] at hT
  change Tendsto (fun c=>L c*M c) atTop _
  apply hT.congr'
  filter_upwards [hdf.eventually_ge_atTop 1,hLf.eventually_ge_atTop 1] with c hc hLc
  change Real.pi*(d c*M c)/(d c/(Real.pi⁻¹*L c))=L c*M c
  have hd:0<d c:=by linarith
  have hL:0<L c:=by linarith
  field_simp

/-- Math Workspace anchor: h-12fab45b56f23731。真实谱计数最大点质量与Bennett尺度。 -/
theorem sinc_bernoulli_source_ex342 :
    Tendsto (fun c=>bernoulliMaxIntegerMass (μ c) (X c)/
      (Real.sqrt (Real.pi/2)/Real.sqrt (Real.log (2*c)))) atTop (𝓝 1) := by
  have hH:0<Real.sqrt (Real.pi/2):=Real.sqrt_pos.mpr (by positivity)
  have hT:=(sinc_bernoulli_max_mass_scaled_log μ X p h hp C hb).div_const (Real.sqrt (Real.pi/2))
  rw [div_self (ne_of_gt hH)] at hT
  apply hT.congr'
  filter_upwards [] with c
  rw [div_div_eq_mul_div,mul_comm]
end Family

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem real_second_nonnegative_on_nonnegative
    (F F1 F2:ℝ→ℝ) (hF:∀ t,0≤t→HasDerivAt F (F1 t) t)
    (hF1:∀ t,0≤t→HasDerivAt F1 (F2 t) t)
    (hF0:F 0=0) (hF10:F1 0=0) (hn:∀ t,0≤t→0≤F2 t)
    (s:ℝ) (hs:0≤s) : 0≤F s := by
  have hdf:DifferentiableOn ℝ F (Ici 0):=fun x hx=>(hF x hx).differentiableAt.differentiableWithinAt
  have hdf1:DifferentiableOn ℝ F1 (Ici 0):=fun x hx=>(hF1 x hx).differentiableAt.differentiableWithinAt
  have hm1:MonotoneOn F1 (Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hdf1.continuousOn (hdf1.mono interior_subset)
    intro x hx
    rw [(hF1 x (interior_subset hx)).deriv]
    exact hn x (interior_subset hx)
  have hnonneg(t:ℝ) (ht:0≤t):0≤F1 t:=by
    rw [←hF10]
    exact hm1 (show (0:ℝ)∈Ici 0 by simp) ht ht
  have hm:MonotoneOn F (Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hdf.continuousOn (hdf.mono interior_subset)
    intro x hx
    rw [(hF x (interior_subset hx)).deriv]
    exact hnonneg x (interior_subset hx)
  rw [←hF0]
  exact hm (show (0:ℝ)∈Ici 0 by simp) hs hs

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem bennett_rate_deriv (x:ℝ) (hx:0≤x) : HasDerivAt bennettRate (Real.log (1+x)) x := by
  have hne:1+x≠0:=by linarith
  have h1:HasDerivAt (fun x:ℝ=>1+x) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
  have hlog:HasDerivAt (fun x:ℝ=>Real.log (1+x)) (1+x)⁻¹ x:=by
    simpa using (Real.hasDerivAt_log hne).comp x h1
  unfold bennettRate
  convert (h1.mul hlog).sub (hasDerivAt_id x) using 1
  field_simp
  ring_nf

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem bennett_rate_taylor_remainder (x:ℝ) (hx:0≤x) :
    0≤bennettRate x-(x^2/2-x^3/6) ∧
    bennettRate x-(x^2/2-x^3/6)≤x^4/12 := by
  let A:ℝ→ℝ:=fun t=>bennettRate t-(t^2/2-t^3/6)
  let A1:ℝ→ℝ:=fun t=>Real.log (1+t)-t+t^2/2
  let A2:ℝ→ℝ:=fun t=>t^2/(1+t)
  have hA(t:ℝ) (ht:0≤t):HasDerivAt A (A1 t) t:=by
    have hf:=bennett_rate_deriv t ht
    have h2:=((hasDerivAt_id t).pow 2).div_const 2
    have h3:=((hasDerivAt_id t).pow 3).div_const 6
    unfold A A1
    convert hf.sub (h2.sub h3) using 1
    simp only [id_eq]
    ring_nf
  have hA1(t:ℝ) (ht:0≤t):HasDerivAt A1 (A2 t) t:=by
    have hne:1+t≠0:=by linarith
    have h1:HasDerivAt (fun x:ℝ=>1+x) 1 t:=by simpa using (hasDerivAt_id t).const_add 1
    have hlog:HasDerivAt (fun x:ℝ=>Real.log (1+x)) (1+t)⁻¹ t:=by
      simpa using (Real.hasDerivAt_log hne).comp t h1
    have h2:=((hasDerivAt_id t).pow 2).div_const 2
    unfold A1 A2
    convert (hlog.sub (hasDerivAt_id t)).add h2 using 1
    simp only [id_eq]
    field_simp
    ring_nf
  have hAz:A 0=0:=by simp [A,bennettRate]
  have hA1z:A1 0=0:=by simp [A1]
  have hA2(t:ℝ) (ht:0≤t):0≤A2 t:=by unfold A2;positivity
  have hA2le(t:ℝ) (ht:0≤t):A2 t≤t^2:=by
    unfold A2
    apply (div_le_iff₀ (show 0<1+t by linarith)).mpr
    nlinarith [mul_nonneg (sq_nonneg t) ht]
  constructor
  · exact real_second_nonnegative_on_nonnegative A A1 A2 hA hA1 hAz hA1z hA2 x hx
  · let B:ℝ→ℝ:=fun t=>t^4/12-A t
    let B1:ℝ→ℝ:=fun t=>t^3/3-A1 t
    let B2:ℝ→ℝ:=fun t=>t^2-A2 t
    have hB(t:ℝ) (ht:0≤t):HasDerivAt B (B1 t) t:=by
      unfold B B1
      convert (((hasDerivAt_id t).pow 4).div_const 12).sub (hA t ht) using 1
      simp only [id_eq]
      ring_nf
    have hB1(t:ℝ) (ht:0≤t):HasDerivAt B1 (B2 t) t:=by
      unfold B1 B2
      convert (((hasDerivAt_id t).pow 3).div_const 3).sub (hA1 t ht) using 1
      simp only [id_eq]
      ring_nf
    have hBz:B 0=0:=by simp [B,hAz]
    have hB1z:B1 0=0:=by simp [B1,hA1z]
    have hB2(t:ℝ) (ht:0≤t):0≤B2 t:=sub_nonneg.mpr (hA2le t ht)
    exact sub_nonneg.mp (real_second_nonnegative_on_nonnegative B B1 B2 hB hB1 hBz hB1z hB2 x hx)

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem bennett_cube_scale_error (D:ℝ) (hD:0<D) :
    0≤D*bennettRate (D^(2/3:ℝ)/D)-(D^(1/3:ℝ)/2-1/6) ∧
      D*bennettRate (D^(2/3:ℝ)/D)-(D^(1/3:ℝ)/2-1/6)≤D^(-1/3:ℝ)/12 := by
  let r:=D^(1/3:ℝ)
  have hr:0<r:=Real.rpow_pos_of_pos hD _
  have hr3:r^3=D:=by
    unfold r
    rw [←Real.rpow_natCast,←Real.rpow_mul hD.le]
    norm_num
  have hr2:r^2=D^(2/3:ℝ):=by
    unfold r
    rw [←Real.rpow_natCast,←Real.rpow_mul hD.le]
    congr 1
    norm_num
  have hri:D^(-1/3:ℝ)=r⁻¹:=by
    rw [show (-1/3:ℝ)=-(1/3) by ring_nf,Real.rpow_neg hD.le]
  have hx:D^(2/3:ℝ)/D=r⁻¹:=by
    rw [←hr2,←hr3]
    field_simp [ne_of_gt hr]
  have ht:=bennett_rate_taylor_remainder r⁻¹ (inv_nonneg.mpr hr.le)
  have hnon:=mul_nonneg hD.le ht.1
  have hle:=mul_le_mul_of_nonneg_left ht.2 hD.le
  have he:D*(bennettRate r⁻¹-((r⁻¹)^2/2-(r⁻¹)^3/6))=
     D*bennettRate r⁻¹-(r/2-1/6):=by
    rw [←hr3]
    field_simp [ne_of_gt hr]
  have he':D*((r⁻¹)^4/12)=r⁻¹/12:=by
    rw [←hr3]
    field_simp [ne_of_gt hr]
  rw [he] at hnon hle
  rw [he'] at hle
  rw [hx,hri]
  exact ⟨hnon,hle⟩

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem bennett_cube_scale_log_upper_rate :
    Tendsto (fun D:ℝ=>(Real.log 2-D*bennettRate (D^(2/3:ℝ)/D))/D^(1/3:ℝ)) atTop (𝓝 (-1/2)) := by
  let r:ℝ→ℝ:=fun D=>D^(1/3:ℝ)
  let K:=|Real.log 2+1/6|+1/12
  have hr:Tendsto r atTop atTop:=tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)
  have hi:Tendsto (fun D=>(r D)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hr
  have hK:Tendsto (fun D=>K/r D) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ hK
  filter_upwards [eventually_ge_atTop (1:ℝ),hr.eventually_ge_atTop 1] with D hD hrD
  have hDp:0<D:=by linarith
  have hrp:0<r D:=by linarith
  have hri:D^(-1/3:ℝ)=(r D)⁻¹:=by
    unfold r
    rw [show (-1/3:ℝ)=-(1/3) by ring_nf,Real.rpow_neg hDp.le]
  obtain ⟨hl,hu⟩:=bennett_cube_scale_error D hDp
  rw [hri] at hu
  change |(Real.log 2-D*bennettRate (D^(2/3:ℝ)/D))/r D-(-1/2)|≤K/r D
  rw [show (Real.log 2-D*bennettRate (D^(2/3:ℝ)/D))/r D-(-1/2)=
    (Real.log 2-D*bennettRate (D^(2/3:ℝ)/D)+r D/2)/r D by field_simp;ring_nf]
  rw [abs_div,abs_of_pos hrp]
  apply (div_le_div_iff_of_pos_right hrp).mpr
  have hinv:(r D)⁻¹≤1:=by
    rw [inv_le_comm₀ hrp zero_lt_one]
    simpa using hrD
  unfold K
  change 0≤D*bennettRate (D^(2/3:ℝ)/D)-(r D/2-1/6) at hl
  change D*bennettRate (D^(2/3:ℝ)/D)-(r D/2-1/6)≤(r D)⁻¹/12 at hu
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.log 2+1/6), neg_abs_le (Real.log 2+1/6)]

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem bennett_cube_scale_moderate_exponents (D:ℝ) (hD:0<D) :
    D^(2/3:ℝ)/Real.sqrt D=D^(1/6:ℝ) ∧
      (D^(2/3:ℝ)/Real.sqrt D)/Real.sqrt D=D^(-1/3:ℝ) := by
  have ha:D^(2/3:ℝ)/Real.sqrt D=D^(1/6:ℝ):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub hD]
    congr 1
    norm_num
  refine ⟨ha,?_⟩
  rw [ha,Real.sqrt_eq_rpow,←Real.rpow_sub hD]
  congr 1
  norm_num

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem bennett_cube_scale_is_moderate :
    Tendsto (fun D:ℝ=>D^(2/3:ℝ)/Real.sqrt D) atTop atTop ∧
      Tendsto (fun D:ℝ=>(D^(2/3:ℝ)/Real.sqrt D)/Real.sqrt D) atTop (𝓝 0) := by
  constructor
  · apply (tendsto_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
    exact (bennett_cube_scale_moderate_exponents D (by linarith)).1.symm
  · apply (tendsto_rpow_neg_atTop (show (0:ℝ)<1/3 by norm_num)).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
    simpa only [neg_div] using (bennett_cube_scale_moderate_exponents D (by linarith)).2.symm

/-- Math Workspace anchor: h-f734f56915fc5156。真实谱计数最大点质量与Bennett尺度。 -/
theorem bennett_rate_source_ex343 :
    (∀ x:ℝ,0≤x→0≤bennettRate x-(x^2/2-x^3/6) ∧
      bennettRate x-(x^2/2-x^3/6)≤x^4/12) ∧
    (∀ D:ℝ,0<D→0≤D*bennettRate (D^(2/3:ℝ)/D)-(D^(1/3:ℝ)/2-1/6) ∧
      D*bennettRate (D^(2/3:ℝ)/D)-(D^(1/3:ℝ)/2-1/6)≤D^(-1/3:ℝ)/12) ∧
    Tendsto (fun D:ℝ=>(Real.log 2-D*bennettRate (D^(2/3:ℝ)/D))/D^(1/3:ℝ)) atTop (𝓝 (-1/2)) ∧
    Tendsto (fun D:ℝ=>D^(2/3:ℝ)/Real.sqrt D) atTop atTop ∧
    Tendsto (fun D:ℝ=>(D^(2/3:ℝ)/Real.sqrt D)/Real.sqrt D) atTop (𝓝 0) :=
  ⟨bennett_rate_taylor_remainder,bennett_cube_scale_error,bennett_cube_scale_log_upper_rate,bennett_cube_scale_is_moderate⟩

end MathLibrary.OpticalCoherence
