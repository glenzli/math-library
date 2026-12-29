import MathLibrary.OpticalCoherence.CountableBernoulliLocalEdgeworth

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
def tiltedSpectrumParameter (p:ℕ→ℝ) (hl:∀j,0≤p j) (hu:∀j,p j≤1) (s:ℝ) (j:ℕ) : I :=
  ⟨bernoulliTiltProb (p j) s,bernoulli_tilt_prob_nonneg _ _ (hl j) (hu j),
    bernoulli_tilt_prob_le_one _ _ (hl j) (hu j)⟩

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem tilted_spectrum_summable (p:ℕ→ℝ) (hl:∀j,0≤p j) (hu:∀j,p j≤1)
    (hp:Summable p) (s:ℝ) :
    Summable (fun j=>bernoulliTiltProb (p j) s) := by
  apply Summable.of_nonneg_of_le (fun j=>bernoulli_tilt_prob_nonneg _ _ (hl j) (hu j)) _ (hp.mul_left (Real.exp (2*|s|)))
  intro j
  exact bernoulli_tilt_prob_compact_bound _ _ _ (hl j) (hu j) (abs_nonneg _)
    (neg_abs_le _) (le_abs_self _)

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem tilted_spectrum_family (p:ℕ→ℝ) (hl:∀j,0≤p j) (hu:∀j,p j≤1) (s:ℝ) :
    IndependentBernoulliSpectrum (spectralBernoulliProduct (tiltedSpectrumParameter p hl hu s))
      spectralBernoulliCoordinate (fun j=>bernoulliTiltProb (p j) s) :=
  spectral_bernoulli_actual_family _

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_tilted_pgf_factor (l s:ℝ) (hl:0≤l) (hu:l≤1) (z:ℂ) :
    1+((Real.exp s:ℂ)*z-1)*(l:ℂ)=
      (bernoulliCumulantFactor l s:ℂ)*(1+(z-1)*(bernoulliTiltProb l s:ℂ)) := by
  have hd:0<bernoulliCumulantFactor l s:=bernoulli_cumulant_factor_pos _ _ hl hu
  unfold bernoulliTiltProb
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hd)]
  unfold bernoulliCumulantFactor
  push_cast
  ring_nf

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_tilted_actual_pgf (hp:Summable p) (s:ℝ) (z:ℂ) :
    bernoulliSpectralPGF μ X ((Real.exp s:ℂ)*z)=
      (Real.exp (bernoulliCumulantSeries p s):ℂ)*
      bernoulliSpectralPGF (spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s))
        spectralBernoulliCoordinate z := by
  let q:=fun j=>bernoulliTiltProb (p j) s
  let ν:=spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s)
  have hq:IndependentBernoulliSpectrum ν spectralBernoulliCoordinate q:=tilted_spectrum_family p h.p_nonneg h.p_le_one s
  have hqs:Summable q:=tilted_spectrum_summable p h.p_nonneg h.p_le_one hp s
  have hF:=bernoulli_partial_pgf_tendsto h hp ((Real.exp s:ℂ)*z)
  simp_rw [bernoulli_partial_pgf h] at hF
  have hQ:=bernoulli_partial_pgf_tendsto hq hqs z
  simp_rw [bernoulli_partial_pgf hq] at hQ
  have hreal:Tendsto (fun J=>∏ j∈Finset.range J,bernoulliCumulantFactor (p j) s) atTop
       (𝓝 (Real.exp (bernoulliCumulantSeries p s))) :=
    (Real.hasProd_of_hasSum_log (fun j=>bernoulli_cumulant_factor_pos (p j) s (h.p_nonneg j) (h.p_le_one j))
      (bernoulli_factor_log_summable p hp s).hasSum).tendsto_prod_nat
  have hrealc: Tendsto (fun J=>((∏ j∈Finset.range J,bernoulliCumulantFactor (p j) s:ℝ):ℂ)) atTop
       (𝓝 ((Real.exp (bernoulliCumulantSeries p s):ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hreal
  have hmul:=hrealc.mul hQ
  apply tendsto_nhds_unique hF
  apply hmul.congr
  intro J
  change ((∏ j∈Finset.range J,bernoulliCumulantFactor (p j) s:ℝ):ℂ)*
    (∏ j∈Finset.range J,(1+(z-1)*(q j:ℂ)))=_
  push_cast
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simpa only [Complex.ofReal_exp,q] using (bernoulli_tilted_pgf_factor (p j) s (h.p_nonneg j) (h.p_le_one j) z).symm

end Actual

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem complex_power_series_of_hasSum (c:ℕ→ℂ) (F:ℂ→ℂ)
    (hs:∀z,HasSum (fun m=>c m*z^m) (F z)) :
    HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ c) 0 ∞ := by
  let S:=FormalMultilinearSeries.ofScalars ℂ c
  have hrad:S.radius=∞:=by
    apply S.radius_eq_top_of_summable_norm
    intro r
    have hsr:Summable (fun m=>‖c m*((r:ℝ):ℂ)^m‖):=(hs ((r:ℝ):ℂ)).summable.norm
    convert hsr using 1
    funext m
    change ‖S m‖*(r:ℝ)^m=‖c m*((r:ℝ):ℂ)^m‖
    rw [norm_mul,norm_pow]
    have he:‖((r:ℝ):ℂ)‖=(r:ℝ):=by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_of_nonneg (NNReal.coe_nonneg r)
    rw [he]
    exact congrArg (fun x:ℝ=>x*(r:ℝ)^m) (FormalMultilinearSeries.ofScalars_norm ℂ c m)
  refine ⟨by rw [hrad],by simp,?_⟩
  intro y hy
  rw [zero_add]
  simpa [S,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using hs y

section Actual2
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_tilted_actual_mass (hp:Summable p) (s:ℝ) (m:ℕ) :
    bernoulliSpectralMass μ X m=
      Real.exp (bernoulliCumulantSeries p s-s*(m:ℝ))*
      bernoulliSpectralMass (spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s))
        spectralBernoulliCoordinate m := by
  let q:=fun j=>bernoulliTiltProb (p j) s
  let ν:=spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s)
  let K:=bernoulliCumulantSeries p s
  let F:=fun z=>bernoulliSpectralPGF μ X ((Real.exp s:ℂ)*z)
  let c:=fun n:ℕ=>(bernoulliSpectralMass μ X n:ℂ)*(Real.exp s:ℂ)^n
  let c':=fun n:ℕ=>(Real.exp K:ℂ)*(bernoulliSpectralMass ν spectralBernoulliCoordinate n:ℂ)
  have hq:IndependentBernoulliSpectrum ν spectralBernoulliCoordinate q:=tilted_spectrum_family p h.p_nonneg h.p_le_one s
  have hqs:Summable q:=tilted_spectrum_summable p h.p_nonneg h.p_le_one hp s
  have hs:∀z,HasSum (fun n=>c n*z^n) (F z):=by
    intro z
    have hh:=bernoulli_spectral_pgf_hasSum h hp ((Real.exp s:ℂ)*z)
    simp_rw [mul_pow,←mul_assoc] at hh
    exact hh
  have hs':∀z,HasSum (fun n=>c' n*z^n) (F z):=by
    intro z
    have hh:=(bernoulli_spectral_pgf_hasSum hq hqs z).mul_left (Real.exp K:ℂ)
    simp_rw [←mul_assoc] at hh
    unfold F
    rw [bernoulli_tilted_actual_pgf h hp]
    exact hh
  have he:=(complex_power_series_of_hasSum c F hs).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (complex_power_series_of_hasSum c' F hs').hasFPowerSeriesAt
  have hval:=congrArg (fun S:FormalMultilinearSeries ℂ ℂ ℂ=>S m (fun _=>(1:ℂ))) he
  have hcoef:c m=c' m:=by simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hval
  unfold c c' at hcoef
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_mul] at hcoef
  have hr:=Complex.ofReal_injective hcoef
  rw [←Real.exp_nat_mul] at hr
  have hex:Real.exp (s*(m:ℝ))≠0:=(Real.exp_pos _).ne'
  rw [mul_comm (m:ℝ) s] at hr
  apply (eq_div_iff hex).mpr at hr
  rw [Real.exp_sub]
  change _=(Real.exp K/Real.exp (s*(m:ℝ)))*_
  rw [div_mul_eq_mul_div]
  exact hr


/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_tilted_integer_mass (hp:Summable p) (s:ℝ) (m:ℤ) :
    bernoulliIntegerMass μ X m=
      Real.exp (bernoulliCumulantSeries p s-s*(m:ℝ))*
      bernoulliIntegerMass (spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s))
        spectralBernoulliCoordinate m := by
  let ν:=spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s)
  have hq:=tilted_spectrum_family p h.p_nonneg h.p_le_one s
  have hqs:=tilted_spectrum_summable p h.p_nonneg h.p_le_one hp s
  by_cases hm:0≤m
  · let n:=m.toNat
    have he:(n:ℤ)=m:=Int.toNat_of_nonneg hm
    rw [←he,bernoulli_integer_mass_nat h hp,bernoulli_integer_mass_nat hq hqs]
    push_cast
    exact bernoulli_tilted_actual_mass h hp s n
  · rw [bernoulli_integer_mass_negative _ (lt_of_not_ge hm),bernoulli_integer_mass_negative _ (lt_of_not_ge hm),mul_zero]

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
def bernoulliActualCountTilt (μ:Measure Ω) (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (s:ℝ) : Measure ℕ :=
  (bernoulliSpectralLaw μ X).tilted (fun n=>s*((n:ℝ)-(∑' j,p j)))

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_actual_count_tilt_law (hp:Summable p) (s:ℝ) :
    bernoulliActualCountTilt μ X p s=
      bernoulliSpectralLaw (spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s))
        spectralBernoulliCoordinate := by
  let ν:=bernoulliSpectralLaw μ X
  let S:=∑' j,p j
  let K:=bernoulliCumulantSeries p s
  let η:=spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s)
  let L:=bernoulliSpectralLaw η spectralBernoulliCoordinate
  have hq:=tilted_spectrum_family p h.p_nonneg h.p_le_one s
  have hqs:=tilted_spectrum_summable p h.p_nonneg h.p_le_one hp s
  haveI hν:IsProbabilityMeasure ν:=μ.isProbabilityMeasure_map (bernoulli_total_nat_aemeasurable h hp)
  haveI hL:IsProbabilityMeasure L:=η.isProbabilityMeasure_map (bernoulli_total_nat_aemeasurable hq hqs)
  let f:=fun n:ℕ=>s*((n:ℝ)-S)
  have hf:Integrable (fun n:ℕ=>Real.exp (f n)) ν:=by
    apply (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (bernoulli_total_nat_aemeasurable h hp)).mpr
    exact bernoulli_centered_exp_integrable h hp s
  have hm:(∫ n:ℕ,Real.exp (f n) ∂ν)=Real.exp (K-s*S):=by
    unfold ν
    rw [bernoulliSpectralLaw,integral_map (bernoulli_total_nat_aemeasurable h hp) (measurable_of_countable _).aestronglyMeasurable]
    change (∫ ω,Real.exp (s*((bernoulliSpectralTotalNat X ω:ℝ)-S)) ∂μ)=_
    have he:(fun ω=>Real.exp (s*((bernoulliSpectralTotalNat X ω:ℝ)-S)))=
        fun ω=>Real.exp (-s*S)*Real.exp (s*(bernoulliSpectralTotalNat X ω:ℝ)):=by
      funext ω;rw [←Real.exp_add];congr 1;ring_nf
    rw [he,integral_const_mul,bernoulli_actual_mgf_eq_exp_series h hp s,←Real.exp_add]
    unfold K;congr 1;ring_nf
  haveI hT:IsProbabilityMeasure (ν.tilted f):=isProbabilityMeasure_tilted hf
  change ν.tilted f=L
  apply Measure.ext_of_singleton
  intro m
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [tilted_apply_eq_ofReal_integral' f (measurableSet_singleton m),hm,integral_singleton]
  rw [smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  have hmass:=bernoulli_tilted_actual_mass h hp s m
  change ν.real {m}=Real.exp (K-s*(m:ℝ))*L.real {m} at hmass
  change ν.real {m}*(Real.exp (f m)/Real.exp (K-s*S))=L.real {m}
  rw [hmass,←Real.exp_sub]
  unfold f
  rw [mul_comm (Real.exp (K-s*(m:ℝ))),mul_assoc,←Real.exp_add]
  have he:K-s*(m:ℝ)+(s*((m:ℝ)-S)-(K-s*S))=0:=by ring_nf
  rw [he,Real.exp_zero,mul_one]

end Actual2

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
def bernoulliSaddleRate {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (s:ℝ) (m:ℤ) : ℝ :=
  s*((m:ℝ)-(∑' j,p j))-bernoulliActualCenteredCumulant μ X p s

section Actual3
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_saddle_rate_eq (hp:Summable p) (s:ℝ) (m:ℤ) :
    bernoulliSaddleRate μ X p s m=s*(m:ℝ)-bernoulliCumulantSeries p s := by
  unfold bernoulliSaddleRate
  rw [bernoulli_actual_centered_cumulant_eq h hp]
  ring_nf

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_saddle_matching_unique (hp:Summable p) (m:ℤ)
    (hD:0<(∑' j,bernoulliSpectralVariance p j)) (s t:ℝ)
    (hs:deriv (bernoulliActualCenteredCumulant μ X p) s=(m:ℝ)-(∑' j,p j))
    (ht:deriv (bernoulliActualCenteredCumulant μ X p) t=(m:ℝ)-(∑' j,p j)) :
    s=t := by
  have hd:deriv (bernoulliActualCenteredCumulant μ X p)=
      fun s=>bernoulliTiltSeries1 p s-(∑' j,p j):=by
    funext u;exact (bernoulli_centered_cumulant_hasDerivAt h hp u).deriv
  have hmono:StrictMono (deriv (bernoulliActualCenteredCumulant μ X p)):=by
    rw [hd]
    apply strictMono_of_deriv_pos
    intro u
    rw [(bernoulli_centered_cumulant_first_hasDerivAt h hp u).deriv]
    exact (mul_pos (Real.exp_pos _) hD).trans_le
      (bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one u).1
  exact hmono.injective (hs.trans ht.symm)


/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_saddle_rate_legendre (hp:Summable p) (m:ℤ) (s:ℝ)
    (hs:deriv (bernoulliActualCenteredCumulant μ X p) s=(m:ℝ)-(∑' j,p j)) :
    sSup (Set.range (fun t=>t*((m:ℝ)-(∑' j,p j))-bernoulliActualCenteredCumulant μ X p t))=
      bernoulliSaddleRate μ X p s m := by
  let G:=bernoulliActualCenteredCumulant μ X p
  let z:ℝ:=(m:ℝ)-(∑' j,p j)
  have hG(u:ℝ):HasDerivAt G (bernoulliTiltSeries1 p u-(∑' j,p j)) u:=
    bernoulli_centered_cumulant_hasDerivAt h hp u
  have hGd:deriv G=fun t=>bernoulliTiltSeries1 p t-(∑' j,p j):=by
    funext t;exact (hG t).deriv
  have hG2(u:ℝ):HasDerivAt (deriv G) (bernoulliTiltSeries2 p u) u:=by
    rw [hGd];exact bernoulli_centered_cumulant_first_hasDerivAt h hp u
  have hGdiff:Differentiable ℝ G:=fun u=>(hG u).differentiableAt
  have hG2diff:Differentiable ℝ (deriv G):=fun u=>(hG2 u).differentiableAt
  have hc:ConvexOn ℝ univ G:=by
    apply convexOn_of_deriv2_nonneg convex_univ hGdiff.continuous.continuousOn
      hGdiff.differentiableOn hG2diff.differentiableOn
    intro u _
    change 0≤deriv (deriv G) u
    rw [(hG2 u).deriv]
    exact (mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (bernoulli_spectral_variance_nonneg h))).trans
      (bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one u).1
  have hGs:HasDerivAt G z s:=by
    have hde:(bernoulliTiltSeries1 p s-(∑' j,p j))=z:=(hG s).deriv.symm.trans hs
    rw [←hde];exact hG s
  have hB:∀ t:ℝ,t*z-G t≤s*z-G s:=by
    intro t
    rcases lt_trichotomy s t with hst|he|hts
    · have hb:=hc.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hst hGs
      change z≤(t-s)⁻¹ • (G t-G s) at hb
      rw [smul_eq_mul,mul_comm,←div_eq_mul_inv] at hb
      exact (by nlinarith [(le_div_iff₀ (sub_pos.mpr hst)).mp hb])
    · rw [he]
    · have hb:=hc.slope_le_of_hasDerivAt (mem_univ t) (mem_univ s) hts hGs
      change (s-t)⁻¹ • (G s-G t)≤z at hb
      rw [smul_eq_mul,mul_comm,←div_eq_mul_inv] at hb
      exact (by nlinarith [(div_le_iff₀ (sub_pos.mpr hts)).mp hb])
  change sSup (Set.range (fun t=>t*z-G t))=s*z-G s
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro v ⟨t,rfl⟩
    exact hB t
  · have hbdd:BddAbove (Set.range (fun t=>t*z-G t)):=⟨s*z-G s,by
      rintro v ⟨t,rfl⟩;exact hB t⟩
    exact le_csSup hbdd ⟨s,rfl⟩

end Actual3

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
def saddleAbsoluteConstant (B:ℝ) : ℝ :=
  Real.sqrt (2*Real.pi)*((∫ t:ℝ,edgeworthErrorMajorant t)/(2*Real.pi))*Real.exp B+1

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem saddle_absolute_constant_pos (B:ℝ) : 0<saddleAbsoluteConstant B := by
  unfold saddleAbsoluteConstant
  have hI:0≤∫ t:ℝ,edgeworthErrorMajorant t:=integral_nonneg edgeworth_error_majorant_nonneg
  positivity

section Actual4
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_saddle_relative_error (hp:Summable p) (B:ℝ)
    (s:ℝ) (hs:|s|≤B) (m:ℤ)
    (hm:deriv (bernoulliActualCenteredCumulant μ X p) s=(m:ℝ)-(∑' j,p j))
    (hD:Real.exp B*(1000:ℝ)^8≤(∑' j,bernoulliSpectralVariance p j)) :
    |Real.sqrt (2*Real.pi*bernoulliTiltSeries2 p s)*
      Real.exp (bernoulliSaddleRate μ X p s m)*bernoulliIntegerMass μ X m-1|
      ≤saddleAbsoluteConstant B/(∑' j,bernoulliSpectralVariance p j) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let Dq:=bernoulliTiltSeries2 p s
  let d:=Real.sqrt Dq
  let H:=Real.sqrt (2*Real.pi)
  let a:=bernoulliSaddleRate μ X p s m
  let q:=fun j=>bernoulliTiltProb (p j) s
  let ν:=spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s)
  let Q:=bernoulliIntegerMass ν spectralBernoulliCoordinate m
  let M:ℝ:=(∫ t:ℝ,edgeworthErrorMajorant t)/(2*Real.pi)
  have hM:0≤M:=div_nonneg (integral_nonneg edgeworth_error_majorant_nonneg) (by positivity)
  have hDp:0<D:=(by positivity : 0<Real.exp B*(1000:ℝ)^8).trans_le hD
  have hq:IndependentBernoulliSpectrum ν spectralBernoulliCoordinate q:=tilted_spectrum_family p h.p_nonneg h.p_le_one s
  have hqs:Summable q:=tilted_spectrum_summable p h.p_nonneg h.p_le_one hp s
  have hqmean:(∑' j,q j)=(m:ℝ):=by
    have ht:deriv (bernoulliActualCenteredCumulant μ X p) s=
      bernoulliTiltSeries1 p s-(∑' j,p j):=(bernoulli_centered_cumulant_hasDerivAt h hp s).deriv
    rw [hm] at ht
    unfold bernoulliTiltSeries1 at ht
    unfold q; linarith
  have hDq:(∑' j,bernoulliSpectralVariance q j)=Dq:=rfl
  have hl:Real.exp (-B)*D≤Dq:=by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -B≤ -|s| by linarith)) hDp.le).trans ?_
    exact (bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one s).1
  have hqD:(1000:ℝ)^8≤Dq:=by
    calc
      _=Real.exp (-B)*(Real.exp B*1000^8):=by rw [←mul_assoc,←Real.exp_add];simp
      _≤Real.exp (-B)*D:=mul_le_mul_of_nonneg_left hD (Real.exp_nonneg _)
      _≤Dq:=hl
  have hqDp:0<Dq:=(by positivity : 0<(1000:ℝ)^8).trans_le hqD
  have hH:0<H:=by unfold H;positivity
  have hd:0<d:=Real.sqrt_pos.mpr hqDp
  have hE:=bernoulli_edgeworth_uniform_pointwise hq hqs m (hDq ▸ hqD)
  rw [hqmean,hDq,sub_self,zero_div] at hE
  have he:standardGaussianDensity 0=H⁻¹:=by unfold standardGaussianDensity H;norm_num
  rw [he] at hE
  have hh:hermiteThree 0=0:=by unfold hermiteThree;norm_num
  rw [hh,mul_zero,add_zero,mul_one] at hE
  have hEd:|d*Q-H⁻¹|≤M/Dq:=by
    exact hE.trans_eq (by unfold M;rw [div_mul_eq_div_div])
  have hE2:|H*(d*Q)-1|≤H*M/Dq:=by
    have he:H*(d*Q-H⁻¹)=H*(d*Q)-1:=by rw [mul_sub,mul_inv_cancel₀ (ne_of_gt hH)]
    rw [←he,abs_mul,abs_of_pos hH]
    exact (mul_le_mul_of_nonneg_left hEd hH.le).trans_eq (by ring_nf)
  have htrans:=bernoulli_tilted_integer_mass h hp s m
  have hrate:=bernoulli_saddle_rate_eq h hp s m
  have htrans':bernoulliIntegerMass μ X m=Real.exp (-a)*Q:=by
    rw [htrans]
    unfold a Q ν
    rw [hrate]
    congr 2
    ring_nf
  have hnorm:Real.sqrt (2*Real.pi*Dq)*Real.exp a*bernoulliIntegerMass μ X m=H*(d*Q):=by
    rw [htrans',Real.sqrt_mul (by positivity)]
    change H*d*Real.exp a*(Real.exp (-a)*Q)=H*(d*Q)
    rw [show H*d*Real.exp a*(Real.exp (-a)*Q)=H*(d*(Real.exp a*Real.exp (-a))*Q) by ring_nf,
      ←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hinv:1/Dq≤Real.exp B/D:=by
    apply (div_le_div_iff₀ hqDp hDp).mpr
    have hbl:=mul_le_mul_of_nonneg_left hl (Real.exp_nonneg B)
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hbl
    simpa using hbl
  change |Real.sqrt (2*Real.pi*Dq)*Real.exp a*bernoulliIntegerMass μ X m-1|≤_
  rw [hnorm]
  refine hE2.trans ?_
  calc
    H*M/Dq=H*M*(1/Dq):=by ring_nf
    _≤H*M*(Real.exp B/D):=mul_le_mul_of_nonneg_left hinv (mul_nonneg hH.le hM)
    _≤_:=by
      unfold saddleAbsoluteConstant
      change H*M*(Real.exp B/D)≤(H*M*Real.exp B+1)/D
      have he:H*M*(Real.exp B/D)=(H*M*Real.exp B)/D:=by ring_nf
      rw [he]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hDp.le


/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_source_saddle_pointwise (hp:Summable p) (B:ℝ)
    (s:ℝ) (hs:|s|≤B) (m:ℤ)
    (hm:deriv (bernoulliActualCenteredCumulant μ X p) s=(m:ℝ)-(∑' j,p j))
    (hD:Real.exp B*(1000:ℝ)^8≤(∑' j,bernoulliSpectralVariance p j)) :
    ∃ ε:ℝ,|ε|≤saddleAbsoluteConstant B/(∑' j,bernoulliSpectralVariance p j) ∧
      bernoulliIntegerMass μ X m=
        Real.exp (-bernoulliSaddleRate μ X p s m)/Real.sqrt (2*Real.pi*bernoulliTiltSeries2 p s)*(1+ε) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let Dq:=bernoulliTiltSeries2 p s
  let H:=Real.sqrt (2*Real.pi*Dq)
  let a:=bernoulliSaddleRate μ X p s m
  let P:=bernoulliIntegerMass μ X m
  have hDp:0<D:=(by positivity : 0<Real.exp B*(1000:ℝ)^8).trans_le hD
  have hqDp:0<Dq:=(mul_pos (Real.exp_pos _) hDp).trans_le
    (bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one s).1
  have hH:0<H:=by unfold H;positivity
  refine ⟨H*Real.exp a*P-1,bernoulli_saddle_relative_error h hp B s hs m hm hD,?_⟩
  change P=Real.exp (-a)/H*(1+(H*Real.exp a*P-1))
  rw [show 1+(H*Real.exp a*P-1)=H*Real.exp a*P by ring_nf]
  rw [div_eq_mul_inv,show Real.exp (-a)*H⁻¹*(H*Real.exp a*P)=
    (H⁻¹*H)*(Real.exp (-a)*Real.exp a)*P by ring_nf,inv_mul_cancel₀ (ne_of_gt hH),←Real.exp_add,
    neg_add_cancel,Real.exp_zero,one_mul,one_mul]

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_source_saddle_pointwise_actual_second (hp:Summable p) (B:ℝ)
    (s:ℝ) (hs:|s|≤B) (m:ℤ)
    (hm:deriv (bernoulliActualCenteredCumulant μ X p) s=(m:ℝ)-(∑' j,p j))
    (hD:Real.exp B*(1000:ℝ)^8≤(∑' j,bernoulliSpectralVariance p j)) :
    ∃ ε:ℝ,|ε|≤saddleAbsoluteConstant B/(∑' j,bernoulliSpectralVariance p j) ∧
      bernoulliIntegerMass μ X m=
        Real.exp (-bernoulliSaddleRate μ X p s m)/Real.sqrt
          (2*Real.pi*iteratedDeriv 2 (bernoulliActualCenteredCumulant μ X p) s)*(1+ε) := by
  rw [bernoulli_actual_centered_cumulant_second h hp]
  exact bernoulli_source_saddle_pointwise h hp B s hs m hm hD

end Actual4

/-- Math Workspace anchor: h-d90e7cfcade56752。真实可数 Bernoulli 局部格点鞍点公式。 -/
theorem bernoulli_source_theorem361 (B:ℝ) :
    ∃ D0 C:ℝ,0<D0 ∧ 0<C ∧ ∀ (Ω:Type*) [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
      (X:ℕ→Ω→ℝ) (p:ℕ→ℝ), IndependentBernoulliSpectrum μ X p → Summable p →
      D0≤(∑' j,bernoulliSpectralVariance p j) →
      ∀ (s:ℝ) (m:ℤ), |s|≤B →
      deriv (bernoulliActualCenteredCumulant μ X p) s=(m:ℝ)-(∑' j,p j) →
      ∃ ε:ℝ,|ε|≤C/(∑' j,bernoulliSpectralVariance p j) ∧
        bernoulliIntegerMass μ X m=
          Real.exp (-bernoulliSaddleRate μ X p s m)/Real.sqrt (2*Real.pi*bernoulliTiltSeries2 p s)*(1+ε) := by
  refine ⟨Real.exp B*1000^8,saddleAbsoluteConstant B,by positivity,saddle_absolute_constant_pos B,?_⟩
  intro Ω _ μ _ X p h hp hD s m hs hm
  exact bernoulli_source_saddle_pointwise h hp B s hs m hm hD

end MathLibrary.OpticalCoherence
