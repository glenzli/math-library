import MathLibrary.OpticalCoherence.RankOneMomentExercises
import Mathlib.Analysis.Complex.Order

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section TwoPoint
variable [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)]

/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
def twoPointMomentMeasure (p:ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1-p) • Measure.dirac 1

omit [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem two_point_moment_probability (p:ℝ) (hp:0≤p) (hP:p≤1) :
    IsProbabilityMeasure (twoPointMomentMeasure p) := by
  constructor
  simp [twoPointMomentMeasure,←ENNReal.ofReal_add hp (sub_nonneg.mpr hP)]

/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem two_point_moment_atoms (p:ℝ) :
    twoPointMomentMeasure p {0}=ENNReal.ofReal p ∧
    twoPointMomentMeasure p {1}=ENNReal.ofReal (1-p) := by
  simp [twoPointMomentMeasure]

omit [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem two_point_moment_degenerate : twoPointMomentMeasure 1=Measure.dirac 0 := by
  simp [twoPointMomentMeasure]

/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem two_point_moment_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p:ℝ) (hp:0≤p) (hP:p≤1) (f:Fin 2→E) :
    (∫ i,f i ∂twoPointMomentMeasure p)=p • f 0+(1-p) • f 1 := by
  have hf (i:Fin 2) : Integrable f (Measure.dirac i) := integrable_dirac (by simp)
  unfold twoPointMomentMeasure
  rw [integral_add_measure ((hf 0).smul_measure (by simp)) ((hf 1).smul_measure (by simp)),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (sub_nonneg.mpr hP)]

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem complex_unit_factor (g:ℂ) : ∃ u:ℂ,‖u‖=1 ∧ g=(‖g‖:ℂ)*u := by
  by_cases h:g=0
  · exact ⟨1,by simp,by simp [h]⟩
  · refine ⟨g/(‖g‖:ℂ),?_,?_⟩
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
    · have hn:(‖g‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr h
      field_simp

/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
def fixedModulusFieldA (a:ℝ) : Fin 2→ℂ := fun _=> (Real.sqrt a:ℂ)
/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
def fixedModulusFieldB (b:ℝ) (u:ℂ) : Fin 2→ℂ := ![(Real.sqrt b:ℂ)*u,-(Real.sqrt b:ℂ)*u]

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem fixed_modulus_norms (a b:ℝ) (u:ℂ) (hu:‖u‖=1) :
    (∀ i,‖fixedModulusFieldA a i‖=Real.sqrt a) ∧
    (∀ i,‖fixedModulusFieldB b u i‖=Real.sqrt b) ∧
    fixedModulusFieldB b u 1= -(fixedModulusFieldB b u 0) := by
  refine ⟨fun i=>by simp [fixedModulusFieldA,abs_of_nonneg (Real.sqrt_nonneg a)],?_,by simp [fixedModulusFieldB]⟩
  intro i
  fin_cases i <;> simp [fixedModulusFieldB,hu,abs_of_nonneg (Real.sqrt_nonneg b)]

/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem fixed_modulus_actual_moments (a b p:ℝ) (ha:0≤a) (hb:0≤b) (hp:0≤p) (hP:p≤1)
    (u:ℂ) (hu:‖u‖=1) :
    intensity (twoPointMomentMeasure p) (fixedModulusFieldA a)=a ∧
    intensity (twoPointMomentMeasure p) (fixedModulusFieldB b u)=b ∧
    cross (twoPointMomentMeasure p) (fixedModulusFieldA a) (fixedModulusFieldB b u)=
      (Real.sqrt (a*b):ℂ)*(2*(p:ℂ)-1)*u := by
  have hn:=fixed_modulus_norms a b u hu
  refine ⟨?_,?_,?_⟩
  · unfold intensity
    rw [two_point_moment_integral p hp hP]
    simp [hn.1,Real.sq_sqrt ha]
    ring
  · unfold intensity
    rw [two_point_moment_integral p hp hP]
    simp [hn.2.1,Real.sq_sqrt hb]
    ring
  · unfold cross
    rw [two_point_moment_integral p hp hP,Real.sqrt_mul ha]
    simp [fixedModulusFieldA,fixedModulusFieldB,Complex.ofReal_mul]
    change (p:ℂ)*(↑(Real.sqrt a)*(↑(Real.sqrt b)*u))+ -(((1-p:ℝ):ℂ)*(↑(Real.sqrt a)*(↑(Real.sqrt b)*u)))=_
    push_cast
    ring

/-- Math Workspace anchor: h-2c1fd928d853287c。真实离散矩实现和复积分三角等号。 -/
theorem fixed_modulus_two_point_realization (a b:ℝ) (g:ℂ) (ha:0≤a) (hb:0≤b) :
    ‖g‖≤Real.sqrt (a*b) ↔
    ∃ (p:ℝ) (f h:Fin 2→ℂ), 0≤p ∧ p≤1 ∧
      IsProbabilityMeasure (twoPointMomentMeasure p) ∧
      MemLp f 2 (twoPointMomentMeasure p) ∧ MemLp h 2 (twoPointMomentMeasure p) ∧
      (∀ i,‖f i‖=Real.sqrt a) ∧ (∀ i,‖h i‖=Real.sqrt b) ∧
      (h 0=h 1 ∨ h 1= - h 0) ∧
      intensity (twoPointMomentMeasure p) f=a ∧ intensity (twoPointMomentMeasure p) h=b ∧
      cross (twoPointMomentMeasure p) f h=g := by
  constructor
  · intro hg
    obtain ⟨u,hu,hu'⟩:=complex_unit_factor g
    let p:=if a*b=0 then (1:ℝ) else (1+‖g‖/Real.sqrt (a*b))/2
    have hab:0≤a*b:=mul_nonneg ha hb
    have hp:0≤p:=by
      dsimp [p]
      split
      · norm_num
      · positivity
    have hP:p≤1:=by
      dsimp [p]
      split
      · norm_num
      · have habs:=Real.sqrt_pos.2 (lt_of_le_of_ne hab (Ne.symm ‹a*b≠0›))
        have h0:‖g‖/Real.sqrt (a*b)≤1:=(div_le_one habs).mpr hg
        linarith
    let ν:=twoPointMomentMeasure p
    letI:IsProbabilityMeasure ν:=two_point_moment_probability p hp hP
    have hm:=fixed_modulus_actual_moments a b p ha hb hp hP u hu
    have hn:=fixed_modulus_norms a b u hu
    refine ⟨p,fixedModulusFieldA a,fixedModulusFieldB b u,hp,hP,inferInstance,
      MemLp.of_discrete,MemLp.of_discrete,hn.1,hn.2.1,Or.inr hn.2.2,hm.1,hm.2.1,?_⟩
    rw [hm.2.2,hu']
    by_cases h0:a*b=0
    · rw [h0,Real.sqrt_zero] at hg ⊢
      have hg0:‖g‖=0:=le_antisymm hg (norm_nonneg _)
      simp [hg0]
    · have hs:Real.sqrt (a*b)≠0:=ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne hab (Ne.symm h0)))
      have hsC:(Real.sqrt (a*b):ℂ)≠0:=by exact_mod_cast hs
      dsimp [p]
      rw [if_neg h0]
      push_cast
      field_simp
      ring
  · rintro ⟨p,f,h,_,_,_,hf,hh,_,_,_,ha',hb',hg'⟩
    have hh':=coherence_bound hf hh
    rw [ha',hb',hg'] at hh'
    nlinarith [Real.sq_sqrt (mul_nonneg ha hb),Real.sqrt_nonneg (a*b),norm_nonneg g]

end TwoPoint


section TriangleEquality
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem unit_complex_conj_mul (u:ℂ) (hu:‖u‖=1):conj u*u=1 := by
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,hu]
  norm_num

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem complex_integral_triangle_eq_iff (C:Ω→ℂ) (hC:Integrable C μ) :
    ‖∫ ω,C ω ∂μ‖=(∫ ω,‖C ω‖ ∂μ) ↔
      ∃ u:ℂ, ‖u‖=1 ∧ ∀ᵐ ω ∂μ,C ω=u*(‖C ω‖:ℂ) := by
  constructor
  · intro h
    obtain ⟨u,hu,hm⟩:=complex_unit_factor (∫ ω,C ω ∂μ)
    have hu':conj u*u=1:=unit_complex_conj_mul u hu
    let D:=fun ω=>conj u*C ω
    have hD:Integrable D μ:=hC.const_mul _
    have hnorm (ω:Ω): ‖D ω‖=‖C ω‖:=by simp [D,hu]
    have hInt : (∫ ω,D ω ∂μ)=(‖∫ ω,C ω ∂μ‖:ℂ):=by
      rw [show (∫ ω,D ω ∂μ)=conj u*(∫ ω,C ω ∂μ) from integral_const_mul _ _,hm]
      rw [←mul_assoc,mul_comm (conj u) (↑‖∫ ω,C ω ∂μ‖:ℂ),mul_assoc,hu',mul_one]
      -- The integral norm on the right must retain the original scalar.
      simp [←hm]
    have hre:(∫ ω,(D ω).re ∂μ)=‖∫ ω,C ω ∂μ‖:=by
      change (∫ ω,RCLike.re (D ω) ∂μ)=_
      rw [integral_re hD]
      change (∫ ω,D ω ∂μ).re=_
      rw [hInt]
      rfl
    have hnon:0≤fun ω=>‖C ω‖-(D ω).re :=by
      intro ω
      change 0≤‖C ω‖-(D ω).re
      rw [←hnorm ω]
      exact sub_nonneg.mpr (Complex.re_le_norm _)
    have hDr:Integrable (fun ω=>(D ω).re) μ:=hD.re
    have hi:Integrable (fun ω=>‖C ω‖-(D ω).re) μ:=hC.norm.sub hDr
    have h0:(∫ ω,‖C ω‖-(D ω).re ∂μ)=0:=by
      rw [integral_sub hC.norm hDr,hre,←h,sub_self]
    refine ⟨u,hu,?_⟩
    have hae: (fun ω=>‖C ω‖-(D ω).re)=ᵐ[μ] 0:=(integral_eq_zero_iff_of_nonneg hnon hi).mp h0
    filter_upwards [hae] with ω hw
    have he:(D ω).re=‖D ω‖:=by rw [hnorm ω];change ‖C ω‖-(D ω).re=0 at hw;linarith
    have hpos:=Complex.re_eq_norm.mp he
    have hz:D ω=(‖C ω‖:ℂ):=by
      apply Complex.ext
      · simpa [hnorm ω] using he
      · simpa using (Complex.nonneg_iff.mp hpos).2.symm
    have hv:u*conj u=1:=by rw [mul_comm,hu']
    calc
      C ω=u*(conj u*C ω):=by rw [←mul_assoc,hv,one_mul]
      _=_:=congrArg (u*·) hz
  · rintro ⟨u,hu,hae⟩
    have hInt:(∫ ω,C ω ∂μ)=u*(↑(∫ ω,‖C ω‖ ∂μ):ℂ):=by
      rw [integral_congr_ae hae]
      calc
        _=u*(∫ ω,(‖C ω‖:ℂ) ∂μ):=integral_const_mul u (fun ω=>(‖C ω‖:ℂ))
        _=_:=congrArg (u*·) integral_complex_ofReal
    rw [hInt,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun ω=>norm_nonneg _)]

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
def amplitudeMismatch (μ:Measure Ω) (f g:Ω→ℂ) : ℝ :=
  ∫ ω,(‖f ω‖-‖g ω‖)^2 ∂μ

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem amplitude_mismatch_integrable (f g:Ω→ℂ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
    Integrable (fun ω=>(‖f ω‖-‖g ω‖)^2) μ := by
  have hC:=cross_integrable hf hg
  have hcoord:(fun ω=>(‖f ω‖-‖g ω‖)^2)=
    fun ω=>‖f ω‖^2+‖g ω‖^2-2*‖conj (f ω)*g ω‖:=by
    funext ω
    rw [norm_mul,Complex.norm_conj]
    ring
  rw [hcoord]
  exact ((intensity_integrable hf).add (intensity_integrable hg)).sub (hC.norm.const_mul _)

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem amplitude_mismatch_formula (f g:Ω→ℂ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
    amplitudeMismatch μ f g=intensity μ f+intensity μ g-2*(∫ ω,‖conj (f ω)*g ω‖ ∂μ) := by
  have hC:=cross_integrable hf hg
  have hcoord:(fun ω=>(‖f ω‖-‖g ω‖)^2)=
    fun ω=>‖f ω‖^2+‖g ω‖^2-2*‖conj (f ω)*g ω‖:=by
    funext ω
    rw [norm_mul,Complex.norm_conj]
    ring
  rw [amplitudeMismatch,hcoord]
  calc
    _=(∫ ω,‖f ω‖^2+‖g ω‖^2 ∂μ)-(∫ ω,2*‖conj (f ω)*g ω‖ ∂μ):=integral_sub ((intensity_integrable hf).add (intensity_integrable hg)) (hC.norm.const_mul _)
    _=_:=congrArg₂ (·-·) (integral_add (intensity_integrable hf) (intensity_integrable hg)) (integral_const_mul (2:ℝ) (fun ω=>‖conj (f ω)*g ω‖))

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem amplitude_mismatch_sharp_eq (f g:Ω→ℂ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
    amplitudeMismatch μ f g≤min_intensity (intensity μ f) (intensity μ g) (cross μ f g) ∧
    (min_intensity (intensity μ f) (intensity μ g) (cross μ f g)=amplitudeMismatch μ f g ↔
      ∃ u:ℂ, ‖u‖=1 ∧ ∀ᵐ ω ∂μ,conj (f ω)*g ω=u*(‖conj (f ω)*g ω‖:ℂ)) := by
  rw [amplitude_mismatch_formula f g hf hg,min_intensity]
  have hC:=cross_integrable hf hg
  have hnorm:=norm_integral_le_integral_norm (μ:=μ) (fun ω=>conj (f ω)*g ω)
  have hEq:=complex_integral_triangle_eq_iff _ hC
  change ‖cross μ f g‖≤_ at hnorm
  change (‖cross μ f g‖=_ ↔ _) at hEq
  exact ⟨by linarith,⟨fun hh=>hEq.mp (by linarith),fun hh=>by linarith [hEq.mpr hh]⟩⟩

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem amplitude_mismatch_actual_minimum (f g:Ω→ℂ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
    IsLeast (Set.range (fun φ:ℝ=>intensity μ (combined f g (phase φ))))
      (min_intensity (intensity μ f) (intensity μ g) (cross μ f g)) ∧
    amplitudeMismatch μ f g≤min_intensity (intensity μ f) (intensity μ g) (cross μ f g) ∧
    (min_intensity (intensity μ f) (intensity μ g) (cross μ f g)=amplitudeMismatch μ f g ↔
      ∃ u:ℂ, ‖u‖=1 ∧ ∀ᵐ ω ∂μ,conj (f ω)*g ω=u*(‖conj (f ω)*g ω‖:ℂ)) := by
  exact ⟨(mean_fringe_extrema hf hg).2.1,amplitude_mismatch_sharp_eq f g hf hg⟩

end TriangleEquality


section Examples
variable [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)]

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
def mismatchStrictA : Fin 2→ℂ := ![1,1]
/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
def mismatchStrictB : Fin 2→ℂ := ![1,Complex.I]
/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
def mismatchEqualA : Fin 2→ℂ := ![1,3]
/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
def mismatchEqualB : Fin 2→ℂ := ![3,1]

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem mismatch_strict_moments :
    let ν:=twoPointMomentMeasure (1/2)
    intensity ν mismatchStrictA=1 ∧ intensity ν mismatchStrictB=1 ∧
      cross ν mismatchStrictA mismatchStrictB=(1+Complex.I)/2 ∧
      amplitudeMismatch ν mismatchStrictA mismatchStrictB=0 := by
  dsimp only
  unfold intensity cross amplitudeMismatch
  repeat' rw [two_point_moment_integral (1/2) (by norm_num) (by norm_num)]
  norm_num [mismatchStrictA,mismatchStrictB,map_ofNat]
  change (((1/2:ℝ):ℂ)*1)+(((1/2:ℝ):ℂ)*Complex.I)=(1+Complex.I)/2
  push_cast
  ring

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem mismatch_equal_moments :
    let ν:=twoPointMomentMeasure (1/2)
    intensity ν mismatchEqualA=5 ∧ intensity ν mismatchEqualB=5 ∧
      cross ν mismatchEqualA mismatchEqualB=3 ∧
      amplitudeMismatch ν mismatchEqualA mismatchEqualB=4 := by
  dsimp only
  unfold intensity cross amplitudeMismatch
  repeat' rw [two_point_moment_integral (1/2) (by norm_num) (by norm_num)]
  norm_num [mismatchEqualA,mismatchEqualB,map_ofNat]
  change (((1/2:ℝ):ℂ)*3)+(((1/2:ℝ):ℂ)*3)=3
  push_cast
  ring

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem mismatch_strict_cross_norm : ‖((1+Complex.I)/2:ℂ)‖=Real.sqrt 2/2 := by
  have hq:‖((1+Complex.I)/2:ℂ)‖^2=1/2:=by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]
  nlinarith [norm_nonneg ((1+Complex.I)/2:ℂ),Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem mismatch_strict_actual_example :
    let ν:=twoPointMomentMeasure (1/2)
    IsProbabilityMeasure ν ∧ MemLp mismatchStrictA 2 ν ∧ MemLp mismatchStrictB 2 ν ∧
      intensity ν mismatchStrictA=intensity ν mismatchStrictB ∧ 0 < intensity ν mismatchStrictA ∧
      min_intensity (intensity ν mismatchStrictA) (intensity ν mismatchStrictB) (cross ν mismatchStrictA mismatchStrictB)=2-Real.sqrt 2 ∧
      amplitudeMismatch ν mismatchStrictA mismatchStrictB <
        min_intensity (intensity ν mismatchStrictA) (intensity ν mismatchStrictB) (cross ν mismatchStrictA mismatchStrictB) := by
  dsimp only
  let ν:=twoPointMomentMeasure (1/2)
  letI:IsProbabilityMeasure ν:=two_point_moment_probability _ (by norm_num) (by norm_num)
  refine ⟨inferInstance,MemLp.of_discrete,MemLp.of_discrete,?_⟩
  obtain ⟨hA,hB,hC,hM⟩:=mismatch_strict_moments
  rw [hA,hB,hC,hM,min_intensity,mismatch_strict_cross_norm]
  refine ⟨rfl,by norm_num,by ring,?_⟩
  nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]

/-- Math Workspace anchor: h-67564294e510f635。真实离散矩实现和复积分三角等号。 -/
theorem mismatch_equal_actual_example :
    let ν:=twoPointMomentMeasure (1/2)
    IsProbabilityMeasure ν ∧ MemLp mismatchEqualA 2 ν ∧ MemLp mismatchEqualB 2 ν ∧
      intensity ν mismatchEqualA=intensity ν mismatchEqualB ∧ 0 < intensity ν mismatchEqualA ∧
      min_intensity (intensity ν mismatchEqualA) (intensity ν mismatchEqualB) (cross ν mismatchEqualA mismatchEqualB)=4 ∧
      min_intensity (intensity ν mismatchEqualA) (intensity ν mismatchEqualB) (cross ν mismatchEqualA mismatchEqualB)=
        amplitudeMismatch ν mismatchEqualA mismatchEqualB ∧
      ‖cross ν mismatchEqualA mismatchEqualB‖ / Real.sqrt (intensity ν mismatchEqualA*intensity ν mismatchEqualB)=3/5 ∧
      ‖cross ν mismatchEqualA mismatchEqualB‖ < Real.sqrt (intensity ν mismatchEqualA*intensity ν mismatchEqualB) := by
  dsimp only
  let ν:=twoPointMomentMeasure (1/2)
  letI:IsProbabilityMeasure ν:=two_point_moment_probability _ (by norm_num) (by norm_num)
  refine ⟨inferInstance,MemLp.of_discrete,MemLp.of_discrete,?_⟩
  obtain ⟨hA,hB,hC,hM⟩:=mismatch_equal_moments
  rw [hA,hB,hC,hM,min_intensity]
  norm_num

end Examples

end MathLibrary.OpticalCoherence
