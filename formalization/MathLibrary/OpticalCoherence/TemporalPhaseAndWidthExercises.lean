import MathLibrary.OpticalCoherence.EvenDensityTemporalLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section AbstractPhase
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

/-- Math Workspace anchor: h-8f7fa503bbd484aa。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem phase_exercise_fringe (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E)
    (hI:intensity μ (E 0)=4) (τ t φ:ℝ) (hΓ:temporalCorrelation μ E τ=2*Complex.I) :
    intensity μ (delayScaledSum E 1 (1/2) t τ φ)=5-2*Real.sin φ := by
  rw [temporal_scaled_sum_fringe E hE,hI,hΓ,phase,Complex.exp_mul_I]
  simp [Complex.mul_re,Complex.mul_im,←Complex.ofReal_sin]
  ring

/-- Math Workspace anchor: h-8f7fa503bbd484aa。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem phase_exercise_extrema (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E)
    (hI:intensity μ (E 0)=4) (τ t:ℝ) (hΓ:temporalCorrelation μ E τ=2*Complex.I) :
    let J:=fun φ=>intensity μ (delayScaledSum E 1 (1/2) t τ φ)
    IsGreatest (Set.range J) 7 ∧ IsLeast (Set.range J) 3 := by
  dsimp only
  have h:=temporal_scaled_sum_extrema E hE 1 (1/2) t τ (by norm_num) (by norm_num)
  dsimp only at h
  rw [hI,hΓ,norm_mul,Complex.norm_I,mul_one] at h
  norm_num at h
  exact h

/-- Math Workspace anchor: h-8f7fa503bbd484aa。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem phase_exercise_phase_classes (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E)
    (hI:intensity μ (E 0)=4) (τ t φ:ℝ) (hΓ:temporalCorrelation μ E τ=2*Complex.I) :
    let J:=fun ψ=>intensity μ (delayScaledSum E 1 (1/2) t τ ψ)
    (J φ=7 ↔ ∃ k:ℤ,φ=3*Real.pi/2+(k:ℝ)*(2*Real.pi)) ∧
    (J φ=3 ↔ ∃ k:ℤ,φ=Real.pi/2+(k:ℝ)*(2*Real.pi)) := by
  dsimp only
  rw [phase_exercise_fringe E hE hI τ t φ hΓ]
  have he1:5-2*Real.sin φ=7 ↔ Real.sin φ= -1:=by constructor <;> intro h <;> linarith
  have he2:5-2*Real.sin φ=3 ↔ Real.sin φ=1:=by constructor <;> intro h <;> linarith
  rw [he1,he2,Real.sin_eq_neg_one_iff,Real.sin_eq_one_iff]
  refine ⟨?_,?_⟩
  · constructor
    · rintro ⟨k,hk⟩
      refine ⟨k-1,?_⟩
      push_cast
      linarith
    · rintro ⟨k,hk⟩
      refine ⟨k+1,?_⟩
      push_cast
      linarith
  · constructor <;> rintro ⟨k,hk⟩ <;> exact ⟨k,hk.symm⟩

/-- Math Workspace anchor: h-8f7fa503bbd484aa。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem phase_exercise_actual_visibility (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E)
    (hI:intensity μ (E 0)=4) (τ t b:ℝ) (hΓ:temporalCorrelation μ E τ=2*Complex.I) (hb:0≤b) :
    temporalVisibility μ E 1 b t τ=b/(1+b^2) := by
  have hp:0 < intensity μ (E 0):=by rw [hI];norm_num
  rw [temporal_actual_visibility E hE hp 1 b t τ (by norm_num) hb (Or.inl (by norm_num)),
    temporalNormalized,hΓ,hI,norm_div,norm_mul,Complex.norm_I,mul_one,temporalVisibility0]
  norm_num
  ring

/-- Math Workspace anchor: h-8f7fa503bbd484aa。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem phase_exercise_visibility_and_sharp_max (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E)
    (hI:intensity μ (E 0)=4) (τ t:ℝ) (hΓ:temporalCorrelation μ E τ=2*Complex.I) :
    temporalVisibility μ E 1 (1/2) t τ=2/5 ∧
    IsGreatest ((fun b=>temporalVisibility μ E 1 b t τ) '' Ici (0:ℝ)) (1/2) := by
  refine ⟨?_,?_⟩
  · rw [phase_exercise_actual_visibility E hE hI τ t _ hΓ (by norm_num)]
    norm_num
  · refine ⟨⟨1,by norm_num,?_⟩,?_⟩
    · change temporalVisibility μ E 1 1 t τ=1/2
      rw [phase_exercise_actual_visibility E hE hI τ t _ hΓ (by norm_num)]
      norm_num
    · rintro _ ⟨b,hb,rfl⟩
      change temporalVisibility μ E 1 b t τ≤1/2
      rw [phase_exercise_actual_visibility E hE hI τ t b hΓ hb]
      exact (div_le_iff₀ (by positivity : 0<1+b^2)).mpr (by nlinarith [sq_nonneg (b-1)])

/-- Math Workspace anchor: h-8f7fa503bbd484aa。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem phase_exercise_visibility_equality_iff (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E)
    (hI:intensity μ (E 0)=4) (τ t b:ℝ) (hΓ:temporalCorrelation μ E τ=2*Complex.I) (hb:0≤b) :
    temporalVisibility μ E 1 b t τ=1/2 ↔ b=1 := by
  rw [phase_exercise_actual_visibility E hE hI τ t b hΓ hb]
  constructor
  · intro h
    have h':b=(1/2)*(1+b^2):=(div_eq_iff (by positivity : 1+b^2≠0)).mp h
    have hh:(b-1)^2=0:=by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  · rintro rfl
    norm_num

end AbstractPhase

/-- Math Workspace anchor: h-846c22aa32984b3c。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem width_exercise_equal_scale_envelope (B I ω₀ a t τ:ℝ) (hB:0<B) (hI:0<I) (ha:0<a) :
    temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I ω₀) a a t τ=
      |Real.sinc (B*τ/2)| := by
  rw [rectangular_actual_visibility B I ω₀ a a t τ hB hI ha.le ha.le (Or.inl ha),temporalVisibility0]
  have he:2*a*a/(a^2+a^2)=1:=by field_simp;ring
  rw [he,one_mul]

/-- Math Workspace anchor: h-846c22aa32984b3c。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem width_exercise_first_positive_zeros (B I₁ I₂ ω₀ a₁ a₂ t₁ t₂:ℝ) (hB:0<B) (hI₁:0<I₁) (hI₂:0<I₂) (ha₁:0<a₁) (ha₂:0<a₂) :
    let V₁:=temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I₁ ω₀) a₁ a₁ t₁
    let V₂:=temporalVisibility (rectangularSpectralMeasure (3*B/2)) (rectangularTemporalField (3*B/2) I₂ ω₀) a₂ a₂ t₂
    IsLeast {τ:ℝ|0<τ ∧ V₁ τ=0} (2*Real.pi/B) ∧
    IsLeast {τ:ℝ|0<τ ∧ V₂ τ=0} (4*Real.pi/(3*B)) ∧
      4*Real.pi/(3*B)<2*Real.pi/B := by
  dsimp only
  have hB₂:0<3*B/2:=by positivity
  have he₁:{τ:ℝ|0<τ ∧ temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I₁ ω₀) a₁ a₁ t₁ τ=0}=
    {τ:ℝ|0<τ ∧ Real.sinc (B*τ/2)=0}:=by
      ext τ
      simp [width_exercise_equal_scale_envelope _ _ _ _ _ _ hB hI₁ ha₁]
  have he₂:{τ:ℝ|0<τ ∧ temporalVisibility (rectangularSpectralMeasure (3*B/2)) (rectangularTemporalField (3*B/2) I₂ ω₀) a₂ a₂ t₂ τ=0}=
    {τ:ℝ|0<τ ∧ Real.sinc ((3*B/2)*τ/2)=0}:=by
      ext τ
      simp [width_exercise_equal_scale_envelope _ _ _ _ _ _ hB₂ hI₂ ha₂]
  rw [he₁,he₂,show 4*Real.pi/(3*B)=2*Real.pi/(3*B/2) by ring]
  refine ⟨rectangular_sinc_first_positive_zero B hB,rectangular_sinc_first_positive_zero _ hB₂,?_⟩
  have hp:=Real.pi_pos
  apply (div_lt_div_iff₀ hB₂ hB).mpr
  nlinarith [mul_pos hp hB]

/-- Math Workspace anchor: h-846c22aa32984b3c。抽象真实复随机变量相位极值与概率特征函数的数值反例。 -/
theorem width_exercise_actual_counterexample (B I₁ I₂ ω₀ a₁ a₂ t₁ t₂:ℝ) (hB:0<B) (hI₁:0<I₁) (hI₂:0<I₂) (ha₁:0<a₁) (ha₂:0<a₂) :
    let τ:=2*Real.pi/B
    let V₁:=temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I₁ ω₀) a₁ a₁ t₁ τ
    let V₂:=temporalVisibility (rectangularSpectralMeasure (3*B/2)) (rectangularTemporalField (3*B/2) I₂ ω₀) a₂ a₂ t₂ τ
    V₁=0 ∧ V₂=2/(3*Real.pi) ∧ V₁<V₂ := by
  dsimp only
  have hB₂:0<3*B/2:=by positivity
  rw [width_exercise_equal_scale_envelope _ _ _ _ _ _ hB hI₁ ha₁,
    width_exercise_equal_scale_envelope _ _ _ _ _ _ hB₂ hI₂ ha₂,
    show B*(2*Real.pi/B)/2=Real.pi by field_simp,
    show 3*B/2*(2*Real.pi/B)/2=3*Real.pi/2 by field_simp]
  have hp:=Real.pi_pos
  have hs:Real.sin (3*Real.pi/2)= -1:=Real.sin_eq_neg_one_iff.mpr ⟨1,by push_cast;ring⟩
  rw [Real.sinc_of_ne_zero hp.ne',Real.sin_pi,zero_div,abs_zero,
    Real.sinc_of_ne_zero (by positivity : 3*Real.pi/2≠0),hs,abs_div,abs_neg,abs_one,
    abs_of_pos (by positivity : 0<3*Real.pi/2),show 1/(3*Real.pi/2)=2/(3*Real.pi) by ring]
  exact ⟨rfl,rfl,by positivity⟩

end MathLibrary.OpticalCoherence
