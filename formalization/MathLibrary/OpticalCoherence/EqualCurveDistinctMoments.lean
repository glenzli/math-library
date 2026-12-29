import MathLibrary.OpticalCoherence.FixedModulusMomentExercises

open MeasureTheory Set
open scoped ENNReal ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
def EqualCurveNineteen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℂ) : Prop :=
  (∀ φ : ℝ, intensity μ (combined f g (phase φ)) = 5+4*Real.cos φ) ∧
  IsGreatest (Set.range (fun φ : ℝ => intensity μ (combined f g (phase φ)))) 9 ∧
  IsLeast (Set.range (fun φ : ℝ => intensity μ (combined f g (phase φ)))) 1 ∧
  (∀ φ : ℝ, intensity μ (combined f g (phase φ)) = 9 ↔
    ∃ k : ℤ, φ = (k : ℝ)*(2*Real.pi)) ∧
  (∀ φ : ℝ, intensity μ (combined f g (phase φ)) = 1 ↔
    ∃ k : ℤ, φ = Real.pi+(k : ℝ)*(2*Real.pi)) ∧
  visibility (intensity μ f) (intensity μ g) (cross μ f g) = 4/5

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem example_nineteen_curve_from_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hS : intensity μ f + intensity μ g = 5) (hΓ : cross μ f g = 2) :
    EqualCurveNineteen μ f g := by
  unfold EqualCurveNineteen
  have hE := mean_fringe_extrema hf hg
  dsimp only at hE
  rw [hS,hΓ] at hE
  norm_num at hE
  refine ⟨fun φ => ?_,hE.1,hE.2.1,hE.2.2.1,hE.2.2.2,?_⟩
  · rw [(mean_fringe hf hg φ).2,hS,hΓ]
    norm_num [fringe_re_im,phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
    ring
  · unfold visibility min_intensity max_intensity
    norm_num [hS,hΓ]

section OnePoint
variable [MeasurableSpace (Fin 1)] [DiscreteMeasurableSpace (Fin 1)]

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
def nineteenMonoMeasure : Measure (Fin 1) := Measure.dirac 0

omit [DiscreteMeasurableSpace (Fin 1)] in
/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_mono_probability : IsProbabilityMeasure nineteenMonoMeasure := by
  unfold nineteenMonoMeasure
  infer_instance

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_one_actual_moments :
    intensity nineteenMonoMeasure (fun _ => (1:ℂ))=1 ∧
    intensity nineteenMonoMeasure (fun _ => (2:ℂ))=4 ∧
    cross nineteenMonoMeasure (fun _ => (1:ℂ)) (fun _ => (2:ℂ))=2 := by
  unfold intensity cross nineteenMonoMeasure
  repeat' rw [integral_dirac]
  norm_num [map_ofNat]

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_one_actual :
    let μ:=nineteenMonoMeasure
    let f : Fin 1→ℂ:=fun _=>1
    let g : Fin 1→ℂ:=fun _=>2
    IsProbabilityMeasure μ ∧
    intensity μ f=1 ∧ intensity μ g=4 ∧ cross μ f g=2 ∧
    cross μ f g/(Real.sqrt (intensity μ f*intensity μ g):ℂ)=1 ∧
    (Real.sqrt (intensity μ f)-Real.sqrt (intensity μ g))^2=1 ∧
    2*(Real.sqrt (intensity μ f*intensity μ g)-‖cross μ f g‖)=0 ∧
    EqualCurveNineteen μ f g := by
  dsimp only
  letI : IsProbabilityMeasure nineteenMonoMeasure:=nineteen_mono_probability
  have hf : MemLp (fun _ : Fin 1=> (1:ℂ)) 2 nineteenMonoMeasure:=MemLp.of_discrete
  have hg : MemLp (fun _ : Fin 1=> (2:ℂ)) 2 nineteenMonoMeasure:=MemLp.of_discrete
  obtain ⟨h1,h2,hΓ⟩:=nineteen_one_actual_moments
  refine ⟨inferInstance,h1,h2,hΓ,?_,?_,?_,example_nineteen_curve_from_moments hf hg (by rw [h1,h2]; norm_num) hΓ⟩
  · rw [h1,h2,hΓ]
    norm_num
  · rw [h1,h2]
    norm_num
  · rw [h1,h2,hΓ]
    norm_num

end OnePoint

section TwoPoint
variable [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)]

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
def nineteenTwoMeasure : Measure (Fin 2) := twoPointMomentMeasure (9/10)

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
def nineteenTwoA : Fin 2 → ℂ := fixedModulusFieldA (5/2)

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
def nineteenTwoB : Fin 2 → ℂ := fixedModulusFieldB (5/2) 1

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_two_actual_phases :
    (∀ i, nineteenTwoA i=(Real.sqrt (5/2):ℂ)) ∧
    (∀ i, nineteenTwoB i=(Real.sqrt (5/2):ℂ)*phase (if i=0 then 0 else Real.pi)) := by
  refine ⟨fun _=>rfl,?_⟩
  intro i
  fin_cases i <;> simp [nineteenTwoB,fixedModulusFieldB,phase,Complex.exp_pi_mul_I]

omit [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_two_probability : IsProbabilityMeasure nineteenTwoMeasure :=
  two_point_moment_probability _ (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_two_atoms :
    nineteenTwoMeasure {0}=ENNReal.ofReal (9/10) ∧
    nineteenTwoMeasure {1}=ENNReal.ofReal (1/10) := by
  have h := two_point_moment_atoms (9/10)
  simpa only [nineteenTwoMeasure,show (1:ℝ)-9/10=1/10 by norm_num] using h

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_two_actual_moments :
    intensity nineteenTwoMeasure nineteenTwoA=5/2 ∧
    intensity nineteenTwoMeasure nineteenTwoB=5/2 ∧
    cross nineteenTwoMeasure nineteenTwoA nineteenTwoB=2 := by
  have h:=fixed_modulus_actual_moments (5/2) (5/2) (9/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by simp)
  change intensity nineteenTwoMeasure nineteenTwoA=5/2 ∧
    intensity nineteenTwoMeasure nineteenTwoB=5/2 ∧
    cross nineteenTwoMeasure nineteenTwoA nineteenTwoB =
      (Real.sqrt ((5/2)*(5/2)):ℂ)*(2*((9/10:ℝ):ℂ)-1)*1 at h
  rw [←pow_two,Real.sqrt_sq (by norm_num : 0≤(5/2:ℝ))] at h
  norm_num at h
  exact h

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_two_actual :
    IsProbabilityMeasure nineteenTwoMeasure ∧
    intensity nineteenTwoMeasure nineteenTwoA=5/2 ∧ intensity nineteenTwoMeasure nineteenTwoB=5/2 ∧
    cross nineteenTwoMeasure nineteenTwoA nineteenTwoB=2 ∧
    cross nineteenTwoMeasure nineteenTwoA nineteenTwoB/
      (Real.sqrt (intensity nineteenTwoMeasure nineteenTwoA*intensity nineteenTwoMeasure nineteenTwoB):ℂ)=4/5 ∧
    (Real.sqrt (intensity nineteenTwoMeasure nineteenTwoA)-Real.sqrt (intensity nineteenTwoMeasure nineteenTwoB))^2=0 ∧
    2*(Real.sqrt (intensity nineteenTwoMeasure nineteenTwoA*intensity nineteenTwoMeasure nineteenTwoB)-
      ‖cross nineteenTwoMeasure nineteenTwoA nineteenTwoB‖)=1 ∧
    EqualCurveNineteen nineteenTwoMeasure nineteenTwoA nineteenTwoB := by
  letI : IsProbabilityMeasure nineteenTwoMeasure:=nineteen_two_probability
  have hf : MemLp nineteenTwoA 2 nineteenTwoMeasure:=MemLp.of_discrete
  have hg : MemLp nineteenTwoB 2 nineteenTwoMeasure:=MemLp.of_discrete
  obtain ⟨h1,h2,hΓ⟩:=nineteen_two_actual_moments
  refine ⟨inferInstance,h1,h2,hΓ,?_,?_,?_,example_nineteen_curve_from_moments hf hg (by rw [h1,h2]; norm_num) hΓ⟩
  · rw [h1,h2,hΓ,←pow_two,Real.sqrt_sq (by norm_num : 0≤(5/2:ℝ))]
    norm_num
  · rw [h1,h2]
    simp
  · rw [h1,h2,hΓ,←pow_two,Real.sqrt_sq (by norm_num : 0≤(5/2:ℝ))]
    norm_num

end TwoPoint

/-- Math Workspace anchor: h-1ffbc9aef01dafaf。一点和两点概率模型的实际二次平均曲线。 -/
theorem nineteen_same_actual_curve [MeasurableSpace (Fin 1)] [DiscreteMeasurableSpace (Fin 1)]
    [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] :
    (∀ φ : ℝ, intensity nineteenMonoMeasure (combined (fun _=>1) (fun _=>2) (phase φ)) =
      intensity nineteenTwoMeasure (combined nineteenTwoA nineteenTwoB (phase φ))) ∧
    intensity nineteenMonoMeasure (fun _=>1) ≠ intensity nineteenTwoMeasure nineteenTwoA ∧
    cross nineteenMonoMeasure (fun _=>1) (fun _=>2) /
      (Real.sqrt (intensity nineteenMonoMeasure (fun _=>1)*intensity nineteenMonoMeasure (fun _=>2)):ℂ) ≠
    cross nineteenTwoMeasure nineteenTwoA nineteenTwoB /
      (Real.sqrt (intensity nineteenTwoMeasure nineteenTwoA*intensity nineteenTwoMeasure nineteenTwoB):ℂ) := by
  obtain ⟨_,h1,_,_,hγ,_,_,hcurve⟩:=nineteen_one_actual
  obtain ⟨_,h2,_,_,hγ',_,_,hcurve'⟩:=nineteen_two_actual
  refine ⟨fun φ=> (hcurve.1 φ).trans (hcurve'.1 φ).symm,?_,?_⟩
  · rw [h1,h2]; norm_num
  · rw [hγ,hγ']; norm_num

end MathLibrary.OpticalCoherence
