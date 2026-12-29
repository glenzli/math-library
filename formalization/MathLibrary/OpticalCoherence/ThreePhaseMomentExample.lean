import MathLibrary.OpticalCoherence.TwoPointPhaseMomentExercises

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phaseAtPi : phase Real.pi = -1 := by
  exact Complex.exp_pi_mul_I

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phaseAtPiHalf : phase (Real.pi/2) = Complex.I := by
  unfold phase
  push_cast
  exact Complex.exp_pi_div_two_mul_I

section Triple
variable [MeasurableSpace (Fin 3)] [DiscreteMeasurableSpace (Fin 3)]

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
def phaseTripleMeasure : Measure (Fin 3) :=
  ((1/4:ℝ≥0):ℝ≥0∞) • Measure.dirac 0 +
  ((1/4:ℝ≥0):ℝ≥0∞) • Measure.dirac 1 +
  ((1/2:ℝ≥0):ℝ≥0∞) • Measure.dirac 2

omit [DiscreteMeasurableSpace (Fin 3)] in
/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_probability : IsProbabilityMeasure phaseTripleMeasure := by
  constructor
  unfold phaseTripleMeasure
  simp only [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,Set.mem_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.coe_add,←ENNReal.coe_add]
  norm_num

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_atoms :
    phaseTripleMeasure {0}=((1/4:ℝ≥0):ℝ≥0∞) ∧
    phaseTripleMeasure {1}=((1/4:ℝ≥0):ℝ≥0∞) ∧
    phaseTripleMeasure {2}=((1/2:ℝ≥0):ℝ≥0∞) := by
  simp [phaseTripleMeasure,Measure.dirac_apply' _ (measurableSet_singleton _)] 

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Fin 3→E) :
    (∫ i,f i ∂phaseTripleMeasure)=(1/4:ℝ) • f 0+(1/4:ℝ) • f 1+(1/2:ℝ) • f 2 := by
  have hi (i : Fin 3) : Integrable f (Measure.dirac i) := integrable_dirac (by simp)
  unfold phaseTripleMeasure
  rw [integral_add_measure (((hi _).smul_measure ENNReal.coe_ne_top).add_measure ((hi _).smul_measure ENNReal.coe_ne_top)) ((hi _).smul_measure ENNReal.coe_ne_top),
    integral_add_measure ((hi _).smul_measure ENNReal.coe_ne_top) ((hi _).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure,integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,integral_dirac]
  norm_num

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
def phaseTripleTheta : Fin 3→ℝ := ![0,Real.pi,Real.pi/2]
/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
def phaseTripleA : Fin 3→ℂ := fun _=>1
/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
def phaseTripleB : Fin 3→ℂ := fun i=>phase (phaseTripleTheta i)

omit [MeasurableSpace (Fin 3)] [DiscreteMeasurableSpace (Fin 3)] in
/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_values :
    phaseTripleB 0=1 ∧ phaseTripleB 1= -1 ∧ phaseTripleB 2=Complex.I := by
  change phase 0=1 ∧ phase Real.pi= -1 ∧ phase (Real.pi/2)=Complex.I
  exact ⟨by simp [phase],phaseAtPi,phaseAtPiHalf⟩

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_actual_moments :
    intensity phaseTripleMeasure phaseTripleA=1 ∧
    intensity phaseTripleMeasure phaseTripleB=1 ∧
    cross phaseTripleMeasure phaseTripleA phaseTripleB=Complex.I/2 ∧
    cross phaseTripleMeasure phaseTripleA phaseTripleB /
      (Real.sqrt (intensity phaseTripleMeasure phaseTripleA*intensity phaseTripleMeasure phaseTripleB):ℂ)
      = Complex.I/2 := by
  obtain ⟨h0,h1,h2⟩:=phase_triple_values
  have ha : intensity phaseTripleMeasure phaseTripleA=1 := by
    rw [intensity,phase_triple_integral]
    norm_num [phaseTripleA]
  have hb : intensity phaseTripleMeasure phaseTripleB=1 := by
    rw [intensity,phase_triple_integral]
    norm_num [h0,h1,h2]
  have hc : cross phaseTripleMeasure phaseTripleA phaseTripleB=Complex.I/2 := by
    rw [cross,phase_triple_integral]
    simp only [phaseTripleA,map_one,one_mul,h0,h1,h2]
    change ((1/4:ℝ):ℂ)*1+((1/4:ℝ):ℂ)*(-1)+((1/2:ℝ):ℂ)*Complex.I=Complex.I/2
    push_cast
    ring
  refine ⟨ha,hb,hc,?_⟩
  rw [ha,hb,hc]
  norm_num

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_actual_fringe (φ : ℝ) :
    intensity phaseTripleMeasure (combined phaseTripleA phaseTripleB (phase φ))=2-Real.sin φ := by
  letI : IsProbabilityMeasure phaseTripleMeasure := phase_triple_probability
  have ha : MemLp phaseTripleA 2 phaseTripleMeasure := MemLp.of_discrete
  have hb : MemLp phaseTripleB 2 phaseTripleMeasure := MemLp.of_discrete
  obtain ⟨h1,h2,hc,_⟩ := phase_triple_actual_moments
  rw [(mean_fringe ha hb φ).2,h1,h2,hc]
  change fringe (1+1) (Complex.I/2) φ = _
  rw [fringe_re_im]
  have hre : (Complex.I/2).re=0 := by norm_num [Complex.div_re]
  have him : (Complex.I/2).im=1/2 := by norm_num [Complex.div_im]
  rw [hre,him]
  ring

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_actual_extrema :
    let J:=fun φ : ℝ=>intensity phaseTripleMeasure (combined phaseTripleA phaseTripleB (phase φ))
    IsGreatest (Set.range J) 3 ∧ IsLeast (Set.range J) 1 ∧
    (∀ φ,J φ=3 ↔ ∃ k:ℤ,φ=-(Real.pi/2)+(k:ℝ)*(2*Real.pi)) ∧
    (∀ φ,J φ=1 ↔ ∃ k:ℤ,φ=Real.pi/2+(k:ℝ)*(2*Real.pi)) ∧
    visibility (intensity phaseTripleMeasure phaseTripleA) (intensity phaseTripleMeasure phaseTripleB)
      (cross phaseTripleMeasure phaseTripleA phaseTripleB)=1/2 := by
  letI : IsProbabilityMeasure phaseTripleMeasure := phase_triple_probability
  have ha : MemLp phaseTripleA 2 phaseTripleMeasure := MemLp.of_discrete
  have hb : MemLp phaseTripleB 2 phaseTripleMeasure := MemLp.of_discrete
  obtain ⟨h1,h2,hc,_⟩ := phase_triple_actual_moments
  have hn : ‖Complex.I/2‖=1/2 := by rw [norm_div];norm_num
  have har : (Complex.I/2).arg=Real.pi/2 := by
    rw [div_eq_mul_inv,show Complex.I*(2:ℂ)⁻¹=(((1/2:ℝ):ℂ)*Complex.I) by push_cast;ring,
      Complex.arg_real_mul _ (by norm_num),Complex.arg_I]
  have h:=mean_fringe_extrema ha hb
  dsimp only at h ⊢
  rw [h1,h2,hc,hn,har] at h
  rw [show Real.pi-Real.pi/2=Real.pi/2 by ring] at h
  norm_num at h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  rw [h1,h2,hc]
  norm_num [visibility,min_intensity,max_intensity,hn]

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_sample_min_values :
    let F := combined phaseTripleA phaseTripleB (phase (Real.pi/2))
    F 0=1+Complex.I ∧ F 1=1-Complex.I ∧ F 2=0 ∧
      ‖F 0‖^2=2 ∧ ‖F 1‖^2=2 ∧ ‖F 2‖^2=0 ∧
      intensity phaseTripleMeasure F=1 := by
  obtain ⟨h0,h1,h2⟩:=phase_triple_values
  let F := combined phaseTripleA phaseTripleB (phase (Real.pi/2))
  change F 0=1+Complex.I ∧ F 1=1-Complex.I ∧ F 2=0 ∧
      ‖F 0‖^2=2 ∧ ‖F 1‖^2=2 ∧ ‖F 2‖^2=0 ∧ intensity phaseTripleMeasure F=1
  have ha : F 0=1+Complex.I := by simp [F,combined,phaseTripleA,phaseAtPiHalf,h0]
  have hb : F 1=1-Complex.I := by simp [F,combined,phaseTripleA,phaseAtPiHalf,h1,sub_eq_add_neg]
  have hc : F 2=0 := by simp [F,combined,phaseTripleA,phaseAtPiHalf,h2,Complex.I_mul_I]
  refine ⟨ha,hb,hc,?_,?_,by rw [hc];norm_num,?_⟩
  · rw [ha,Complex.sq_norm,Complex.normSq_apply]
    norm_num [Complex.add_re,Complex.add_im]
  · rw [hb,Complex.sq_norm,Complex.normSq_apply]
    norm_num [Complex.sub_re,Complex.sub_im]
  · rw [show intensity phaseTripleMeasure F=2-Real.sin (Real.pi/2) from phase_triple_actual_fringe _]
    norm_num

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_triple_averaging_angle_invalid :
    (∫ i, phaseTripleTheta i ∂phaseTripleMeasure)=Real.pi/2 ∧
    (∫ i, phaseTripleB i ∂phaseTripleMeasure)=Complex.I/2 ∧
    phase (∫ i, phaseTripleTheta i ∂phaseTripleMeasure)=Complex.I ∧
    phase (∫ i, phaseTripleTheta i ∂phaseTripleMeasure) ≠ (∫ i, phaseTripleB i ∂phaseTripleMeasure) ∧
    min_intensity 1 1 (phase (∫ i, phaseTripleTheta i ∂phaseTripleMeasure))=0 := by
  have hθ : (∫ i, phaseTripleTheta i ∂phaseTripleMeasure)=Real.pi/2 := by
    rw [phase_triple_integral]
    change (1/4:ℝ) • (0:ℝ)+(1/4:ℝ) • Real.pi+(1/2:ℝ) • (Real.pi/2)=_
    simp only [smul_eq_mul]
    ring
  have hB : (∫ i, phaseTripleB i ∂phaseTripleMeasure)=Complex.I/2 := by
    have h:=phase_triple_actual_moments.2.2.1
    simpa [cross,phaseTripleA] using h
  refine ⟨hθ,hB,by rw [hθ,phaseAtPiHalf],?_,?_⟩
  · rw [hθ,phaseAtPiHalf,hB]
    intro h
    have he:=congrArg Complex.im h
    norm_num [Complex.div_im] at he
  · rw [hθ,phaseAtPiHalf]
    norm_num [min_intensity]

end Triple

section TwoPoint
variable [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)]

/-- Math Workspace anchor: h-587d1fea9beeffd9。真实三点有限概率模型及二次平均曲线。 -/
theorem phase_two_flat_actual_contrast :
    let ν:=twoPointMomentMeasure (1/2)
    let A:=twoPhaseA
    let B:=twoPhaseB Real.pi
    cross ν A B=0 ∧
    (∀ φ:ℝ,intensity ν (combined A B (phase φ))=2) ∧
    visibility (intensity ν A) (intensity ν B) (cross ν A B)=0 ∧
    ∀ φ:ℝ,‖combined A B (phase φ) 0‖^2=2+2*Real.cos φ ∧
      ‖combined A B (phase φ) 1‖^2=2-2*Real.cos φ := by
  dsimp only
  let ν:=twoPointMomentMeasure (1/2)
  letI : IsProbabilityMeasure ν := two_point_moment_probability _ (by norm_num) (by norm_num)
  have ha : MemLp twoPhaseA 2 ν := MemLp.of_discrete
  have hb : MemLp (twoPhaseB Real.pi) 2 ν := MemLp.of_discrete
  obtain ⟨h1,h2,hc⟩:=two_phase_actual_moments (1/2) Real.pi (by norm_num) (by norm_num)
  have hz : twoPhaseCross (1/2) Real.pi=0 := by
    unfold twoPhaseCross
    rw [phaseAtPi]
    norm_num
  rw [hz] at hc
  refine ⟨hc,fun φ=>?_,?_,fun φ=>?_⟩
  · rw [(mean_fringe ha hb φ).2,h1,h2,hc]
    norm_num [fringe]
  · rw [h1,h2,hc]
    norm_num [visibility,min_intensity,max_intensity]
  · change ‖(1:ℂ)+phase φ*1‖^2=2+2*Real.cos φ ∧
      ‖(1:ℂ)+phase φ*phase Real.pi‖^2=2-2*Real.cos φ
    rw [mul_one,phaseAtPi]
    constructor <;> rw [Complex.sq_norm,Complex.normSq_apply] <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,phase,Complex.exp_re,Complex.exp_im] <;>
      nlinarith [Real.sin_sq_add_cos_sq φ]

end TwoPoint

end MathLibrary.OpticalCoherence
