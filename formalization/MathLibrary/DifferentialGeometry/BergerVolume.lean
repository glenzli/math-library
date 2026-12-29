import MathLibrary.DifferentialGeometry.HopfNative
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.RealDeriv

namespace MathLibrary.DifferentialGeometry.BergerVolume
open Set Filter MeasureTheory Metric Matrix Manifold Module
open scoped Real ENNReal InnerProductSpace ContDiff Topology Manifold Matrix BigOperators ComplexConjugate
open MathLibrary.DifferentialGeometry.HopfDistance (C2 R3 UnitPoint phase phase_projection actual_fiber_eq complex_re_inner hopfMatrix)
open MathLibrary.DifferentialGeometry.HopfNative

noncomputable section

local instance sphere3Fact : Fact (finrank ℝ C2=3+1) := HopfNative.sphere3_dimension
local instance sphere2Fact : Fact (finrank ℝ R3=2+1) := HopfNative.sphere2_dimension
local instance tangent3Finite (z : S3) : FiniteDimensional ℝ (T3 z) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))

/-- Actual orthogonal complement direction in the complex tangent line. -/
def nAmbient (z : S3) : C2 := complexPair (-conj ((z:C2) 1)) (conj ((z:C2) 0))

theorem nAmbient_norm (z : S3) : ‖nAmbient z‖=1 := by
  have H : ‖nAmbient z‖^2=1 := by
    rw [nAmbient,complexPair_norm,Complex.normSq_neg,Complex.normSq_conj,Complex.normSq_conj]
    have h := MathLibrary.DifferentialGeometry.HopfDistance.unit_complex_coordinates (toUnit3 z)
    change Complex.normSq ((z:C2) 0)+Complex.normSq ((z:C2) 1)=1 at h
    linarith
  nlinarith [norm_nonneg (nAmbient z)]

theorem nAmbient_horizontal (z : S3) : inner ℂ (z:C2) (nAmbient z)=0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two,nAmbient]
  simp [RCLike.inner_apply]
  ring

theorem iN_horizontal (z : S3) : inner ℂ (z:C2) (Complex.I • nAmbient z)=0 := by
  rw [inner_smul_right,nAmbient_horizontal,mul_zero]

theorem tangent_of_complex_orth (z : S3) (v : C2) (hv : inner ℂ (z:C2) v=0) :
    ∃ u : T3 z, inc3 z u=v := by
  apply inc3_range
  rw [complex_re_inner,hv,Complex.zero_re]

def N (z : S3) : T3 z :=
  Classical.choose (tangent_of_complex_orth z (nAmbient z) (nAmbient_horizontal z))
def IN (z : S3) : T3 z :=
  Classical.choose (tangent_of_complex_orth z (Complex.I • nAmbient z) (iN_horizontal z))

theorem N_actual (z : S3) : inc3 z (N z)=nAmbient z :=
  Classical.choose_spec (tangent_of_complex_orth z (nAmbient z) (nAmbient_horizontal z))
theorem IN_actual (z : S3) : inc3 z (IN z)=Complex.I • nAmbient z :=
  Classical.choose_spec (tangent_of_complex_orth z (Complex.I • nAmbient z) (iN_horizontal z))

theorem horizontals (z : S3) : N z∈horizontal z ∧ IN z∈horizontal z := by
  constructor
  · rw [horizontal_iff,N_actual,nAmbient_horizontal]
  · rw [horizontal_iff,IN_actual,iN_horizontal]

def frame (z : S3) : Fin 3→T3 z := ![N z,IN z,vertical z]

theorem frame_round_pairing (z : S3) (i j : Fin 3) :
    sourceMetric z (frame z i) (frame z j)=if i=j then 1 else 0 := by
  have h00 : sourceMetric z (N z) (N z)=1 := by
    rw [sourceMetric,N_actual,real_inner_self_eq_norm_sq,nAmbient_norm,one_pow]
  have h11 : sourceMetric z (IN z) (IN z)=1 := by
    rw [sourceMetric,IN_actual,real_inner_self_eq_norm_sq,norm_smul,Complex.norm_I,nAmbient_norm,mul_one,one_pow]
  have h01 : sourceMetric z (N z) (IN z)=0 := by
    rw [sourceMetric,N_actual,IN_actual,complex_re_inner,inner_smul_right,inner_self_eq_norm_sq_to_K,nAmbient_norm]
    norm_num
  have h20 := (horizontal_metric_orthogonal z (N z)).mp (horizontals z).1
  have h21 := (horizontal_metric_orthogonal z (IN z)).mp (horizontals z).2
  have hcomm (u v : T3 z) : sourceMetric z u v=sourceMetric z v u := real_inner_comm _ _
  fin_cases i <;> fin_cases j <;> simp [frame,h00,h11,h01,h20,h21,vertical_unit,
    hcomm (IN z) (N z),hcomm (N z) (vertical z),hcomm (IN z) (vertical z)]

theorem actual_frame_orthonormal (z : S3) : Orthonormal ℝ (fun i => inc3 z (frame z i)) := by
  rw [orthonormal_iff_ite]
  exact frame_round_pairing z

theorem actual_frame_linearIndependent (z : S3) : LinearIndependent ℝ (frame z) :=
  LinearIndependent.of_comp (inc3 z).toLinearMap (actual_frame_orthonormal z).linearIndependent

def frameBasis (z : S3) : Basis (Fin 3) ℝ (T3 z) :=
  basisOfLinearIndependentOfCardEqFinrank (actual_frame_linearIndependent z)
    (by change Fintype.card (Fin 3)=finrank ℝ (EuclideanSpace ℝ (Fin 3)); simp)

theorem frame_basis_actual (z : S3) (i : Fin 3) : frameBasis z i=frame z i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (actual_frame_linearIndependent z)
    (by change Fintype.card (Fin 3)=finrank ℝ (EuclideanSpace ℝ (Fin 3)); simp)) i

/-- The exact Berger form from the source: pull back the true half-radius
base metric and multiply the actual vertical coframe by epsilon². -/
def berger (ε : ℝ) (z : S3) (v w : T3 z) : ℝ :=
  targetMetric (hopf z) (dp z v) (dp z w)+ε^2*readVertical z v*readVertical z w

theorem berger_positive (ε : ℝ) (he : 0<ε) (z : S3) (v : T3 z) (hv : v≠0) :
    0<berger ε z v v := by
  have h0 : 0≤targetMetric (hopf z) (dp z v) (dp z v) := by
    rw [targetMetric,real_inner_self_eq_norm_sq]
    positivity
  have h1 : 0≤ε^2*readVertical z v*readVertical z v := by
    rw [mul_assoc,←sq]
    positivity
  by_contra! H
  change targetMetric (hopf z) (dp z v) (dp z v)+ε^2*readVertical z v*readVertical z v≤0 at H
  have hd : dp z v=0 := by
    by_contra hn
    linarith [target_positive (hopf z) (dp z v) hn]
  have hr : readVertical z v=0 := by
    by_contra hn
    have hh : 0<ε^2*readVertical z v*readVertical z v := by
      rw [mul_assoc,←sq]
      exact mul_pos (sq_pos_of_pos he) (sq_pos_of_ne_zero hn)
    linarith
  obtain ⟨a,ha⟩ := (true_kernel z v).mp hd
  have H' := congrArg (readVertical z) ha
  rw [hr,map_smul,vertical_read_one,smul_eq_mul,mul_one] at H'
  rw [←H',zero_smul] at ha
  exact hv ha

theorem frame_vertical_read (z : S3) (i : Fin 3) :
    readVertical z (frame z i)=if i=2 then 1 else 0 := by
  have H0 : readVertical z (N z)=0 := (horizontals z).1
  have H1 : readVertical z (IN z)=0 := (horizontals z).2
  fin_cases i <;> simp [frame,H0,H1,vertical_read_one]

theorem frame_base_pairing (z : S3) (i j : Fin 3) :
    targetMetric (hopf z) (dp z (frame z i)) (dp z (frame z j))=
      if i=j ∧ i≠2 then 1 else 0 := by
  have he0 (w : T2 (hopf z)) : targetMetric (hopf z) 0 w=0 := by simp [targetMetric]
  have he1 (u : T2 (hopf z)) : targetMetric (hopf z) u 0=0 := by simp [targetMetric]
  have h00 := horizontal_inner_preserving z (N z) (N z) (horizontals z).1 (horizontals z).1
  have h01 := horizontal_inner_preserving z (N z) (IN z) (horizontals z).1 (horizontals z).2
  have h10 := horizontal_inner_preserving z (IN z) (N z) (horizontals z).2 (horizontals z).1
  have h11 := horizontal_inner_preserving z (IN z) (IN z) (horizontals z).2 (horizontals z).2
  have r00 := frame_round_pairing z 0 0
  have r01 := frame_round_pairing z 0 1
  have r10 := frame_round_pairing z 1 0
  have r11 := frame_round_pairing z 1 1
  simp [frame] at r00 r01 r10 r11
  fin_cases i <;> fin_cases j <;> simp [frame,h00,h01,h10,h11,r00,r01,r10,r11,dp_vertical_zero,he0,he1]

theorem frame_berger_pairing (ε : ℝ) (z : S3) (i j : Fin 3) :
    berger ε z (frame z i) (frame z j)=if i=j then (if i=2 then ε^2 else 1) else 0 := by
  rw [berger,frame_base_pairing,frame_vertical_read,frame_vertical_read]
  fin_cases i <;> fin_cases j <;> simp

def roundGram (z : S3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => sourceMetric z (frameBasis z i) (frameBasis z j)

def bergerGram (ε : ℝ) (z : S3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => berger ε z (frameBasis z i) (frameBasis z j)

theorem round_gram_identity (z : S3) : roundGram z=1 := by
  ext i j
  simp [roundGram,frame_basis_actual,frame_round_pairing,Matrix.one_apply]

theorem berger_gram_diagonal (ε : ℝ) (z : S3) :
    bergerGram ε z=Matrix.diagonal ![1,1,ε^2] := by
  ext i j
  rw [bergerGram,frame_basis_actual,frame_basis_actual,frame_berger_pairing,Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem berger_det (ε : ℝ) (z : S3) : (bergerGram ε z).det=ε^2 := by
  rw [berger_gram_diagonal,Matrix.det_diagonal,Fin.prod_univ_three]
  simp

/-- The genuine pointwise volume-density ratio in the actual basis,
not a preassigned scalar. Because the basis is round orthonormal, the
square root of the determinant here is exactly the usual volume ratio. -/
def volumeDensity (ε : ℝ) (z : S3) : ℝ :=
  Real.sqrt ((bergerGram ε z).det/(roundGram z).det)

theorem density_scale (ε : ℝ) (he : 0<ε) (z : S3) : volumeDensity ε z=ε := by
  rw [volumeDensity,berger_det,round_gram_identity,Matrix.det_one,div_one,Real.sqrt_sq he.le]

/-- For the physical base, its actual induced metric is a quarter of
the round unit metric, hence the corresponding area density ratio
is one quarter (dimension two). -/
theorem base_metric_scale (p : S2) (v w : T2 p) :
    targetMetric p v w=(1/4:ℝ)*inner ℝ (inc2 p v) (inc2 p w) := by
  rw [targetMetric,real_inner_smul_left,real_inner_smul_right]
  ring

theorem base_gram_det_scale (G : Matrix (Fin 2) (Fin 2) ℝ) :
    ((1/4:ℝ) • G).det=(1/16:ℝ)*G.det := by
  rw [Matrix.det_smul,Fintype.card_fin]
  norm_num

theorem base_density_scale : Real.sqrt ((1/4:ℝ)^2)=1/4 := by rw [Real.sqrt_sq (by norm_num : 0≤(1/4:ℝ))]

def roundVolume : Measure S3 := (volume : Measure C2).toSphere

def baseArea : Measure S2 := ENNReal.ofReal (1/4:ℝ) • (volume : Measure R3).toSphere

def bergerVolume (ε : ℝ) : Measure S3 :=
  roundVolume.withDensity (fun z => ENNReal.ofReal (volumeDensity ε z))

theorem round_volume_total : roundVolume univ=ENNReal.ofReal (2*Real.pi^2) := by
  have hdim : finrank ℝ C2=4 := sphere3Fact.out
  rw [roundVolume,Measure.toSphere_apply_univ,hdim,
    InnerProductSpace.volume_ball_of_dim_even (k:=2) hdim (0:C2) 1]
  norm_num
  rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num : 0≤(4:ℝ))]
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
  congr 1
  ring

theorem base_area_total : baseArea univ=ENNReal.ofReal Real.pi := by
  rw [baseArea,Measure.smul_apply,Measure.toSphere_apply_univ,
    show finrank ℝ R3=3 from finrank_euclideanSpace_fin,EuclideanSpace.volume_ball_fin_three]
  norm_num
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,←ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ)),
    ←ENNReal.ofReal_mul (by norm_num : 0≤(1/4:ℝ))]
  congr 1
  ring

theorem berger_volume_by_density (ε : ℝ) (he : 0<ε) :
    bergerVolume ε univ=ENNReal.ofReal (2*Real.pi^2*ε) := by
  have H : (fun z : S3 => ENNReal.ofReal (volumeDensity ε z))=fun _ => ENNReal.ofReal ε :=
    funext fun z => congrArg ENNReal.ofReal (density_scale ε he z)
  rw [bergerVolume,H,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_const,round_volume_total,
    ←ENNReal.ofReal_mul he.le]
  congr 1
  ring

/-- Actual full phase orbit, a smooth native sphere curve. -/
def phasePath (z : S3) (θ : ℝ) : S3 := fromUnit3 (phase θ (toUnit3 z))

theorem phasePath_ambient (z : S3) (θ : ℝ) :
    (phasePath z θ:C2)=Complex.exp ((θ:ℂ)*Complex.I) • (z:C2) := rfl

theorem phase_trig (z : S3) (t : ℝ) :
    (phasePath z t:C2)=Real.cos t • (z:C2)+Real.sin t • (Complex.I • (z:C2)) := by
  rw [phasePath_ambient,Complex.exp_ofReal_mul_I]
  ext i
  change ((Real.cos t:ℂ)+(Real.sin t:ℂ)*Complex.I)*((z:C2) i)=
    (Real.cos t:ℂ)*((z:C2) i)+(Real.sin t:ℂ)*(Complex.I*((z:C2) i))
  ring

theorem phase_ambient_smooth (z : S3) : ContDiff ℝ ∞ (fun t => (phasePath z t:C2)) := by
  simp only [phase_trig]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem phase_path_smooth (z : S3) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (phasePath z) := by
  have H := (phase_ambient_smooth z).contMDiff.codRestrict_sphere (n:=3) (fun t => (phasePath z t).property)
  exact H

theorem phase_ambient_derivative (z : S3) (t : ℝ) :
    HasDerivAt (fun u => (phasePath z u:C2)) (Complex.I • (phasePath z t:C2)) t := by
  simp only [phase_trig]
  have H := ((Real.hasDerivAt_cos t).smul_const (z:C2)).add
    ((Real.hasDerivAt_sin t).smul_const (Complex.I • (z:C2)))
  convert H using 1
  ext i
  have hre (a : ℝ) (v : C2) : (a • v) i=(a:ℂ)*v i := rfl
  simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,hre]
  change Complex.I*((Real.cos t:ℂ)*((z:C2) i)+(Real.sin t:ℂ)*(Complex.I*((z:C2) i)))=
    ((-Real.sin t:ℝ):ℂ)*((z:C2) i)+(Real.cos t:ℂ)*(Complex.I*((z:C2) i))
  rw [Complex.ofReal_neg]
  calc
    _=(Complex.I*(Real.cos t:ℂ)+(Real.sin t:ℂ)*Complex.I^2)*((z:C2) i) := by ring
    _=_ := by rw [Complex.I_sq]; ring

def phaseVelocity (z : S3) (t : ℝ) : T3 (phasePath z t) :=
  mfderiv 𝓘(ℝ) (𝓡 3) (phasePath z) t 1

theorem phase_velocity_actual (z : S3) (t : ℝ) :
    inc3 (phasePath z t) (phaseVelocity z t)=Complex.I • (phasePath z t:C2) := by
  have HD : MDifferentiableAt (𝓡 3) 𝓘(ℝ,C2) (Subtype.val : S3→C2) (phasePath z t) :=
    (contMDiff_coe_sphere (m:=∞) (n:=3) (E:=C2)).mdifferentiableAt (by simp)
  have HC := (phase_path_smooth z).mdifferentiableAt (by simp) (x:=t)
  have H := mfderiv_comp_apply t HD HC (1:ℝ)
  rw [mfderiv_eq_fderiv] at H
  change deriv (fun u => (phasePath z u:C2)) t=inc3 (phasePath z t) (phaseVelocity z t) at H
  rw [H.symm,(phase_ambient_derivative z t).deriv]

theorem phase_velocity_vertical (z : S3) (t : ℝ) :
    phaseVelocity z t=vertical (phasePath z t) :=
  inc3_injective _ ((phase_velocity_actual z t).trans (vertical_actual _).symm)

theorem matrixRead_injective : Function.Injective matrixRead := by
  intro p q h
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem phase_fiber (z : S3) : Set.range (phasePath z)=hopf ⁻¹' {hopf z} := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    change hopf (phasePath z t)=hopf z
    apply Subtype.ext
    have H := phase_projection (toUnit3 z) t
    change hopfMatrix (toUnit3 (phasePath z t))=hopfMatrix (toUnit3 z) at H
    rw [←true_matrix_projection,←true_matrix_projection] at H
    have HE := matrixRead_injective H
    have HH := congrArg (fun x : R3 => (2:ℝ) • x) HE
    simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using HH
  · intro h
    have hm : hopf p=hopf z := h
    have H : hopfMatrix (toUnit3 p)=hopfMatrix (toUnit3 z) := by
      rw [←true_matrix_projection,←true_matrix_projection,hm]
    obtain ⟨t,ht⟩ := (actual_fiber_eq (toUnit3 p) (toUnit3 z)).mpr H
    exact ⟨t,Subtype.ext (congrArg (fun u : UnitPoint C2 => (u:C2)) ht)⟩

theorem phase_orbit_period (z : S3) (s t : ℝ) :
    phasePath z s=phasePath z t ↔ ∃ k : ℤ,s=t+k*(2*Real.pi) := by
  have hz : inner ℂ (z:C2) (z:C2)=1 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hn : ‖(z:C2)‖=1 := (toUnit3 z).property
    rw [hn]; norm_num
  constructor
  · intro h
    have h' := congrArg (fun p : S3 => inner ℂ (z:C2) (p:C2)) h
    change inner ℂ (z:C2) (phasePath z s:C2)=inner ℂ (z:C2) (phasePath z t:C2) at h'
    rw [phasePath_ambient,phasePath_ambient,inner_smul_right,inner_smul_right,hz,mul_one,mul_one] at h'
    have H : Circle.exp s=Circle.exp t := Subtype.ext h'
    exact Circle.exp_eq_exp.mp H
  · intro h
    have H := congrArg (fun c : Circle => (c:ℂ)) (Circle.exp_eq_exp.mpr h)
    apply Subtype.ext
    rw [phasePath_ambient,phasePath_ambient]
    rw [show Complex.exp ((s:ℂ)*Complex.I)=Complex.exp ((t:ℂ)*Complex.I) from H]

/-- The genuine fiber curve has Berger speed epsilon at every point,
so its full-turn arclength is 2*pi*epsilon. -/
def fiberSpeed (ε : ℝ) (z : S3) (t : ℝ) : ℝ :=
  Real.sqrt (berger ε (phasePath z t) (phaseVelocity z t) (phaseVelocity z t))

theorem fiber_speed (ε : ℝ) (he : 0<ε) (z : S3) (t : ℝ) : fiberSpeed ε z t=ε := by
  rw [fiberSpeed,phase_velocity_vertical,berger,dp_vertical_zero,vertical_read_one,targetMetric]
  simp [Real.sqrt_sq he.le]

def fiberLength (ε : ℝ) (z : S3) : ℝ := ∫ t in 0..2*Real.pi, fiberSpeed ε z t

theorem fiber_length (ε : ℝ) (he : 0<ε) (z : S3) :
    fiberLength ε z=2*Real.pi*ε := by
  rw [fiberLength,show fiberSpeed ε z=(fun _ : ℝ => ε) from funext (fiber_speed ε he z)]
  simp [intervalIntegral.integral_const]

/-- Actual fiber integral over the actual half-radius base: each fiber is
the image of its actual full-turn arc, independent of the chosen start. -/
def fiberStart (p : S2) : S3 := Classical.choose (hopf_surjective p)

theorem fiberStart_projection (p : S2) : hopf (fiberStart p)=p :=
  Classical.choose_spec (hopf_surjective p)

def fiberIntegral (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : S2, ENNReal.ofReal (fiberLength ε (fiberStart p)) ∂baseArea

theorem volume_by_fiber_integral (ε : ℝ) (he : 0<ε) :
    fiberIntegral ε=ENNReal.ofReal (2*Real.pi^2*ε) := by
  rw [fiberIntegral,show (fun p : S2 => ENNReal.ofReal (fiberLength ε (fiberStart p)))=
      (fun _ => ENNReal.ofReal (2*Real.pi*ε)) from funext fun p => congrArg ENNReal.ofReal (fiber_length ε he (fiberStart p)),
    lintegral_const,base_area_total,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Math Workspace anchor: h-179caf527df29923
Exercise 23.4: genuine Berger determinant density, and a second direct
fiber integral (the true horizontal block and actual vertical scalar
block give the pointwise local product of volume forms). -/
theorem berger_source_volume (ε : ℝ) (he : 0<ε) :
    (∀ z : S3,volumeDensity ε z=ε) ∧
    bergerVolume ε univ=ENNReal.ofReal (2*Real.pi^2*ε) ∧
    baseArea univ=ENNReal.ofReal Real.pi ∧
    (∀ z : S3,fiberLength ε z=2*Real.pi*ε) ∧
    fiberIntegral ε=bergerVolume ε univ :=
  ⟨density_scale ε he,berger_volume_by_density ε he,base_area_total,fiber_length ε he,
    (volume_by_fiber_integral ε he).trans (berger_volume_by_density ε he).symm⟩

end
end MathLibrary.DifferentialGeometry.BergerVolume
