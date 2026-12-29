import MathLibrary.OpticalCoherence.FourCycleCompletion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Matrix Complex Set
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
def cyclePhaseFactor (θ φ:ℝ) : ℂ := Complex.exp (((φ-θ:ℝ):ℂ)*Complex.I)
/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
def cyclePhaseEdge (θ φ:ℝ) (a:ℂ) : ℂ := cyclePhaseFactor θ φ*a

/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_factor_norm (θ φ:ℝ) : ‖cyclePhaseFactor θ φ‖=1 := by
  exact Complex.norm_exp_ofReal_mul_I (φ-θ)

/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_factor_trans (θ φ ψ:ℝ) : cyclePhaseFactor θ φ*cyclePhaseFactor φ ψ=cyclePhaseFactor θ ψ := by
  unfold cyclePhaseFactor
  rw [←Complex.exp_add]
  push_cast
  ring_nf

/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_factor_conj (θ φ:ℝ) : conj (cyclePhaseFactor θ φ)=cyclePhaseFactor φ θ := by
  unfold cyclePhaseFactor
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_edge_norm (θ φ:ℝ) (a:ℂ) : ‖cyclePhaseEdge θ φ a‖=‖a‖ := by
  rw [cyclePhaseEdge,norm_mul,cycle_phase_factor_norm,one_mul]

/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_centers (a b c d:ℂ) (t1 t2 t3 t4:ℝ) :
    let a':=cyclePhaseEdge t1 t2 a
    let b':=cyclePhaseEdge t2 t3 b
    let c':=cyclePhaseEdge t3 t4 c
    let d':=cyclePhaseEdge t4 t1 d
    a'*b'=cyclePhaseFactor t1 t3*(a*b) ∧
      conj (c'*d')=cyclePhaseFactor t1 t3*conj (c*d) := by
  dsimp only
  constructor
  · unfold cyclePhaseEdge
    calc
      _=(cyclePhaseFactor t1 t2*cyclePhaseFactor t2 t3)*(a*b) := by ring
      _=_ := by rw [cycle_phase_factor_trans]
  · unfold cyclePhaseEdge
    rw [show cyclePhaseFactor t3 t4*c*(cyclePhaseFactor t4 t1*d) =
        (cyclePhaseFactor t3 t4*cyclePhaseFactor t4 t1)*(c*d) by ring,
      cycle_phase_factor_trans,map_mul,cycle_phase_factor_conj]

/-- Math Workspace anchor: h-067200a75d5ee498。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_feasibility_invariant (a b c d:ℂ) (t1 t2 t3 t4:ℝ)
    (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hd:‖d‖≤1) :
    let a':=cyclePhaseEdge t1 t2 a
    let b':=cyclePhaseEdge t2 t3 b
    let c':=cyclePhaseEdge t3 t4 c
    let d':=cyclePhaseEdge t4 t1 d
    (∃ x y:ℂ,(fourCycleMatrix a' b' c' d' x y).PosSemidef) ↔
      ∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef := by
  dsimp only
  have h:=cycle_phase_centers a b c d t1 t2 t3 t4
  rw [four_cycle_psd_iff_center_distance _ _ _ _ (by simpa [cycle_phase_edge_norm] using ha)
    (by simpa [cycle_phase_edge_norm] using hb) (by simpa [cycle_phase_edge_norm] using hc)
    (by simpa [cycle_phase_edge_norm] using hd),four_cycle_psd_iff_center_distance _ _ _ _ ha hb hc hd,
    h.1,h.2,←mul_sub,norm_mul,cycle_phase_factor_norm,one_mul]
  simp [fourCycleRadius,cycle_phase_edge_norm]

/-- Math Workspace anchor: h-5bde92b937a31354。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_distance_sq (a b c d:ℂ) :
    ‖a*b-conj (c*d)‖^2=(‖a‖*‖b‖)^2+(‖c‖*‖d‖)^2-
      2*(‖a‖*‖b‖)*(‖c‖*‖d‖)*Real.cos ((a*b*c*d).arg) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_conj,Complex.conj_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,norm_mul]
  rw [show (a*b*(c*d)).re=(a*b*c*d).re by ring_nf]
  rw [←Complex.norm_mul_cos_arg, norm_mul,norm_mul,norm_mul]
  ring

/-- Math Workspace anchor: h-5bde92b937a31354。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_cos_iff (a b c d:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hd:‖d‖≤1)
    (ha0:a≠0) (hb0:b≠0) (hc0:c≠0) (hd0:d≠0) :
    let p:=‖a‖*‖b‖
    let q:=‖c‖*‖d‖
    (∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      (p^2+q^2-(fourCycleRadius a b+fourCycleRadius c d)^2)/(2*p*q)≤Real.cos ((a*b*c*d).arg) := by
  dsimp only
  have hp:0<‖a‖*‖b‖:=mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hb0)
  have hq:0<‖c‖*‖d‖:=mul_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr hd0)
  have hpos:0<2*(‖a‖*‖b‖)*(‖c‖*‖d‖):=mul_pos (mul_pos (by norm_num) hp) hq
  have hrad:0≤fourCycleRadius a b+fourCycleRadius c d:=add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [four_cycle_psd_iff_center_distance _ _ _ _ ha hb hc hd,←sq_le_sq₀ (norm_nonneg _) hrad,
    cycle_phase_distance_sq,div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Math Workspace anchor: h-5bde92b937a31354。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_threshold_impossible (T φ:ℝ) (h:1<T): ¬T≤Real.cos φ :=
  not_le.mpr ((Real.cos_le_one φ).trans_lt h)

/-- Math Workspace anchor: h-5bde92b937a31354。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_threshold_all (T φ:ℝ) (h:T≤-1): T≤Real.cos φ := h.trans (Real.neg_one_le_cos φ)

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_equal_radius (a b:ℂ) (η:ℝ) (hη0:0≤η) (hη1:η≤1) (ha:‖a‖=η) (hb:‖b‖=η) :
    fourCycleRadius a b=1-η^2 := by
  unfold fourCycleRadius
  rw [ha,hb,←pow_two]
  exact Real.sqrt_sq (by nlinarith)

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_equal_norm_distance (a b c d:ℂ) (η:ℝ) (ha:‖a‖=η) (hb:‖b‖=η) (hc:‖c‖=η) (hd:‖d‖=η) :
    ‖a*b-conj (c*d)‖=2*η^2*|Real.sin ((a*b*c*d).arg/2)| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [cycle_phase_distance_sq,ha,hb,hc,hd]
  simp only [mul_pow,sq_abs]
  have hcos: Real.cos ((a*b*c*d).arg)=1-2*Real.sin ((a*b*c*d).arg/2)^2 := by
    rw [←Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  rw [hcos]
  ring

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_equal_norm_feasible (a b c d:ℂ) (η:ℝ) (hη0:0<η) (hη1:η≤1)
    (ha:‖a‖=η) (hb:‖b‖=η) (hc:‖c‖=η) (hd:‖d‖=η) :
    (∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      η^2*|Real.sin ((a*b*c*d).arg/2)|≤1-η^2 := by
  rw [four_cycle_psd_iff_center_distance _ _ _ _ (ha.symm ▸ hη1) (hb.symm ▸ hη1) (hc.symm ▸ hη1) (hd.symm ▸ hη1),
    cycle_equal_norm_distance _ _ _ _ η ha hb hc hd,cycle_equal_radius _ _ η hη0.le hη1 ha hb,
    cycle_equal_radius _ _ η hη0.le hη1 hc hd]
  constructor <;> intro h <;> linarith

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_small_equal_radius_all (a b c d:ℂ) (η:ℝ) (hη0:0<η) (hη1:η≤1)
    (hsmall:η≤1/Real.sqrt 2) (ha:‖a‖=η) (hb:‖b‖=η) (hc:‖c‖=η) (hd:‖d‖=η) :
    ∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef := by
  apply (cycle_equal_norm_feasible _ _ _ _ η hη0 hη1 ha hb hc hd).mpr
  have hs: η^2≤1/2:=by
    have h:= (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))).mp hsmall
    have ht : (η*Real.sqrt 2)^2≤1^2 := (sq_le_sq₀ (by positivity) (by norm_num)).mpr h
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at ht
    linarith
  have hsin:=Real.abs_sin_le_one ((a*b*c*d).arg/2)
  nlinarith [mul_le_mul_of_nonneg_left hsin (sq_nonneg η)]

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_sin_half_abs_principal (φ:ℝ) (hφ:|φ|≤Real.pi) (T:ℝ) (hT0:0≤T) (hT1:T≤1) :
    |Real.sin (φ/2)|≤T ↔ |φ|≤2*Real.arcsin T := by
  have hhalf: |φ/2|≤Real.pi/2:=by rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];linarith
  have harg: |φ|/2∈Icc (-(Real.pi/2)) (Real.pi/2):=⟨by linarith [abs_nonneg φ,Real.pi_pos],by linarith⟩
  have ht:=Real.arcsin_mem_Icc T
  have he:|Real.sin (φ/2)|=Real.sin (|φ|/2) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos]),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [he]
  conv_lhs => rw [←Real.sin_arcsin (by linarith) hT1]
  rw [Real.strictMonoOn_sin.le_iff_le harg ht]
  constructor <;> intro h <;> linarith

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_large_equal_radius_phase (a b c d:ℂ) (η:ℝ) (hη0:0<η) (hη1:η≤1)
    (hlarge:1/Real.sqrt 2<η) (ha:‖a‖=η) (hb:‖b‖=η) (hc:‖c‖=η) (hd:‖d‖=η) :
    (∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      |(a*b*c*d).arg|≤2*Real.arcsin ((1-η^2)/η^2) := by
  rw [cycle_equal_norm_feasible _ _ _ _ η hη0 hη1 ha hb hc hd]
  have ht:0≤(1-η^2)/η^2:=div_nonneg (by nlinarith) (sq_nonneg η)
  have ht':(1-η^2)/η^2≤1:=by
    have h:= (div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))).mp hlarge
    have hh : (1:ℝ)^2<(η*Real.sqrt 2)^2 := (sq_lt_sq₀ (by norm_num) (by positivity)).mpr h
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at hh
    apply (div_le_iff₀ (sq_pos_of_pos hη0)).mpr
    linarith
  have hphase:=cycle_sin_half_abs_principal ((a*b*c*d).arg) (Complex.abs_arg_le_pi _) ((1-η^2)/η^2) ht ht'
  constructor
  · intro h
    exact hphase.mp ((le_div_iff₀ (sq_pos_of_pos hη0)).mpr (by simpa [mul_comm] using h))
  · intro h
    exact (by simpa [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hη0)).mp (hphase.mpr h))

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_unit_equal_radius_phase (a b c d:ℂ) (ha:‖a‖=1) (hb:‖b‖=1) (hc:‖c‖=1) (hd:‖d‖=1) :
    (∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔ (a*b*c*d).arg=0 := by
  have hlarge:(1:ℝ)/Real.sqrt 2<1 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)),one_mul]
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [cycle_large_equal_radius_phase _ _ _ _ 1 (by norm_num) (by norm_num) hlarge ha hb hc hd]
  norm_num

/-- Math Workspace anchor: h-5bde92b937a31354。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_realization_of_norms (r s t u φ:ℝ) (hr:0<r) (hs:0<s) (ht:0<t) (hu:0<u)
    (hφ:φ∈Ioc (-Real.pi) Real.pi) :
    ∃ a b c d:ℂ, ‖a‖=r ∧ ‖b‖=s ∧ ‖c‖=t ∧ ‖d‖=u ∧ (a*b*c*d).arg=φ := by
  refine ⟨(r:ℂ),(s:ℂ),(t:ℂ),(u:ℂ)*Complex.exp ((φ:ℂ)*Complex.I),?_,?_,?_,?_,?_⟩
  · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  · simp [Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
  · rw [show (r:ℂ)*(s:ℂ)*(t:ℂ)*((u:ℂ)*Complex.exp ((φ:ℂ)*Complex.I)) =
        ((r*s*t*u:ℝ):ℂ)*Complex.exp ((φ:ℂ)*Complex.I) by push_cast;ring,
      Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity : 0<r*s*t*u) hφ

/-- Math Workspace anchor: h-e3c999c38b1c7b83。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_equal_norm_phase_realization (η φ:ℝ) (hη:0<η) (hφ:φ∈Ioc (-Real.pi) Real.pi) :
    ∃ a b c d:ℂ, ‖a‖=η ∧ ‖b‖=η ∧ ‖c‖=η ∧ ‖d‖=η ∧ (a*b*c*d).arg=φ :=
  cycle_phase_realization_of_norms η η η η φ hη hη hη hη hφ

/-- Math Workspace anchor: h-5bde92b937a31354。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_phase_actual_threshold (a b c d:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hd:‖d‖≤1)
    (ha0:a≠0) (hb0:b≠0) (hc0:c≠0) (hd0:d≠0) :
    let p:=‖a‖*‖b‖
    let q:=‖c‖*‖d‖
    let T:=(p^2+q^2-(fourCycleRadius a b+fourCycleRadius c d)^2)/(2*p*q)
    (1<T → ¬∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ∧
      (T≤-1 → ∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) := by
  dsimp only
  have he:=cycle_phase_cos_iff a b c d ha hb hc hd ha0 hb0 hc0 hd0
  dsimp only at he
  rw [he]
  exact ⟨fun h=>cycle_phase_threshold_impossible _ _ h,fun h=>cycle_phase_threshold_all _ _ h⟩

end MathLibrary.OpticalCoherence
