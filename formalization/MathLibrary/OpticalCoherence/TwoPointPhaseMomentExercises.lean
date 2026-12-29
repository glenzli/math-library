import MathLibrary.OpticalCoherence.FixedModulusMomentExercises

open MeasureTheory Filter Set
open scoped ENNReal NNReal ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section TwoPointPhase
variable [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)]

/-- Math Workspace anchor: h-5238302d291c42b9。真实二点复随机场矩、平均曲线与相位分布极值。 -/
def phaseOppositeA : Fin 2→ℂ := ![1,-1]
/-- Math Workspace anchor: h-5238302d291c42b9。真实二点复随机场矩、平均曲线与相位分布极值。 -/
def phaseOppositeB : Fin 2→ℂ := ![Complex.I,-Complex.I]

/-- Math Workspace anchor: h-5238302d291c42b9。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem phase_opposite_actual_moments :
    let ν:=twoPointMomentMeasure (1/2)
    (∫ ω,phaseOppositeA ω ∂ν)=0 ∧ (∫ ω,phaseOppositeB ω ∂ν)=0 ∧
      intensity ν phaseOppositeA=1 ∧ intensity ν phaseOppositeB=1 ∧ cross ν phaseOppositeA phaseOppositeB=Complex.I := by
  dsimp only
  unfold intensity cross
  repeat' rw [two_point_moment_integral (1/2) (by norm_num) (by norm_num)]
  norm_num [phaseOppositeA,phaseOppositeB,map_ofNat]
  change (((1/2:ℝ):ℂ)*Complex.I)+(((1/2:ℝ):ℂ)*Complex.I)=Complex.I
  push_cast
  ring

/-- Math Workspace anchor: h-5238302d291c42b9。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem phase_opposite_actual_fringe (φ:ℝ) :
    intensity (twoPointMomentMeasure (1/2)) (combined phaseOppositeA phaseOppositeB (phase φ))=2-2*Real.sin φ := by
  let ν:=twoPointMomentMeasure (1/2)
  letI:IsProbabilityMeasure ν:=two_point_moment_probability _ (by norm_num) (by norm_num)
  have hA:MemLp phaseOppositeA 2 ν:=MemLp.of_discrete
  have hB:MemLp phaseOppositeB 2 ν:=MemLp.of_discrete
  obtain ⟨_,_,h1,h2,hC⟩:=phase_opposite_actual_moments
  rw [(mean_fringe hA hB φ).2,h1,h2,hC]
  have he:=fringe_re_im 2 Complex.I φ
  rw [show (1:ℝ)+1=2 by norm_num]
  simpa [fringe] using he

/-- Math Workspace anchor: h-5238302d291c42b9。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem phase_opposite_actual_extrema :
    let ν:=twoPointMomentMeasure (1/2)
    let J:=fun φ:ℝ=>intensity ν (combined phaseOppositeA phaseOppositeB (phase φ))
    IsGreatest (Set.range J) 4 ∧ IsLeast (Set.range J) 0 ∧
    (∀ φ,J φ=4 ↔ ∃ k:ℤ,φ=-Real.pi/2+(k:ℝ)*(2*Real.pi)) ∧
    (∀ φ,J φ=0 ↔ ∃ k:ℤ,φ=Real.pi/2+(k:ℝ)*(2*Real.pi)) ∧
    visibility (intensity ν phaseOppositeA) (intensity ν phaseOppositeB) (cross ν phaseOppositeA phaseOppositeB)=1 := by
  dsimp only
  let ν:=twoPointMomentMeasure (1/2)
  letI:IsProbabilityMeasure ν:=two_point_moment_probability _ (by norm_num) (by norm_num)
  have hA:MemLp phaseOppositeA 2 ν:=MemLp.of_discrete
  have hB:MemLp phaseOppositeB 2 ν:=MemLp.of_discrete
  have h:=mean_fringe_extrema hA hB
  dsimp only at h
  obtain ⟨_,_,h1,h2,hC⟩:=phase_opposite_actual_moments
  rw [h1,h2,hC] at h ⊢
  norm_num [Complex.arg_I,visibility,min_intensity,max_intensity] at h ⊢
  rw [show Real.pi-Real.pi/2=Real.pi/2 by ring] at h
  simpa [ν,neg_div,one_div] using h

/-- Math Workspace anchor: h-5238302d291c42b9。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem phase_opposite_averaging_difference (φ:ℝ) :
    let ν:=twoPointMomentMeasure (1/2)
    (∫ ω,combined phaseOppositeA phaseOppositeB (phase φ) ω ∂ν)=0 ∧
      ‖(∫ ω,phaseOppositeA ω ∂ν)+phase φ*(∫ ω,phaseOppositeB ω ∂ν)‖^2=0 ∧
      intensity ν (combined phaseOppositeA phaseOppositeB (phase 0))=2 := by
  dsimp only
  obtain ⟨hA,hB,_,_,_⟩:=phase_opposite_actual_moments
  refine ⟨?_,by rw [hA,hB];simp,by rw [phase_opposite_actual_fringe];simp⟩
  rw [two_point_moment_integral (1/2) (by norm_num) (by norm_num)]
  simp [phaseOppositeA,phaseOppositeB,combined]
  change (((2⁻¹:ℝ):ℂ)*1)+(((2⁻¹:ℝ):ℂ)*(phase φ*Complex.I))+(-(((1-2⁻¹:ℝ):ℂ)*1)+ -(((1-2⁻¹:ℝ):ℂ)*(phase φ*Complex.I)))=0
  push_cast
  ring

/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
def twoPhaseA : Fin 2→ℂ := fun _=>1
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
def twoPhaseB (α:ℝ) : Fin 2→ℂ := ![1,phase α]
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
def twoPhaseCross (p α:ℝ) : ℂ := (p:ℂ)+((1-p:ℝ):ℂ)*phase α
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
def twoPhaseV (p α:ℝ) : ℝ := ‖twoPhaseCross p α‖

/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_actual_moments (p α:ℝ) (hp:0≤p) (hP:p≤1) :
    let ν:=twoPointMomentMeasure p
    intensity ν twoPhaseA=1 ∧ intensity ν (twoPhaseB α)=1 ∧ cross ν twoPhaseA (twoPhaseB α)=twoPhaseCross p α := by
  dsimp only
  unfold intensity cross
  repeat' rw [two_point_moment_integral p hp hP]
  simp [twoPhaseA,twoPhaseB,norm_phase,twoPhaseCross]
  change ((p:ℂ)*1)+(((1-p:ℝ):ℂ)*phase α)=_
  push_cast
  ring

/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_actual_visibility (p α:ℝ) (hp:0≤p) (hP:p≤1) :
    let ν:=twoPointMomentMeasure p
    visibility (intensity ν twoPhaseA) (intensity ν (twoPhaseB α)) (cross ν twoPhaseA (twoPhaseB α))=twoPhaseV p α := by
  obtain ⟨h1,h2,hC⟩:=two_phase_actual_moments p α hp hP
  dsimp only
  rw [h1,h2,hC]
  unfold visibility min_intensity max_intensity twoPhaseV
  ring_nf

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_norm_square (p α:ℝ) :
    twoPhaseV p α ^ 2=p^2+(1-p)^2+2*p*(1-p)*Real.cos α := by
  unfold twoPhaseV twoPhaseCross
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,phase,Complex.exp_re,Complex.exp_im]
  nlinarith [Real.sin_sq_add_cos_sq α]

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_norm_square_half (p α:ℝ) :
    twoPhaseV p α ^ 2=1-4*p*(1-p)*Real.sin (α/2)^2 := by
  rw [two_phase_norm_square,show α=2*(α/2) from by ring,Real.cos_two_mul]
  rw [show 2*(α/2)/2=α/2 from by ring]
  nlinarith [Real.sin_sq_add_cos_sq (α/2)]

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_nonneg (p α:ℝ):0≤twoPhaseV p α:=norm_nonneg _

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_minimum (p α:ℝ) (ha:0≤α) (hA:α≤Real.pi) :
    Real.cos (α/2)≤twoPhaseV p α ∧
      (twoPhaseV p α=Real.cos (α/2) ↔ α=0 ∨ p=1/2) := by
  have hc:=Real.cos_nonneg_of_mem_Icc (x:=α/2) ⟨by linarith [Real.pi_pos],by linarith⟩
  have he:twoPhaseV p α ^ 2=Real.cos (α/2)^2+4*(p-1/2)^2*Real.sin (α/2)^2:=by
    rw [two_phase_norm_square_half]
    nlinarith [Real.sin_sq_add_cos_sq (α/2)]
  have hv:=two_phase_nonneg p α
  have hb:Real.cos (α/2)≤twoPhaseV p α:=by
    nlinarith [mul_nonneg (sq_nonneg (p-1/2)) (sq_nonneg (Real.sin (α/2)))]
  refine ⟨hb,?_⟩
  constructor
  · intro hh
    rw [hh] at he
    by_cases h0:α=0
    · exact Or.inl h0
    · have hs:=Real.sin_pos_of_pos_of_lt_pi (x:=α/2) (by linarith [lt_of_le_of_ne ha (Ne.symm h0)]) (by linarith [Real.pi_pos])
      right
      have hp:(p-1/2)^2=0:=by
        have hprod:4*(p-1/2)^2*Real.sin (α/2)^2=0:=by linarith
        have hsq:Real.sin (α/2)^2≠0:=pow_ne_zero _ (ne_of_gt hs)
        exact (mul_eq_zero.mp (mul_eq_zero.mp hprod |>.resolve_right hsq)).resolve_left (by norm_num)
      nlinarith
  · rintro (h0|hhalf)
    · rw [h0] at he ⊢
      simp at he ⊢
      rcases he with he|he
      · exact he
      · linarith [two_phase_nonneg p 0]
    · rw [hhalf] at he ⊢
      norm_num at he
      nlinarith [two_phase_nonneg (1/2) α]


omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_zero_iff (p α:ℝ) (ha:0≤α) (hA:α≤Real.pi) :
    twoPhaseV p α=0 ↔ α=Real.pi ∧ p=1/2 := by
  obtain ⟨hb,he⟩:=two_phase_minimum p α ha hA
  constructor
  · intro h
    have hc:Real.cos (α/2)=0:=le_antisymm (h ▸ hb) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩)
    have hα:α=Real.pi:=by
      by_contra! hn
      have hh:=Real.cos_pos_of_mem_Ioo (x:=α/2) ⟨by linarith [Real.pi_pos],by linarith [lt_of_le_of_ne hA hn]⟩
      linarith
    have hp:α=0 ∨ p=1/2:=he.mp (h.trans hc.symm)
    exact ⟨hα,hp.resolve_left (by rw [hα];exact ne_of_gt Real.pi_pos)⟩
  · rintro ⟨rfl,rfl⟩
    have h:=he.mpr (Or.inr rfl)
    simpa using h

omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_one_iff (p α:ℝ) (hp:0≤p) (hP:p≤1) (ha:0≤α) (hA:α≤Real.pi) :
    twoPhaseV p α=1 ↔ α=0 ∨ p=0 ∨ p=1 := by
  have he:=two_phase_norm_square_half p α
  have hv:=two_phase_nonneg p α
  constructor
  · intro h
    rw [h] at he
    by_cases h0:α=0
    · exact Or.inl h0
    · right
      have hs:=Real.sin_pos_of_pos_of_lt_pi (x:=α/2) (by linarith [lt_of_le_of_ne ha (Ne.symm h0)]) (by linarith [Real.pi_pos])
      have hz:4*p*(1-p)*Real.sin (α/2)^2=0:=by linarith
      have h1:= (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (ne_of_gt hs))
      rcases mul_eq_zero.mp h1 with h2|h2
      · exact Or.inl ((mul_eq_zero.mp h2).resolve_left (by norm_num))
      · exact Or.inr (by linarith)
  · rintro (rfl|rfl|rfl)
    · rw [zero_div,Real.sin_zero] at he
      nlinarith
    · norm_num at he
      rcases he with he|he
      · exact he
      · linarith
    · norm_num at he
      rcases he with he|he
      · exact he
      · linarith

/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_actual_fringe_extrema (p α:ℝ) (hp:0≤p) (hP:p≤1) :
    let ν:=twoPointMomentMeasure p
    let J:=fun φ:ℝ=>intensity ν (combined twoPhaseA (twoPhaseB α) (phase φ))
    IsGreatest (Set.range J) (2+2*twoPhaseV p α) ∧ IsLeast (Set.range J) (2-2*twoPhaseV p α) := by
  dsimp only
  let ν:=twoPointMomentMeasure p
  letI:IsProbabilityMeasure ν:=two_point_moment_probability _ hp hP
  have hA:MemLp twoPhaseA 2 ν:=MemLp.of_discrete
  have hB:MemLp (twoPhaseB α) 2 ν:=MemLp.of_discrete
  obtain ⟨h1,h2,hC⟩:=two_phase_actual_moments p α hp hP
  have h:=mean_fringe_extrema hA hB
  dsimp only at h
  rw [h1,h2,hC,show (1:ℝ)+1=2 by norm_num] at h
  exact ⟨by simpa [twoPhaseV,ν] using h.1,by simpa [twoPhaseV,ν] using h.2.1⟩

/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_actual_flat_dark (p α:ℝ) (hp:0≤p) (hP:p≤1) (ha:0≤α) (hA:α≤Real.pi) :
    let ν:=twoPointMomentMeasure p
    let J:=fun φ:ℝ=>intensity ν (combined twoPhaseA (twoPhaseB α) (phase φ))
    ((∀ φ ψ:ℝ,J φ=J ψ) ↔ α=Real.pi ∧ p=1/2) ∧
    ((∃ φ:ℝ,IsLeast (Set.range J) (J φ) ∧ J φ=0) ↔ α=0 ∨ p=0 ∨ p=1) := by
  dsimp only
  obtain ⟨hmax,hmin⟩:=two_phase_actual_fringe_extrema p α hp hP
  refine ⟨?_,?_⟩
  · rw [←two_phase_zero_iff p α ha hA]
    constructor
    · intro h
      obtain ⟨φ,hφ⟩:=hmax.1
      obtain ⟨ψ,hψ⟩:=hmin.1
      have hsame:=h φ ψ
      change intensity (twoPointMomentMeasure p) (combined twoPhaseA (twoPhaseB α) (phase φ))=_ at hφ
      change intensity (twoPointMomentMeasure p) (combined twoPhaseA (twoPhaseB α) (phase ψ))=_ at hψ
      rw [hφ,hψ] at hsame
      linarith
    · intro h φ ψ
      have hbounds (φ:ℝ) :
        intensity (twoPointMomentMeasure p) (combined twoPhaseA (twoPhaseB α) (phase φ))=2:=by
        have hl:=hmin.2 ⟨φ,rfl⟩
        have hu:=hmax.2 ⟨φ,rfl⟩
        rw [h] at hl hu
        change _≤ intensity (twoPointMomentMeasure p) (combined twoPhaseA (twoPhaseB α) (phase φ)) at hl
        change intensity (twoPointMomentMeasure p) (combined twoPhaseA (twoPhaseB α) (phase φ))≤_ at hu
        linarith
      exact (hbounds φ).trans (hbounds ψ).symm
  · rw [←two_phase_one_iff p α hp hP ha hA]
    constructor
    · rintro ⟨φ,hφ,h0⟩
      have hEq:=hmin.unique hφ
      rw [h0] at hEq
      linarith
    · intro h
      obtain ⟨φ,hφ⟩:=hmin.1
      dsimp only at hφ
      refine ⟨φ,?_,?_⟩
      · rw [hφ]
        exact hmin
      · rw [hφ,h]
        norm_num


omit [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-5238302d291c42b9。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem phase_opposite_samples_at_zero :
    combined phaseOppositeA phaseOppositeB (phase 0) 0=1+Complex.I ∧
    combined phaseOppositeA phaseOppositeB (phase 0) 1= -(1+Complex.I) ∧
    ‖combined phaseOppositeA phaseOppositeB (phase 0) 0‖^2=2 ∧
    ‖combined phaseOppositeA phaseOppositeB (phase 0) 1‖^2=2 := by
  norm_num [combined,phaseOppositeA,phaseOppositeB,phase,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_actual_visibility_square (p α:ℝ) (hp:0≤p) (hP:p≤1) :
    let ν:=twoPointMomentMeasure p
    let V:=visibility (intensity ν twoPhaseA) (intensity ν (twoPhaseB α)) (cross ν twoPhaseA (twoPhaseB α))
    V^2=p^2+(1-p)^2+2*p*(1-p)*Real.cos α ∧ V^2=1-4*p*(1-p)*Real.sin (α/2)^2 := by
  dsimp only
  rw [two_phase_actual_visibility p α hp hP]
  exact ⟨two_phase_norm_square p α,two_phase_norm_square_half p α⟩

/-- Math Workspace anchor: h-5da8df4b07747c51。真实二点复随机场矩、平均曲线与相位分布极值。 -/
theorem two_phase_actual_visibility_minimizer (p α:ℝ) (hp:0≤p) (hP:p≤1) (ha:0≤α) (hA:α≤Real.pi) :
    let W:=fun q:ℝ=>visibility (intensity (twoPointMomentMeasure q) twoPhaseA)
      (intensity (twoPointMomentMeasure q) (twoPhaseB α)) (cross (twoPointMomentMeasure q) twoPhaseA (twoPhaseB α))
    IsLeast (W '' Set.Icc 0 1) (Real.cos (α/2)) ∧ (W p=Real.cos (α/2) ↔ α=0 ∨ p=1/2) := by
  dsimp only
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
    dsimp only
    rw [two_phase_actual_visibility (1/2) α (by norm_num) (by norm_num)]
    exact (two_phase_minimum (1/2) α ha hA).2.mpr (Or.inr rfl)
  · rintro _ ⟨q,hq,rfl⟩
    dsimp only
    rw [two_phase_actual_visibility q α hq.1 hq.2]
    exact (two_phase_minimum q α ha hA).1
  · rw [two_phase_actual_visibility p α hp hP]
    exact (two_phase_minimum p α ha hA).2

end TwoPointPhase

end MathLibrary.OpticalCoherence
