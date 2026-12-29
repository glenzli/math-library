import MathLibrary.OpticalCoherence.FourCyclePhase

open Matrix Complex Set
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-af7a3ca8bef60d09。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_three_quarters_large : (1:ℝ)/Real.sqrt 2<3/4 := by
  rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))]
  have hs:0≤(3/4:ℝ)*Real.sqrt 2:=by positivity
  apply (sq_lt_sq₀ (by norm_num) hs).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- Math Workspace anchor: h-af7a3ca8bef60d09。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_three_quarters_angle_interval (a b c d:ℂ)
    (ha:‖a‖=3/4) (hb:‖b‖=3/4) (hc:‖c‖=3/4) (hd:‖d‖=3/4) :
    (∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      -(2*Real.arcsin (7/9)) ≤ (a*b*c*d).arg ∧ (a*b*c*d).arg ≤ 2*Real.arcsin (7/9) := by
  have h:=cycle_large_equal_radius_phase a b c d (3/4) (by norm_num) (by norm_num) cycle_three_quarters_large ha hb hc hd
  have he: (1-(3/4:ℝ)^2)/(3/4:ℝ)^2=7/9 := by norm_num
  rw [he,abs_le] at h
  exact h

/-- Math Workspace anchor: h-af7a3ca8bef60d09。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_three_quarters_pi_impossible (a b c d:ℂ)
    (ha:‖a‖=3/4) (hb:‖b‖=3/4) (hc:‖c‖=3/4) (hd:‖d‖=3/4) (hφ:(a*b*c*d).arg=Real.pi) :
    ¬∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef := by
  rw [cycle_equal_norm_feasible _ _ _ _ (3/4) (by norm_num) (by norm_num) ha hb hc hd,hφ,Real.sin_pi_div_two]
  norm_num

/-- Math Workspace anchor: h-af7a3ca8bef60d09。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_three_quarters_exact_phase_set (φ:ℝ) (hφ:φ∈Ioc (-Real.pi) Real.pi) :
    (∃ a b c d:ℂ, ‖a‖=3/4 ∧ ‖b‖=3/4 ∧ ‖c‖=3/4 ∧ ‖d‖=3/4 ∧ (a*b*c*d).arg=φ ∧
      ∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      -(2*Real.arcsin (7/9))≤φ ∧ φ≤2*Real.arcsin (7/9) := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,harg,h⟩
    have hh:=(cycle_three_quarters_angle_interval a b c d ha hb hc hd).mp h
    rwa [harg] at hh
  · intro h
    obtain ⟨a,b,c,d,ha,hb,hc,hd,harg⟩:=cycle_equal_norm_phase_realization (3/4) φ (by norm_num) hφ
    refine ⟨a,b,c,d,ha,hb,hc,hd,harg,(cycle_three_quarters_angle_interval _ _ _ _ ha hb hc hd).mpr ?_⟩
    rwa [harg]

/-- Math Workspace anchor: h-59429bff62db4fd6。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_negative_edge_disk_values :
    let a:ℂ := 3/4
    let b:ℂ := 3/4
    let c:ℂ := 3/4
    let d:ℂ := -3/4
    ‖a‖=3/4 ∧ ‖b‖=3/4 ∧ ‖c‖=3/4 ∧ ‖d‖=3/4 ∧
    a*b=9/16 ∧ conj (c*d)= -9/16 ∧
      fourCycleRadius a b=7/16 ∧ fourCycleRadius c d=7/16 ∧ ‖a*b-conj (c*d)‖=9/8 := by
  dsimp only
  have hn:‖(3/4:ℂ)‖=3/4:=by norm_num [norm_div]
  have hn':‖(-3/4:ℂ)‖=3/4:=by norm_num [norm_div]
  refine ⟨hn,hn,hn,hn',by norm_num,?_,?_,?_,?_⟩
  · norm_num [map_mul,map_div₀,map_ofNat]
  · rw [cycle_equal_radius _ _ (3/4) (by norm_num) (by norm_num) hn hn]; norm_num
  · rw [cycle_equal_radius _ _ (3/4) (by norm_num) (by norm_num) hn hn']; norm_num
  · have he:(3/4:ℂ)*(3/4)-conj ((3/4:ℂ)*(-3/4))=9/8:=by norm_num [map_mul,map_div₀,map_ofNat]
    rw [he]
    norm_num [norm_div]

/-- Math Workspace anchor: h-59429bff62db4fd6。实际四点复 Hermitian 闭环相位与圆盘几何。 -/
theorem cycle_negative_edge_no_psd : ¬∃ x y:ℂ,(fourCycleMatrix (3/4) (3/4) (3/4) (-3/4) x y).PosSemidef := by
  obtain ⟨ha,hb,hc,hd,_,_,hr,hq,hD⟩:=cycle_negative_edge_disk_values
  rw [four_cycle_psd_iff_center_distance _ _ _ _ (by rw [ha];norm_num) (by rw [hb];norm_num)
    (by rw [hc];norm_num) (by rw [hd];norm_num),hr,hq,hD]
  norm_num

end MathLibrary.OpticalCoherence
