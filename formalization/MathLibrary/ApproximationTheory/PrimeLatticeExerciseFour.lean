import MathLibrary.ApproximationTheory.RankOneLatticeRMS

namespace MathLibrary.ApproximationTheory.PrimeLatticeExerciseFour
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeRMS
open scoped Classical BigOperators
noncomputable section

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
def lEx80Vec (a b : ℤ) : lFrequency 2 := fun i=>if i=0 then a else b

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_vec_coords (a b : ℤ) : lEx80Vec a b 0=a ∧ lEx80Vec a b 1=b := by
  simp [lEx80Vec]

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_dual10 (k : lFrequency 2) :
    k∈lDualNonzero 7 (lEx80Vec 1 0) ↔ ((7:ℤ)∣k 0) ∧ k≠0 := by
  change (k∈lDual 7 (lEx80Vec 1 0) ∧ k≠0) ↔ _
  rw [l_dual_iff,lDot,Fin.sum_univ_two]
  norm_num [lEx80Vec]

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_dual12 (k : lFrequency 2) :
    k∈lDualNonzero 7 (lEx80Vec 1 2) ↔ ((7:ℤ)∣k 0+2*k 1) ∧ k≠0 := by
  change (k∈lDual 7 (lEx80Vec 1 2) ∧ k≠0) ↔ _
  rw [l_dual_iff,lDot,Fin.sum_univ_two]
  norm_num [lEx80Vec,mul_comm]

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
def lEx80WeightRoot (k : lFrequency 2) : ℕ :=
  max 1 (k 0).natAbs*max 1 (k 1).natAbs

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_factor_square (m : ℤ) :
    lFactor 1 m = ((max 1 m.natAbs : ℕ):ℝ)^2 := by
  rw [lFactor,Nat.cast_max,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs,
    show (2:ℝ)*1=(2:ℕ) by norm_num,Real.rpow_natCast]

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_weight_square (k : lFrequency 2) :
    lWeight (fun _ : Fin 2 => (1:ℝ)) k=(lEx80WeightRoot k:ℝ)^2 := by
  unfold lWeight lEx80WeightRoot
  rw [Fin.prod_univ_two]
  simp only [l_ex80_4_factor_square,Nat.cast_mul]
  ring

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_low_frequency (k : lFrequency 2)
    (hdiv : (7:ℤ)∣k 0+2*k 1) (h0 : (k 0).natAbs≤1) (h1 : (k 1).natAbs≤1) :
    k=0 := by
  have h0' : |k 0|≤1 := by rw [←Int.natCast_natAbs]; exact_mod_cast h0
  have h1' : |k 1|≤1 := by rw [←Int.natCast_natAbs]; exact_mod_cast h1
  obtain ⟨h00,h01⟩:=abs_le.mp h0'
  obtain ⟨h10,h11⟩:=abs_le.mp h1'
  have hab : |k 0+2*k 1|<7 := by rw [abs_lt]; omega
  have H := Int.eq_zero_of_abs_lt_dvd hdiv hab
  funext i
  fin_cases i
  · change k 0=0
    omega
  · change k 1=0
    omega

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_weight12_lower {k : lFrequency 2} (hk : k∈lDualNonzero 7 (lEx80Vec 1 2)) :
    4≤lWeight (fun _ : Fin 2 => (1:ℝ)) k := by
  have H := (l_ex80_4_dual12 k).1 hk
  have hr : 2≤lEx80WeightRoot k := by
    by_contra hn
    have hb : lEx80WeightRoot k≤1 := by omega
    have a0 : 0<max 1 (k 0).natAbs := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
    have a1 : 0<max 1 (k 1).natAbs := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
    have hb0 : max 1 (k 0).natAbs≤lEx80WeightRoot k := Nat.le_mul_of_pos_right _ a1
    have hb1 : max 1 (k 1).natAbs≤lEx80WeightRoot k := Nat.le_mul_of_pos_left _ a0
    exact H.2 (l_ex80_4_low_frequency k H.1
      ((le_max_right _ _).trans (hb0.trans hb)) ((le_max_right _ _).trans (hb1.trans hb)))
  rw [l_ex80_4_weight_square]
  have hr' : (2:ℝ)≤(lEx80WeightRoot k:ℝ) := by exact_mod_cast hr
  nlinarith

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_weight10_lower (k : lFrequency 2) :
    1≤lWeight (fun _ : Fin 2 => (1:ℝ)) k :=
  l_weight_ge_one (fun _=>by norm_num) k

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_witness10 :
    lEx80Vec 0 1∈lDualNonzero 7 (lEx80Vec 1 0) ∧
      lWeight (fun _ : Fin 2 => (1:ℝ)) (lEx80Vec 0 1)=1 := by
  constructor
  · rw [l_ex80_4_dual10]
    constructor
    · norm_num [lEx80Vec]
    · intro H
      have h := congrFun H (1:Fin 2)
      norm_num [lEx80Vec] at h
  · rw [l_ex80_4_weight_square]
    norm_num [lEx80WeightRoot,lEx80Vec]

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_witness12 :
    lEx80Vec (-2) 1∈lDualNonzero 7 (lEx80Vec 1 2) ∧
      lWeight (fun _ : Fin 2 => (1:ℝ)) (lEx80Vec (-2) 1)=4 := by
  constructor
  · rw [l_ex80_4_dual12]
    constructor
    · norm_num [lEx80Vec]
    · intro H
      have h := congrFun H (1:Fin 2)
      norm_num [lEx80Vec] at h
  · rw [l_ex80_4_weight_square]
    norm_num [lEx80WeightRoot,lEx80Vec]

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_rms_of_min (z : lFrequency 2) {M : ℝ} (hM : 0<M)
    (hbound : ∀ k∈lDualNonzero 7 z,M≤lWeight (fun _ : Fin 2 => (1:ℝ)) k)
    (hw : ∃ k∈lDualNonzero 7 z,lWeight (fun _ : Fin 2 => (1:ℝ)) k=M) :
    lERms (fun _ : Fin 2 => (1:ℝ)) 7 z=Real.sqrt (M⁻¹) := by
  obtain ⟨k,hk,hmax,he,_⟩:=l_rms_exact (by decide : 0<2)
    (s:=fun _ : Fin 2 => (1:ℝ)) (fun _=>by norm_num) (by decide : 0<7) z
  obtain ⟨j,hj,hjweight⟩:=hw
  have hl : (lWeight (fun _ : Fin 2 => (1:ℝ)) k)⁻¹≤M⁻¹ := inv_anti₀ hM (hbound k hk)
  have hg : M⁻¹≤(lWeight (fun _ : Fin 2 => (1:ℝ)) k)⁻¹ := by
    rw [←hjweight]
    exact hmax.2 ⟨j,hj,rfl⟩
  rw [le_antisymm hl hg] at he
  have hr : 0≤lERms (fun _ : Fin 2 => (1:ℝ)) 7 z := by
    unfold lERms
    apply Real.sSup_nonneg
    rintro x ⟨f,_,_,rfl⟩
    exact Real.sqrt_nonneg _
  calc
    _ = Real.sqrt (lERms (fun _ : Fin 2 => (1:ℝ)) 7 z ^ 2) := (Real.sqrt_sq hr).symm
    _ = _ := congrArg Real.sqrt he

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_rms10 : lERms (fun _ : Fin 2 => (1:ℝ)) 7 (lEx80Vec 1 0)=1 := by
  rw [l_ex80_4_rms_of_min _ (by norm_num : (0:ℝ)<1)
    (fun k _=>l_ex80_4_weight10_lower k) ⟨lEx80Vec 0 1,l_ex80_4_witness10⟩]
  norm_num

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_rms12 : lERms (fun _ : Fin 2 => (1:ℝ)) 7 (lEx80Vec 1 2)=1/2 := by
  rw [l_ex80_4_rms_of_min _ (by norm_num : (0:ℝ)<4)
    (fun _ hk=>l_ex80_4_weight12_lower hk) ⟨lEx80Vec (-2) 1,l_ex80_4_witness12⟩,
    show (4:ℝ)⁻¹=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤1/2)]

/-- Math Workspace anchor: h-c5e67950f6f24a12 -/
theorem l_ex80_4_half :
    lERms (fun _ : Fin 2 => (1:ℝ)) 7 (lEx80Vec 1 2)=
      (1/2:ℝ)*lERms (fun _ : Fin 2 => (1:ℝ)) 7 (lEx80Vec 1 0) := by
  rw [l_ex80_4_rms12,l_ex80_4_rms10,mul_one]

end
end MathLibrary.ApproximationTheory.PrimeLatticeExerciseFour
