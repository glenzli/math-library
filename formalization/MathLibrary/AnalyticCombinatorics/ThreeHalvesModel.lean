import MathLibrary.AnalyticCombinatorics.GammaRate

set_option autoImplicit false
open Set Filter Finset
open scoped Topology Asymptotics

namespace MathLibrary.AnalyticCombinatorics
noncomputable section

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_actual_Taylor :
    HasFPowerSeriesOnBall (fun z : ℂ => (1-z)^(3/2:ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (realPowerCoeff (3/2) n : ℂ))) 0 1 := by
  apply (realPowerGerm_series (3/2)).congr
  intro z hz
  have hn : 1-z≠0 := by
    have hz' : ‖z‖<1 := by simpa [←ENNReal.ofReal_one,Metric.eball_ofReal] using hz
    intro he
    have he' : z=1 := by linear_combination -he
    rw [he',norm_one] at hz'
    exact lt_irrefl 1 hz'
  change realPowerGerm (3/2) z = (1-z)^(3/2:ℂ)
  rw [realPowerGerm,Complex.cpow_def,if_neg hn,mul_comm]
  push_cast
  rfl

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem half_noninteger (k : ℤ) : (1/2 : ℝ)≠(k:ℝ) := by
  intro h
  have he : ((2*k:ℤ):ℝ)=1 := by push_cast; linarith
  have he' : 2*k=1 := by exact_mod_cast he
  omega

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem halfCoeff_negative (n : ℕ) (hn : 1≤n) : realPowerCoeff (1/2) n<0 := by
  have h := realPowerCoeff_sign (1/2) 0 (by norm_num) (by norm_num) n
  rw [min_eq_right hn] at h
  norm_num at h
  linarith

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem gamma_negative_half : Real.Gamma (-(1/2)) = -2*Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s:=-(1/2)) (by norm_num)
  norm_num at h
  rw [Real.Gamma_one_half_eq] at h
  linarith

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem halfCoeff_asymptotic_identity (n : ℕ) (hn : 1≤n) :
    realPowerCoeff (1/2) n = (-1/(2*Real.sqrt Real.pi))*(n:ℝ)^(-3/2:ℝ)*
      (1+relativePowerError (1/2) n) := by
  rw [realPowerCoeff_relative_identity (1/2) half_noninteger hn,gamma_negative_half,
    show -(1/2:ℝ)-1=(-3/2:ℝ) by norm_num]
  have hp := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem halfCoeff_asymptotic :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
      ∀ n : ℕ, 1≤n →
        realPowerCoeff (1/2) n = (-1/(2*Real.sqrt Real.pi))*(n:ℝ)^(-3/2:ℝ)*(1+e n) :=
  ⟨relativePowerError (1/2),relativePowerError_bigO (1/2) half_noninteger,halfCoeff_asymptotic_identity⟩

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_ratio (n : ℕ) :
    realPowerCoeff (3/2) n = (-3)/(2*(n:ℝ)-3)*realPowerCoeff (1/2) n := by
  cases n with
  | zero => norm_num [realPowerCoeff]
  | succ m =>
    rw [show (3/2:ℝ)=1/2+1 by norm_num,(realPowerCoeff_shift_exact (1/2) m).2,
      realPowerCoeff_succ (1/2) m,Nat.cast_succ]
    have hne : 2*(m:ℝ)-1≠0 := by
      intro h
      have he : ((2*m:ℕ):ℝ)=1 := by push_cast; linarith
      have he' : 2*m=1 := by exact_mod_cast he
      omega
    have hn : (m:ℝ)+1≠0 := by positivity
    rw [show 2*((m:ℝ)+1)-3=2*(m:ℝ)-1 by ring]
    field_simp [hne,hn]
    ring

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_choose_ratio (n : ℕ) :
    Ring.choose (3/2:ℝ) n = (3/2)/(3/2-(n:ℝ))*Ring.choose (1/2:ℝ) n := by
  have h := threeHalves_ratio n
  rw [realPowerCoeff_signed_choose,realPowerCoeff_signed_choose] at h
  have hne : 3/2-(n:ℝ)≠0 := by
    intro h'
    have he : ((2*n:ℕ):ℝ)=3 := by push_cast; linarith
    have he' : 2*n=3 := by exact_mod_cast he
    omega
  have hr : (-3:ℝ)/(2*(n:ℝ)-3)=(3/2)/(3/2-(n:ℝ)) := by
    have he : 2*(n:ℝ)-3≠0 := by
      intro hh
      apply hne
      linarith
    rw [show 3/2-(n:ℝ)=-(2*(n:ℝ)-3)/2 by ring]
    field_simp [he]
  rw [hr] at h
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℝ)≠0))
  rw [h]
  ring

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_coeff_zero : realPowerCoeff (3/2) 0=1 := by simp [realPowerCoeff]

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_coeff_one : realPowerCoeff (3/2) 1= -(3/2) := by
  norm_num [realPowerCoeff,Finset.prod_range_succ]

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_coeff_pos (n : ℕ) (hn : 2≤n) :
    0<realPowerCoeff (3/2) n := by
  rw [threeHalves_ratio n]
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (by linarith)) (halfCoeff_negative n (by omega))

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
def threeHalvesRelativeError (n : ℕ) : ℝ :=
  (1+relativePowerError (1/2) n)/(1-3/(2*(n:ℝ)))-1

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalvesRelativeError_identity (n : ℕ) (hn : 2≤n) :
    threeHalvesRelativeError n =
      (relativePowerError (1/2) n+3/(2*(n:ℝ)))/(1-3/(2*(n:ℝ))) := by
  unfold threeHalvesRelativeError
  have h : (2:ℝ)≤n := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by positivity
  have hd : 1-3/(2*(n:ℝ))≠0 := by
    have hh : 3/(2*(n:ℝ))≤3/4 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    linarith
  rw [div_sub_one hd]
  congr 1
  ring

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalvesRelativeError_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 2≤n → |threeHalvesRelativeError n|≤C/(n:ℝ) := by
  obtain ⟨C,hC,he⟩ := relativePowerError_bound (1/2) half_noninteger
  refine ⟨4*(C+3/2),by positivity,?_⟩
  intro n hn
  have h : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by positivity
  have hd : 1/4≤1-3/(2*(n:ℝ)) := by
    have hh : 3/(2*(n:ℝ))≤3/4 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    linarith
  have hd0 : 0<1-3/(2*(n:ℝ)) := by linarith
  rw [threeHalvesRelativeError_identity n hn,abs_div,abs_of_pos hd0]
  calc
    _ ≤ (|relativePowerError (1/2) n|+|3/(2*(n:ℝ))|)/(1-3/(2*(n:ℝ))) :=
      div_le_div_of_nonneg_right (abs_add_le _ _) hd0.le
    _ ≤ (C/(n:ℝ)+3/(2*(n:ℝ)))/(1-3/(2*(n:ℝ))) := by
      apply div_le_div_of_nonneg_right _ hd0.le
      rw [abs_of_nonneg (by positivity : 0≤3/(2*(n:ℝ)))]
      exact add_le_add_left (he n (by omega)) _
    _ ≤ (C/(n:ℝ)+3/(2*(n:ℝ)))/(1/4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = _ := by field_simp

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalvesRelativeError_bigO :
    threeHalvesRelativeError =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) := by
  obtain ⟨C,hC,h⟩ := threeHalvesRelativeError_bound
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
  simpa [div_eq_mul_inv] using h n hn

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_asymptotic_identity (n : ℕ) (hn : 2≤n) :
    realPowerCoeff (3/2) n = (3/(4*Real.sqrt Real.pi))*(n:ℝ)^(-5/2:ℝ)*
      (1+threeHalvesRelativeError n) := by
  rw [threeHalves_ratio n,halfCoeff_asymptotic_identity n (by omega),threeHalvesRelativeError]
  have h : (2:ℝ)≤n := by exact_mod_cast hn
  have h0 : 0<(n:ℝ) := by positivity
  have hp : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hd : 2*(n:ℝ)-3≠0 := by linarith
  have hd' : 1-3/(2*(n:ℝ))≠0 := by
    have hh : 3/(2*(n:ℝ))≤3/4 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    linarith
  have hpow : (n:ℝ)^(-3/2:ℝ)=(n:ℝ)^(-5/2:ℝ)*(n:ℝ) := by
    calc
      _ = (n:ℝ)^((-5/2:ℝ)+1) := by norm_num
      _ = (n:ℝ)^(-5/2:ℝ)*(n:ℝ)^ (1:ℝ) := Real.rpow_add h0 _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hpow]
  field_simp
  ring

/-- Math Workspace anchor: h-f12bbb7813efbc19 -/
theorem threeHalves_asymptotic :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
      ∀ n : ℕ, 2≤n →
        realPowerCoeff (3/2) n = (3/(4*Real.sqrt Real.pi))*(n:ℝ)^(-5/2:ℝ)*(1+e n) :=
  ⟨threeHalvesRelativeError,threeHalvesRelativeError_bigO,threeHalves_asymptotic_identity⟩

end
end MathLibrary.AnalyticCombinatorics
