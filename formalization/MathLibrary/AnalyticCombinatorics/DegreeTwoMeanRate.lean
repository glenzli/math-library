import MathLibrary.AnalyticCombinatorics.DegreeMarkedPGF

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Asymptotics
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem markedDegreeTwoCount_eq (n : ℕ) (T : LabelledTree (Fin n)) :
    degreeMarkCount n T 1=degreeTwoCount n T := by
  unfold degreeMarkCount degreeTwoCount
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  omega

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwo_probability_exact (n : ℕ) (hn : 3≤n) (i : Fin n) :
    uniformTreeProb n (fun T => T.val.degree i=2)=
      ((n-2:ℕ):ℚ)/(n:ℚ)*(1-1/(n:ℚ))^(n-3) := by
  have he : (fun T : LabelledTree (Fin n) => T.val.degree i=2)=(fun T => T.val.degree i-1=1) :=
    funext fun T => propext (by omega)
  rw [he,degreeMinusOne_distribution n (by omega) i 1,Nat.choose_one_right,pow_one,
    show n-2-1=n-3 by omega]
  ring

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwoCount_expectation_exact (n : ℕ) (hn : 3≤n) :
    uniformTreeExpect n (fun T => ((degreeTwoCount n T):ℚ)) =
      ((n-2:ℕ):ℚ)*(1-1/(n:ℚ))^(n-3) := by
  rw [degreeTwoCount_mean n (by omega),←degreeTwo_probability n (by omega) (⟨0,by omega⟩ : Fin n),
    degreeTwo_probability_exact n hn]
  have hn0 : (n:ℚ)≠0 := by positivity
  field_simp

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
def degreeTwoRealMean (n : ℕ) : ℝ :=
  realUniformTreeMean n (fun T => (degreeTwoCount n T:ℝ))

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwoRealMean_exact (n : ℕ) (hn : 3≤n) :
    degreeTwoRealMean n=((n:ℝ)-2)*(1-1/(n:ℝ))^(n-3) := by
  unfold degreeTwoRealMean
  have h := realUniformTreeMean_cast n (fun T => (degreeTwoCount n T:ℚ))
  rw [degreeTwoCount_expectation_exact n hn] at h
  push_cast [Nat.cast_sub (by omega : 2≤n)] at h
  exact h


/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeMarkedN1RealMean_exact (n : ℕ) (hn : 3≤n) :
    realUniformTreeMean n (fun T => (degreeMarkCount n T 1:ℝ))=
      ((n:ℝ)-2)*(1-1/(n:ℝ))^(n-3) := by
  simp_rw [markedDegreeTwoCount_eq]
  exact degreeTwoRealMean_exact n hn


/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
def degreeTwoLogCorrection (n : ℕ) : ℝ :=
  ((n-3:ℕ):ℝ)*Real.log (1-1/(n:ℝ))+1

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwo_log_error_bound (n : ℕ) (hn : 3≤n) :
    |degreeTwoLogCorrection n-5/(2*(n:ℝ))|≤4*(1/(n:ℝ))^2 := by
  let u : ℝ := 1/(n:ℝ)
  let m : ℝ := ((n-3:ℕ):ℝ)
  have hn0 : 0<(n:ℝ) := by positivity
  have hu : 0≤u := by positivity
  have hu2 : u≤1/2 := by
    apply (div_le_iff₀ hn0).mpr
    have hh : (3:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hm0 : 0≤m := by positivity
  have hmn : m≤(n:ℝ) := by dsimp [m]; exact_mod_cast Nat.sub_le n 3
  have hnu : (n:ℝ)*u=1 := by dsimp [u]; field_simp
  have hnu3 : (n:ℝ)*u^3=u^2 := by
    calc
      _ = ((n:ℝ)*u)*u^2 := by ring
      _ = _ := by rw [hnu,one_mul]
  have he : degreeTwoLogCorrection n-5/(2*(n:ℝ))=
      m*(Real.log (1-u)+u+u^2/2)+3*u^2/2 := by
    unfold degreeTwoLogCorrection
    dsimp [m,u]
    rw [Nat.cast_sub hn]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |m*(Real.log (1-u)+u+u^2/2)|+|3*u^2/2| := abs_add_le _ _
    _ ≤ m*(2*u^3)+3*u^2/2 := by
      rw [abs_mul,abs_of_nonneg hm0,abs_of_nonneg (by positivity : 0≤3*u^2/2)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (leafLogTaylor_two hu hu2) hm0) _
    _ ≤ 4*u^2 := by
      have hh := mul_le_mul_of_nonneg_right hmn (by positivity : 0≤2*u^3)
      have he' : (n:ℝ)*(2*u^3)=2*u^2 := by rw [←mul_assoc,mul_comm (n:ℝ) 2,mul_assoc,hnu3]
      rw [he'] at hh
      nlinarith [sq_nonneg u]

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwo_log_error_bigO :
    (fun n : ℕ => degreeTwoLogCorrection n-5/(2*(n:ℝ))) =O[atTop]
      (fun n : ℕ => (1/(n:ℝ))^2) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1/(n:ℝ)))]
  exact degreeTwo_log_error_bound n hn

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwo_log_correction_small (n : ℕ) (hn : 4≤n) :
    |degreeTwoLogCorrection n|≤4/(n:ℝ) ∧ |degreeTwoLogCorrection n|≤1 := by
  let u : ℝ := 1/(n:ℝ)
  have hn0 : 0<(n:ℝ) := by positivity
  have hu : 0≤u := by positivity
  have hu4 : u≤1/4 := by
    apply (div_le_iff₀ hn0).mpr
    have h4 : (4:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hh := degreeTwo_log_error_bound n (by omega)
  have he : degreeTwoLogCorrection n=degreeTwoLogCorrection n-5/(2*(n:ℝ))+5*u/2 := by
    dsimp [u]; ring
  have hbound : |degreeTwoLogCorrection n|≤4*u := by
    nth_rw 1 [he]
    calc
      _ ≤ |degreeTwoLogCorrection n-5/(2*(n:ℝ))|+|5*u/2| := abs_add_le _ _
      _ ≤ 4*u^2+5*u/2 := by rw [abs_of_nonneg (by positivity : 0≤5*u/2)]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg hu (show 0≤1-4*u by linarith)]
  constructor
  · simpa [u,mul_div_assoc] using hbound
  · linarith

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwo_exp_error_bound (n : ℕ) (hn : 4≤n) :
    |Real.exp (degreeTwoLogCorrection n)-1-5/(2*(n:ℝ))|≤20*(1/(n:ℝ))^2 := by
  let u : ℝ := 1/(n:ℝ)
  have hu : 0≤u := by positivity
  have hh := degreeTwo_log_correction_small n hn
  have hsq : (degreeTwoLogCorrection n)^2≤16*u^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (degreeTwoLogCorrection n)) hh.1 2
    rw [sq_abs] at h
    dsimp [u]
    calc
      _ ≤ (4/(n:ℝ))^2 := h
      _ = _ := by ring
  have he : Real.exp (degreeTwoLogCorrection n)-1-5/(2*(n:ℝ)) =
      (Real.exp (degreeTwoLogCorrection n)-1-degreeTwoLogCorrection n)+
      (degreeTwoLogCorrection n-5/(2*(n:ℝ))) := by ring
  rw [he]
  calc
    _ ≤ |Real.exp (degreeTwoLogCorrection n)-1-degreeTwoLogCorrection n|+
        |degreeTwoLogCorrection n-5/(2*(n:ℝ))| := abs_add_le _ _
    _ ≤ (degreeTwoLogCorrection n)^2+4*u^2 :=
      add_le_add (Real.abs_exp_sub_one_sub_id_le hh.2) (degreeTwo_log_error_bound n (by omega))
    _ ≤ _ := by linarith

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwo_exp_error_bigO :
    (fun n : ℕ => Real.exp (degreeTwoLogCorrection n)-1-5/(2*(n:ℝ))) =O[atTop]
      (fun n : ℕ => (1/(n:ℝ))^2) := by
  refine IsBigO.of_bound 20 ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1/(n:ℝ)))]
  exact degreeTwo_exp_error_bound n hn

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwoRealMean_exp_identity (n : ℕ) (hn : 3≤n) :
    degreeTwoRealMean n=((n:ℝ)-2)*Real.exp (-1)*Real.exp (degreeTwoLogCorrection n) := by
  have hn0 : 0<(n:ℝ) := by positivity
  have hbase : 0<1-1/(n:ℝ) := by
    have h3 : (3:ℝ)≤n := by exact_mod_cast hn
    exact sub_pos.mpr ((div_lt_one hn0).mpr (by linarith))
  rw [degreeTwoRealMean_exact n hn,mul_assoc,←Real.exp_add]
  have he : -1+degreeTwoLogCorrection n=((n-3:ℕ):ℝ)*Real.log (1-1/(n:ℝ)) := by
    unfold degreeTwoLogCorrection; ring
  rw [he,←Real.log_pow,Real.exp_log (pow_pos hbase _)]

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwoRealMean_rate_bound (n : ℕ) (hn : 4≤n) :
    |degreeTwoRealMean n-(n:ℝ)*Real.exp (-1)-Real.exp (-1)/2|≤25/(n:ℝ) := by
  let u : ℝ := 1/(n:ℝ)
  let p : ℝ := Real.exp (-1)
  have hn0 : 0<(n:ℝ) := by positivity
  have h4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hu : 0≤u := by positivity
  have hp0 : 0≤p := Real.exp_nonneg _
  have hp1 : p≤1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hm : 0≤(n:ℝ)-2 := by linarith
  have hnu : (n:ℝ)*u=1 := by dsimp [u]; field_simp
  have hnu2 : (n:ℝ)*u^2=u := by
    calc
      _ = ((n:ℝ)*u)*u := by ring
      _ = _ := by rw [hnu,one_mul]
  have he : degreeTwoRealMean n-(n:ℝ)*p-p/2 =
      p*(((n:ℝ)-2)*(Real.exp (degreeTwoLogCorrection n)-1-5/(2*(n:ℝ)))-5*u) := by
    rw [degreeTwoRealMean_exp_identity n (by omega)]
    dsimp [p,u]
    field_simp
    ring
  change |degreeTwoRealMean n-(n:ℝ)*p-p/2|≤25/(n:ℝ)
  rw [he,abs_mul,abs_of_nonneg hp0]
  have hsmall := degreeTwo_exp_error_bound n hn
  have herror :
      |((n:ℝ)-2)*(Real.exp (degreeTwoLogCorrection n)-1-5/(2*(n:ℝ)))-5*u|≤25*u := by
    calc
      _ ≤ |((n:ℝ)-2)*(Real.exp (degreeTwoLogCorrection n)-1-5/(2*(n:ℝ)))|+|5*u|  := by simpa using abs_sub_le (((n:ℝ)-2)*(Real.exp (degreeTwoLogCorrection n)-1-5/(2*(n:ℝ)))) 0 (5*u)
      _ ≤ ((n:ℝ)-2)*(20*u^2)+5*u := by
        rw [abs_mul,abs_of_nonneg hm,abs_of_nonneg (by positivity : 0≤5*u)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hsmall hm) _
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (show (n:ℝ)-2≤n by linarith) (by positivity : 0≤20*u^2)
        have hh' : (n:ℝ)*(20*u^2)=20*u := by rw [←mul_assoc,mul_comm (n:ℝ) 20,mul_assoc,hnu2]
        rw [hh'] at hh
        linarith
  calc
    _ ≤ p*(25*u) := mul_le_mul_of_nonneg_left herror hp0
    _ ≤ 1*(25*u) := mul_le_mul_of_nonneg_right hp1 (by positivity)
    _ = _ := by dsimp [u]; ring

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeTwoRealMean_expansion :
    (fun n : ℕ => degreeTwoRealMean n-(n:ℝ)*Real.exp (-1)-Real.exp (-1)/2)
      =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  refine IsBigO.of_bound 25 ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(n:ℝ))]
  simpa [mul_div_assoc] using degreeTwoRealMean_rate_bound n hn

/-- Math Workspace anchor: h-7e2417ccb7beae99 -/
theorem degreeMarkedN1RealMean_expansion :
    (fun n : ℕ => realUniformTreeMean n (fun T => (degreeMarkCount n T 1:ℝ))-
      (n:ℝ)*Real.exp (-1)-Real.exp (-1)/2)
      =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  simp_rw [markedDegreeTwoCount_eq]
  exact degreeTwoRealMean_expansion

end
end MathLibrary.AnalyticCombinatorics
