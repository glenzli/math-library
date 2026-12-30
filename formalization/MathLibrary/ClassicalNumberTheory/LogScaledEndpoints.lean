import MathLibrary.ClassicalNumberTheory.LogIrrational

namespace MathLibrary.ClassicalNumberTheory

/-- The explicit nonadjacent pair satisfies the exact sufficient condition.
Math Workspace anchor: h-987c11280c8af75f -/
theorem log_seven_fifths_bound :
    4*logIntegralMax 5 7 = 4*(12-2*Real.sqrt 35) ∧
    (47:ℝ)<8*Real.sqrt 35 ∧
    (2209:ℕ)<2240 ∧ 4*logIntegralMax 5 7<1 := by
  have hprod : Real.sqrt 5*Real.sqrt 7=Real.sqrt 35 := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤5)]
    norm_num
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have h7 := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  have he : 4*logIntegralMax 5 7 = 4*(12-2*Real.sqrt 35) := by
    unfold logIntegralMax
    nlinarith
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤35)
  have hpos := Real.sqrt_nonneg 35
  have h47 : (47:ℝ)<8*Real.sqrt 35 := by
    by_contra! h
    have hn : 0≤(47-8*Real.sqrt 35)*(47+8*Real.sqrt 35) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith
  exact ⟨he,h47,by decide,by linarith⟩

/-- The actual log(7/5) is irrational using the proved sufficient criterion.
Math Workspace anchor: h-987c11280c8af75f -/
theorem log_seven_fifths_irrational : Irrational (Real.log ((7:ℝ)/5)) := by
  exact log_irrational_of_integral_bound 5 7 (by decide) (by decide)
    log_seven_fifths_bound.2.2.2

/-- Simultaneous positive integer scaling changes M linearly but leaves L invariant.
Math Workspace anchor: h-987c11280c8af75f -/
theorem log_scaled_max_ratio (a b c : ℕ) (ha : 0<a) (hab : a<b) (hc : 0<c) :
    logIntegralMax ((c*a:ℕ):ℝ) ((c*b:ℕ):ℝ)=(c:ℝ)*logIntegralMax a b ∧
    Real.log (((c*b:ℕ):ℝ)/((c*a:ℕ):ℝ))=Real.log ((b:ℝ)/a) := by
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans hab
  constructor
  · push_cast
    unfold logIntegralMax
    rw [Real.sqrt_mul hc'.le,Real.sqrt_mul hc'.le,←mul_sub,mul_pow,Real.sq_sqrt hc'.le]
  · push_cast
    congr 1
    field_simp

/-- For sufficiently large scaling the exact sufficient bound fails, despite
the logarithm and numerical ratio remaining unchanged.
Math Workspace anchor: h-987c11280c8af75f -/
theorem log_scaled_condition_eventually_fails (a b : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ N : ℕ, 0<N ∧ ∀ c : ℕ, N≤c →
      1≤4*logIntegralMax ((c*a:ℕ):ℝ) ((c*b:ℕ):ℝ) ∧
      Real.log (((c*b:ℕ):ℝ)/((c*a:ℕ):ℝ))=Real.log ((b:ℝ)/a) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hab' : (a:ℝ)<b := by exact_mod_cast hab
  have hM := (logIntegralKernel_maximum a b ha' hab').1
  have h4 : 0<4*logIntegralMax (a:ℝ) (b:ℝ) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(4*logIntegralMax (a:ℝ) (b:ℝ)))
  have hNr : (0:ℝ)<N := lt_trans (by positivity) hN
  have hNp : 0<N := by exact_mod_cast hNr
  refine ⟨N,hNp,?_⟩
  intro c hc
  have hcp := hNp.trans_le hc
  obtain ⟨hMscale,hLscale⟩ := log_scaled_max_ratio a b c ha hab hcp
  have hc' : (N:ℝ)≤c := by exact_mod_cast hc
  have hcLarge := (div_lt_iff₀ h4).mp (hN.trans_le hc')
  refine ⟨?_,hLscale⟩
  rw [hMscale]
  nlinarith

/-- Specializing to the nonadjacent pair shows the condition may fail after
scaling while the actual logarithm remains irrational.
Math Workspace anchor: h-987c11280c8af75f -/
theorem log_seven_fifths_scaled_failure :
    ∃ N : ℕ, 0<N ∧ ∀ c : ℕ, N≤c →
      1≤4*logIntegralMax ((c*5:ℕ):ℝ) ((c*7:ℕ):ℝ) ∧
      Irrational (Real.log (((c*7:ℕ):ℝ)/((c*5:ℕ):ℝ))) := by
  obtain ⟨N,hN,h⟩ := log_scaled_condition_eventually_fails 5 7 (by decide) (by decide)
  refine ⟨N,hN,?_⟩
  intro c hc
  obtain ⟨hfail,hlog⟩ := h c hc
  exact ⟨hfail,by rw [hlog]; exact log_seven_fifths_irrational⟩

end MathLibrary.ClassicalNumberTheory
