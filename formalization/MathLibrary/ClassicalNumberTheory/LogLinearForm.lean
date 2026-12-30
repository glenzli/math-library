import MathLibrary.ClassicalNumberTheory.LogCoefficientRootLimit
import MathLibrary.ClassicalNumberTheory.CommonDenominatorBound

namespace MathLibrary.ClassicalNumberTheory
open Finset Set MeasureTheory
open scoped BigOperators

private def logTermCoefficient (a b n h s : ℕ) : ℤ :=
  (n.choose h:ℤ)*(n.choose s:ℤ)*(-(a:ℤ))^(n-h)*(-1)^s*(b:ℤ)^(n-s)
private def logTermExponent (n h s : ℕ) : ℤ := (h:ℤ)+s-n-1
private noncomputable def logTermValue (a b n h s : ℕ) : ℝ :=
  (logTermCoefficient a b n h s:ℝ)*(∫ x in (a:ℝ)..(b:ℝ), x^(logTermExponent n h s))
private noncomputable def logCentralTerm (a b n h s : ℕ) : ℝ :=
  if s=n-h then (logTermCoefficient a b n h s:ℝ)*Real.log ((b:ℝ)/a) else 0

private theorem logTerm_integrable {a b : ℕ} (ha : 0<a) (hab : a≤b) (n h s : ℕ) :
    IntervalIntegrable (fun x : ℝ => (logTermCoefficient a b n h s:ℝ)*x^(logTermExponent n h s))
      volume a b := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hab' : (a:ℝ)≤b := by exact_mod_cast hab
  apply ContinuousOn.intervalIntegrable_of_Icc hab'
  have hc := (continuousOn_zpow₀ (logTermExponent n h s) : ContinuousOn
    (fun x : ℝ => x^(logTermExponent n h s)) {0}ᶜ)
  exact continuousOn_const.mul (hc.mono (fun x hx => (ha'.trans_le hx.1).ne'))

/-- Actual integral expanded as a double sum of Laurent monomials.
Math Workspace anchor: h-7bef43a574a87eb5 -/
theorem logSmallIntegral_double_expansion (a b n : ℕ) (ha : 0<a) (hab : a<b) :
    logSmallIntegral a b n = ∑ h ∈ range (n+1), ∑ s ∈ range (n+1), logTermValue a b n h s := by
  have hab' : (a:ℝ)≤b := by exact_mod_cast hab.le
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hfun : EqOn (logSmallIntegrand a b n)
      (fun x : ℝ => ∑ h ∈ range (n+1), ∑ s ∈ range (n+1),
        (logTermCoefficient a b n h s:ℝ)*x^(logTermExponent n h s)) (uIcc (a:ℝ) b) := by
    intro x hx
    rw [uIcc_of_le hab'] at hx
    have hx0 := (ha'.trans_le hx.1).ne'
    unfold logSmallIntegrand
    rw [div_pow,mul_pow,sub_eq_add_neg x (a:ℝ),sub_eq_add_neg (b:ℝ) x,
      add_comm (b:ℝ) (-x),add_pow,add_pow,sum_mul_sum]
    simp only [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun h hh => sum_congr rfl fun s hs => ?_
    unfold logTermCoefficient logTermExponent
    push_cast
    rw [show -x=(-1:ℝ)*x by ring,mul_pow,zpow_sub₀ hx0,zpow_one,zpow_sub₀ hx0,zpow_add₀ hx0]
    simp only [zpow_natCast]
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  unfold logSmallIntegral
  have hi : ∀ h ∈ range (n+1), IntervalIntegrable (fun x : ℝ => ∑ s ∈ range (n+1), (logTermCoefficient a b n h s:ℝ)*x^(logTermExponent n h s)) volume a b := by
    intro h _
    convert IntervalIntegrable.sum (range (n+1)) (fun s _ => logTerm_integrable ha hab.le n h s) using 1
    ext x
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_congr hfun,intervalIntegral.integral_finset_sum hi]
  refine sum_congr rfl fun h _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun s _ => logTerm_integrable ha hab.le n h s)]
  refine sum_congr rfl fun s _ => ?_
  rw [intervalIntegral.integral_const_mul]
  rfl

private theorem logCentral_sum (a b n : ℕ) :
    (∑ h ∈ range (n+1), ∑ s ∈ range (n+1), logCentralTerm a b n h s) =
      logLinearCoefficient a b n * Real.log ((b:ℝ)/a) := by
  unfold logLinearCoefficient
  rw [sum_mul]
  refine sum_congr rfl fun h hh => ?_
  have hn : h≤n := by have := mem_range.mp hh; omega
  have hmem : n-h∈range (n+1) := by apply Finset.mem_range.mpr; omega
  unfold logCentralTerm
  rw [sum_ite_eq',if_pos hmem]
  unfold logTermCoefficient
  push_cast
  rw [Nat.choose_symm hn,show n-(n-h)=h by omega]
  have hsign : (-(a:ℝ))^(n-h)*(-1:ℝ)^(n-h)=(a:ℝ)^(n-h) := by
    rw [←mul_pow]
    congr 1
    ring
  calc
    _ = ((n.choose h:ℝ)^2*((-(a:ℝ))^(n-h)*(-1:ℝ)^(n-h))*(b:ℝ)^h)*Real.log ((b:ℝ)/a) := by ring
    _ = _ := by rw [hsign]

private theorem logTerm_central {a b n h s : ℕ} (ha : 0<a) (hab : a<b) (hh : h≤n) (hs : s=n-h) :
    logTermValue a b n h s = logCentralTerm a b n h s := by
  have he : logTermExponent n h s = -1 := by unfold logTermExponent; omega
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans hab
  unfold logTermValue logCentralTerm
  rw [he]
  simp only [zpow_neg_one,integral_inv_of_pos ha' hb',if_pos hs]

private theorem logTerm_noncentral_integral {a b n h s : ℕ} (ha : 0<a) (hab : a<b)
    (hne : h+s≠n) :
    logTermValue a b n h s =
      (logTermCoefficient a b n h s:ℝ)*
        (((b:ℝ)^((h:ℤ)+s-n)-(a:ℝ)^((h:ℤ)+s-n))/(((h:ℤ)+s-n:ℤ):ℝ)) := by
  have hab' : (a:ℝ)≤b := by exact_mod_cast hab.le
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  unfold logTermValue
  have h0 : (0:ℝ)∉uIcc (a:ℝ) b := by rw [uIcc_of_le hab']; intro hz; linarith [hz.1]
  have hne' : logTermExponent n h s ≠ -1 := by unfold logTermExponent; omega
  rw [integral_zpow (Or.inr ⟨hne',h0⟩)]
  congr 1
  have he : logTermExponent n h s+1=(h:ℤ)+s-n := by unfold logTermExponent; omega
  rw [he]
  have her : ((logTermExponent n h s:ℤ):ℝ)+1=(((h:ℤ)+s-n:ℤ):ℝ) := by exact_mod_cast he
  rw [her]

private theorem logTerm_cleared {a b n h s : ℕ} (ha : 0<a) (hab : a<b)
    (hh : h≤n) (hs : s≤n) :
    ∃ z : ℤ, (commonDenominator n:ℝ)*(logTermValue a b n h s-logCentralTerm a b n h s)=(z:ℝ) := by
  by_cases heq : h+s=n
  · have hse : s=n-h := by omega
    rw [logTerm_central ha hab hh hse,sub_self,mul_zero]
    exact ⟨0,by simp⟩
  have hse : s≠n-h := by omega
  unfold logCentralTerm
  rw [if_neg hse,sub_zero,logTerm_noncentral_integral ha hab heq]
  have ha' : (a:ℝ)≠0 := by exact_mod_cast ha.ne'
  have hb' : (b:ℝ)≠0 := by exact_mod_cast (ha.trans hab).ne'
  rcases lt_or_gt_of_ne heq with hlt | hgt
  · let u : ℕ := n-h-s
    have hu : 0<u := by dsimp [u]; omega
    have hun : u≤n := by dsimp [u]; omega
    have haU : u≤n-h := by dsimp [u]; omega
    have hbU : u≤n-s := by dsimp [u]; omega
    obtain ⟨d,hd⟩ := (commonDenominator_dvd_iff n _).mp (dvd_refl _) u hu hun
    have hde : (commonDenominator n:ℝ)=(u:ℝ)*(d:ℝ) := by exact_mod_cast hd
    let k : ℤ := (n.choose h:ℤ)*(n.choose s:ℤ)*(-(a:ℤ))^(n-h-u)*(-1)^(s+u)*(b:ℤ)^(n-s-u)
    have hk : (logTermCoefficient a b n h s:ℝ) = (k:ℝ)*(a:ℝ)^u*(b:ℝ)^u := by
      unfold logTermCoefficient
      dsimp [k]
      push_cast
      have h1 : (-(a:ℝ))^(n-h)=(-(a:ℝ))^(n-h-u)*(-(a:ℝ))^u := by rw [←pow_add]; congr 1; omega
      have h2 : (b:ℝ)^(n-s)=(b:ℝ)^(n-s-u)*(b:ℝ)^u := by rw [←pow_add]; congr 1; omega
      rw [h1,h2,pow_add]
      have hsign : (-(a:ℝ))^u=(-1:ℝ)^u*(a:ℝ)^u := by rw [←mul_pow]; congr 1; ring
      rw [hsign]
      ring
    have he : (h:ℤ)+s-n=-(u:ℤ) := by dsimp [u]; omega
    have hu' : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
    refine ⟨(d:ℤ)*k*((b:ℤ)^u-(a:ℤ)^u),?_⟩
    rw [he,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,Int.cast_neg,hde,hk]
    push_cast
    field_simp
    ring
  · let u : ℕ := h+s-n
    have hu : 0<u := by dsimp [u]; omega
    have hun : u≤n := by dsimp [u]; omega
    obtain ⟨d,hd⟩ := (commonDenominator_dvd_iff n _).mp (dvd_refl _) u hu hun
    have hde : (commonDenominator n:ℝ)=(u:ℝ)*(d:ℝ) := by exact_mod_cast hd
    have he : (h:ℤ)+s-n=(u:ℤ) := by dsimp [u]; omega
    have hu' : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
    refine ⟨(d:ℤ)*logTermCoefficient a b n h s*((b:ℤ)^u-(a:ℤ)^u),?_⟩
    rw [he,zpow_natCast,zpow_natCast,hde]
    push_cast
    field_simp

private theorem sum_int_values (s : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ i∈s, ∃ z : ℤ, f i=(z:ℝ)) : ∃ z : ℤ, (∑ i∈s,f i)=(z:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    obtain ⟨z,hz⟩ := h i (mem_insert_self _ _)
    obtain ⟨w,hw⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨z+w,by rw [sum_insert hi,hz,hw,Int.cast_add]⟩

/-- Whole remainder multiplied by the actual D_n is a genuine integer.
Math Workspace anchor: h-7bef43a574a87eb5 -/
theorem logLinearForm_integer_remainder (a b n : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ z : ℤ, (commonDenominator n:ℝ)*
      (logSmallIntegral a b n - logLinearCoefficient a b n*Real.log ((b:ℝ)/a))=(z:ℝ) := by
  rw [logSmallIntegral_double_expansion a b n ha hab,←logCentral_sum a b n,←sum_sub_distrib]
  simp only [←sum_sub_distrib,mul_sum]
  apply sum_int_values
  intro h hh
  apply sum_int_values
  intro s hs
  exact logTerm_cleared ha hab (by have := mem_range.mp hh; omega) (by have := mem_range.mp hs; omega)

/-- Exact positive integer coefficient and rational remainder, with D_n
clearing all denominators for the actual I_n and actual C_n.
Math Workspace anchor: h-7bef43a574a87eb5 -/
theorem logLinearForm_exact (a b n : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ C : ℤ, 0<C ∧ (C:ℝ)=logLinearCoefficient a b n ∧
      ∃ R : ℚ, logSmallIntegral a b n = (C:ℝ)*Real.log ((b:ℝ)/a)+(R:ℝ) ∧
        ∃ z : ℤ, (commonDenominator n:ℚ)*R=(z:ℚ) := by
  let C : ℤ := ∑ h ∈ range (n+1), (n.choose h:ℤ)^2*(a:ℤ)^(n-h)*(b:ℤ)^h
  have hC : (C:ℝ)=logLinearCoefficient a b n := by
    unfold C logLinearCoefficient
    push_cast
    rfl
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans hab
  have hCp : 0<C := by
    have hp := logLinearCoefficient_pos a b ha' hb' n
    rw [←hC] at hp
    exact_mod_cast hp
  have hD := (commonDenominator_pos n).ne'
  obtain ⟨z,hz⟩ := logLinearForm_integer_remainder a b n ha hab
  let R : ℚ := (z:ℚ)/(commonDenominator n:ℚ)
  refine ⟨C,hCp,hC,R,?_,z,?_⟩
  · dsimp [R]
    push_cast
    rw [hC]
    have hD' : (commonDenominator n:ℝ)≠0 := by exact_mod_cast hD
    have h : logSmallIntegral a b n-logLinearCoefficient a b n*Real.log ((b:ℝ)/a)=(z:ℝ)/(commonDenominator n:ℝ) := (eq_div_iff hD').mpr (by simpa [mul_comm] using hz)
    linarith
  · dsimp [R]
    have hD' : (commonDenominator n:ℚ)≠0 := by exact_mod_cast hD
    field_simp

end MathLibrary.ClassicalNumberTheory
