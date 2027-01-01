import MathLibrary.ClassicalNumberTheory.LagrangeShiftReciprocal
import MathLibrary.ClassicalNumberTheory.ContinuedFractionError
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Filter GenContFract
open scoped ENNReal Topology

/-- The two explicit positive roots proposed by the source solution.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
noncomputable def lagrangePeriod13A : ℝ := (3+Real.sqrt 21)/6

/-- The full quotient beginning with the digit three.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
noncomputable def lagrangePeriod13B : ℝ := (3+Real.sqrt 21)/2

/-- The positive values, their exact equations, and their integer parts.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_equations :
    1<lagrangePeriod13A ∧ lagrangePeriod13A<2 ∧
    3<lagrangePeriod13B ∧ lagrangePeriod13B<4 ∧
    lagrangePeriod13B=3*lagrangePeriod13A ∧
    lagrangePeriod13A^2-lagrangePeriod13A-1/3=0 ∧
    lagrangePeriod13A-1=1/lagrangePeriod13B ∧
    lagrangePeriod13B-3=1/lagrangePeriod13A ∧
    ⌊lagrangePeriod13A⌋=(1:ℤ) ∧ ⌊lagrangePeriod13B⌋=(3:ℤ) := by
  have hslo : (4:ℝ)<Real.sqrt 21 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hshi : Real.sqrt 21<(5:ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤21)
  have ha : 1<lagrangePeriod13A := by unfold lagrangePeriod13A; linarith
  have ha' : lagrangePeriod13A<2 := by unfold lagrangePeriod13A; linarith
  have hb : 3<lagrangePeriod13B := by unfold lagrangePeriod13B; linarith
  have hb' : lagrangePeriod13B<4 := by unfold lagrangePeriod13B; linarith
  have hAp : 0<lagrangePeriod13A := by linarith
  have hBp : 0<lagrangePeriod13B := by linarith
  refine ⟨ha,ha',hb,hb',?_,?_,?_,?_,?_,?_⟩
  · unfold lagrangePeriod13A lagrangePeriod13B
    ring
  · unfold lagrangePeriod13A
    nlinarith only [hs]
  · apply (eq_div_iff hBp.ne').mpr
    unfold lagrangePeriod13A lagrangePeriod13B
    nlinarith only [hs]
  · apply (eq_div_iff hAp.ne').mpr
    unfold lagrangePeriod13A lagrangePeriod13B
    nlinarith only [hs]
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨ha.le,ha'⟩
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨hb.le,hb'⟩

/-- The actual positive complete quotient A is irrational, from the
exact nonsquare 21 and a nonzero rational affine transformation.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_irrational : Irrational lagrangePeriod13A := by
  have h21 : ¬IsSquare (21:ℕ) := by
    rintro ⟨r,hr⟩
    by_cases h : r≤4
    · have hh := Nat.mul_le_mul h h
      nlinarith
    · have hr' : 5≤r := by omega
      have hh := Nat.mul_le_mul hr' hr'
      nlinarith
  have hs : Irrational (Real.sqrt ((21:ℕ):ℝ)) :=
    irrational_sqrt_natCast_iff.mpr h21
  have h := (hs.natCast_add 3).div_natCast (by decide : (6:ℕ)≠0)
  simpa [lagrangePeriod13A] using h

private theorem period13_step :
    (Int.fract lagrangePeriod13A)⁻¹=lagrangePeriod13B ∧
    (Int.fract lagrangePeriod13B)⁻¹=lagrangePeriod13A := by
  obtain ⟨_,_,_,_,_,_,ha,hb,hfa,hfb⟩ := lagrange_period13_equations
  constructor
  · rw [Int.fract,hfa]
    norm_num only [Int.cast_one]
    rw [ha,one_div,inv_inv]
  · rw [Int.fract,hfb]
    norm_num only [Int.cast_ofNat]
    rw [hb,one_div,inv_inv]

/-- These are the actual complete quotients in the existing continued
fraction object, not just unrelated solutions of a quadratic equation.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_complete_quotients (n : ℕ) :
    cfCompleteQuotient lagrangePeriod13A n =
      if n%2=0 then lagrangePeriod13A else lagrangePeriod13B := by
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient lagrangePeriod13A n))⁻¹=_
    rw [ih]
    by_cases h : n%2=0
    · rw [if_pos h,if_neg (by omega : (n+1)%2≠0),period13_step.1]
    · rw [if_neg h,if_pos (by omega : (n+1)%2=0),period13_step.2]

/-- Consequently the actual digits are 1,3,1,3,... .
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_digits (n : ℕ) :
    ⌊cfCompleteQuotient lagrangePeriod13A n⌋ =
      if n%2=0 then (1:ℤ) else 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,ha,hb⟩ := lagrange_period13_equations
  rw [lagrange_period13_complete_quotients]
  by_cases h : n%2=0
  · simp [h,ha]
  · simp [h,hb]

/-- The actual previous/current convergent denominator ratio q_(j-1)/q_j,
with zero previous denominator at the initial index.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
noncomputable def lagrangeBackwardTail (x : ℝ) (j : ℕ) : ℝ :=
  let g := GenContFract.of x
  (g.contsAux j).b/g.dens j

private theorem lagrange_den_pos {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0<(GenContFract.of x).dens n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos)
    (irrational_cf_fib_le_den hx n)

private theorem backward_nonneg {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0≤lagrangeBackwardTail x n :=
  div_nonneg zero_le_of_contsAux_b (lagrange_den_pos hx n).le

/-- The actual backward ratio has the reciprocal recurrence used in
the textbook's two-sided tail formula.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_backward_step {x : ℝ} (hx : Irrational x) (n : ℕ) :
    lagrangeBackwardTail x (n+1)=
      1/((⌊cfCompleteQuotient x (n+1)⌋:ℝ)+lagrangeBackwardTail x n) := by
  let g := GenContFract.of x
  let a : ℝ := (⌊cfCompleteQuotient x (n+1)⌋:ℝ)
  have hq : 0<g.dens n := lagrange_den_pos hx n
  have hp : 0≤(g.contsAux n).b := zero_le_of_contsAux_b
  have ha : 1≤a := by
    have h : (1:ℤ)≤⌊cfCompleteQuotient x (n+1)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast (cfCompleteQuotient_succ_gt_one hx n).le)
    change (1:ℝ)≤(⌊cfCompleteQuotient x (n+1)⌋:ℝ)
    exact_mod_cast h
  have hD : 0<a*g.dens n+(g.contsAux n).b :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) hq) hp
  have hR : 0<a+(g.contsAux n).b/g.dens n :=
    add_pos_of_pos_of_nonneg (by linarith) (div_nonneg hp hq.le)
  have hrec : g.dens (n+1)=a*g.dens n+(g.contsAux n).b :=
    (cf_continuants_step hx n).2
  change (g.contsAux (n+1)).b/g.dens (n+1) =
    1/(a+(g.contsAux n).b/g.dens n)
  rw [← nth_cont_eq_succ_nth_contAux,← den_eq_conts_b,hrec]
  apply (div_eq_div_iff hD.ne' hR.ne').mpr
  have hc : g.dens n*((g.contsAux n).b/g.dens n)=(g.contsAux n).b := by
    field_simp [hq.ne']
  rw [mul_add,hc,one_mul,mul_comm (g.dens n) a]

private theorem period13_backward_even_step (n : ℕ) :
    lagrangeBackwardTail lagrangePeriod13A (2*n+1) =
      1/(3+lagrangeBackwardTail lagrangePeriod13A (2*n)) := by
  have h := lagrange_backward_step lagrange_period13_irrational (2*n)
  rw [lagrange_period13_digits,if_neg (by omega : (2*n+1)%2≠0)] at h
  simpa using h

private theorem period13_backward_odd_step (n : ℕ) :
    lagrangeBackwardTail lagrangePeriod13A (2*n+2) =
      1/(1+lagrangeBackwardTail lagrangePeriod13A (2*n+1)) := by
  have h := lagrange_backward_step lagrange_period13_irrational (2*n+1)
  rw [lagrange_period13_digits,if_pos (by omega : (2*n+1+1)%2=0)] at h
  simpa using h

private theorem offset_one_three_contraction {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    |(1/(1+1/(3+u)))-(1/(1+1/(3+v)))| ≤ (1/4)*|u-v| := by
  have h3u : 0<3+u := by linarith
  have h3v : 0<3+v := by linarith
  have h4u : 0<4+u := by linarith
  have h4v : 0<4+v := by linarith
  have hiu : 0<1+1/(3+u) := by positivity
  have hiv : 0<1+1/(3+v) := by positivity
  have he : (1/(1+1/(3+u)))-(1/(1+1/(3+v))) =
      (u-v)/((4+u)*(4+v)) := by
    field_simp [h3u.ne',h3v.ne',h4u.ne',h4v.ne',hiu.ne',hiv.ne']; ring
  have hprod : 4≤(4+u)*(4+v) := by
    have h := mul_le_mul (show (4:ℝ)≤4+u by linarith)
      (show (4:ℝ)≤4+v by linarith) (by norm_num) h4u.le
    linarith
  rw [he,abs_div,abs_of_pos (mul_pos h4u h4v)]
  calc
    _ ≤ |u-v|/4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hprod
    _ = _ := by ring

private theorem period13_even_tendsto :
    Tendsto (fun n : ℕ => lagrangeBackwardTail lagrangePeriod13A (2*n))
      atTop (𝓝 (1/lagrangePeriod13A)) := by
  let r : ℝ := 1/lagrangePeriod13A
  let s : ℝ := 1/lagrangePeriod13B
  obtain ⟨ha,_,hb,_,_,_,hA,hB,_,_⟩ := lagrange_period13_equations
  have hr : 0≤r := div_nonneg (by norm_num) (by linarith)
  have h₁ : 1/(3+r)=s := by dsimp [r,s]; rw [← hB]; ring_nf
  have h₂ : 1/(1+s)=r := by dsimp [r,s]; rw [← hA]; ring_nf
  have hf : 1/(1+1/(3+r))=r := by rw [h₁,h₂]
  have hgeom : ∀ n : ℕ, |lagrangeBackwardTail lagrangePeriod13A (2*n)-r| ≤
    (1/4:ℝ)^n * |lagrangeBackwardTail lagrangePeriod13A 0-r| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        |lagrangeBackwardTail lagrangePeriod13A (2*(n+1))-r| =
            |(1/(1+1/(3+lagrangeBackwardTail lagrangePeriod13A (2*n))))-
              1/(1+1/(3+r))| := by
          rw [show 2*(n+1)=2*n+2 by omega,
            period13_backward_odd_step,period13_backward_even_step,hf]
        _ ≤ (1/4:ℝ)*|lagrangeBackwardTail lagrangePeriod13A (2*n)-r| :=
          offset_one_three_contraction (backward_nonneg lagrange_period13_irrational _) hr
        _ ≤ (1/4:ℝ)*((1/4:ℝ)^n*|lagrangeBackwardTail lagrangePeriod13A 0-r|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hlim : Tendsto (fun n : ℕ => (1/4:ℝ)^n*|lagrangeBackwardTail lagrangePeriod13A 0-r|)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4)
        (by norm_num : (1/4:ℝ)<1)).mul_const |lagrangeBackwardTail lagrangePeriod13A 0-r|
  change Tendsto _ atTop (𝓝 r)
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq]
  exact (hgeom n).trans_lt h

/-- The actual even and odd backward ratios have the two different
limits needed for the exercise, using the two-step contraction.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_backward_limits :
    Tendsto (fun n : ℕ => lagrangeBackwardTail lagrangePeriod13A (2*n))
      atTop (𝓝 (1/lagrangePeriod13A)) ∧
    Tendsto (fun n : ℕ => lagrangeBackwardTail lagrangePeriod13A (2*n+1))
      atTop (𝓝 (1/lagrangePeriod13B)) := by
  obtain ⟨ha,_,hb,_,_,_,_,hB,_,_⟩ := lagrange_period13_equations
  have hr : 0<1/lagrangePeriod13A := by positivity
  have hden : (3:ℝ)+1/lagrangePeriod13A≠0 := by positivity
  have ht := (tendsto_const_nhds (x:=(3:ℝ))).add period13_even_tendsto
  have hdiv := (tendsto_const_nhds (x:=(1:ℝ))).div ht hden
  have hfix : 1/(3+1/lagrangePeriod13A)=1/lagrangePeriod13B := by
    rw [← hB]
    ring_nf
  rw [hfix] at hdiv
  refine ⟨period13_even_tendsto,hdiv.congr' ?_⟩
  exact Eventually.of_forall fun n => (period13_backward_even_step n).symm

/-- The genuine double-tail sequence in the source: next full quotient
plus previous/current denominator ratio.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
noncomputable def lagrangePeriod13TailSum (n : ℕ) : ℝ :=
  cfCompleteQuotient lagrangePeriod13A (n+1)+
    lagrangeBackwardTail lagrangePeriod13A n

/-- The even j subsequence has next full quotient B and limit sqrt(21);
the odd j subsequence has next full quotient A and limit sqrt(21)/3.
This establishes exactly which subsequence decides the limsup.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_tail_limits :
    Tendsto (fun n : ℕ => lagrangePeriod13TailSum (2*n))
      atTop (𝓝 (Real.sqrt 21)) ∧
    Tendsto (fun n : ℕ => lagrangePeriod13TailSum (2*n+1))
      atTop (𝓝 (Real.sqrt 21/3)) := by
  obtain ⟨_,_,_,_,_,_,hA,hB,_,_⟩ := lagrange_period13_equations
  have hlarge : lagrangePeriod13B+1/lagrangePeriod13A=Real.sqrt 21 := by
    rw [← hB]
    unfold lagrangePeriod13B
    ring
  have hsmall : lagrangePeriod13A+1/lagrangePeriod13B=Real.sqrt 21/3 := by
    rw [← hA]
    unfold lagrangePeriod13A
    ring
  have he := (tendsto_const_nhds (x:=lagrangePeriod13B)).add lagrange_period13_backward_limits.1
  have ho := (tendsto_const_nhds (x:=lagrangePeriod13A)).add lagrange_period13_backward_limits.2
  rw [hlarge] at he
  rw [hsmall] at ho
  constructor
  · refine he.congr' (Eventually.of_forall fun n => ?_)
    change _=cfCompleteQuotient lagrangePeriod13A (2*n+1)+
      lagrangeBackwardTail lagrangePeriod13A (2*n)
    rw [lagrange_period13_complete_quotients,if_neg (by omega : (2*n+1)%2≠0)]
  · refine ho.congr' (Eventually.of_forall fun n => ?_)
    change _=cfCompleteQuotient lagrangePeriod13A (2*n+1+1)+
      lagrangeBackwardTail lagrangePeriod13A (2*n+1)
    rw [lagrange_period13_complete_quotients,if_pos (by omega : (2*n+1+1)%2=0)]

private theorem parity_filters :
    map (fun n : ℕ => 2*n) atTop ⊔ map (fun n : ℕ => 2*n+1) atTop =
      (atTop : Filter ℕ) := by
  ext s
  simp only [mem_sup,mem_map,mem_atTop_sets,Set.mem_preimage]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨2*max a b+1,?_⟩
    intro n hn
    have ham : a≤max a b := le_max_left _ _
    have hbm : b≤max a b := le_max_right _ _
    by_cases he : n%2=0
    · have hh : n=2*(n/2) := by omega
      rw [hh]
      exact ha _ (by omega)
    · have hh : n=2*(n/2)+1 := by omega
      rw [hh]
      exact hb _ (by omega)
  · rintro ⟨a,ha⟩
    exact ⟨⟨a,fun n hn => ha _ (by omega)⟩,⟨a,fun n hn => ha _ (by omega)⟩⟩

/-- The exact maximum of the two subsequential limits is the genuine
extended nonnegative limsup of the double-tail sequence.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_tail_limsup :
    limsup (fun n => ENNReal.ofReal (lagrangePeriod13TailSum n)) atTop =
      ENNReal.ofReal (Real.sqrt 21) := by
  have he := (ENNReal.tendsto_ofReal lagrange_period13_tail_limits.1).limsup_eq
  have ho := (ENNReal.tendsto_ofReal lagrange_period13_tail_limits.2).limsup_eq
  change limsup ((fun n => ENNReal.ofReal (lagrangePeriod13TailSum n)) ∘
    (fun n : ℕ => 2*n)) atTop=ENNReal.ofReal (Real.sqrt 21) at he
  change limsup ((fun n => ENNReal.ofReal (lagrangePeriod13TailSum n)) ∘
    (fun n : ℕ => 2*n+1)) atTop=ENNReal.ofReal (Real.sqrt 21/3) at ho
  rw [limsup_comp] at he ho
  rw [← parity_filters,limsup_sup_filter,he,ho]
  exact sup_eq_left.mpr (ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg 21]))

/-- The actual Lagrange constant of the pure periodic number, applying
the preceding chapter theorem identifying L with the double-tail
limsup. The identification is an explicit premise, whereas the
actual digits, ratios, two limits and limsup are proved above.
Math Workspace anchor: h-41fbc3daa9e58c72 -/
theorem lagrange_period13_L_value
    (hL : lagrangeL lagrangePeriod13A =
      limsup (fun n => ENNReal.ofReal (lagrangePeriod13TailSum n)) atTop) :
    lagrangeL lagrangePeriod13A=ENNReal.ofReal (Real.sqrt 21) :=
  hL.trans lagrange_period13_tail_limsup

end MathLibrary.ClassicalNumberTheory

#check @MathLibrary.ClassicalNumberTheory.lagrangePeriod13A
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod13A
#check @MathLibrary.ClassicalNumberTheory.lagrangePeriod13B
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod13B
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_equations
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_equations
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_irrational
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_irrational
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_complete_quotients
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_complete_quotients
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_digits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_digits
#check @MathLibrary.ClassicalNumberTheory.lagrangeBackwardTail
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeBackwardTail
#check @MathLibrary.ClassicalNumberTheory.lagrange_backward_step
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_backward_step
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_backward_limits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_backward_limits
#check @MathLibrary.ClassicalNumberTheory.lagrangePeriod13TailSum
#print axioms MathLibrary.ClassicalNumberTheory.lagrangePeriod13TailSum
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_tail_limits
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_tail_limits
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_tail_limsup
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_tail_limsup
#check @MathLibrary.ClassicalNumberTheory.lagrange_period13_L_value
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_period13_L_value
