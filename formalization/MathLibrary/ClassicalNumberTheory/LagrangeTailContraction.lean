import MathLibrary.ClassicalNumberTheory.LagrangeUnboundedDigits
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory

/-- The reverse-tail action T_m(s) from the textbook.
Math Workspace anchor: h-7c8b6e645f3c62da -/
noncomputable def lagrangeTailAction (m : ℕ) (s : ℝ) : ℝ := 1 / ((m:ℝ)+s)

/-- Each positive-digit action maps the actual interval [0,1] into itself.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_tail_action_interval {m : ℕ} (hm : 1≤m) {s : ℝ}
    (hs : 0≤s ∧ s≤1) :
    0≤lagrangeTailAction m s ∧ lagrangeTailAction m s≤1 := by
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  have hp : 0<(m:ℝ)+s := by linarith [hs.1]
  unfold lagrangeTailAction
  constructor
  · exact div_nonneg zero_le_one hp.le
  · exact (div_le_iff₀ hp).2 (by linarith [hs.1])

private theorem tail_two_den_ge_two {u v : ℕ} (hu : 1≤u) (hv : 1≤v)
    {s : ℝ} (hs : 0≤s) : (2:ℝ)≤(v:ℝ)*((u:ℝ)+s)+1 := by
  have hu' : (1:ℝ)≤(u:ℝ)+s := by
    have hu'' : (1:ℝ)≤u := by exact_mod_cast hu
    linarith
  have hv' : (1:ℝ)≤v := by exact_mod_cast hv
  have h := mul_le_mul hv' hu' (by norm_num : (0:ℝ)≤1) (by linarith : (0:ℝ)≤v)
  linarith

private theorem tail_two_fraction {u v : ℕ} (hu : 1≤u) (hv : 1≤v)
    {s : ℝ} (hs : 0≤s) :
    lagrangeTailAction v (lagrangeTailAction u s) =
      ((u:ℝ)+s)/((v:ℝ)*((u:ℝ)+s)+1) := by
  have hu' : (1:ℝ)≤u := by exact_mod_cast hu
  have ha : 0 < (u:ℝ)+s := by linarith
  have hb : 0 < (v:ℝ)*((u:ℝ)+s)+1 := by linarith [tail_two_den_ge_two hu hv hs]
  have hv' : (1:ℝ)≤v := by exact_mod_cast hv
  have hc : 0 < (v:ℝ)+1/((u:ℝ)+s) := by
    have hd : 0 < 1/((u:ℝ)+s) := one_div_pos.mpr ha
    linarith
  unfold lagrangeTailAction
  field_simp [ha.ne',hb.ne',hc.ne']

/-- The actual derivative of the two-action composition and the source's
one-quarter bound on [0,1].
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_tail_two_derivative {u v : ℕ} (hu : 1≤u) (hv : 1≤v)
    {s : ℝ} (hs : 0≤s ∧ s≤1) :
    HasDerivAt (fun t : ℝ => lagrangeTailAction v (lagrangeTailAction u t))
      (1/((v:ℝ)*((u:ℝ)+s)+1)^2) s ∧
    1/((v:ℝ)*((u:ℝ)+s)+1)^2≤(1/4:ℝ) := by
  have hu' : (1:ℝ)≤u := by exact_mod_cast hu
  have hv' : (1:ℝ)≤v := by exact_mod_cast hv
  have ha : 0 < (u:ℝ)+s := by linarith [hs.1]
  have hc : 0 < (v:ℝ)+((u:ℝ)+s)⁻¹ := by
    have hd := inv_pos.mpr ha
    linarith
  have h1 : HasDerivAt (fun t : ℝ => (u:ℝ)+t) 1 s :=
    (hasDerivAt_id' s).const_add (u:ℝ)
  have h2 : HasDerivAt (fun t : ℝ => ((u:ℝ)+t)⁻¹) (-1/((u:ℝ)+s)^2) s :=
    h1.fun_inv ha.ne'
  have h3 : HasDerivAt (fun t : ℝ => (v:ℝ)+((u:ℝ)+t)⁻¹)
      (-1/((u:ℝ)+s)^2) s := h2.const_add (v:ℝ)
  have h4 : HasDerivAt (fun t : ℝ => ((v:ℝ)+((u:ℝ)+t)⁻¹)⁻¹)
      (-(-1/((u:ℝ)+s)^2)/((v:ℝ)+((u:ℝ)+s)⁻¹)^2) s :=
    h3.fun_inv hc.ne'
  have hd := tail_two_den_ge_two hu hv hs.1
  have hd' : 0<(v:ℝ)*((u:ℝ)+s)+1 := by linarith
  constructor
  · have he : -(-1/((u:ℝ)+s)^2)/((v:ℝ)+((u:ℝ)+s)⁻¹)^2 =
        1/((v:ℝ)*((u:ℝ)+s)+1)^2 := by
      field_simp [ha.ne',hc.ne',hd'.ne']
    rw [he] at h4
    simpa only [lagrangeTailAction,one_div] using h4
  · have hsq : (4:ℝ)≤((v:ℝ)*((u:ℝ)+s)+1)^2 := by nlinarith [sq_nonneg ((v:ℝ)*((u:ℝ)+s)+1-2)]
    exact (div_le_div_iff₀ (sq_pos_of_pos hd') (by norm_num : (0:ℝ)<4)).2 (by linarith)

/-- The two-action difference contracts by at most a quarter. The proof
uses the exact fractional difference and the same denominator bound.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_tail_two_contract {u v : ℕ} (hu : 1≤u) (hv : 1≤v)
    {s t : ℝ} (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1) :
    |lagrangeTailAction v (lagrangeTailAction u s) -
      lagrangeTailAction v (lagrangeTailAction u t)| ≤ (1/4:ℝ)*|s-t| := by
  let A := (v:ℝ)*((u:ℝ)+s)+1
  let B := (v:ℝ)*((u:ℝ)+t)+1
  have hA : 2≤A := tail_two_den_ge_two hu hv hs.1
  have hB : 2≤B := tail_two_den_ge_two hu hv ht.1
  have hAp : 0<A := by linarith
  have hBp : 0<B := by linarith
  have hAB : 4≤A*B := by
    have h := mul_le_mul hA hB (by norm_num : (0:ℝ)≤2) hAp.le
    norm_num at h
    exact h
  rw [tail_two_fraction hu hv hs.1,tail_two_fraction hu hv ht.1]
  change |((u:ℝ)+s)/A-((u:ℝ)+t)/B| ≤ _
  have he : ((u:ℝ)+s)/A-((u:ℝ)+t)/B = (s-t)/(A*B) := by
    field_simp [hAp.ne',hBp.ne']
    simp only [A,B]
    ring
  rw [he,abs_div,abs_of_pos (mul_pos hAp hBp)]
  calc
    |s-t|/(A*B) ≤ |s-t|/4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hAB
    _ = (1/4:ℝ)*|s-t| := by ring

/-- Actual successive application of an ordered list of digits, from the
older prefix towards the present point.
Math Workspace anchor: h-7c8b6e645f3c62da -/
noncomputable def lagrangeApplyTail (digits : List ℕ) (s : ℝ) : ℝ :=
  digits.foldl (fun value m => lagrangeTailAction m value) s

/-- Any finite positive digit list preserves the interval.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_apply_tail_interval (digits : List ℕ) (hp : ∀ m∈digits, 1≤m)
    {s : ℝ} (hs : 0≤s ∧ s≤1) :
    0≤lagrangeApplyTail digits s ∧ lagrangeApplyTail digits s≤1 := by
  induction digits generalizing s with
  | nil => simpa only [lagrangeApplyTail,List.foldl_nil] using hs
  | cons u rest ih =>
    have hu : 1≤u := hp u (List.mem_cons_self)
    have hr : ∀ m∈rest, 1≤m := fun m hm => hp m (List.mem_cons_of_mem u hm)
    exact ih hr (lagrange_tail_action_interval hu hs)

/-- Arbitrary common ordered lists of 2k positive digits: relative
difference shrinks by (1/4)^k, not only for periodic digits.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_apply_tail_contract (k : ℕ) (digits : List ℕ)
    (hl : digits.length=2*k) (hp : ∀ m∈digits, 1≤m)
    {s t : ℝ} (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1) :
    |lagrangeApplyTail digits s-lagrangeApplyTail digits t| ≤ (1/4:ℝ)^k*|s-t| := by
  induction k generalizing digits s t with
  | zero =>
    have hnil : digits=[] := List.length_eq_zero_iff.mp (by simpa only [Nat.mul_zero] using hl)
    simp [hnil,lagrangeApplyTail]
  | succ k ih =>
    cases digits with
    | nil => simp only [List.length_nil] at hl; omega
    | cons u digits =>
      cases digits with
      | nil => simp only [List.length_nil,List.length_cons] at hl; omega
      | cons v rest =>
        have hu : 1≤u := hp u List.mem_cons_self
        have hv : 1≤v := hp v (List.mem_cons_of_mem u List.mem_cons_self)
        have hr : ∀ m∈rest, 1≤m := fun m hm =>
          hp m (List.mem_cons_of_mem u (List.mem_cons_of_mem v hm))
        have hrl : rest.length=2*k := by simp only [List.length_cons] at hl; omega
        have hs' := lagrange_tail_action_interval hv (lagrange_tail_action_interval hu hs)
        have ht' := lagrange_tail_action_interval hv (lagrange_tail_action_interval hu ht)
        have hc := ih rest hrl hr hs' ht'
        change |lagrangeApplyTail rest (lagrangeTailAction v (lagrangeTailAction u s)) -
          lagrangeApplyTail rest (lagrangeTailAction v (lagrangeTailAction u t))| ≤ _
        refine hc.trans ?_
        calc
          (1/4:ℝ)^k*|lagrangeTailAction v (lagrangeTailAction u s) -
              lagrangeTailAction v (lagrangeTailAction u t)| ≤
              (1/4:ℝ)^k*((1/4:ℝ)*|s-t|) :=
                mul_le_mul_of_nonneg_left (lagrange_tail_two_contract hu hv hs ht) (by positivity)
          _ = (1/4:ℝ)^(k+1)*|s-t| := by rw [pow_succ]; ring

/-- The exact absolute error bound from the exercise.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_apply_tail_absolute (k : ℕ) (digits : List ℕ)
    (hl : digits.length=2*k) (hp : ∀ m∈digits, 1≤m)
    {s t : ℝ} (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1) :
    |lagrangeApplyTail digits s-lagrangeApplyTail digits t| ≤ (1/4:ℝ)^k := by
  have h := lagrange_apply_tail_contract k digits hl hp hs ht
  have habs : |s-t|≤1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  exact h.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left habs (by positivity : 0≤(1/4:ℝ)^k))

/-- Actual contiguous positive-index continued fraction digits, beginning
with the digit acting on backward tail j.
Math Workspace anchor: h-7c8b6e645f3c62da -/
noncomputable def lagrangeDigitsWindow (x : ℝ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | j,n+1 => lagrangePositiveDigit x j :: lagrangeDigitsWindow x (j+1) n

/-- This is genuinely a list of n positive digits of the given irrational.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_digits_window_valid {x : ℝ} (hx : Irrational x) (j n : ℕ) :
    (lagrangeDigitsWindow x j n).length=n ∧
    ∀ m∈lagrangeDigitsWindow x j n, 1≤m := by
  induction n generalizing j with
  | zero => simp [lagrangeDigitsWindow]
  | succ n ih =>
    obtain ⟨hl,hp⟩ := ih (j+1)
    constructor
    · simp [lagrangeDigitsWindow,hl]
    · intro m hm
      rw [lagrangeDigitsWindow,List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact (lagrange_positive_digit_exact hx j).1
      · exact hp m hm

/-- The chosen action sequence is exactly the evolution of the actual
backward denominator ratio over that window.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_tail_window_exact {x : ℝ} (hx : Irrational x) (j n : ℕ) :
    lagrangeApplyTail (lagrangeDigitsWindow x j n) (lagrangeBackwardTail x j) =
      lagrangeBackwardTail x (j+n) := by
  induction n generalizing j with
  | zero => simp [lagrangeDigitsWindow,lagrangeApplyTail]
  | succ n ih =>
    have hcast := congrArg (fun z : ℤ => (z:ℝ)) (lagrange_positive_digit_exact hx j).2
    simp only [Int.cast_natCast] at hcast
    have hstep : lagrangeTailAction (lagrangePositiveDigit x j) (lagrangeBackwardTail x j) =
        lagrangeBackwardTail x (j+1) := by
      rw [lagrangeTailAction,hcast,lagrange_backward_step hx j]
    change lagrangeApplyTail (lagrangeDigitsWindow x (j+1) n)
      (lagrangeTailAction (lagrangePositiveDigit x j) (lagrangeBackwardTail x j)) = _
    rw [hstep,ih]
    congr 1
    omega

/-- Truncating a genuine far prefix, replacing its actual backward ratio
by any initial value in [0,1], changes the actual double-tail contribution
by at most 4^{-k}, while the forward complete quotient remains fixed.
Math Workspace anchor: h-7c8b6e645f3c62da -/
theorem lagrange_double_tail_truncation {x : ℝ} (hx : Irrational x)
    (j k : ℕ) {t : ℝ} (ht : 0≤t ∧ t≤1) :
    |lagrangeDoubleTail x (j+2*k) -
      (cfCompleteQuotient x (j+2*k+1) +
        lagrangeApplyTail (lagrangeDigitsWindow x j (2*k)) t)| ≤ (1/4:ℝ)^k := by
  obtain ⟨hl,hp⟩ := lagrange_digits_window_valid hx j (2*k)
  have h := lagrange_apply_tail_absolute k (lagrangeDigitsWindow x j (2*k)) hl hp
    (lagrange_backward_unit_interval hx j) ht
  rw [lagrange_tail_window_exact hx] at h
  unfold lagrangeDoubleTail
  have he : cfCompleteQuotient x (j+2*k+1) + lagrangeBackwardTail x (j+2*k) -
      (cfCompleteQuotient x (j+2*k+1) + lagrangeApplyTail (lagrangeDigitsWindow x j (2*k)) t) =
      lagrangeBackwardTail x (j+2*k)-lagrangeApplyTail (lagrangeDigitsWindow x j (2*k)) t := by ring
  rwa [he]

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.lagrangeTailAction
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeTailAction
#check MathLibrary.ClassicalNumberTheory.lagrange_tail_action_interval
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_tail_action_interval
#check MathLibrary.ClassicalNumberTheory.lagrange_tail_two_derivative
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_tail_two_derivative
#check MathLibrary.ClassicalNumberTheory.lagrange_tail_two_contract
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_tail_two_contract
#check MathLibrary.ClassicalNumberTheory.lagrangeApplyTail
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeApplyTail
#check MathLibrary.ClassicalNumberTheory.lagrange_apply_tail_interval
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_apply_tail_interval
#check MathLibrary.ClassicalNumberTheory.lagrange_apply_tail_contract
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_apply_tail_contract
#check MathLibrary.ClassicalNumberTheory.lagrange_apply_tail_absolute
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_apply_tail_absolute
#check MathLibrary.ClassicalNumberTheory.lagrangeDigitsWindow
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeDigitsWindow
#check MathLibrary.ClassicalNumberTheory.lagrange_digits_window_valid
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_digits_window_valid
#check MathLibrary.ClassicalNumberTheory.lagrange_tail_window_exact
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_tail_window_exact
#check MathLibrary.ClassicalNumberTheory.lagrange_double_tail_truncation
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_double_tail_truncation
