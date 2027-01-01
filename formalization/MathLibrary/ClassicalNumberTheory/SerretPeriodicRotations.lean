import MathLibrary.ClassicalNumberTheory.SerretDiscriminantForty
import MathLibrary.ClassicalNumberTheory.SqrtCFPeriod
import MathLibrary.ClassicalNumberTheory.LagrangePeriodOneTwo

namespace MathLibrary.ClassicalNumberTheory

/-- A shortest period of the actual integer digit function is positive,
is a period at every index, and is minimal among all positive periods.
Math Workspace anchor: h-59d3e679c6fe0830 -/
def serretShortestPeriod (f : ℕ→ℤ) (p : ℕ) : Prop :=
  0<p ∧ (∀ n : ℕ, f (n+p)=f n) ∧
    ∀ q : ℕ, 0<q → (∀ n : ℕ, f (n+q)=f n) → p≤q

/-- The precise finite-word criterion: equal shortest lengths, and one
word is a cyclic shift of the other on its entire finite index set.
Math Workspace anchor: h-59d3e679c6fe0830 -/
def serretRotatedWord (f g : ℕ→ℤ) (p q : ℕ) : Prop :=
  p=q ∧ ∃ s<p, ∀ i<p, g i=f ((s+i)%p)

private theorem serret_period_mul (f : ℕ→ℤ) (p : ℕ)
    (h : ∀ n, f (n+p)=f n) (n k : ℕ) :
    f (n+k*p)=f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,h,ih]

private theorem serret_period_mod (f : ℕ→ℤ) (p : ℕ)
    (h : ∀ n, f (n+p)=f n) (n : ℕ) :
    f n=f (n%p) := by
  have he : n%p+(n/p)*p=n := by
    rw [Nat.mul_comm (n/p) p]
    exact Nat.mod_add_div n p
  simpa only [he] using serret_period_mul f p h (n%p) (n/p)

/-- Given any aligned tails of two purely periodic streams, the period
of the second permits shifting its discarded prefix back to index zero.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_periodic_tail_full_shift (f g : ℕ→ℤ) (q m n : ℕ)
    (hq : 0<q) (hper : ∀ k, g (k+q)=g k)
    (h : ∀ k : ℕ, f (m+k)=g (n+k)) :
    ∃ s : ℕ, ∀ t : ℕ, g t=f (s+t) := by
  have hn : n≤n*q := by
    simpa using Nat.mul_le_mul_left n (show 1≤q by omega)
  let k := n*q-n
  have hnk : n+k=n*q := by dsimp [k]; omega
  refine ⟨m+k,fun t => ?_⟩
  have he := h (k+t)
  rw [←Nat.add_assoc,←Nat.add_assoc,hnk,Nat.add_comm (n*q) t,
    serret_period_mul g q hper t n] at he
  exact he.symm

/-- Periods are inherited by every shift of the entire periodic stream.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_shift_inherits_period {f g : ℕ→ℤ} {s p : ℕ}
    (hshift : ∀ n, g n=f (s+n)) (hp : ∀ n, f (n+p)=f n) :
    ∀ n, g (n+p)=g n := by
  intro n
  rw [hshift,hshift,←Nat.add_assoc,hp]

/-- The source's general combinatorial assertion for complete infinite
periodic digit streams, with genuinely least periods and finite words.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_period_rotation_iff (f g : ℕ→ℤ) (p q : ℕ)
    (hf : serretShortestPeriod f p) (hg : serretShortestPeriod g q) :
    (∃ m n : ℕ, ∀ k : ℕ, f (m+k)=g (n+k)) ↔ serretRotatedWord f g p q := by
  obtain ⟨hp,hpf,hminf⟩ := hf
  obtain ⟨hq,hqg,hming⟩ := hg
  constructor
  · rintro ⟨m,n,h⟩
    obtain ⟨s,hs⟩ := serret_periodic_tail_full_shift f g q m n hq hqg h
    obtain ⟨t,ht⟩ := serret_periodic_tail_full_shift g f p n m hp hpf
      (fun k => (h k).symm)
    have he : p=q := le_antisymm
      (hminf q hq (serret_shift_inherits_period ht hqg))
      (hming p hp (serret_shift_inherits_period hs hpf))
    refine ⟨he,s%p,Nat.mod_lt _ hp,?_⟩
    intro i _
    rw [hs i,serret_period_mod f p hpf (s+i)]
    congr 1
    rw [Nat.add_mod s i p,Nat.add_mod (s%p) i p,Nat.mod_mod]
  · rintro ⟨he,s,_,hs⟩
    subst q
    refine ⟨s,0,?_⟩
    intro k
    rw [zero_add,serret_period_mod g p hqg k,hs (k%p) (Nat.mod_lt _ hp),
      serret_period_mod f p hpf (s+k)]
    congr 1
    rw [Nat.add_mod s k p,Nat.add_mod s (k%p) p,Nat.mod_mod]

/-- The actual full digit stream of a real regular continued fraction.
Math Workspace anchor: h-59d3e679c6fe0830 -/
noncomputable def serretActualDigits (x : ℝ) (n : ℕ) : ℤ :=
  ⌊cfCompleteQuotient x n⌋

private theorem serret_quotient_index_shift (x : ℝ) (m n : ℕ) :
    cfCompleteQuotient (cfCompleteQuotient x m) n=cfCompleteQuotient x (m+n) := by
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient (cfCompleteQuotient x m) n))⁻¹ =
      (Int.fract (cfCompleteQuotient x (m+n)))⁻¹
    rw [ih]

/-- The actual real common-quotient tail relation is equivalent to
matching the complete remaining integer digit sequences. The converse
uses the existing genuine convergent-limit uniqueness proof.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_actual_tail_digits_iff (x y : ℝ) :
    serretTailEquivalent x y ↔
      ∃ m n : ℕ, ∀ k : ℕ, serretActualDigits x (m+k)=serretActualDigits y (n+k) := by
  constructor
  · rintro ⟨m,n,h⟩
    exact ⟨m,n,fun k => congrArg (fun z : ℝ => ⌊z⌋) (serret_shared_complete_tail h k)⟩
  · rintro ⟨m,n,h⟩
    refine ⟨m,n,?_⟩
    apply cf_complete_same_digits_eq
    intro k
    rw [serret_quotient_index_shift,serret_quotient_index_shift]
    exact h k

/-- Actual purely periodic real numbers have a common infinite continued
fraction tail exactly when their shortest finite words are cyclic shifts.
No earlier general Serret theorem is assumed.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_actual_rotation_iff (x y : ℝ) (p q : ℕ)
    (hf : serretShortestPeriod (serretActualDigits x) p)
    (hg : serretShortestPeriod (serretActualDigits y) q) :
    serretTailEquivalent x y ↔
      serretRotatedWord (serretActualDigits x) (serretActualDigits y) p q :=
  (serret_actual_tail_digits_iff x y).trans
    (serret_period_rotation_iff _ _ p q hf hg)

/-- Actual digit sequence of the prior genuine pure-period 1,2 quotient.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_actual_word12 (n : ℕ) :
    serretActualDigits lagrangePeriod12A n = if n%2=0 then (1:ℤ) else 2 :=
  lagrange_period12_digits n

/-- Actual digit sequence of the genuine phase-shifted pure period 2,1;
the complete quotient is the previously verified next quotient.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_actual_word21 (n : ℕ) :
    serretActualDigits lagrangePeriod12B n = if n%2=0 then (2:ℤ) else 1 := by
  have h : cfCompleteQuotient lagrangePeriod12A 1=lagrangePeriod12B := by
    simpa using lagrange_period12_complete_quotients 1
  unfold serretActualDigits
  rw [←h,serret_quotient_index_shift,lagrange_period12_digits]
  by_cases hn : n%2=0
  · rw [if_neg (by omega : (1+n)%2≠0),if_pos hn]
  · rw [if_pos (by omega : (1+n)%2=0),if_neg hn]

/-- The third actual real number with period word 1,1,2 is the next
phase of the previously verified D=40 cycle 2,1,1.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_actual_word112 (n : ℕ) :
    serretActualDigits (serretD40Plus 3 (-4)) n = if n%3=2 then (2:ℤ) else 1 := by
  have h : cfCompleteQuotient (serretD40Plus 2 (-4)) 1=serretD40Plus 3 (-4) := by
    simpa using serret_d40_three_quotients 1
  unfold serretActualDigits
  rw [←h,serret_quotient_index_shift,(serret_d40_period_words (1+n)).2]
  by_cases hn : n%3=2
  · rw [if_pos (by omega : (1+n)%3=0),if_pos hn]
  · rw [if_neg (by omega : (1+n)%3≠0),if_neg hn]

/-- The actual first two streams have least period 2, and the third
really has least period 3, not merely periods of those lengths.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_actual_shortest_examples :
    serretShortestPeriod (serretActualDigits lagrangePeriod12A) 2 ∧
    serretShortestPeriod (serretActualDigits lagrangePeriod12B) 2 ∧
    serretShortestPeriod (serretActualDigits (serretD40Plus 3 (-4))) 3 := by
  refine ⟨⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩⟩
  · intro n
    rw [serret_actual_word12,serret_actual_word12,show (n+2)%2=n%2 by omega]
  · intro q hq hper
    by_contra! h
    have h1 : q=1 := by omega
    subst q
    have he := hper 0
    norm_num [serret_actual_word12] at he
  · intro n
    rw [serret_actual_word21,serret_actual_word21,show (n+2)%2=n%2 by omega]
  · intro q hq hper
    by_contra! h
    have h1 : q=1 := by omega
    subst q
    have he := hper 0
    norm_num [serret_actual_word21] at he
  · intro n
    rw [serret_actual_word112,serret_actual_word112,show (n+3)%3=n%3 by omega]
  · intro q hq hper
    by_contra! h
    have he : q=1 ∨ q=2 := by omega
    rcases he with rfl | rfl
    · have hh := hper 1
      norm_num [serret_actual_word112] at hh
    · have hh := hper 0
      norm_num [serret_actual_word112] at hh

/-- The actual three numbers in the stated exercise are irrational, and
exactly the first two have equivalent tails; the third differs from both.
Math Workspace anchor: h-59d3e679c6fe0830 -/
theorem serret_actual_examples_classification :
    Irrational lagrangePeriod12A ∧ Irrational lagrangePeriod12B ∧
    Irrational (serretD40Plus 3 (-4)) ∧
    serretTailEquivalent lagrangePeriod12A lagrangePeriod12B ∧
    ¬serretTailEquivalent lagrangePeriod12A (serretD40Plus 3 (-4)) ∧
    ¬serretTailEquivalent lagrangePeriod12B (serretD40Plus 3 (-4)) := by
  obtain ⟨hA,hB,hC⟩ := serret_actual_shortest_examples
  have hnext : cfCompleteQuotient lagrangePeriod12A 1=lagrangePeriod12B := by
    simpa using lagrange_period12_complete_quotients 1
  have hiB : Irrational lagrangePeriod12B := by
    rw [←hnext]
    exact cfCompleteQuotient_irrational lagrange_period12_irrational 1
  refine ⟨lagrange_period12_irrational,hiB,
    (serret_d40_irrational_roots (B:= -4) (by decide : (0:ℤ)<3)).1,
    ⟨1,0,hnext⟩,?_,?_⟩
  · intro h
    have he := (serret_actual_rotation_iff _ _ 2 3 hA hC).1 h
    exact (by decide : (2:ℕ)≠3) he.1
  · intro h
    have he := (serret_actual_rotation_iff _ _ 2 3 hB hC).1 h
    exact (by decide : (2:ℕ)≠3) he.1

#check serretShortestPeriod
#print axioms serretShortestPeriod
#check serretRotatedWord
#print axioms serretRotatedWord
#check serret_periodic_tail_full_shift
#print axioms serret_periodic_tail_full_shift
#check serret_shift_inherits_period
#print axioms serret_shift_inherits_period
#check serret_period_rotation_iff
#print axioms serret_period_rotation_iff
#check serretActualDigits
#print axioms serretActualDigits
#check serret_actual_tail_digits_iff
#print axioms serret_actual_tail_digits_iff
#check serret_actual_rotation_iff
#print axioms serret_actual_rotation_iff
#check serret_actual_word12
#print axioms serret_actual_word12
#check serret_actual_word21
#print axioms serret_actual_word21
#check serret_actual_word112
#print axioms serret_actual_word112
#check serret_actual_shortest_examples
#print axioms serret_actual_shortest_examples
#check serret_actual_examples_classification
#print axioms serret_actual_examples_classification

end MathLibrary.ClassicalNumberTheory
