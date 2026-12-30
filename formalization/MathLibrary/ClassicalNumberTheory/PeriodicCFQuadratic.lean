import MathLibrary.ClassicalNumberTheory.SqrtCFPeriod

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

private theorem cf_shift (x : ℝ) (m n : ℕ) :
    cfCompleteQuotient (cfCompleteQuotient x m) n=cfCompleteQuotient x (m+n) := by
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient (cfCompleteQuotient x m) n))⁻¹ =
      (Int.fract (cfCompleteQuotient x (m+n)))⁻¹
    rw [ih]

private theorem cf_step_cross (x : ℝ) (hx : Irrational x) (n : ℕ) :
    cfCompleteQuotient x (n+1)*(cfCompleteQuotient x n-(⌊cfCompleteQuotient x n⌋:ℝ))=1 := by
  have h := ((cfCompleteQuotient_irrational hx n).sub_intCast ⌊cfCompleteQuotient x n⌋).ne_zero
  change (Int.fract (cfCompleteQuotient x n))⁻¹*
    (cfCompleteQuotient x n-(⌊cfCompleteQuotient x n⌋:ℝ))=1
  rw [Int.fract]
  exact inv_mul_cancel₀ h

/-- True finite block matrix coefficients, with strict positive lower-left
entry, expressed by the exact projective relation to the actual next quotient.
Math Workspace anchor: h-b9420bb5815dc796 -/
theorem cf_positive_block_cross (x : ℝ) (hx : Irrational x) (m k : ℕ) (hm : 0<m) :
    ∃ A B C E : ℤ, 0<A ∧ 0<B ∧ 0<C ∧ 0≤E ∧
      cfCompleteQuotient x m*((C:ℝ)*cfCompleteQuotient x (m+k+1)+(E:ℝ))=
        (A:ℝ)*cfCompleteQuotient x (m+k+1)+(B:ℝ) := by
  induction k with
  | zero =>
    have h : 1<cfCompleteQuotient x m := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      exact cfCompleteQuotient_succ_gt_one hx j
    have ha : (1:ℤ)≤⌊cfCompleteQuotient x m⌋ := Int.le_floor.mpr (by exact_mod_cast h.le)
    refine ⟨⌊cfCompleteQuotient x m⌋,1,1,0,by omega,by decide,by decide,by decide,?_⟩
    have he := cf_step_cross x hx m
    simp only [Int.cast_one,Int.cast_zero,one_mul,add_zero]
    linear_combination he
  | succ k ih =>
    obtain ⟨A,B,C,E,hA,hB,hC,hE,he⟩ := ih
    let b := ⌊cfCompleteQuotient x (m+k+1)⌋
    have h : 1<cfCompleteQuotient x (m+k+1) := cfCompleteQuotient_succ_gt_one hx (m+k)
    have hb : 0<b := by
      have h' : (1:ℤ)≤b := Int.le_floor.mpr (by exact_mod_cast h.le)
      omega
    refine ⟨A*b+B,A,C*b+E,C,by positivity,hA,by positivity,hC.le,?_⟩
    have hz := cf_step_cross x hx (m+k+1)
    change cfCompleteQuotient x (m+k+1+1)*(cfCompleteQuotient x (m+k+1)-(b:ℝ))=1 at hz
    change cfCompleteQuotient x m*((((C*b+E:ℤ):ℝ))*cfCompleteQuotient x (m+k+1+1)+(C:ℝ))=
      (((A*b+B:ℤ):ℝ))*cfCompleteQuotient x (m+k+1+1)+(A:ℝ)
    push_cast
    linear_combination cfCompleteQuotient x (m+k+1+1)*he -
      (cfCompleteQuotient x m*(C:ℝ)-(A:ℝ))*hz

private theorem cf_quadratic_constant_ne_zero {y : ℝ} (hy : Irrational y)
    (A B C : ℤ) (ha : A≠0) (h : (A:ℝ)*y^2+(B:ℝ)*y+(C:ℝ)=0) : C≠0 := by
  intro hc
  rw [hc,Int.cast_zero,add_zero] at h
  have hf : y*((A:ℝ)*y+(B:ℝ))=0 := by
    calc
      _ = (A:ℝ)*y^2+(B:ℝ)*y := by ring
      _ = 0 := h
  have hl := (mul_eq_zero.mp hf).resolve_left hy.ne_zero
  apply hy.ne_rational (-B) A
  push_cast
  apply (eq_div_iff (by exact_mod_cast ha : (A:ℝ)≠0)).mpr
  linarith [hl, mul_comm (A:ℝ) y]

private theorem cf_quadratic_prefix (x : ℝ) (hx : Irrational x) (n : ℕ) :
    (∃ A B C : ℤ, A≠0 ∧
      (A:ℝ)*(cfCompleteQuotient x n)^2+(B:ℝ)*cfCompleteQuotient x n+(C:ℝ)=0) →
      ∃ A B C : ℤ, A≠0 ∧ (A:ℝ)*x^2+(B:ℝ)*x+(C:ℝ)=0 := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rintro ⟨A,B,C,ha,hpoly⟩
    have hc := cf_quadratic_constant_ne_zero (cfCompleteQuotient_irrational hx (n+1)) A B C ha hpoly
    let a := ⌊cfCompleteQuotient x n⌋
    have hz := cf_step_cross x hx n
    change cfCompleteQuotient x (n+1)*(cfCompleteQuotient x n-(a:ℝ))=1 at hz
    apply ih
    refine ⟨C,B-2*C*a,A-B*a+C*a^2,hc,?_⟩
    push_cast
    linear_combination (cfCompleteQuotient x n-(a:ℝ))^2*hpoly -
      ((A:ℝ)*(cfCompleteQuotient x (n+1)*(cfCompleteQuotient x n-(a:ℝ))+1)+
        (B:ℝ)*(cfCompleteQuotient x n-(a:ℝ)))*hz

/-- The eventual periodicity of actual digits implies a genuine quadratic
integer equation, of exact degree two, for the original irrational number.
Math Workspace anchor: h-b9420bb5815dc796 -/
theorem eventual_periodic_cf_quadratic (x : ℝ) (hx : Irrational x) (m k : ℕ)
    (hk : 0<k)
    (hp : ∀ n : ℕ, m≤n → ⌊cfCompleteQuotient x n⌋=⌊cfCompleteQuotient x (n+k)⌋) :
    ∃ A B C : ℤ, A≠0 ∧ (A:ℝ)*x^2+(B:ℝ)*x+(C:ℝ)=0 := by
  let j := m+1
  have hr : cfCompleteQuotient x j=cfCompleteQuotient x (j+k) := by
    apply cf_complete_same_digits_eq
    intro n
    rw [cf_shift,cf_shift,show j+k+n=j+n+k by omega]
    exact hp (j+n) (by dsimp [j]; omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨A,B,C,E,_,_,hc,_,hblock⟩ := cf_positive_block_cross x hx j t (by dsimp [j]; omega)
  rw [ht] at hr
  change cfCompleteQuotient x j=cfCompleteQuotient x (j+t+1) at hr
  rw [←hr] at hblock
  apply cf_quadratic_prefix x hx j
  refine ⟨C,E-A,-B,by omega,?_⟩
  push_cast
  linear_combination hblock

/-- An irrational number never satisfies any nonzero equation of degree at most one.
Math Workspace anchor: h-b9420bb5815dc796 -/
theorem irrational_no_integer_linear (x : ℝ) (hx : Irrational x) (a b : ℤ)
    (h : (a:ℝ)*x+(b:ℝ)=0) : a=0 ∧ b=0 := by
  have ha : a=0 := by
    by_contra hn
    apply hx.ne_rational (-b) a
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn : (a:ℝ)≠0)).mpr
    linarith [h,mul_comm (a:ℝ) x]
  subst a
  norm_num at h
  exact ⟨rfl,h⟩

end MathLibrary.ClassicalNumberTheory
