import MathLibrary.ClassicalNumberTheory.PellTwo

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- Actual period-one expansion for the general square plus one family.
Math Workspace anchor: h-3fcd56313f70aa28 -/
theorem pell_m_square_one_actual_period (m : ℕ) (hm : 1≤m) :
    let D : ℕ := m^2+1
    (GenContFract.of (Real.sqrt (D:ℝ))).h=(m:ℝ) ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=cfCompleteQuotient (Real.sqrt (D:ℝ)) 2 ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt (D:ℝ))).s.get? n=some ⟨1,2*(m:ℝ)⟩) := by
  obtain ⟨h,hr,_,hs,_⟩ := sqrt_m_sq_add_one_period m hm
  exact ⟨h,hr,hs⟩

/-- Actual integer positive norm-one unit, the square of (m,1).
Math Workspace anchor: h-3fcd56313f70aa28 -/
def pellMSquareOneBase (m : ℤ) : Pell.Solution₁ (m^2+1) :=
  Pell.Solution₁.mk (2*m^2+1) (2*m) (by ring)

/-- The actual generator has least positive coordinates; any solution x>1
must have |y|≥2m, by comparing the two integer squares.
Math Workspace anchor: h-3fcd56313f70aa28 -/
theorem pell_m_square_one_fundamental (m : ℤ) (hm : 1≤m) :
    Pell.IsFundamental (pellMSquareOneBase m) := by
  refine ⟨?_,?_,?_⟩
  · change 1<2*m^2+1
    nlinarith
  · change 0<2*m
    omega
  · intro b hb
    let y := |b.y|
    have hy : 0<y := abs_pos.mpr (Pell.Solution₁.y_ne_zero_of_one_lt_x hb)
    have h : b.x^2-(m^2+1)*y^2=1 := by
      dsimp [y]
      rw [sq_abs]
      exact b.prop
    have hx : 0≤b.x := by omega
    have hmy : 0≤m*y := by positivity
    have hlt : m*y<b.x := (sq_lt_sq₀ hmy hx).mp (by nlinarith [sq_nonneg y])
    have hle : m*y+1≤b.x := by omega
    have hs := (sq_le_sq₀ (by positivity : 0≤m*y+1) hx).mpr hle
    have hbound : 2*m≤y := by
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hn) hy
      nlinarith
    have hprod := mul_le_mul_of_nonneg_left hbound (by omega : 0≤m)
    change 2*m^2+1≤b.x
    nlinarith

/-- All and only positive norm-one integer solutions are positive powers
of the true fundamental element of this parameter family.
Math Workspace anchor: h-3fcd56313f70aa28 -/
theorem pell_m_square_one_positive (m : ℤ) (hm : 1≤m) (u v : ℤ) :
    (0<u ∧ 0<v ∧ u^2-(m^2+1)*v^2=1) ↔
    ∃ n : ℕ, 0<n ∧ u=(pellMSquareOneBase m^n).x ∧ v=(pellMSquareOneBase m^n).y := by
  constructor
  · rintro ⟨hu,hv,h⟩
    let a : Pell.Solution₁ (m^2+1) := Pell.Solution₁.mk u v h
    obtain ⟨n,hn⟩ := (pell_m_square_one_fundamental m hm).eq_pow_of_nonneg (a:=a) hu hv.le
    have hp : 0<n := by
      by_contra! hzero
      have hz : n=0 := by omega
      rw [hz,pow_zero] at hn
      have hy := congrArg Pell.Solution₁.y hn
      change v=0 at hy
      omega
    exact ⟨n,hp,congrArg Pell.Solution₁.x hn,congrArg Pell.Solution₁.y hn⟩
  · rintro ⟨n,hn,rfl,rfl⟩
    have hx : 0<(pellMSquareOneBase m).x := (pell_m_square_one_fundamental m hm).x_pos
    have hy : 0<(pellMSquareOneBase m).y := (pell_m_square_one_fundamental m hm).2.1
    refine ⟨Pell.Solution₁.x_pow_pos hx n,?_,(pellMSquareOneBase m^n).prop⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact Pell.Solution₁.y_pow_succ_pos hx hy k

/-- The norm-minus-one unit (m,1) multiplied by a true norm-one natural power.
Math Workspace anchor: h-3fcd56313f70aa28 -/
def pellMSquareOneNegativePair (m : ℤ) (n : ℕ) : ℤ×ℤ :=
  (m*(pellMSquareOneBase m^n).x+(m^2+1)*(pellMSquareOneBase m^n).y,
    (pellMSquareOneBase m^n).x+m*(pellMSquareOneBase m^n).y)

private theorem pell_m_square_one_power_nonneg (m : ℤ) (hm : 1≤m) (n : ℕ) :
    0<(pellMSquareOneBase m^n).x ∧ 0≤(pellMSquareOneBase m^n).y := by
  have hx := (pell_m_square_one_fundamental m hm).x_pos
  have hy := (pell_m_square_one_fundamental m hm).2.1
  refine ⟨Pell.Solution₁.x_pow_pos hx n,?_⟩
  cases n with
  | zero => simp
  | succ n => exact (Pell.Solution₁.y_pow_succ_pos hx hy n).le

/-- The negative solution (m,1) is minimal in both coordinates.
Math Workspace anchor: h-3fcd56313f70aa28 -/
theorem pell_m_square_one_negative_minimum (m : ℤ) (hm : 1≤m) :
    m^2-(m^2+1)*1^2= -1 ∧
    ∀ u v : ℤ, 0<u → 0<v → u^2-(m^2+1)*v^2= -1 → m≤u ∧ 1≤v := by
  constructor
  · ring
  · intro u v hu hv h
    have hv1 : 1≤v := by omega
    have hs : m^2≤u^2 := by
      have hv2 := (sq_le_sq₀ (by decide : (0:ℤ)≤1) hv.le).mpr hv1
      have hprod := mul_le_mul_of_nonneg_left hv2 (by positivity : 0≤m^2+1)
      nlinarith
    exact ⟨(sq_le_sq₀ (by omega : 0≤m) hu.le).mp hs,hv1⟩

/-- All positive norm-minus-one solutions, by division by the least negative
unit followed by the precise existing Mathlib generator theorem.
Math Workspace anchor: h-3fcd56313f70aa28 -/
theorem pell_m_square_one_negative (m : ℤ) (hm : 1≤m) (u v : ℤ) :
    (0<u ∧ 0<v ∧ u^2-(m^2+1)*v^2= -1) ↔
    ∃ n : ℕ, (u,v)=pellMSquareOneNegativePair m n := by
  constructor
  · rintro ⟨hu,hv,h⟩
    have hv1 : 1≤v := by omega
    have hv2 := (sq_le_sq₀ (by decide : (0:ℤ)≤1) hv.le).mpr hv1
    have hvu : m*v≤u := (sq_le_sq₀ (by positivity) hu.le).mp (by nlinarith)
    have hu2v : m*u<(m^2+1)*v := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      have hprod := mul_pos (by positivity : 0<m^2+1) (sq_pos_of_pos hv)
      have he : ((m^2+1)*v)^2-(m*u)^2=(m^2+1)*v^2+m^2 := by
        linear_combination -(m^2)*h
      nlinarith [he,sq_nonneg m]
    have hnorm : ((m^2+1)*v-m*u)^2-(m^2+1)*(u-m*v)^2=1 := by linear_combination -h
    let a : Pell.Solution₁ (m^2+1) := Pell.Solution₁.mk ((m^2+1)*v-m*u) (u-m*v) hnorm
    obtain ⟨n,hn⟩ := (pell_m_square_one_fundamental m hm).eq_pow_of_nonneg (a:=a)
      (by change 0<(m^2+1)*v-m*u; omega) (by change 0≤u-m*v; omega)
    have hx := congrArg Pell.Solution₁.x hn
    have hy := congrArg Pell.Solution₁.y hn
    change (m^2+1)*v-m*u=(pellMSquareOneBase m^n).x at hx
    change u-m*v=(pellMSquareOneBase m^n).y at hy
    refine ⟨n,?_⟩
    unfold pellMSquareOneNegativePair
    apply Prod.ext
    · dsimp only
      linear_combination m*hx+(m^2+1)*hy
    · dsimp only
      linear_combination hx+m*hy
  · rintro ⟨n,h⟩
    unfold pellMSquareOneNegativePair at h
    injection h with hx hy
    rw [hx,hy]
    obtain ⟨ha,hb⟩ := pell_m_square_one_power_nonneg m hm n
    refine ⟨by positivity,by positivity,?_⟩
    linear_combination -(pellMSquareOneBase m^n).prop

private theorem pell_m_square_one_value_mul (m : ℤ) (a b : Pell.Solution₁ (m^2+1)) :
    ((a*b).x:ℝ)+((a*b).y:ℝ)*Real.sqrt ((m^2+1:ℤ):ℝ)=
      ((a.x:ℝ)+(a.y:ℝ)*Real.sqrt ((m^2+1:ℤ):ℝ))*
      ((b.x:ℝ)+(b.y:ℝ)*Real.sqrt ((m^2+1:ℤ):ℝ)) := by
  rw [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
  push_cast
  have hs : (Real.sqrt ((m^2+1:ℤ):ℝ))^2=((m^2+1:ℤ):ℝ) := Real.sq_sqrt (by positivity)
  push_cast at hs
  linear_combination -((a.y:ℝ)*(b.y:ℝ))*hs

/-- The real algebraic expressions of the actual unit powers and negative family,
plus the literal squaring relation between the two minimal units.
Math Workspace anchor: h-3fcd56313f70aa28 -/
theorem pell_m_square_one_real_powers (m : ℤ) (n : ℕ) :
    let a := Real.sqrt ((m^2+1:ℤ):ℝ)
    ((pellMSquareOneBase m^n).x:ℝ)+((pellMSquareOneBase m^n).y:ℝ)*a=
      (2*(m:ℝ)^2+1+2*(m:ℝ)*a)^n ∧
    ((pellMSquareOneNegativePair m n).1:ℝ)+((pellMSquareOneNegativePair m n).2:ℝ)*a=
      ((m:ℝ)+a)*(2*(m:ℝ)^2+1+2*(m:ℝ)*a)^n ∧
    ((m:ℝ)+a)^2=2*(m:ℝ)^2+1+2*(m:ℝ)*a := by
  dsimp only
  let a := Real.sqrt ((m^2+1:ℤ):ℝ)
  have hs : a^2=(m:ℝ)^2+1 := by
    have h := Real.sq_sqrt (show (0:ℝ)≤((m^2+1:ℤ):ℝ) by positivity)
    dsimp [a]
    push_cast at h ⊢
    exact h
  have hp : ((pellMSquareOneBase m^n).x:ℝ)+((pellMSquareOneBase m^n).y:ℝ)*a=
      (2*(m:ℝ)^2+1+2*(m:ℝ)*a)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (pellMSquareOneBase m) n,pow_succ (2*(m:ℝ)^2+1+2*(m:ℝ)*a) n,pell_m_square_one_value_mul m]
      change (((pellMSquareOneBase m^n).x:ℝ)+((pellMSquareOneBase m^n).y:ℝ)*a)*
        (((pellMSquareOneBase m).x:ℝ)+((pellMSquareOneBase m).y:ℝ)*a)=
          (2*(m:ℝ)^2+1+2*(m:ℝ)*a)^n*(2*(m:ℝ)^2+1+2*(m:ℝ)*a)
      rw [ih]
      simp only [pellMSquareOneBase,Pell.Solution₁.x_mk,Pell.Solution₁.y_mk]
      push_cast; rfl
  refine ⟨hp,?_,?_⟩
  · change ((pellMSquareOneNegativePair m n).1:ℝ)+((pellMSquareOneNegativePair m n).2:ℝ)*a=_
    unfold pellMSquareOneNegativePair
    push_cast
    dsimp [a] at hp hs ⊢
    push_cast at hp hs ⊢
    rw [←hp]
    linear_combination -((pellMSquareOneBase m^n).y:ℝ)*hs
  · change ((m:ℝ)+a)^2=2*(m:ℝ)^2+1+2*(m:ℝ)*a
    linear_combination hs

end MathLibrary.ClassicalNumberTheory
