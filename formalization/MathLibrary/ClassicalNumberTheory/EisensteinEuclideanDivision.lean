import MathLibrary.ClassicalNumberTheory.EisensteinPrincipalIndex
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped QuadraticAlgebra

private theorem round_half_integer (m n : ℤ) (hn : 0<n) :
    let k := (2*m+n)/(2*n);
    -n ≤ 2*(m-n*k) ∧ 2*(m-n*k) ≤ n := by
  dsimp only
  have hp : 0<2*n := by omega
  have h0 := Int.emod_nonneg (2*m+n) (ne_of_gt hp)
  have h1 := Int.emod_lt_of_pos (2*m+n) hp
  have he := Int.emod_add_mul_ediv (2*m+n) (2*n)
  constructor <;> nlinarith only [h0,h1,he]

private theorem norm_residual_bound (a b n : ℤ)
    (ha : -n≤2*a ∧ 2*a≤n) (hb : -n≤2*b ∧ 2*b≤n) :
    4*(a*a+(-1)*a*b-(-1)*b*b)≤3*n*n := by
  have ha' := mul_nonneg (sub_nonneg.mpr ha.2) (by linarith [ha.1] : 0≤n+2*a)
  have hb' := mul_nonneg (sub_nonneg.mpr hb.2) (by linarith [hb.1] : 0≤n+2*b)
  nlinarith only [ha',hb',sq_nonneg (a+b)]

/-- Actual Euclidean norm division on the integer quadratic algebra.
Rounding each coordinate of z*conj(w)/N(w) produces q, then r=z-q*w.
The integer bound 4*N(r)≤3*N(w) is precisely the source's rational 3/4 bound.
Math Workspace anchor: h-e759d577848ed562 -/
theorem eisenstein_euclidean_division (z w : EisensteinInteger) (hw : w≠0) :
    ∃ q r : EisensteinInteger, z=q*w+r ∧
      4*QuadraticAlgebra.norm r≤3*QuadraticAlgebra.norm w ∧
      ((QuadraticAlgebra.norm r : ℤ) : ℚ) ≤ (3/4 : ℚ)*((QuadraticAlgebra.norm w : ℤ) : ℚ) ∧
      QuadraticAlgebra.norm r<QuadraticAlgebra.norm w := by
  let n := QuadraticAlgebra.norm w
  have hn : 0<n := (eisenstein_principal_ideal_index w hw).1
  let t := z*star w
  let q : EisensteinInteger := ⟨(2*t.re+n)/(2*n),(2*t.im+n)/(2*n)⟩
  let r := z-q*w
  have hq : r*star w=t-q*(algebraMap ℤ EisensteinInteger n) := by
    dsimp [r,t,n]
    rw [sub_mul,mul_assoc,← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have hre : (r*star w).re=t.re-n*((2*t.re+n)/(2*n)) := by
    rw [hq]
    simp [q,mul_comm]
  have him : (r*star w).im=t.im-n*((2*t.im+n)/(2*n)) := by
    rw [hq]
    simp [q,mul_comm]
  have ha : -n≤2*(r*star w).re ∧ 2*(r*star w).re≤n := by
    rw [hre]
    exact round_half_integer t.re n hn
  have hb : -n≤2*(r*star w).im ∧ 2*(r*star w).im≤n := by
    rw [him]
    exact round_half_integer t.im n hn
  have hbound := norm_residual_bound (r*star w).re (r*star w).im n ha hb
  change 4*QuadraticAlgebra.norm (r*star w)≤3*n*n at hbound
  rw [map_mul,QuadraticAlgebra.norm_star] at hbound
  change 4*(QuadraticAlgebra.norm r*n)≤3*n*n at hbound
  have hc : (4*QuadraticAlgebra.norm r)*n ≤ (3*n)*n := by
    nlinarith only [hbound]
  have hh : 4*QuadraticAlgebra.norm r≤3*n := le_of_mul_le_mul_right hc hn
  refine ⟨q,r,by dsimp [r]; abel,hh,?_,by omega⟩
  have hQ : (4 : ℚ)*((QuadraticAlgebra.norm r : ℤ) : ℚ)≤3*(n : ℚ) := by exact_mod_cast hh
  change ((QuadraticAlgebra.norm r : ℤ) : ℚ)≤(3/4 : ℚ)*(n : ℚ)
  linarith

end MathLibrary.ClassicalNumberTheory
