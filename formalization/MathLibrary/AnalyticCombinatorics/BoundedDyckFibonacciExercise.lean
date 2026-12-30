import MathLibrary.AnalyticCombinatorics.BoundedDyckLowCapsExercise
import Mathlib.Data.Nat.Fib.Basic

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv PowerSeries
open scoped Classical
noncomputable section

/-- The denominator of the third height-cap OGF is a unit, and
the equation holds for the actual bounded Dyck counts. Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckOGF_three_cap_product :
    (1-3*PowerSeries.X+PowerSeries.X^2)*boundedDyckOGF 3=1-2*PowerSeries.X := by
  let x:PowerSeries ℚ:=PowerSeries.X
  let a:PowerSeries ℚ:=1-2*x
  let b:PowerSeries ℚ:=1-x
  let c:PowerSeries ℚ:=1-3*x+x^2
  have ha : a.constantCoeff≠0:=by unfold a x; simp
  have hab : a*boundedDyckOGF 2=b:=by
    rw [boundedDyckOGF_two_cap]
    change a*(b*a⁻¹)=b
    calc
      _ = b*(a*a⁻¹) := by ring
      _ = b := by rw [PowerSeries.mul_inv_cancel a ha,mul_one]
  have he : (1-x*boundedDyckOGF 2)*boundedDyckOGF 3=1:=by
    rw [boundedDyckOGF_continuedFraction 2]
    apply PowerSeries.mul_inv_cancel
    unfold x
    simp
  have hc : c=a*(1-x*boundedDyckOGF 2):=by
    calc
      c = a-x*b := by unfold a b c; ring
      _ = a-x*(a*boundedDyckOGF 2) := by rw [hab]
      _ = a*(1-x*boundedDyckOGF 2) := by ring
  change c*boundedDyckOGF 3=a
  rw [hc,mul_assoc,he,mul_one]

/-- Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckOGF_three_cap :
    boundedDyckOGF 3=(1-2*PowerSeries.X)*(1-3*PowerSeries.X+PowerSeries.X^2)⁻¹ := by
  let c:PowerSeries ℚ:=1-3*PowerSeries.X+PowerSeries.X^2
  have hc : c.constantCoeff≠0:=by unfold c; simp
  have h:=boundedDyckOGF_three_cap_product
  change c*boundedDyckOGF 3=1-2*PowerSeries.X at h
  change boundedDyckOGF 3=(1-2*PowerSeries.X)*c⁻¹
  calc
    _ = (c⁻¹*c)*boundedDyckOGF 3 := by rw [PowerSeries.inv_mul_cancel c hc,one_mul]
    _ = c⁻¹*(1-2*PowerSeries.X) := by rw [mul_assoc,h]
    _ = _ := mul_comm _ _

/-- Bezout identity over every field (in particular over the complex
numbers): the displayed rational expression has no common root. Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckThree_no_common_root {K : Type*} [Field K] (r : K) :
    1-2*r=0 → 1-3*r+r^2≠0 := by
  intro h1 h2
  have h : (1:K)=(1-2*r)*(5-2*r)-4*(1-3*r+r^2) := by ring
  rw [h1,h2,zero_mul,mul_zero,sub_zero] at h
  exact one_ne_zero h

/-- Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckCount_one_any_positive_cap (h : ℕ) :
    boundedDyckCount 1 (h+1)=1 := by
  rw [boundedDyckCount_succ]
  simp [boundedDyckCount_zero]

/-- Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckCount_three_cap_two :
    boundedDyckCount 2 3=2 := by
  rw [boundedDyckCount_succ]
  norm_num [Finset.sum_range_succ,boundedDyckCount_zero,boundedDyckCount_one_any_positive_cap]

/-- True coefficient recurrence after the initial 1,1,2. Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckCount_three_cap_recurrence (n : ℕ) :
    boundedDyckCount (n+3) 3+boundedDyckCount (n+1) 3 =
      3*boundedDyckCount (n+2) 3 := by
  let x:PowerSeries ℚ:=PowerSeries.X
  let g:=boundedDyckOGF 3
  have hp:=boundedDyckOGF_three_cap_product
  change (1-3*x+x^2)*g=1-2*x at hp
  have he : g-(x*g+x*g+x*g)+x*(x*g)=1-(x+x) := by
    calc
      _ = (1-3*x+x^2)*g := by ring
      _ = 1-2*x := hp
      _ = _ := by ring
  have h:=congrArg (PowerSeries.coeff (n+3)) he
  unfold x g at h
  simp only [map_add,map_sub,PowerSeries.coeff_succ_X_mul,boundedDyckOGF_coeff,
    PowerSeries.coeff_one,PowerSeries.coeff_X,if_neg (show n+3≠0 by omega),
    if_neg (show n+3≠1 by omega),add_zero,sub_zero] at h
  have hr : (boundedDyckCount (n+3) 3:ℚ)+(boundedDyckCount (n+1) 3:ℚ)=
      3*(boundedDyckCount (n+2) 3:ℚ) := by linarith
  exact_mod_cast hr

/-- The odd-index Fibonacci recurrence from three consecutive
instances of Mathlib's standard genuine Fibonacci recursion. Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckOddFib_recurrence (m : ℕ) :
    Nat.fib (m+4)+Nat.fib m=3*Nat.fib (m+2) := by
  have h1:=@Nat.fib_add_two m
  have h2:=@Nat.fib_add_two (m+1)
  have h3:=@Nat.fib_add_two (m+2)
  change Nat.fib (m+3)=Nat.fib (m+1)+Nat.fib (m+2) at h2
  change Nat.fib (m+4)=Nat.fib (m+2)+Nat.fib (m+3) at h3
  omega

/-- Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckCount_three_cap_fib_pair (n : ℕ) :
    boundedDyckCount (n+1) 3=Nat.fib (2*n+1) ∧
      boundedDyckCount (n+2) 3=Nat.fib (2*n+3) := by
  induction n with
  | zero =>
    constructor
    · rw [boundedDyckCount_one_any_positive_cap]
      rfl
    · rw [boundedDyckCount_three_cap_two]
      rfl
  | succ n ih =>
    have hD:=boundedDyckCount_three_cap_recurrence n
    have hF:=boundedDyckOddFib_recurrence (2*n+1)
    have h1 : 2*(n+1)+1=2*n+3:=by omega
    have h2 : 2*(n+1)+3=(2*n+1)+4:=by omega
    rw [h1,h2]
    constructor
    · exact ih.2
    · change boundedDyckCount (n+3) 3=Nat.fib (2*n+1+4)
      rw [ih.1,ih.2] at hD
      change Nat.fib (2*n+1+4)+Nat.fib (2*n+1)=
        3*Nat.fib (2*n+3) at hF
      omega

/-- Exactly the original positive semi-length formula. Math Workspace anchor: h-1253fc848059edf8 -/
theorem boundedDyckCount_three_cap_fib (n : ℕ) (hn : 1≤n) :
    boundedDyckCount n 3=Nat.fib (2*n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show 2*(n+1)-1=2*n+1 by omega]
    exact (boundedDyckCount_three_cap_fib_pair n).1

end
end MathLibrary.AnalyticCombinatorics
