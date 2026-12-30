import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Cast.Field

namespace MathLibrary.ClassicalNumberTheory

open Finset Filter
open scoped BigOperators Topology Nat

/-- The unscaled finite exponential sum S_n. -/
noncomputable def eFactorialPrefix (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), 1/(k.factorial : ℝ)

/-- Its exact scaled integer numerator B_n. -/
def eFactorialInteger (n : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), n.factorial/k.factorial

/-- The scaled real tail R_n. -/
noncomputable def eFactorialRemainder (n : ℕ) : ℝ :=
  (n.factorial : ℝ)*Real.exp 1 - eFactorialInteger n

/-- The factorial cancels each denominator: the scaled sum is the given integer.
Math Workspace anchor: h-2ad30db6faee76b8 -/
theorem e_factorial_prefix_integer (n : ℕ) :
    (eFactorialInteger n : ℝ) = (n.factorial : ℝ)*eFactorialPrefix n := by
  rw [eFactorialInteger,Nat.cast_sum,eFactorialPrefix,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (by have := mem_range.mp hk; omega))
    (by positivity : (k.factorial : ℝ) ≠ 0)]
  ring

private theorem e_series : HasSum (fun k : ℕ => 1/(k.factorial : ℝ)) (Real.exp 1) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [one_pow] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)

/-- The product of consecutive factors in the omitted part is exact.
Math Workspace anchor: h-2ad30db6faee76b8 -/
theorem e_factorial_consecutive_product (n h : ℕ) :
    n.factorial * (∏ i ∈ range h, (n+i+1)) = (n+h).factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [prod_range_succ,←mul_assoc,ih,show n+(h+1)=n+h+1 by omega,
      Nat.factorial_succ]
    ring

/-- The scaled residual equals the infinite sum of actual reciprocal factorial
ratios (equivalently of the consecutive products in the text).
Math Workspace anchor: h-2ad30db6faee76b8 -/
theorem e_factorial_tail_identity (n : ℕ) :
    eFactorialRemainder n = ∑' j : ℕ, (n.factorial : ℝ)/((n+1+j).factorial : ℝ) := by
  have hs : Summable (fun k : ℕ => 1/(k.factorial : ℝ)) := e_series.summable
  have he := hs.sum_add_tsum_nat_add (n+1)
  rw [e_series.tsum_eq] at he
  have he' : eFactorialPrefix n+(∑' j : ℕ, 1/((n+1+j).factorial : ℝ)) = Real.exp 1 := by
    simpa [eFactorialPrefix,Nat.add_comm] using he
  rw [eFactorialRemainder,e_factorial_prefix_integer,←he',mul_add,add_sub_cancel_left]
  rw [←tsum_mul_left]
  congr 1
  funext j
  ring

private theorem e_tail_summable (n : ℕ) :
    Summable (fun j : ℕ => (n.factorial : ℝ)/((n+1+j).factorial : ℝ)) := by
  have hs := (summable_nat_add_iff (n+1)).2 e_series.summable
  simpa only [Nat.add_comm,div_eq_mul_inv,one_mul] using hs.mul_left (n.factorial : ℝ)

/-- The omitted terms' scaled positive tail has the strict bounds of the textbook.
Math Workspace anchor: h-2ad30db6faee76b8 -/
theorem e_factorial_tail_bounds {n : ℕ} (hn : 1≤n) :
    1/((n:ℝ)+1) < eFactorialRemainder n ∧ eFactorialRemainder n < 1/(n:ℝ) := by
  rw [e_factorial_tail_identity]
  let f (j : ℕ) : ℝ := (n.factorial : ℝ)/((n+1+j).factorial : ℝ)
  let r : ℝ := 1/((n:ℝ)+1)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr0 : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := by dsimp [r]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hf : Summable f := e_tail_summable n
  have hf0 : ∀ j, 0<f j := by intro j; dsimp [f]; positivity
  have hf_first : f 0 = r := by
    simp only [f,r,add_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  have hs := hf.sum_le_tsum {0,1} (fun j _ => (hf0 j).le)
  rw [sum_insert (by decide : (0:ℕ)∉({1}:Finset ℕ)),sum_singleton,hf_first] at hs
  have hlow : r < ∑' j, f j := lt_of_lt_of_le (by linarith [hf0 1]) hs
  have hle : ∀ j : ℕ, f j≤r^(j+1) := by
    intro j
    have hc : n.factorial * (n+1)^(j+1)≤(n+1+j).factorial := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (Nat.factorial_mul_pow_le_factorial (m:=n) (n:=j+1))
    have hc' : (n.factorial:ℝ)*((n:ℝ)+1)^(j+1)≤((n+1+j).factorial:ℝ) := by
      exact_mod_cast hc
    dsimp [f,r]
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hc'
  have hstrict : f 1 < r^(1+1) := by
    have hn1 : (0:ℝ)<n+1 := by positivity
    have hfac : ((n+1+1).factorial:ℝ) = ((n:ℝ)+2)*(((n:ℝ)+1)*(n.factorial:ℝ)) := by
      rw [Nat.factorial_succ,Nat.factorial_succ]
      push_cast
      ring
    dsimp [f,r]
    rw [div_pow,one_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,hfac]
    have hp : 0<((n:ℝ)+1)*(n.factorial:ℝ) := by positivity
    calc
      _ = ((n:ℝ)+1)*(((n:ℝ)+1)*(n.factorial:ℝ)) := by ring
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hp
  have hg : Summable (fun j : ℕ => r^(j+1)) := by
    simpa only [pow_succ,mul_comm] using (hasSum_geometric_of_lt_one hr0.le hr1).summable.mul_left r
  have hupper := Summable.tsum_lt_tsum_of_nonneg (fun j => (hf0 j).le) hle hstrict hg
  have hgeom : (∑' j : ℕ, r^(j+1)) = 1/(n:ℝ) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right,tsum_geometric_of_lt_one hr0.le hr1]
    dsimp [r]
    field_simp
    rw [add_sub_cancel_right]; exact div_self hn0.ne'
  rw [hgeom] at hupper
  exact ⟨hlow,hupper⟩

/-- The actual number e is irrational by the positive scaled factorial residual,
which would be an integer strictly between zero and one under a rationality assumption.
Math Workspace anchor: h-2ad30db6faee76b8 -/
theorem e_irrational_factorial : Irrational (Real.exp 1) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hr
  let n := b.natAbs
  have hn : 1≤n := by dsimp [n]; have := Int.natAbs_pos.mpr hb; omega
  have hd : n ∣ n.factorial := Nat.dvd_factorial (by omega) le_rfl
  have hdb : b ∣ (n.factorial : ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa [n] using hd
  obtain ⟨k,hk⟩ := hdb
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hk' : (n.factorial:ℝ) = (b:ℝ)*(k:ℝ) := by exact_mod_cast hk
  have hscaled : (n.factorial:ℝ)*Real.exp 1 = ((k*a:ℤ):ℝ) := by
    rw [hr,hk',Int.cast_mul]
    field_simp
  have hR : eFactorialRemainder n = ((k*a-(eFactorialInteger n:ℤ):ℤ):ℝ) := by
    rw [eFactorialRemainder,hscaled,Int.cast_sub,Int.cast_natCast]
  have ⟨hl,hu⟩ := e_factorial_tail_bounds hn
  have hpos : (0:ℝ)<eFactorialRemainder n := lt_trans (by positivity) hl
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hlt : eFactorialRemainder n<1 := lt_of_lt_of_le hu ((div_le_one (by positivity)).mpr hn1)
  rw [hR] at hpos hlt
  have hp : (0:ℤ)< k*a-(eFactorialInteger n:ℤ) := by exact_mod_cast hpos
  have hlt' : k*a-(eFactorialInteger n:ℤ)<(1:ℤ) := by exact_mod_cast hlt
  omega

/-- Exercise 17.1: explicit strict bounds on the unscaled remainder.
Math Workspace anchor: h-e39b6fc981db8ec2 -/
theorem e_factorial_unscaled_tail {n : ℕ} (hn : 1≤n) :
    1/((n+1).factorial:ℝ) < Real.exp 1-eFactorialPrefix n ∧
    Real.exp 1-eFactorialPrefix n < 1/((n:ℝ)*(n.factorial:ℝ)) ∧
    1/((n:ℝ)*(n.factorial:ℝ)) = (1+1/(n:ℝ))/((n+1).factorial:ℝ) := by
  obtain ⟨hl,hu⟩ := e_factorial_tail_bounds hn
  have he : eFactorialRemainder n = (n.factorial:ℝ)*(Real.exp 1-eFactorialPrefix n) := by
    rw [eFactorialRemainder,e_factorial_prefix_integer]; ring
  rw [he] at hl hu
  have hnf : (0:ℝ)<n.factorial := by positivity
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hrec : ((n+1).factorial:ℝ)=((n:ℝ)+1)*(n.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine ⟨?_,?_,?_⟩
  · rw [hrec,←div_div]
    exact (div_lt_iff₀ hnf).mpr (by simpa only [mul_comm] using hl)
  · rw [← div_div]
    exact (lt_div_iff₀ hnf).mpr (by simpa [mul_comm] using hu)
  · rw [hrec]
    field_simp

/-- The sharp equivalent in the worked answer, expressed as a genuine limit.
Math Workspace anchor: h-e39b6fc981db8ec2 -/
theorem e_factorial_tail_equivalent :
    Tendsto (fun n : ℕ => ((n+1).factorial:ℝ)*(Real.exp 1-eFactorialPrefix n)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => (1:ℝ)+1/(n:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have ht := (e_factorial_unscaled_tail hn).1
    exact le_of_lt ((div_lt_iff₀ (by positivity : (0:ℝ)<(n+1).factorial)).mp ht |> fun h => by simpa [mul_comm] using h)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨_,hu,he⟩ := e_factorial_unscaled_tail hn
    rw [he] at hu
    exact le_of_lt ((lt_div_iff₀ (by positivity : (0:ℝ)<(n+1).factorial)).mp hu |> fun h => by simpa [mul_comm] using h)

end MathLibrary.ClassicalNumberTheory
