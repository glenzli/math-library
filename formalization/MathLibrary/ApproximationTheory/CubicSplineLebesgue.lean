import MathLibrary.ApproximationTheory.CubicSplineInterpolation

namespace MathLibrary.ApproximationTheory
open Set Filter
open scoped BigOperators Topology
noncomputable section

def cubicWeight (t : ℝ) (k : ℤ) : ℝ := splineData 3 (fun j=>cubicGreen (j-k)) t

def cubicLebesgue (t : ℝ) : ℝ := ∑' k : ℤ, |cubicWeight t k|

theorem cubic_weight_finset (t : ℝ) (k : ℤ) :
    cubicWeight t k=∑ j∈splineBand 3 t, cubicGreen (j-k)*centeredSpline 3 (t-j) :=
  spline_data_finset 3 _ _

theorem cubic_weight_absolute (t : ℝ) : Summable (fun k : ℤ=>|cubicWeight t k|) := by
  have hs : Summable (fun k : ℤ=>∑ j∈splineBand 3 t,|cubicGreen (j-k)| * centeredSpline 3 (t-j)) :=
    summable_sum (fun j _ => (cubic_green_shift_sum j).1.mul_right _)
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hs
  intro k
  rw [cubic_weight_finset]
  calc
    _ ≤ ∑ j∈splineBand 3 t, |cubicGreen (j-k)*centeredSpline 3 (t-j)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul,abs_of_nonneg (centered_spline_nonneg _ _)]

theorem cubic_weight_row_absolute (t : ℝ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) :
    Summable (fun k : ℤ=>|cubicWeight t k*y k|) := by
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ ((cubic_weight_absolute t).mul_right M)
  intro k
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)

theorem cubic_weight_interpolant (h : ℝ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (x : ℝ) :
    cubicInterpolant h y x=∑' k : ℤ,cubicWeight (x/h) k*y k := by
  let t := x/h
  unfold cubicInterpolant
  change splineData 3 (cubicInverse y) t=_
  rw [spline_data_finset]
  simp_rw [cubic_weight_finset,Finset.sum_mul]
  have hs (j : ℤ) : Summable (fun k : ℤ => cubicGreen (j-k)*centeredSpline 3 (t-j)*y k) := by
    convert (cubic_inverse_summable y M hy j).mul_right (centeredSpline 3 (t-j)) using 1
    funext k; ring
  rw [Summable.tsum_finsetSum (fun j _ => hs j)] 
  apply Finset.sum_congr rfl
  intro j _
  rw [cubicInverse,← tsum_mul_right]
  congr 1
  funext k
  ring

theorem cubic_inverse_const (a : ℝ) : cubicInverse (fun _=>a)=fun _=>a := by
  symm
  exact cubic_inverse_unique _ _ |a| |a| (fun _=>le_rfl) (fun _=>le_rfl) (fun _=>by simp [cubicA]; ring)

theorem cubic_green_total : ∑' k : ℤ,cubicGreen k=1 := by
  have h := congrFun (cubic_inverse_const 1) 0
  change (∑' k : ℤ,cubicGreen (0-k)*1)=1 at h
  simp only [zero_sub,mul_one,cubic_green_even] at h
  exact h

theorem cubic_interpolant_const (h a x : ℝ) : cubicInterpolant h (fun _=>a) x=a := by
  rw [cubicInterpolant,cubic_inverse_const,spline_data_const]

theorem cubic_weight_partition (t : ℝ) : ∑' k : ℤ,cubicWeight t k=1 := by
  have h := cubic_weight_interpolant 1 (fun _=>1) 1 (fun _=>by norm_num) t
  rw [cubic_interpolant_const] at h
  simpa using h.symm

theorem cubic_weight_translate (t : ℝ) (r k : ℤ) :
    cubicWeight (t+(r:ℝ)) (k+r)=cubicWeight t k := by
  unfold cubicWeight splineData
  rw [← (Equiv.addRight r).tsum_eq (fun j : ℤ=>cubicGreen (j-(k+r))*centeredSpline 3 (t+(r:ℝ)-(j:ℝ)))]
  congr 1
  funext j
  change cubicGreen (j+r-(k+r))*centeredSpline 3 (t+(r:ℝ)-((j+r:ℤ):ℝ))=_
  rw [Int.cast_add,show j+r-(k+r)=j-k by ring,show t+(r:ℝ)-((j:ℝ)+(r:ℝ))=t-(j:ℝ) by ring]

theorem cubic_weight_reflect (t : ℝ) (k : ℤ) : cubicWeight (1-t) (1-k)=cubicWeight t k := by
  unfold cubicWeight splineData
  rw [← (Equiv.subLeft (1:ℤ)).tsum_eq (fun j : ℤ=>cubicGreen (j-(1-k))*centeredSpline 3 (1-t-(j:ℝ)))]
  congr 1
  funext j
  change cubicGreen (1-j-(1-k))*centeredSpline 3 (1-t-((1-j:ℤ):ℝ))=_
  rw [Int.cast_sub,Int.cast_one,show 1-j-(1-k)= -(j-k) by ring,cubic_green_even,
    show 1-t-(1-(j:ℝ))= -(t-(j:ℝ)) by ring,centered_spline_even 2]

theorem cubic_lebesgue_periodic (r : ℤ) (t : ℝ) : cubicLebesgue (t+(r:ℝ))=cubicLebesgue t := by
  unfold cubicLebesgue
  rw [← (Equiv.addRight r).tsum_eq (fun k : ℤ=>|cubicWeight (t+(r:ℝ)) k|)]
  congr 1
  funext k
  rw [show Equiv.addRight r k=k+r by rfl,cubic_weight_translate]

theorem cubic_lebesgue_reflect (t : ℝ) : cubicLebesgue (1-t)=cubicLebesgue t := by
  unfold cubicLebesgue
  rw [← (Equiv.subLeft (1:ℤ)).tsum_eq (fun k : ℤ=>|cubicWeight (1-t) k|)]
  congr 1
  funext k
  rw [show Equiv.subLeft (1:ℤ) k=1-k by rfl,cubic_weight_reflect]

theorem cubic_interpolant_row_bound (h : ℝ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k,|y k|≤M) (x : ℝ) :
    |cubicInterpolant h y x|≤M*cubicLebesgue (x/h) := by
  rw [cubic_weight_interpolant h y M hy,cubicLebesgue]
  have hs := (cubic_weight_absolute (x/h)).mul_left M
  rw [← tsum_mul_left]
  have he := tsum_of_norm_bounded (f:=fun k : ℤ => cubicWeight (x/h) k*y k) hs.hasSum (fun k=>by
    rw [Real.norm_eq_abs,abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _))
  simpa only [Real.norm_eq_abs] using he

def cubicRowSign (t : ℝ) (k : ℤ) : ℝ := if 0≤cubicWeight t k then 1 else -1

theorem cubic_row_sign_abs (t : ℝ) (k : ℤ) : |cubicRowSign t k|=1 := by
  unfold cubicRowSign
  split <;> norm_num

theorem cubic_row_sign_mul (t : ℝ) (k : ℤ) : cubicWeight t k*cubicRowSign t k=|cubicWeight t k| := by
  unfold cubicRowSign
  split
  · rename_i h
    rw [mul_one,abs_of_nonneg h]
  · rename_i h
    rw [mul_neg_one,abs_of_nonpos (le_of_not_ge h)]

/-- Math Workspace anchor: h-b57c3d47bccaf620
实际曲线行权 ℓ_k(t)=∑_j B(t−j)g_{j−k}，每点有限 j 求和、对整数 k 绝对可和；真实插值=数据加权行，∑_k g_k=∑_k ℓ_k=1；Λ(t) 的精确逐点最大幅度由该行符号取到，单位周期和反射对称。 -/
theorem cubic_row_attain (h : ℝ) (M : ℝ) (hM : 0≤M) (x : ℝ) :
    (∀ k, |M*cubicRowSign (x/h) k|≤M) ∧
      cubicInterpolant h (fun k=>M*cubicRowSign (x/h) k) x=M*cubicLebesgue (x/h) := by
  have hb (k : ℤ) : |M*cubicRowSign (x/h) k|≤M := by rw [abs_mul,abs_of_nonneg hM,cubic_row_sign_abs,mul_one]
  refine ⟨hb,?_⟩
  rw [cubic_weight_interpolant h _ M hb,cubicLebesgue,← tsum_mul_left]
  congr 1
  funext k
  rw [mul_left_comm,cubic_row_sign_mul]

theorem cubic_cell_kernel_small (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    centeredSpline 3 (t-2)=t^3/6 := by
  unfold centeredSpline
  rw [show t-2+(((3:ℕ):ℝ)+1)/2=t by norm_num]
  -- unfold shifted cubic using actual truncated power.
  rw [cardinal_spline_truncated 3 (by decide)]
  norm_num [splineTruncSum,Finset.sum_range_succ,show Nat.choose 4 2=6 by decide]
  rw [max_eq_left ht.1,max_eq_right (by linarith [ht.2] : t-1≤0),
    max_eq_right (by linarith [ht.2] : t-2≤0),max_eq_right (by linarith [ht.2] : t-3≤0),
    max_eq_right (by linarith [ht.2] : t-4≤0)]
  ring

theorem cubic_cell_kernel_mid (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    centeredSpline 3 (t-1)=(1+3*t+3*t^2-3*t^3)/6 := by
  unfold centeredSpline
  rw [show t-1+(((3:ℕ):ℝ)+1)/2=t+1 by norm_num;ring,cardinal_spline_truncated 3 (by decide)]
  norm_num [splineTruncSum,Finset.sum_range_succ,show Nat.choose 4 2=6 by decide]
  rw [max_eq_left (by linarith [ht.1] : 0≤t+1),max_eq_left ht.1,
    max_eq_right (by linarith [ht.2] : t+1-2≤0),max_eq_right (by linarith [ht.2] : t+1-3≤0),
    max_eq_right (by linarith [ht.2] : t+1-4≤0)]
  ring

theorem cubic_cell_kernel_four (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    centeredSpline 3 (t+1)=(1-t)^3/6 ∧ centeredSpline 3 t=(4-6*t^2+3*t^3)/6 ∧
    centeredSpline 3 (t-1)=(1+3*t+3*t^2-3*t^3)/6 ∧ centeredSpline 3 (t-2)=t^3/6 := by
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨?_,?_,cubic_cell_kernel_mid t ht,cubic_cell_kernel_small t ht⟩
  · rw [← cubic_cell_kernel_small (1-t) ht',show 1-t-2= -(t+1) by ring,centered_spline_even 2]
  · rw [← show centeredSpline 3 ((1-t)-1)=centeredSpline 3 t by
      rw [show 1-t-1= -t by ring,centered_spline_even 2],cubic_cell_kernel_mid (1-t) ht']
    ring

theorem cubic_cell_four_data (c : ℤ→ℝ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    splineData 3 c t=c (-1)*centeredSpline 3 (t+1)+c 0*centeredSpline 3 t+
      c 1*centeredSpline 3 (t-1)+c 2*centeredSpline 3 (t-2) := by
  unfold splineData
  let S : Finset ℤ := {-1,0,1,2}
  rw [tsum_eq_sum (s:=S)]
  · norm_num [S,Finset.sum_insert,Finset.sum_singleton]
    ring
  · intro k hk
    have hn : k≤ -2 ∨ 3≤k := by simp [S] at hk; omega
    have hz : centeredSpline 3 (t-(k:ℝ))=0 := by
      rcases hn with h|h
      · by_cases he : k= -2
        · subst k
          by_cases htz : t=0
          · rw [htz]; norm_num [centered_four_values.2.2]
          · apply centered_spline_zero_outside
            rw [abs_of_nonneg (by norm_num; linarith [ht.1])]
            norm_num
            linarith [lt_of_le_of_ne ht.1 (Ne.symm htz)]
        · have hh : (k:ℝ)≤ -3 := by exact_mod_cast (show k≤ -3 by omega)
          apply centered_spline_zero_outside
          rw [abs_of_nonneg (by linarith [ht.1])]
          norm_num
          linarith [ht.1]
      · by_cases he : k=3
        · subst k
          by_cases htz : t=1
          · rw [htz]; norm_num; rw [centered_spline_even 2,centered_four_values.2.2]
          · apply centered_spline_zero_outside
            rw [abs_of_nonpos (by norm_num; linarith [ht.2])]
            norm_num
            linarith [lt_of_le_of_ne ht.2 htz]
        · have hh : (4:ℝ)≤k := by exact_mod_cast (show 4≤k by omega)
          apply centered_spline_zero_outside
          rw [abs_of_nonpos (by linarith [ht.2])]
          norm_num
          linarith [ht.2]
    rw [hz,mul_zero]

def cubicTail (t : ℝ) : ℝ :=
  centeredSpline 3 (t+1)-cubicQ*centeredSpline 3 t+
    cubicQ^2*centeredSpline 3 (t-1)-cubicQ^3*centeredSpline 3 (t-2)

theorem cubic_tail_formula (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cubicTail t= -(1-cubicQ^2)/2*t*(1-t)*(1-(1-cubicQ)*t) := by
  obtain ⟨h1,h0,h2,h3⟩ := cubic_cell_kernel_four t ht
  rw [cubicTail,h1,h0,h2,h3]
  have hq := cubic_q_properties.2.2
  linear_combination (cubicQ*(t^3/3-t^2/2)+t^3/3-t^2/2+1/6)*hq

theorem cubic_tail_nonpos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : cubicTail t≤0 := by
  rw [cubic_tail_formula t ht]
  have hq := cubic_q_properties
  have h1 : 0≤1-cubicQ^2 := by nlinarith [sq_nonneg (1-cubicQ)]
  have h2 : 0≤1-t := by linarith [ht.2]
  have h3 : 0≤1-(1-cubicQ)*t := by
    have h := mul_le_of_le_one_right (show 0≤1-cubicQ by linarith) ht.2
    linarith
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg h1 (by norm_num : (0:ℝ)≤2)) ht.1) h2) h3
  linarith

theorem cubic_weight_left_nat (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (n : ℕ) :
    cubicWeight t (-((n:ℤ)+1))=Real.sqrt 3*(-cubicQ)^n*cubicTail t := by
  rw [cubicWeight,cubic_cell_four_data _ t ht,cubicTail]
  have h1 : (-1-(-((n:ℤ)+1))).natAbs=n := by omega
  have h0 : (0-(-((n:ℤ)+1))).natAbs=n+1 := by omega
  have h2 : (1-(-((n:ℤ)+1))).natAbs=n+2 := by omega
  have h3 : (2-(-((n:ℤ)+1))).natAbs=n+3 := by omega
  simp only [cubicGreen,h1,h0,h2,h3,pow_add]
  ring

theorem cubic_weight_right_nat (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (n : ℕ) :
    cubicWeight t ((n:ℤ)+2)=Real.sqrt 3*(-cubicQ)^n*cubicTail (1-t) := by
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have he := cubic_weight_reflect (1-t) (-((n:ℤ)+1))
  rw [show 1-(1-t)=t by ring,show (1:ℤ)-(-((n:ℤ)+1))=(n:ℤ)+2 by ring] at he
  exact he.trans (cubic_weight_left_nat (1-t) ht' n)

def cubicD : ℝ := Real.sqrt 3*(1-cubicQ^2)/2

theorem cubic_D_pos : 0<cubicD := by
  unfold cubicD
  have hq := cubic_q_properties
  have hp : 0<1-cubicQ^2 := by nlinarith
  positivity

theorem cubic_weight_center_formula (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cubicWeight t 0=(1-t)^2*(1+2*t)+cubicD*t^2*(1-t) := by
  obtain ⟨h1,h0,h2,h3⟩ := cubic_cell_kernel_four t ht
  rw [cubicWeight,cubic_cell_four_data _ t ht,h1,h0,h2,h3]
  norm_num [cubicGreen,cubicD,cubicQ]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  linear_combination (Real.sqrt 3*(-t^3/3+t^2/2)+2*t^3/3-t^2+1/3)*hs

theorem cubic_center_nonnegative (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    0≤cubicWeight t 0 ∧ 0≤cubicWeight t 1 := by
  have h0 (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : 0≤cubicWeight s 0 := by
    rw [cubic_weight_center_formula s hs]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hs.1]))
      (mul_nonneg (mul_nonneg cubic_D_pos.le (sq_nonneg _)) (by linarith [hs.2]))
  refine ⟨h0 t ht,?_⟩
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have he := h0 (1-t) ht'
  have hr := cubic_weight_reflect t 1
  rw [show (1:ℤ)-1=0 by norm_num] at hr
  exact hr ▸ he

theorem cubic_int_tails_sum (f : ℤ→ℝ) (hf : Summable f) :
    ∑' k : ℤ,f k=f 0+f 1+(∑' n : ℕ,f (-((n:ℤ)+1)))+
      ∑' n : ℕ,f ((n:ℤ)+2) := by
  have hl : Summable (fun n : ℕ=>f (n:ℤ)) := hf.comp_injective Nat.cast_injective
  have hr : Summable (fun n : ℕ=>f (-((n:ℤ)+1))) := hf.comp_injective (fun a b h=>by omega)
  rw [← tsum_nat_add_neg_add_one hf,hl.tsum_add hr]
  have hs : Summable (fun n : ℕ=>f ((n+1:ℕ):ℤ)) := (summable_nat_add_iff 1).mpr hl
  rw [hl.tsum_eq_zero_add,hs.tsum_eq_zero_add]
  push_cast
  have he : (fun n : ℕ => f (((n:ℤ)+1)+1))=fun n : ℕ=>f ((n:ℤ)+2) := by funext n; congr 1
  rw [he]
  ring

theorem cubic_tail_pair_formula (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cubicTail t+cubicTail (1-t)= -(1-cubicQ^2)*(1+cubicQ)*t*(1-t)/2 := by
  rw [cubic_tail_formula t ht,cubic_tail_formula (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩]
  ring

theorem cubic_left_tail_sum (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (∑' n : ℕ,cubicWeight t (-((n:ℤ)+1)))=Real.sqrt 3*cubicTail t/(1+cubicQ) := by
  simp_rw [cubic_weight_left_nat t ht]
  simp only [tsum_mul_left,tsum_mul_right]
  rw [tsum_geometric_of_abs_lt_one (by rw [abs_neg,abs_of_pos cubic_q_properties.1]; exact cubic_q_properties.2.1)]
  ring

theorem cubic_right_tail_sum (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (∑' n : ℕ,cubicWeight t ((n:ℤ)+2))=Real.sqrt 3*cubicTail (1-t)/(1+cubicQ) := by
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simp_rw [cubic_weight_right_nat t ht]
  rw [← cubic_left_tail_sum (1-t) ht']
  simp_rw [cubic_weight_left_nat (1-t) ht']

theorem cubic_left_tail_abs_sum (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (∑' n : ℕ,|cubicWeight t (-((n:ℤ)+1))|)= -Real.sqrt 3*cubicTail t/(1-cubicQ) := by
  simp_rw [cubic_weight_left_nat t ht,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_pow,abs_neg,
    abs_of_pos cubic_q_properties.1,abs_of_nonpos (cubic_tail_nonpos t ht)]
  simp only [tsum_mul_left,tsum_mul_right]
  rw [tsum_geometric_of_lt_one cubic_q_properties.1.le cubic_q_properties.2.1]
  ring

theorem cubic_right_tail_abs_sum (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (∑' n : ℕ,|cubicWeight t ((n:ℤ)+2)|)= -Real.sqrt 3*cubicTail (1-t)/(1-cubicQ) := by
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simp_rw [cubic_weight_right_nat t ht]
  rw [← cubic_left_tail_abs_sum (1-t) ht']
  simp_rw [cubic_weight_left_nat (1-t) ht']

/-- Math Workspace anchor: h-983e23c2de9f76c5
真 Lebesgue 函数 Λ(t)=1+√3(1+q)t(1−t) 对闭格段 t∈[0,1]，中点严格唯一最大且节点值1；任意 h>0 的实际曲线最大范数从数据到曲线恰为 (1+3√3)/4。 -/
theorem cubic_lebesgue_cell (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cubicLebesgue t=1+Real.sqrt 3*(1+cubicQ)*t*(1-t) := by
  have hs := cubic_int_tails_sum (cubicWeight t) (summable_abs_iff.mp (cubic_weight_absolute t))
  rw [cubic_weight_partition,cubic_left_tail_sum t ht,cubic_right_tail_sum t ht] at hs
  unfold cubicLebesgue
  rw [cubic_int_tails_sum _ (cubic_weight_absolute t),cubic_left_tail_abs_sum t ht,cubic_right_tail_abs_sum t ht,
    abs_of_nonneg (cubic_center_nonnegative t ht).1,abs_of_nonneg (cubic_center_nonnegative t ht).2]
  have he : cubicWeight t 0+cubicWeight t 1=
      1-Real.sqrt 3*(cubicTail t+cubicTail (1-t))/(1+cubicQ) := by
    rw [mul_add,add_div]
    linarith
  rw [he]
  rw [add_assoc,show -Real.sqrt 3*cubicTail t/(1-cubicQ)+ -Real.sqrt 3*cubicTail (1-t)/(1-cubicQ)=
    -Real.sqrt 3*(cubicTail t+cubicTail (1-t))/(1-cubicQ) by ring,cubic_tail_pair_formula t ht]
  have hq := cubic_q_properties
  field_simp [show 1+cubicQ≠0 by linarith,show 1-cubicQ≠0 by linarith]
  ring

def cubicLebesgueMax : ℝ := (1+3*Real.sqrt 3)/4

theorem cubic_lebesgue_half : cubicLebesgue (1/2)=cubicLebesgueMax := by
  rw [cubic_lebesgue_cell _ (by norm_num),cubicLebesgueMax,cubicQ]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem cubic_lebesgue_bound (t : ℝ) : cubicLebesgue t≤cubicLebesgueMax := by
  let j := ⌊t⌋
  have ht : t-(j:ℝ)∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), (sub_le_iff_le_add).mpr
    (by simpa only [add_comm] using (Int.lt_floor_add_one t).le)⟩
  have he := cubic_lebesgue_periodic j (t-(j:ℝ))
  rw [sub_add_cancel] at he
  rw [he,cubic_lebesgue_cell _ ht,← cubic_lebesgue_half,cubic_lebesgue_cell _ (by norm_num)]
  have hp := mul_nonneg (Real.sqrt_nonneg 3) (show 0≤1+cubicQ by linarith [cubic_q_properties.1])
  have hh : (t-(j:ℝ))*(1-(t-(j:ℝ)))≤1/4 := by nlinarith [sq_nonneg (t-(j:ℝ)-1/2)]
  nlinarith [mul_le_mul_of_nonneg_left hh hp]

theorem cubic_interpolant_sharp_bound (h : ℝ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (x : ℝ) :
    |cubicInterpolant h y x|≤cubicLebesgueMax*M := by
  have hnon : 0≤M := (abs_nonneg _).trans (hy 0)
  calc
    _ ≤ M*cubicLebesgue (x/h) := cubic_interpolant_row_bound h y M hy x
    _ ≤ _ := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right (cubic_lebesgue_bound _) hnon

theorem cubic_interpolant_sharp_attain (h : ℝ) (hh : 0<h) (M : ℝ) (hM : 0≤M) :
    (∀ k, |M*cubicRowSign (1/2) k|≤M) ∧
    cubicInterpolant h (fun k=>M*cubicRowSign (1/2) k) (h/2)=cubicLebesgueMax*M := by
  have he := cubic_row_attain h M hM (h/2)
  rw [show h/2/h=1/2 by field_simp,cubic_lebesgue_half,mul_comm M] at he
  exact he

def cubicD2 (y : ℤ→ℝ) (j : ℤ) : ℝ := y (j+1)-2*y j+y (j-1)

theorem cubic_D2_bound (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (j : ℤ) :
    |cubicD2 y j|≤4*M := by
  unfold cubicD2
  have h1 := abs_le.mp (hy (j+1))
  have h2 := abs_le.mp (hy j)
  have h3 := abs_le.mp (hy (j-1))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cubic_correction_bound (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (j : ℤ) :
    |splineCorrection 3 y j|≤(5/3)*M := by
  have h1 := abs_le.mp (hy (j+1))
  have h2 := abs_le.mp (hy j)
  have h3 := abs_le.mp (hy (j-1))
  rw [spline_correction_row]
  norm_num
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cubic_A_correction (y : ℤ→ℝ) (j : ℤ) :
    cubicA (splineCorrection 3 y) j=y j-cubicD2 (cubicD2 y) j/36 := by
  simp only [cubicA,splineCorrection,cubicD2]
  norm_num
  ring_nf

theorem cubic_inverse_correction_exact (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (j : ℤ) :
    cubicInverse y j-splineCorrection 3 y j=cubicInverse (cubicD2 (cubicD2 y)) j/36 := by
  let c : ℤ→ℝ := fun j=>36*(cubicInverse y j-splineCorrection 3 y j)
  have hc (j : ℤ) : |c j|≤36*(3*M+(5/3)*M) := by
    dsimp [c]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (cubic_inverse_bound y M hy j)
      (cubic_correction_bound y M hy j))) (by norm_num)
  have hA (j : ℤ) : cubicA c j=cubicD2 (cubicD2 y) j := by
    have he : cubicA c j=36*(cubicA (cubicInverse y) j-cubicA (splineCorrection 3 y) j) := by
      simp [cubicA,c]; ring
    rw [he,cubic_inverse_solves y M hy,cubic_A_correction]
    ring
  have hd := cubic_inverse_unique _ c (16*M) _ (fun j=>by
    have he := cubic_D2_bound _ (4*M) (cubic_D2_bound y M hy) j
    linarith) hc hA
  have he := congrFun hd j
  dsimp [c] at he
  linarith

def cubicForward (n : ℕ) (h : ℝ) (f : ℝ→ℝ) : ℝ→ℝ :=
  match n with
  | 0 => f
  | n+1 => cubicForward n h (fun x=>f (x+h)-f x)

theorem cubic_forward_bound (n : ℕ) (h M : ℝ) (hh : 0<h) (f : ℝ→ℝ)
    (hf : ContDiff ℝ (n:ℕ) f) (hM : ∀ x,|iteratedDeriv n f x|≤M) (x : ℝ) :
    |cubicForward n h f x|≤h^n*M := by
  induction n generalizing f M with
  | zero => simpa [cubicForward] using hM x
  | succ n ih =>
    have hn : ContDiff ℝ (n:ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    let g : ℝ→ℝ := fun x=>f (x+h)-f x
    have hshift : ContDiff ℝ (n:ℕ) (fun x=>f (x+h)) := hn.comp (contDiff_id.add contDiff_const)
    have hg : ContDiff ℝ (n:ℕ) g := hshift.sub hn
    have hgd (z : ℝ) : |iteratedDeriv n g z|≤M*h := by
      change |iteratedDeriv n ((fun x=>f (x+h))-f) z|≤M*h
      rw [iteratedDeriv_sub hshift.contDiffAt hn.contDiffAt,iteratedDeriv_comp_add_const]
      have hdiff : Differentiable ℝ (iteratedDeriv n f) := hf.differentiable_iteratedDeriv' n
      have hbound (z : ℝ) : ‖deriv (iteratedDeriv n f) z‖≤M := by
        rw [← iteratedDeriv_succ,Real.norm_eq_abs]
        exact hM z
      have he := Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ)
        (fun z _=>hdiff z) (fun z _=>hbound z) (convex_univ) (mem_univ z) (mem_univ (z+h))
      simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos hh] using he
    change |cubicForward n h g x|≤h^(n+1)*M
    exact (ih (M*h) g hg hgd).trans_eq (by ring)

theorem cubic_D2_fourth_bound (h M : ℝ) (hh : 0<h) (f : ℝ→ℝ) (hf : ContDiff ℝ 4 f)
    (hM : ∀ x,|iteratedDeriv 4 f x|≤M) (j : ℤ) :
    |cubicD2 (cubicD2 (fun k : ℤ => f ((k:ℝ)*h))) j|≤h^4*M := by
  have he : cubicD2 (cubicD2 (fun k : ℤ=>f ((k:ℝ)*h))) j=cubicForward 4 h f (((j:ℝ)-2)*h) := by
    simp only [cubicD2,cubicForward,Int.cast_add,Int.cast_sub,Int.cast_one]
    ring_nf
  rw [he]
  exact cubic_forward_bound 4 h M hh f hf hM _

theorem cubic_interpolant_quasi_bound (h M C : ℝ) (hh : 0<h) (f : ℝ→ℝ) (hf : ContDiff ℝ 4 f)
    (hb : ∀ x,|f x|≤C) (hM : ∀ x,|iteratedDeriv 4 f x|≤M) (x : ℝ) :
    |cubicInterpolant h (fun j=>f ((j:ℝ)*h)) x-splineCorrectedQ 3 h f x|≤h^4*M/12 := by
  let y : ℤ→ℝ := fun j=>f ((j:ℝ)*h)
  rw [cubicInterpolant,spline_correctedQ_data,splineCorrectedData,← spline_data_sub]
  change |splineData 3 (cubicInverse y-splineCorrection 3 y) (x/h)|≤_
  apply spline_data_bound
  intro j
  change |cubicInverse y j-splineCorrection 3 y j|≤_
  rw [cubic_inverse_correction_exact y C (fun j=>hb _),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤36)]
  have hb' := cubic_inverse_bound (cubicD2 (cubicD2 y)) (h^4*M) (cubic_D2_fourth_bound h M hh f hf hM) j
  linarith

theorem cubic_interpolant_fourth_error (h M C : ℝ) (hh : 0<h) (f : ℝ→ℝ) (hf : ContDiff ℝ 4 f)
    (hb : ∀ x,|f x|≤C) (hM : ∀ x,|iteratedDeriv 4 f x|≤M) (x : ℝ) :
    |cubicInterpolant h (fun j=>f ((j:ℝ)*h)) x-f x|≤(137/24)*h^4*M := by
  have h1 := cubic_interpolant_quasi_bound h M C hh f hf hb hM x
  have h2 := spline_corrected_fourth_error 0 h x M hh f hf hM
  norm_num at h2
  linarith [(abs_sub_le (cubicInterpolant h (fun j=>f ((j:ℝ)*h)) x) (splineCorrectedQ 3 h f x) (f x))]

theorem cubic_interpolant_noise_add (h : ℝ) (y e : ℤ→ℝ) (C ε : ℝ) (hy : ∀ j,|y j|≤C)
    (he : ∀ j,|e j|≤ε) (x : ℝ) :
    cubicInterpolant h (y+e) x=cubicInterpolant h y x+cubicInterpolant h e x := by
  have h1 : cubicInverse (y+e)=cubicInverse y+cubicInverse e := funext (cubic_inverse_add y e C ε hy he)
  rw [cubicInterpolant,h1,spline_data_add]
  rfl

theorem cubic_interpolant_fourth_noise (h M C ε : ℝ) (hh : 0<h) (f : ℝ→ℝ) (hf : ContDiff ℝ 4 f)
    (hb : ∀ x,|f x|≤C) (hM : ∀ x,|iteratedDeriv 4 f x|≤M) (e : ℤ→ℝ)
    (he : ∀ j,|e j|≤ε) (x : ℝ) :
    |cubicInterpolant h ((fun j : ℤ=>f ((j:ℝ)*h))+e) x-f x|≤(137/24)*h^4*M+cubicLebesgueMax*ε := by
  rw [cubic_interpolant_noise_add h _ e C ε (fun j=>hb _) he]
  have h1 := cubic_interpolant_fourth_error h M C hh f hf hb hM x
  have h2 := cubic_interpolant_sharp_bound h e ε he x
  rw [show cubicInterpolant h (fun j=>f ((j:ℝ)*h)) x+cubicInterpolant h e x-f x=
    (cubicInterpolant h (fun j=>f ((j:ℝ)*h)) x-f x)+cubicInterpolant h e x by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Math Workspace anchor: h-29ab4709503fac24
1/4 与3/4 精确 Λ=1+3√3(1+q)/16，中点=(1+3√3)/4，均小于3；实际每点噪声≤ε 时，中点选该行符号严格达到真实最大曲线误差。 -/
theorem cubic_lebesgue_quarters :
    cubicLebesgue (1/4)=1+3*Real.sqrt 3*(1+cubicQ)/16 ∧
    cubicLebesgue (3/4)=1+3*Real.sqrt 3*(1+cubicQ)/16 ∧
    cubicLebesgue (1/2)=cubicLebesgueMax ∧
    cubicLebesgue (1/4)<3 ∧ cubicLebesgue (1/2)<3 ∧ cubicLebesgue (3/4)<3 := by
  have h1 : cubicLebesgue (1/4)=1+3*Real.sqrt 3*(1+cubicQ)/16 := by
    rw [cubic_lebesgue_cell _ (by norm_num)]; ring
  have h3 : cubicLebesgue (3/4)=1+3*Real.sqrt 3*(1+cubicQ)/16 := by
    rw [cubic_lebesgue_cell _ (by norm_num)]; ring
  have hmax : cubicLebesgueMax<3 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hn := Real.sqrt_nonneg 3
    have h : Real.sqrt 3<2 := by nlinarith
    unfold cubicLebesgueMax
    linarith
  exact ⟨h1,h3,cubic_lebesgue_half,(cubic_lebesgue_bound _).trans_lt hmax,
    (cubic_lebesgue_bound _).trans_lt hmax,(cubic_lebesgue_bound _).trans_lt hmax⟩

theorem cubic_alternating_shift (t : ℝ) (j : ℤ) :
    splineData 3 cubicAlternating (t+(j:ℝ))=cubicAlternating j*splineData 3 cubicAlternating t := by
  unfold splineData
  rw [← (Equiv.addRight j).tsum_eq (fun k : ℤ=>cubicAlternating k*centeredSpline 3 (t+(j:ℝ)-(k:ℝ))),
    ← tsum_mul_left]
  congr 1
  funext k
  change cubicAlternating (k+j)*centeredSpline 3 (t+(j:ℝ)-((k+j:ℤ):ℝ))=
    cubicAlternating j*(cubicAlternating k*centeredSpline 3 (t-(k:ℝ)))
  rw [Int.cast_add,show t+(j:ℝ)-((k:ℝ)+(j:ℝ))=t-(k:ℝ) by ring]
  unfold cubicAlternating
  rw [zpow_add₀ (by norm_num : (-1:ℝ)≠0)]
  ring

/-- Math Workspace anchor: h-d697a22566b3ac48
交替数据 y_k=(−1)^k 系数由第21章真逆精确三倍，任意 h>0、每个整数格 j 中点 h(j+1/2) 实际插值曲线为0。 -/
theorem cubic_alternating_midpoint (h : ℝ) (hh : 0<h) (j : ℤ) :
    cubicInterpolant h cubicAlternating (((j:ℝ)+1/2)*h)=0 := by
  unfold cubicInterpolant
  rw [mul_div_cancel_right₀ _ hh.ne']
  have he : cubicInverse cubicAlternating=(3:ℝ)•cubicAlternating := funext cubic_inverse_sharp
  rw [he,spline_data_smul,add_comm,cubic_alternating_shift]
  have h0 : splineData 3 cubicAlternating (1/2)=0 := by
    rw [cubic_cell_four_data _ _ (by norm_num)]
    obtain ⟨h1,h0,h2,h3⟩ := cubic_cell_kernel_four (1/2) (by norm_num)
    rw [h1,h0,h2,h3]
    norm_num [cubicAlternating]
  rw [h0,mul_zero,mul_zero]

def cubicTruncatedGreen (R : ℕ) (j : ℤ) : ℝ := if j.natAbs≤R then cubicGreen j else 0

def cubicRemainderGreen (R : ℕ) (j : ℤ) : ℝ := cubicGreen j-cubicTruncatedGreen R j

theorem cubic_remainder_abs (R : ℕ) (j : ℤ) :
    |cubicRemainderGreen R j|=if R<j.natAbs then Real.sqrt 3*cubicQ^j.natAbs else 0 := by
  unfold cubicRemainderGreen cubicTruncatedGreen
  by_cases h : j.natAbs≤R
  · rw [if_pos h,if_neg (not_lt_of_ge h),sub_self,abs_zero]
  · rw [if_neg h,if_pos (lt_of_not_ge h),sub_zero,cubic_green_abs]

theorem cubic_remainder_abs_summable (R : ℕ) :
    Summable (fun j : ℤ=>|cubicRemainderGreen R j|) := by
  apply Summable.of_nonneg_of_le (fun j=>abs_nonneg _) _ cubic_green_summable_abs
  intro j
  rw [cubic_remainder_abs,cubic_green_abs]
  split
  · exact le_rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg cubic_q_properties.1.le _)

theorem cubic_remainder_mass (R : ℕ) :
    ∑' j : ℤ, |cubicRemainderGreen R j|=2*Real.sqrt 3*cubicQ^(R+1)/(1-cubicQ) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat
    (fun j=>by simp [cubic_remainder_abs,Int.natAbs_neg]) (cubic_remainder_abs_summable R),
    tsum_pnat_eq_tsum_succ (f:=fun n : ℕ=>|cubicRemainderGreen R (n:ℤ)|)]
  simp only [cubic_remainder_abs,Int.natAbs_zero,Nat.not_lt_zero,if_false,zero_add,Int.natAbs_natCast,nsmul_eq_mul]
  let f : ℕ→ℝ := fun n=>if R<n+1 then Real.sqrt 3*cubicQ^(n+1) else 0
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le (fun n=>by
      unfold f
      split
      · exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg cubic_q_properties.1.le _)
      · exact le_rfl) _
      (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one cubic_q_properties.1.le cubic_q_properties.2.1)).mul_left (Real.sqrt 3))
    intro n
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg cubic_q_properties.1.le _)
  have hz : ∑ n∈Finset.range R,f n=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    change (if R<n+1 then Real.sqrt 3*cubicQ^(n+1) else 0)=0
    rw [if_neg (by have h := Finset.mem_range.mp hn; omega)]
  have he := hf.sum_add_tsum_nat_add R
  rw [hz,zero_add] at he
  change (2:ℝ) * (∑' n,f n)=_
  rw [← he]
  have htail (n : ℕ) : f (n+R)=Real.sqrt 3*cubicQ^(R+1)*cubicQ^n := by
    change (if R<n+R+1 then Real.sqrt 3*cubicQ^(n+R+1) else 0)=_
    rw [if_pos (by omega),show n+R+1=R+1+n by omega,pow_add]
    ring
  simp_rw [htail]
  rw [tsum_mul_left,tsum_geometric_of_lt_one cubic_q_properties.1.le cubic_q_properties.2.1]
  ring

def cubicTruncatedInverse (R : ℕ) (y : ℤ→ℝ) (j : ℤ) : ℝ :=
  ∑' k : ℤ,cubicTruncatedGreen R (j-k)*y k

def cubicTruncatedInterpolant (R : ℕ) (h : ℝ) (y : ℤ→ℝ) (x : ℝ) : ℝ :=
  splineData 3 (cubicTruncatedInverse R y) (x/h)

theorem cubic_trunc_summable (R : ℕ) (y : ℤ→ℝ) (j : ℤ) :
    Summable (fun k=>cubicTruncatedGreen R (j-k)*y k) := by
  apply summable_of_ne_finset_zero (s:=Finset.Icc (j-R) (j+R))
  intro k hk
  have hk' : ¬ (j-k).natAbs≤R := by
    intro h
    apply hk
    simp only [Finset.mem_Icc]
    omega
  rw [cubicTruncatedGreen,if_neg hk',zero_mul]

theorem cubic_trunc_coefficient_bound (R : ℕ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k,|y k|≤M) (j : ℤ) :
    |cubicInverse y j-cubicTruncatedInverse R y j|≤2*Real.sqrt 3*M*cubicQ^(R+1)/(1-cubicQ) := by
  unfold cubicInverse cubicTruncatedInverse
  rw [← (cubic_inverse_summable y M hy j).tsum_sub (cubic_trunc_summable R y j)]
  have he : (fun k : ℤ=>cubicGreen (j-k)*y k-cubicTruncatedGreen R (j-k)*y k)=
    fun k=>cubicRemainderGreen R (j-k)*y k := by funext k; rw [cubicRemainderGreen,sub_mul]
  rw [he]
  have hs : Summable (fun k : ℤ=>|cubicRemainderGreen R (j-k)|) :=
    (Equiv.subLeft j).summable_iff.mpr (cubic_remainder_abs_summable R)
  have hm : ∑' k : ℤ,|cubicRemainderGreen R (j-k)|=2*Real.sqrt 3*cubicQ^(R+1)/(1-cubicQ) :=
    ((Equiv.subLeft j).tsum_eq (fun k : ℤ=>|cubicRemainderGreen R k|)).trans (cubic_remainder_mass R)
  have h := tsum_of_norm_bounded (f:=fun k : ℤ => cubicRemainderGreen R (j-k)*y k)
    (hs.mul_right M).hasSum (fun k=>by rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _))
  rw [Real.norm_eq_abs,tsum_mul_right,hm] at h
  exact h.trans_eq (by ring)

theorem cubic_trunc_curve_bound (R : ℕ) (h : ℝ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k,|y k|≤M) (x : ℝ) :
    |cubicInterpolant h y x-cubicTruncatedInterpolant R h y x|≤2*Real.sqrt 3*M*cubicQ^(R+1)/(1-cubicQ) := by
  rw [cubicInterpolant,cubicTruncatedInterpolant,← spline_data_sub]
  exact spline_data_bound 3 _ _ _ (cubic_trunc_coefficient_bound R y M hy)

theorem cubic_trunc_impulse (R : ℕ) (j : ℤ) : cubicTruncatedInverse R cubicDelta j=cubicTruncatedGreen R j := by
  unfold cubicTruncatedInverse cubicDelta
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

/-- Math Workspace anchor: h-5e68c756eca57709
任意非负整数 R 的实际截断逆核及真实有限窗口插值；原曲线统一偏差≤2√3 M q^(R+1)/(1−q)；对 δ0 读数在节点 R+1 严格非零 g_R/6，所以截断一般不能精确穿点。 -/
theorem cubic_trunc_not_interpolation (R : ℕ) (h : ℝ) (hh : 0<h) :
    cubicTruncatedInterpolant R h cubicDelta (((R:ℝ)+1)*h)=cubicGreen (R:ℤ)/6 ∧
    cubicTruncatedInterpolant R h cubicDelta (((R:ℝ)+1)*h)≠cubicDelta ((R:ℤ)+1) := by
  have h1 : cubicTruncatedInterpolant R h cubicDelta (((R:ℝ)+1)*h)=cubicGreen (R:ℤ)/6 := by
    unfold cubicTruncatedInterpolant
    rw [mul_div_cancel_right₀ _ hh.ne',← Int.cast_natCast,← Int.cast_one,← Int.cast_add,cubic_spline_node]
    simp_rw [cubicA,cubic_trunc_impulse,cubicTruncatedGreen]
    rw [show (R:ℤ)+1-1=(R:ℤ) by omega]
    have ha : ((R:ℤ)+1).natAbs=R+1 := by omega
    have hb : ((R:ℤ)+1+1).natAbs=R+2 := by omega
    simp [ha,hb]
  refine ⟨h1,?_⟩
  rw [h1,cubicDelta,if_neg (by omega)]
  apply div_ne_zero _ (by norm_num)
  unfold cubicGreen
  exact mul_ne_zero (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<3)).ne'
    (pow_ne_zero _ (neg_ne_zero.mpr cubic_q_properties.1.ne'))

def CubicPolynomialGrowth (c : ℤ→ℝ) : Prop :=
  ∃ d : ℕ,∃ M : ℝ,0≤M ∧ ∀ j,|c j|≤M*(1+|(j:ℝ)|)^d

theorem cubic_geometric_polynomial_summable (d : ℕ) :
    Summable (fun j : ℤ=>(1+|(j:ℝ)|)^d*cubicQ^j.natAbs) := by
  have hq := cubic_q_properties
  have hs : Summable (fun n : ℕ=>(n:ℝ)^d*cubicQ^n) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rw [Real.norm_eq_abs,abs_of_pos hq.1]; exact hq.2.1)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left cubicQ⁻¹
  have ht' : Summable (fun n : ℕ=>(1+(n:ℝ))^d*cubicQ^n) := by
    convert ht using 1
    funext n
    push_cast
    rw [pow_succ,add_comm (1:ℝ)]
    field_simp [hq.1.ne']
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),Int.natAbs_natCast] using ht'
  · simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      Int.natAbs_neg,Int.natAbs_natCast] using ht'

theorem cubic_growth_absolute (c : ℤ→ℝ) (hc : CubicPolynomialGrowth c) (j : ℤ) :
    Summable (fun k : ℤ=>|cubicGreen (j-k)*c k|) := by
  obtain ⟨d,M,hM,hc⟩ := hc
  let C := Real.sqrt 3*M*(1+|(j:ℝ)|)^d
  have hs : Summable (fun i : ℤ=>C*((1+|(i:ℝ)|)^d*cubicQ^i.natAbs)) :=
    (cubic_geometric_polynomial_summable d).mul_left C
  have ht : Summable (fun i : ℤ=>|cubicGreen i*c (j-i)|) := by
    apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hs
    intro i
    rw [abs_mul,cubic_green_abs]
    have h1 : 1+|((j-i:ℤ):ℝ)| ≤ (1+|(j:ℝ)|)*(1+|(i:ℝ)|) := by
      rw [Int.cast_sub]
      nlinarith [abs_sub (j:ℝ) (i:ℝ),mul_nonneg (abs_nonneg (j:ℝ)) (abs_nonneg (i:ℝ))]
    have hp := pow_le_pow_left₀ (by positivity : 0≤1+|((j-i:ℤ):ℝ)|) h1 d
    rw [mul_pow] at hp
    calc
      _ ≤ Real.sqrt 3*cubicQ^i.natAbs*(M*(1+|((j-i:ℤ):ℝ)|)^d) :=
        mul_le_mul_of_nonneg_left (hc (j-i)) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg cubic_q_properties.1.le _))
      _ ≤ Real.sqrt 3*cubicQ^i.natAbs*(M*((1+|(j:ℝ)|)^d*(1+|(i:ℝ)|)^d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hM)
          (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg cubic_q_properties.1.le _))
      _ = _ := by unfold C; ring
  have he : Summable (fun k : ℤ=>|cubicGreen (j-k)*c (j-(j-k))|) :=
    (Equiv.subLeft j).summable_iff.mpr ht
  simpa only [sub_sub_cancel] using he

theorem cubic_growth_summable (c : ℤ→ℝ) (hc : CubicPolynomialGrowth c) (j : ℤ) :
    Summable (fun k : ℤ=>cubicGreen (j-k)*c k) := summable_abs_iff.mp (cubic_growth_absolute c hc j)

theorem cubic_inverse_left_growth (c : ℤ→ℝ) (hc : CubicPolynomialGrowth c) (j : ℤ) :
    cubicInverse (cubicA c) j=c j := by
  let f (r : ℤ) (k : ℤ) := cubicGreen (r-k)*c k
  have hf (r : ℤ) : Summable (f r) := cubic_growth_summable c hc _
  let fm : ℤ→ℝ := fun k=>cubicGreen (j-k)*c (k-1)
  let fp : ℤ→ℝ := fun k=>cubicGreen (j-k)*c (k+1)
  have hm : (fun k=>fm (k+1))=f (j-1) := by
    funext k
    unfold fm f
    rw [add_sub_cancel_right,show j-(k+1)=j-1-k by ring]
  have hp : (fun k=>fp (k-1))=f (j+1) := by
    funext k
    unfold fp f
    rw [sub_add_cancel,show j-(k-1)=j+1-k by ring]
  have hsm : Summable fm := (Equiv.addRight (1:ℤ)).summable_iff.mp (by change Summable (fun k=>fm (k+1)); rw [hm]; exact hf _)
  have hsp : Summable fp := (Equiv.addRight (-1:ℤ)).summable_iff.mp (by
    change Summable (fun k=>fp (k+ -1))
    simp only [← sub_eq_add_neg,hp]; exact hf _)
  have htm : ∑' k,fm k=∑' k,f (j-1) k := by
    rw [← (Equiv.addRight (1:ℤ)).tsum_eq fm]
    exact congrArg (fun g : ℤ→ℝ=>∑' k,g k) hm
  have htp : ∑' k,fp k=∑' k,f (j+1) k := by
    rw [← (Equiv.addRight (-1:ℤ)).tsum_eq fp]
    exact congrArg (fun g : ℤ→ℝ=>∑' k,g k) (by simpa only [sub_eq_add_neg] using hp)
  unfold cubicInverse
  have he : (fun k : ℤ=>cubicGreen (j-k)*cubicA c k)=
    fun k=>(fm k+4*f j k+fp k)*(6:ℝ)⁻¹ := by
    funext k
    unfold cubicA fm fp f
    ring
  rw [he,tsum_mul_right,(hsm.add ((hf j).mul_left 4)).tsum_add hsp,hsm.tsum_add ((hf j).mul_left 4),
    htm,htp,← (hf (j-1)).tsum_add ((hf j).mul_left 4),
    ← ((hf (j-1)).add ((hf j).mul_left 4)).tsum_add (hf (j+1)),← tsum_mul_right]
  have he' : (fun k : ℤ=>(f (j-1) k+4*f j k+f (j+1) k)*(6:ℝ)⁻¹)=
      fun k=>cubicDelta (j-k)*c k := by
    funext k
    rw [← cubic_green_delta]
    unfold f cubicA
    rw [show j-1-k=j-k-1 by ring,show j+1-k=j-k+1 by ring]
    ring
  rw [he',tsum_eq_single j]
  · simp [cubicDelta]
  · intro k hk; simp [cubicDelta,show j-k≠0 by omega]

def cubicQuarticCoeff (j : ℤ) : ℝ := (j:ℝ)^4-2*(j:ℝ)^2+1/3

theorem cubic_quartic_growth : CubicPolynomialGrowth cubicQuarticCoeff := by
  refine ⟨4,4,by norm_num,?_⟩
  intro j
  have ha : |(j:ℝ)|^4=(j:ℝ)^4 := by rw [show 4=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
  have hb : |(j:ℝ)|^2=(j:ℝ)^2 := sq_abs _
  unfold cubicQuarticCoeff
  apply abs_le.mpr
  constructor <;> nlinarith [abs_nonneg (j:ℝ), pow_nonneg (abs_nonneg (j:ℝ)) 3,
    pow_nonneg (abs_nonneg (j:ℝ)) 4,sq_nonneg (j:ℝ)]

theorem cubic_quartic_data_growth : CubicPolynomialGrowth (fun j : ℤ=>(j:ℝ)^4) := by
  refine ⟨4,1,by norm_num,?_⟩
  intro j
  rw [one_mul,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _

theorem cubic_quartic_coefficient (j : ℤ) :
    cubicInverse (fun k : ℤ=>(k:ℝ)^4) j=cubicQuarticCoeff j := by
  have he : cubicA cubicQuarticCoeff=fun k : ℤ=>(k:ℝ)^4 := by
    funext k
    simp [cubicA,cubicQuarticCoeff,Int.cast_sub,Int.cast_add]
    ring
  rw [← he,cubic_inverse_left_growth cubicQuarticCoeff cubic_quartic_growth]

/-- Math Workspace anchor: h-400606256e21a40e
一般至多多项式增长的数据，真实指数逆核在每格绝对收敛，且对这种增长 c 有 g*(Ac)=c；对实际四次数据 j⁴ 真逆系数为 j⁴−2j²+1/3，h=1 闭格段真曲线误差−t²(t−1)²。 -/
theorem cubic_quartic_error (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cubicInterpolant 1 (fun k : ℤ=>(k:ℝ)^4) t-t^4= -t^2*(t-1)^2 := by
  unfold cubicInterpolant
  rw [div_one,cubic_cell_four_data _ _ ht]
  simp_rw [cubic_quartic_coefficient]
  obtain ⟨h1,h0,h2,h3⟩ := cubic_cell_kernel_four t ht
  rw [h1,h0,h2,h3]
  norm_num [cubicQuarticCoeff]
  ring

/-- Math Workspace anchor: h-ec2b2127142d49d7
四阶导数上界8、ε>0 时选择 h≤(3 Λ_* ε/137)^(1/4)，保证真实光滑误差预算≤精确噪声项；非零统一仪器偏移在实际插值中完全保留，不可由加密消除。 -/
theorem cubic_noise_step_budget (h ε : ℝ) (hh : 0<h) (he : 0<ε)
    (hbudget : h≤(3*cubicLebesgueMax*ε/137)^(1/4:ℝ)) :
    (137/3)*h^4≤cubicLebesgueMax*ε := by
  have hpos : 0≤3*cubicLebesgueMax*ε/137 := by
    unfold cubicLebesgueMax
    positivity
  have h4 := pow_le_pow_left₀ hh.le hbudget 4
  have hpow : ((3*cubicLebesgueMax*ε/137)^(1/4:ℝ))^4=3*cubicLebesgueMax*ε/137 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hpos]
    norm_num
  rw [hpow] at h4
  linarith

theorem cubic_constant_noise_preserved (h : ℝ) (y : ℤ→ℝ) (M ε x : ℝ) (hy : ∀ k,|y k|≤M) :
    cubicInterpolant h (y+(fun _ : ℤ=>ε)) x-cubicInterpolant h y x=ε := by
  rw [cubic_interpolant_noise_add h y _ M |ε| hy (fun _=>le_rfl),cubic_interpolant_const]
  ring

theorem cubic_tail_negative (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : cubicTail t<0 := by
  rw [cubic_tail_formula t ⟨ht.1.le,ht.2.le⟩]
  have hq := cubic_q_properties
  have h1 : 0<1-cubicQ^2 := by nlinarith
  have h2 : 0<1-t := by linarith [ht.2]
  have h3 : 0<1-(1-cubicQ)*t := by
    have h := mul_le_of_le_one_right (show 0≤1-cubicQ by linarith) ht.2.le
    linarith
  have hp := mul_pos (mul_pos (mul_pos (div_pos h1 (by norm_num : (0:ℝ)<2)) ht.1) h2) h3
  linarith

theorem cubic_lebesgue_cell_max_iff (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cubicLebesgue t=cubicLebesgueMax ↔ t=1/2 := by
  constructor
  · intro he
    rw [← cubic_lebesgue_half,cubic_lebesgue_cell _ ht,cubic_lebesgue_cell _ (by norm_num)] at he
    have h1 : 0<Real.sqrt 3*(1+cubicQ) := mul_pos (Real.sqrt_pos_of_pos (by norm_num))
      (by linarith [cubic_q_properties.1])
    have he' : (Real.sqrt 3*(1+cubicQ))*(t-1/2)^2=0 := by linear_combination -he
    have hsq := (mul_eq_zero.mp he').resolve_left h1.ne'
    nlinarith
  · rintro rfl
    exact cubic_lebesgue_half

theorem cubic_lebesgue_node (j : ℤ) : cubicLebesgue (j:ℝ)=1 := by
  have he := cubic_lebesgue_periodic j 0
  rw [zero_add,cubic_lebesgue_cell 0 (by norm_num)] at he
  simpa using he

/-- Math Workspace anchor: h-8a694c76f137fd4f
任意有界真 C⁴ 函数 f、四阶导数有界 M、h>0 及样点独立 ε 误差：统一曲线误差≤137h⁴M/24+(1+3√3)ε/4。光滑常数不是最优宣称，噪声常数精确。 -/
theorem cubic_interpolant_fourth_noise_sup (h M C ε : ℝ) (hh : 0<h) (f : ℝ→ℝ) (hf : ContDiff ℝ 4 f)
    (hb : ∀ x,|f x|≤C) (hM : ∀ x,|iteratedDeriv 4 f x|≤M) (e : ℤ→ℝ)
    (he : ∀ j,|e j|≤ε) :
    splineSupAbs (fun x => cubicInterpolant h ((fun j : ℤ=>f ((j:ℝ)*h))+e) x-f x)≤
      (137/24)*h^4*M+cubicLebesgueMax*ε :=
  spline_sup_abs_le _ _ (cubic_interpolant_fourth_noise h M C ε hh f hf hb hM e he)

end
end MathLibrary.ApproximationTheory
