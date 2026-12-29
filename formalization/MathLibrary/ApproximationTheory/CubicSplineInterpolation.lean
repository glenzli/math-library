import MathLibrary.ApproximationTheory.SplineQuasiInterpolation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Fourier.ZMod

namespace MathLibrary.ApproximationTheory
open Set Filter Polynomial
open scoped BigOperators Topology
noncomputable section

def cubicA (c : ℤ→ℝ) (j : ℤ) : ℝ := (c (j-1)+4*c j+c (j+1))/6

/-- Math Workspace anchor: h-e244954b8af9b655
实际三次核 B=M4 的任意整数读数合成每点有限，任意 h>0 真 C² 且每格至多三次；节点精确为三对角和 A c（左右1/6，中间2/3）。 -/
theorem cubic_spline_node (c : ℤ→ℝ) (j : ℤ) :
    splineData 3 c (j:ℝ)=cubicA c j := by
  unfold splineData cubicA
  let S : Finset ℤ := {j-1,j,j+1}
  rw [tsum_eq_sum (s:=S)]
  · have h1 : j-1≠j := by omega
    have h2 : j-1≠j+1 := by omega
    have h3 : j≠j+1 := by omega
    simp only [S,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton, h1,h2,h3,
      false_or,not_false_eq_true, Finset.sum_singleton]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_one]
    rw [show (j:ℝ)-((j:ℝ)-1)=1 by ring,sub_self,show (j:ℝ)-((j:ℝ)+1)= -1 by ring]
    rw [centered_four_values.2.1,centered_four_values.1,centered_four_integer_weights.1]
    ring
  · intro k hk
    rw [← Int.cast_sub,spline_four_int]
    have h0 : j-k≠0 := by intro h; apply hk; simp [S,show k=j by omega]
    have h1 : ¬(j-k= -1 ∨ j-k=1) := by
      intro h; apply hk
      rcases h with h|h
      · simp [S,show k=j+1 by omega]
      · simp [S,show k=j-1 by omega]
    rw [if_neg h0,if_neg h1,mul_zero]

theorem cubic_spline_raw_smooth (c : ℤ→ℝ) : ContDiff ℝ 2 (splineData 3 c) := by
  have hc : ContDiff ℝ 2 (centeredSpline 3) := by
    have h : ContDiff ℝ (2:ℕ) (cardinalSpline 3) := cardinal_spline_smooth 2
    exact h.comp (contDiff_id.add contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro t
  let f : ℝ→ℝ := fun z => ∑ k∈splineBand 3 t,c k*centeredSpline 3 (z-k)
  have hf : ContDiff ℝ 2 f := by
    unfold f
    simpa only [Finset.sum_apply] using (ContDiff.sum (s:=splineBand 3 t) (f:=fun k z => c k*centeredSpline 3 (z-k))
      (fun k _ => contDiff_const.mul (hc.comp (contDiff_id.sub contDiff_const))))
  apply hf.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1/2)] with z hz
  have hz' : dist z t<1/2 := hz
  rw [Real.dist_eq,abs_sub_comm] at hz'
  have hh := spline_data_local_finset 3 c t (t-z) hz'.le
  rw [show t-(t-z)=z by ring] at hh
  exact hh

def cubicQ : ℝ := 2-Real.sqrt 3

def cubicGreen (j : ℤ) : ℝ := Real.sqrt 3*(-cubicQ)^j.natAbs

def cubicDelta (j : ℤ) : ℝ := if j=0 then 1 else 0

theorem cubic_q_properties : 0<cubicQ ∧ cubicQ<1 ∧ cubicQ^2-4*cubicQ+1=0 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hn := Real.sqrt_nonneg 3
  have h1 : 1<Real.sqrt 3 := by nlinarith
  have h2 : Real.sqrt 3<2 := by nlinarith
  unfold cubicQ
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem cubic_green_abs (j : ℤ) : |cubicGreen j|=Real.sqrt 3*cubicQ^j.natAbs := by
  rw [cubicGreen,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_pow,abs_neg,
    abs_of_pos cubic_q_properties.1]

theorem cubic_green_even (j : ℤ) : cubicGreen (-j)=cubicGreen j := by simp [cubicGreen]

theorem cubic_green_positive_recurrence (j : ℤ) (hj : 0<j) : cubicA cubicGreen j=0 := by
  have h1 : (j-1).natAbs+1=j.natAbs := by omega
  have h2 : j.natAbs+1=(j+1).natAbs := by omega
  unfold cubicA cubicGreen
  rw [← h2,pow_succ,← h1,pow_succ]
  have h := cubic_q_properties.2.2
  linear_combination (Real.sqrt 3*(-cubicQ)^(j-1).natAbs/6)*h

theorem cubic_green_delta (j : ℤ) : cubicA cubicGreen j=cubicDelta j := by
  rcases lt_trichotomy j 0 with hj|rfl|hj
  · have hn := cubic_green_positive_recurrence (-j) (by omega)
    unfold cubicA at hn ⊢
    rw [show -j-1= -(j+1) by omega,show -j+1= -(j-1) by omega,cubic_green_even,
      cubic_green_even,cubic_green_even] at hn
    rw [cubicDelta,if_neg (by omega)]
    linarith
  · unfold cubicA cubicGreen cubicDelta cubicQ
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · rw [cubic_green_positive_recurrence j hj,cubicDelta,if_neg (by omega)]

theorem cubic_green_summable_abs : Summable (fun j : ℤ => |cubicGreen j|) := by
  simp_rw [cubic_green_abs]
  apply Summable.mul_left
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro (summable_geometric_of_lt_one cubic_q_properties.1.le cubic_q_properties.2.1)
    (summable_geometric_of_lt_one cubic_q_properties.1.le cubic_q_properties.2.1)

theorem cubic_green_mass : ∑' j : ℤ, |cubicGreen j|=3 := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun j => by rw [cubic_green_even]) cubic_green_summable_abs,
    tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => |cubicGreen (n:ℤ)|)]
  simp only [cubic_green_abs,Int.natAbs_natCast,Int.natAbs_zero,pow_zero,mul_one,
    pow_succ,← mul_assoc,tsum_mul_right,tsum_mul_left,nsmul_eq_mul]
  rw [tsum_geometric_of_lt_one cubic_q_properties.1.le cubic_q_properties.2.1]
  have hq := cubic_q_properties.2.1
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold cubicQ at *
  field_simp [show 1-(2-Real.sqrt 3)≠0 by linarith]
  norm_num
  linear_combination -hs

def cubicInverse (y : ℤ→ℝ) (j : ℤ) : ℝ := ∑' k : ℤ,cubicGreen (j-k)*y k

theorem cubic_green_shift_sum (j : ℤ) :
    (Summable fun k : ℤ => |cubicGreen (j-k)|) ∧ ∑' k : ℤ, |cubicGreen (j-k)|=3 := by
  constructor
  · exact (Equiv.subLeft j).summable_iff (f:=fun k : ℤ => |cubicGreen k|) |>.mpr cubic_green_summable_abs
  · rw [← cubic_green_mass]
    exact (Equiv.subLeft j).tsum_eq (fun k : ℤ => |cubicGreen k|)

theorem cubic_inverse_absolute (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (j : ℤ) :
    Summable (fun k : ℤ => |cubicGreen (j-k)*y k|) := by
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ ((cubic_green_shift_sum j).1.mul_right M)
  intro k
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)

theorem cubic_inverse_summable (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (j : ℤ) :
    Summable (fun k : ℤ => cubicGreen (j-k)*y k) :=
  summable_abs_iff.mp (cubic_inverse_absolute y M hy j)

theorem cubic_inverse_bound (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (j : ℤ) :
    |cubicInverse y j|≤3*M := by
  let f : ℤ→ℝ := fun k => cubicGreen (j-k)*y k
  have hf : Summable f := cubic_inverse_summable y M hy j
  have hs := (cubic_green_shift_sum j).1.mul_right M
  have he : ∑' k : ℤ, |cubicGreen (j-k)| * M=3*M := by
    rw [tsum_mul_right,(cubic_green_shift_sum j).2]
  apply abs_le.mpr
  constructor
  · change -(3*M)≤∑' k,f k
    rw [← he,← tsum_neg]
    apply Summable.tsum_le_tsum _ hs.neg hf
    intro k
    have hk := mul_le_mul_of_nonneg_left (hy k) (abs_nonneg (cubicGreen (j-k)))
    dsimp [f]
    rw [← abs_mul] at hk
    linarith [neg_abs_le (cubicGreen (j-k)*y k)]
  · change (∑' k,f k)≤3*M
    rw [← he]
    apply Summable.tsum_le_tsum _ hf hs
    intro k
    have hk := mul_le_mul_of_nonneg_left (hy k) (abs_nonneg (cubicGreen (j-k)))
    dsimp [f]
    rw [← abs_mul] at hk
    exact (le_abs_self _).trans hk

/-- Math Workspace anchor: h-01e9e026ed585465
q=2−√3 真 0<q<1，g_j=√3(−q)^|j| 为全整数网格 A 的指数逆；真实绝对可和与质量3，对任意有界 y 真卷积为唯一有界解，精确最大范数3；改单点影响ηg_{j−k}。 -/
theorem cubic_inverse_solves (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (j : ℤ) :
    cubicA (cubicInverse y) j=y j := by
  unfold cubicA cubicInverse
  have h1 := cubic_inverse_summable y M hy (j-1)
  have h2 := cubic_inverse_summable y M hy j
  have h3 := cubic_inverse_summable y M hy (j+1)
  rw [← tsum_mul_left,← h1.tsum_add (h2.mul_left 4),← (h1.add (h2.mul_left 4)).tsum_add h3,
    div_eq_mul_inv,← tsum_mul_right]
  have he : (fun k : ℤ => (cubicGreen (j-1-k)*y k+4*(cubicGreen (j-k)*y k)+
       cubicGreen (j+1-k)*y k)*(6:ℝ)⁻¹)=fun k=>cubicDelta (j-k)*y k := by
    funext k
    rw [← cubic_green_delta]
    unfold cubicA
    rw [show j-1-k=j-k-1 by omega,show j+1-k=j-k+1 by omega]
    ring
  rw [he,tsum_eq_single j]
  · simp [cubicDelta]
  · intro k hk
    rw [cubicDelta,if_neg (by omega),zero_mul]

theorem cubic_A_linear_sub (c d : ℤ→ℝ) (j : ℤ) : cubicA (c-d) j=cubicA c j-cubicA d j := by
  simp [cubicA]; ring

theorem cubic_bounded_homogeneous_zero (c : ℤ→ℝ) (M : ℝ) (hc : ∀ j, |c j|≤M)
    (hz : ∀ j, cubicA c j=0) : c=0 := by
  let s : Set ℝ := Set.range fun j : ℤ => |c j|
  have hbb : BddAbove s := ⟨M,by rintro _ ⟨j,rfl⟩; exact hc j⟩
  have hne : s.Nonempty := ⟨|c 0|,⟨0,rfl⟩⟩
  let b := sSup s
  have hb (j : ℤ) : |c j|≤b := le_csSup hbb ⟨j,rfl⟩
  have hq (j : ℤ) : |c j|≤b/2 := by
    have h := hz j
    unfold cubicA at h
    have hh : 4*c j= -(c (j-1)+c (j+1)) := by linarith
    have he := congrArg abs hh
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_neg] at he
    linarith [abs_add_le (c (j-1)) (c (j+1)), hb (j-1),hb (j+1)]
  have hhalf : b≤b/2 := csSup_le hne (by rintro _ ⟨j,rfl⟩; exact hq j)
  funext j
  exact abs_eq_zero.mp (le_antisymm (by linarith [hb j]) (abs_nonneg _))

theorem cubic_inverse_unique (y c : ℤ→ℝ) (M C : ℝ) (hy : ∀ k, |y k|≤M)
    (hc : ∀ k, |c k|≤C) (hA : ∀ j,cubicA c j=y j) : c=cubicInverse y := by
  have he := cubic_bounded_homogeneous_zero (c-cubicInverse y) (C+3*M) (fun j => by
    change |c j-cubicInverse y j|≤C+3*M
    exact (abs_sub _ _).trans (add_le_add (hc j) (cubic_inverse_bound y M hy j))) (fun j => by
    rw [cubic_A_linear_sub,hA,cubic_inverse_solves y M hy,sub_self])
  exact sub_eq_zero.mp he

def cubicAlternating (j : ℤ) : ℝ := (-1:ℝ)^j

theorem cubic_alternating_abs (j : ℤ) : |cubicAlternating j|=1 := by
  simp [cubicAlternating,abs_zpow]

theorem cubic_inverse_sharp : ∀ j : ℤ, cubicInverse cubicAlternating j=3*cubicAlternating j := by
  have hb (j : ℤ) : |3*cubicAlternating j|≤3 := by rw [abs_mul,cubic_alternating_abs]; norm_num
  have hA (j : ℤ) : cubicA (fun k => 3*cubicAlternating k) j=cubicAlternating j := by
    unfold cubicA cubicAlternating
    dsimp only
    rw [zpow_sub₀ (by norm_num : (-1:ℝ)≠0),zpow_add₀ (by norm_num : (-1:ℝ)≠0)]
    norm_num
    ring
  exact fun j => (congrFun (cubic_inverse_unique _ _ 1 3 (fun j=>le_of_eq (cubic_alternating_abs j)) hb hA) j).symm

/-- Exact interpolating curve, with the index n=3 of centeredSpline denoting order four. -/
def cubicInterpolant (h : ℝ) (y : ℤ→ℝ) (x : ℝ) : ℝ :=
  splineData 3 (cubicInverse y) (x/h)

theorem cubic_interpolant_smooth (h : ℝ) (y : ℤ→ℝ) : ContDiff ℝ 2 (cubicInterpolant h y) :=
  (cubic_spline_raw_smooth _).comp (contDiff_id.div_const h)

theorem cubic_interpolant_piece (h : ℝ) (hh : 0<h) (y : ℤ→ℝ) (j : ℤ) :
    ∃ p : ℝ[X], p.natDegree≤3 ∧ ∀ x∈Icc ((j:ℝ)*h) (((j:ℝ)+1)*h),
      cubicInterpolant h y x=p.eval x := by
  obtain ⟨p,hp,he⟩ := spline_data_piece 3 (by norm_num) (j+2) (cubicInverse y)
  refine ⟨p.comp (C h⁻¹*X),?_,?_⟩
  · exact natDegree_comp_le.trans ((Nat.mul_le_mul hp ((natDegree_C_mul_le _ _).trans (by simp))).trans_eq (Nat.mul_one _))
  · intro x hx
    unfold cubicInterpolant
    have h1 := (le_div_iff₀ hh).mpr hx.1
    have h2 := (div_le_iff₀ hh).mpr hx.2
    rw [he (x/h) (by push_cast; norm_num; linarith) (by push_cast; norm_num; linarith),
      Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    congr 1
    ring

/-- Math Workspace anchor: h-18a14acd20ff2018
实际三次插值算子 I_hy，由逆卷积数据与真实局部 B 样条合成；有界 y 精确穿过所有节点，曲线统一最大范数≤3||y||∞，不宣称此曲线粗界最优。 -/
theorem cubic_interpolant_node (h : ℝ) (hh : 0<h) (y : ℤ→ℝ) (M : ℝ)
    (hy : ∀ k, |y k|≤M) (j : ℤ) : cubicInterpolant h y ((j:ℝ)*h)=y j := by
  unfold cubicInterpolant
  rw [mul_div_cancel_right₀ _ hh.ne',cubic_spline_node,cubic_inverse_solves y M hy]

theorem cubic_interpolant_bound (h : ℝ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M) (x : ℝ) :
    |cubicInterpolant h y x|≤3*M := spline_data_bound 3 _ _ _ (cubic_inverse_bound y M hy)

def cubicImpulse (k : ℤ) (η : ℝ) (j : ℤ) : ℝ := if j=k then η else 0

theorem cubic_impulse_bound (k : ℤ) (η : ℝ) (j : ℤ) : |cubicImpulse k η j|≤|η| := by
  unfold cubicImpulse
  split <;> simp

theorem cubic_impulse_inverse (k : ℤ) (η : ℝ) (j : ℤ) :
    cubicInverse (cubicImpulse k η) j=η*cubicGreen (j-k) := by
  unfold cubicInverse cubicImpulse
  rw [tsum_eq_single k]
  · simp [mul_comm]
  · intro i hi; rw [if_neg hi,mul_zero]

theorem cubic_inverse_add (y z : ℤ→ℝ) (M N : ℝ) (hy : ∀ k, |y k|≤M) (hz : ∀ k, |z k|≤N)
    (j : ℤ) : cubicInverse (y+z) j=cubicInverse y j+cubicInverse z j := by
  unfold cubicInverse
  rw [← (cubic_inverse_summable y M hy j).tsum_add (cubic_inverse_summable z N hz j)]
  congr 1
  funext k
  simp [mul_add]

theorem cubic_inverse_impulse_change (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M)
    (k j : ℤ) (η : ℝ) :
    cubicInverse (y+cubicImpulse k η) j-cubicInverse y j=η*cubicGreen (j-k) := by
  rw [cubic_inverse_add y _ M |η| hy (cubic_impulse_bound k η),cubic_impulse_inverse]
  ring

/-- Math Workspace anchor: h-475215ab012292b0
任意有界背景读数，仅0点加 η，五项精确 √3η(q²,−q,1,−q,q²)，任意整数 r 上绝对值 √3|η|q^|r|。 -/
theorem cubic_impulse_five (y : ℤ→ℝ) (M η : ℝ) (hy : ∀ k, |y k|≤M) :
    let δ (j : ℤ) := cubicInverse (y+cubicImpulse 0 η) j-cubicInverse y j
    δ (-2)=Real.sqrt 3*η*cubicQ^2 ∧ δ (-1)= -(Real.sqrt 3*η*cubicQ) ∧
    δ 0=Real.sqrt 3*η ∧ δ 1= -(Real.sqrt 3*η*cubicQ) ∧ δ 2=Real.sqrt 3*η*cubicQ^2 ∧
    ∀ r : ℤ, |δ r|=Real.sqrt 3*|η| *cubicQ^r.natAbs := by
  dsimp only
  simp_rw [cubic_inverse_impulse_change y M hy,Int.sub_zero]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [cubicGreen]; ring
  · norm_num [cubicGreen]; ring
  · norm_num [cubicGreen]; ring
  · norm_num [cubicGreen]; ring
  · norm_num [cubicGreen]; ring
  · intro r
    rw [abs_mul,cubic_green_abs]
    ring

theorem cubic_interpolant_impulse_change (h : ℝ) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M)
    (k : ℤ) (η x : ℝ) :
    cubicInterpolant h (y+cubicImpulse k η) x-cubicInterpolant h y x=
    cubicInterpolant h (cubicImpulse k η) x := by
  have he : cubicInverse (y+cubicImpulse k η)=cubicInverse y+cubicInverse (cubicImpulse k η) := by
    funext j
    exact cubic_inverse_add y _ M |η| hy (cubic_impulse_bound k η) j
  simp only [cubicInterpolant,he,spline_data_add]
  ring

/-- Math Workspace anchor: h-62bfda9a75b71a43
改单点 k，距 |x/h−k|≥2 时曲线变化绝对值≤√3|η|q^(|x/h−k|−2)，任意不同节点 j≠k 实际变化严格为0。 -/
theorem cubic_interpolant_impulse_tail (h : ℝ) (_hh : 0<h) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M)
    (k : ℤ) (η x : ℝ) (_hx : 2≤|x/h-(k:ℝ)|) :
    |cubicInterpolant h (y+cubicImpulse k η) x-cubicInterpolant h y x|≤
      Real.sqrt 3*|η| *cubicQ^(|x/h-(k:ℝ)|-2) := by
  rw [cubic_interpolant_impulse_change h y M hy]
  unfold cubicInterpolant
  refine spline_data_bound_local 3 _ _ _ (by
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.rpow_nonneg cubic_q_properties.1.le _)) ?_
  intro j hj
  rw [cubic_impulse_inverse,abs_mul,cubic_green_abs]
  have ht : |x/h-(j:ℝ)|≤2 := by norm_num at hj; exact hj
  have he : |x/h-(k:ℝ)|-2≤((j-k).natAbs:ℝ) := by
    have htri := abs_sub_le (x/h) (j:ℝ) (k:ℝ)
    have hi : ((j-k).natAbs:ℝ)=|(j:ℝ)-(k:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    rw [hi]
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge cubic_q_properties.1 cubic_q_properties.2.1.le he
  rw [Real.rpow_natCast] at hpow
  calc
    _ = Real.sqrt 3*|η| *cubicQ^(j-k).natAbs := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem cubic_interpolant_impulse_other_node (h : ℝ) (hh : 0<h) (y : ℤ→ℝ) (M : ℝ)
    (hy : ∀ k, |y k|≤M) (j k : ℤ) (hjk : j≠k) (η : ℝ) :
    cubicInterpolant h (y+cubicImpulse k η) ((j:ℝ)*h)-cubicInterpolant h y ((j:ℝ)*h)=0 := by
  rw [cubic_interpolant_impulse_change h y M hy,cubic_interpolant_node h hh _ |η| (cubic_impulse_bound k η)]
  simp [cubicImpulse,hjk]

def CubicPiecewise (h : ℝ) (v : ℝ→ℝ) : Prop :=
  ContDiff ℝ 2 v ∧ ∀ j : ℤ, ∃ p : ℝ[X],p.natDegree≤3 ∧
    ∀ x∈Icc ((j:ℝ)*h) (((j:ℝ)+1)*h), v x=p.eval x

theorem cubic_interpolant_piecewise (h : ℝ) (hh : 0<h) (y : ℤ→ℝ) :
    CubicPiecewise h (cubicInterpolant h y) :=
  ⟨cubic_interpolant_smooth h y,cubic_interpolant_piece h hh y⟩

theorem cubic_derivative_eq_on {f g : ℝ→ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a b : ℝ) (hab : a<b) (he : EqOn f g (Icc a b)) : EqOn (deriv f) (deriv g) (Icc a b) := by
  intro x hx
  have hd1 := ((hf x).hasDerivAt.hasDerivWithinAt : HasDerivWithinAt f (deriv f x) (Icc a b) x)
  have hd2 := ((hg x).hasDerivAt.hasDerivWithinAt : HasDerivWithinAt g (deriv g x) (Icc a b) x)
  exact (hd1.derivWithin (uniqueDiffOn_Icc hab x hx)).symm.trans
    (((hd2.congr he (he hx)).derivWithin (uniqueDiffOn_Icc hab x hx)))

theorem cubic_polynomial_derivative (a b c d t : ℝ) :
    HasDerivAt (splineCubic a b c d) (b+2*c*t+3*d*t^2) t := by
  unfold splineCubic
  convert (((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).add
    (((hasDerivAt_id t).pow 2).const_mul c)).add (((hasDerivAt_id t).pow 3).const_mul d) using 1
  simp only [id_eq]
  ring

theorem cubic_polynomial_derivative2 (_a : ℝ) (b c d t : ℝ) :
    HasDerivAt (fun x=>b+2*c*x+3*d*x^2) (2*c+6*d*t) t := by
  convert (((hasDerivAt_const t b).add ((hasDerivAt_id t).const_mul (2*c))).add
    (((hasDerivAt_id t).pow 2).const_mul (3*d))) using 1
  simp only [id_eq]
  ring

theorem cubic_derivative_contDiff {v : ℝ→ℝ} (hv : ContDiff ℝ 2 v) : Differentiable ℝ (deriv v) := by
  have h := (contDiff_succ_iff_deriv (n:=1)).mp hv
  exact h.2.2.differentiable (by norm_num)

theorem cubic_normalized_hermite (v : ℝ→ℝ) (hv : CubicPiecewise 1 v)
    (hz : ∀ j : ℤ, v j=0) (j : ℤ) :
    ∀ t∈Icc (0:ℝ) 1,
      v ((j:ℝ)+t)=deriv v j*(t^3-2*t^2+t)+deriv v (j+1)*(t^3-t^2) ∧
      deriv (deriv v) ((j:ℝ)+t)=deriv v j*(6*t-4)+deriv v (j+1)*(6*t-2) := by
  obtain ⟨p,hp,hpe⟩ := hv.2 j
  let P := p.comp (X+C (j:ℝ))
  have hP : P.natDegree≤3 := by
    unfold P
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hp
      ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))).trans_eq (Nat.mul_one _))
  let a := P.coeff 0
  let b := P.coeff 1
  let c := P.coeff 2
  let d := P.coeff 3
  let f : ℝ→ℝ := fun t=>v ((j:ℝ)+t)
  have hfe : EqOn f (splineCubic a b c d) (Icc (0:ℝ) 1) := by
    intro t ht
    change v ((j:ℝ)+t)=splineCubic a b c d t
    rw [hpe _ (by constructor <;> simp only [mul_one] <;> linarith [ht.1,ht.2]),
      ← congrFun (spline_polynomial_cubic P hP) t]
    simp [P,Polynomial.eval_comp,add_comm]
  have hfd : ∀ t, deriv f t=deriv v ((j:ℝ)+t) := by
    intro t
    exact (((hv.1.differentiable (by norm_num) ((j:ℝ)+t)).hasDerivAt).comp t
      ((hasDerivAt_id t).const_add (j:ℝ))).deriv.trans (by ring)
  have hfdiff : Differentiable ℝ f :=
    (hv.1.differentiable (by norm_num)).comp (by fun_prop)
  have hde := cubic_derivative_eq_on hfdiff
    (fun t=>(cubic_polynomial_derivative a b c d t).differentiableAt) 0 1 (by norm_num) hfe
  have hd : EqOn (deriv f) (fun t=>b+2*c*t+3*d*t^2) (Icc (0:ℝ) 1) :=
    fun t ht=>(hde ht).trans (cubic_polynomial_derivative a b c d t).deriv
  have hfd' : deriv f=fun t=>deriv v ((j:ℝ)+t) := funext hfd
  have hfdiff' : Differentiable ℝ (deriv f) := by
    rw [hfd']
    exact (cubic_derivative_contDiff hv.1).comp (by fun_prop)
  have hdd := cubic_derivative_eq_on hfdiff'
    (fun t=>(cubic_polynomial_derivative2 a b c d t).differentiableAt) 0 1 (by norm_num) hd
  have hfd2 (t : ℝ) : deriv (deriv f) t=deriv (deriv v) ((j:ℝ)+t) := by
    rw [hfd']
    exact (((cubic_derivative_contDiff hv.1 ((j:ℝ)+t)).hasDerivAt).comp t
      ((hasDerivAt_id t).const_add (j:ℝ))).deriv.trans (by ring)
  have hzero : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hone : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have ha := hfe hzero
  have hb := hfe hone
  have hc := hd hzero
  have hd1 := hd hone
  change f 0=_ at ha
  change f 1=_ at hb
  simp [f,splineCubic,hz] at ha
  have hz1 : v ((j:ℝ)+1)=0 := by rw [← Int.cast_one,← Int.cast_add,hz]
  simp only [f,hz1,splineCubic,one_pow,mul_one] at hb
  rw [hfd] at hc hd1
  simp at hc hd1
  intro t ht
  have he := hfe ht
  have h2 := (hdd ht).trans (cubic_polynomial_derivative2 a b c d t).deriv
  rw [hfd2] at h2
  change v ((j:ℝ)+t)=splineCubic a b c d t at he
  unfold splineCubic at he
  have hca : c= -2*deriv v j-deriv v ((j:ℝ)+1) := by linarith
  have hda : d=deriv v j+deriv v ((j:ℝ)+1) := by linarith
  constructor
  · rw [he,← ha,← hc,hca,hda]
    ring
  · rw [h2,hca,hda]
    ring

theorem cubic_unit_zero_unique (v : ℝ→ℝ) (hv : CubicPiecewise 1 v) (M : ℝ)
    (hb : ∀ x, |v x|≤M) (hz : ∀ j : ℤ,v j=0) : v=0 := by
  let d : ℤ→ℝ := fun j=>deriv v j
  have hd (j : ℤ) : |d j|≤(27/2)*M := by
    have h1 := (cubic_normalized_hermite v hv hz j (1/3) (by norm_num)).1
    have h2 := (cubic_normalized_hermite v hv hz j (2/3) (by norm_num)).1
    have he : d j=9*v ((j:ℝ)+1/3)-(9/2)*v ((j:ℝ)+2/3) := by
      unfold d
      norm_num at h1 h2
      linarith
    rw [he]
    calc
      _ ≤ |9*v ((j:ℝ)+1/3)|+|(9/2)*v ((j:ℝ)+2/3)| := abs_sub _ _
      _ ≤ (27/2)*M := by
        rw [abs_mul,abs_mul]
        norm_num
        linarith [hb ((j:ℝ)+1/3),hb ((j:ℝ)+2/3)]
  have hA (j : ℤ) : cubicA d j=0 := by
    have h1 := (cubic_normalized_hermite v hv hz (j-1) 1 (by norm_num)).2
    have h2 := (cubic_normalized_hermite v hv hz j 0 (by norm_num)).2
    push_cast at h1
    norm_num at h1 h2
    unfold cubicA d
    push_cast
    linarith
  have hd0 := cubic_bounded_homogeneous_zero d _ hd hA
  funext x
  let j : ℤ := ⌊x⌋
  have ht : x-(j:ℝ)∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x), (sub_le_iff_le_add).mpr (by simpa only [add_comm] using (Int.lt_floor_add_one x).le)⟩
  have he := (cubic_normalized_hermite v hv hz j (x-(j:ℝ)) ht).1
  rw [show (j:ℝ)+(x-(j:ℝ))=x by ring] at he
  have h0 (k : ℤ) : deriv v k=0 := congrFun hd0 k
  rw [h0 j,← Int.cast_one,← Int.cast_add,h0 (j+1)] at he
  simpa using he

theorem cubic_scaled_zero_unique (h : ℝ) (hh : 0<h) (v : ℝ→ℝ) (hv : CubicPiecewise h v)
    (M : ℝ) (hb : ∀ x, |v x|≤M) (hz : ∀ j : ℤ,v ((j:ℝ)*h)=0) : v=0 := by
  let w : ℝ→ℝ := fun t=>v (t*h)
  have hw : CubicPiecewise 1 w := by
    refine ⟨hv.1.comp (contDiff_id.mul contDiff_const),?_⟩
    intro j
    obtain ⟨p,hp,hpe⟩ := hv.2 j
    refine ⟨p.comp (X*C h),?_,?_⟩
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hp ((natDegree_mul_le (p:=X) (q:=C h)).trans (by simp))).trans_eq (Nat.mul_one _))
    · intro t ht
      simp only [mul_one] at ht
      have he := hpe _ ⟨mul_le_mul_of_nonneg_right ht.1 hh.le,mul_le_mul_of_nonneg_right ht.2 hh.le⟩
      change v (t*h)=(p.comp (X*C h)).eval t
      rwa [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  have hw0 := cubic_unit_zero_unique w hw M (fun t=>hb _) hz
  funext x
  have he := congrFun hw0 (x/h)
  change v (x/h*h)=0 at he
  rwa [div_mul_cancel₀ _ hh.ne'] at he

/-- Math Workspace anchor: h-8588138e51509942
在全部有界 C² 且每格真实多项式次数≤3 的样条中，穿过任意给定有界读数的唯一函数为 I_hy。 -/
theorem cubic_interpolant_all_unique (h : ℝ) (hh : 0<h) (y : ℤ→ℝ) (M : ℝ) (hy : ∀ k, |y k|≤M)
    (s : ℝ→ℝ) (C : ℝ) (hs : CubicPiecewise h s) (hb : ∀ x, |s x|≤C)
    (hn : ∀ j : ℤ,s ((j:ℝ)*h)=y j) : s=cubicInterpolant h y := by
  have hi := cubic_interpolant_piecewise h hh y
  have hd : CubicPiecewise h (s-cubicInterpolant h y) := by
    refine ⟨hs.1.sub hi.1,?_⟩
    intro j
    obtain ⟨p,hp,he⟩ := hs.2 j
    obtain ⟨q,hq,hf⟩ := hi.2 j
    exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le hp hq),fun x hx=>by simp [he x hx,hf x hx]⟩
  have he := cubic_scaled_zero_unique h hh _ hd (C+3*M) (fun x=>by
    exact (abs_sub _ _).trans (add_le_add (hb x) (cubic_interpolant_bound h y M hy x))) (fun j=>by
    simp [hn,cubic_interpolant_node h hh y M hy])
  exact sub_eq_zero.mp he

def cubicPeriodGreen (N : ℕ) (m : ℤ) : ℝ := ∑' l : ℤ,cubicGreen (m+l*(N:ℤ))

theorem cubic_period_green_absolute (N : ℕ) (hN : 0<N) (m : ℤ) :
    Summable (fun l : ℤ => |cubicGreen (m+l*(N:ℤ))|) := by
  apply cubic_green_summable_abs.comp_injective
  intro a b hab
  have hn : (N:ℤ)≠0 := by exact_mod_cast hN.ne'
  exact mul_right_cancel₀ hn (add_left_cancel hab)

/-- Math Workspace anchor: h-aa2dea3a3d1947c9
任意 N≥1 的周期数据，逆卷积严格等于有限周期卷积，各余数的指数尾项完整绕回；唯一周期解而非截断。 -/
theorem cubic_periodized_inverse (N : ℕ) (hN : 0<N) (y : ℤ→ℝ) (M : ℝ)
    (hy : ∀ k,|y k|≤M) (hp : Function.Periodic y (N:ℤ)) (j : ℤ) :
    cubicInverse y j=∑ r : Fin N,cubicPeriodGreen N (j-(r.val:ℤ))*y (r.val:ℤ) := by
  letI : NeZero N := ⟨hN.ne'⟩
  let e : Fin N × ℤ ≃ ℤ := (Equiv.prodComm (Fin N) ℤ).trans (Int.divModEquiv N).symm
  let f : ℤ→ℝ := fun k=>cubicGreen (j-k)*y k
  have hf : Summable f := cubic_inverse_summable y M hy j
  have hs : Summable (fun p : Fin N × ℤ=>f (e p)) := e.summable_iff.mpr hf
  change (∑' k,f k)=_
  rw [← e.tsum_eq f,hs.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro r _
  unfold cubicPeriodGreen
  rw [← tsum_mul_right]
  have he (l : ℤ) : e (r,l)=l*(N:ℤ)+(r.val:ℤ) := rfl
  simp only [f,he]
  have hye (l : ℤ) : y (l*(N:ℤ)+(r.val:ℤ))=y (r.val:ℤ) := by
    rw [add_comm]
    exact hp.int_mul l _
  simp_rw [hye]
  let en : ℤ≃ℤ := Equiv.neg ℤ
  rw [← en.tsum_eq (fun l : ℤ=>cubicGreen (j-(r.val:ℤ)+l*(N:ℤ))*y (r.val:ℤ))]
  congr 1
  funext l
  change cubicGreen (j-(l*(N:ℤ)+(r.val:ℤ)))*y (r.val:ℤ)=
    cubicGreen (j-(r.val:ℤ)+(-l)*(N:ℤ))*y (r.val:ℤ)
  congr 2
  ring

theorem cubic_inverse_periodic (N : ℕ) (y : ℤ→ℝ) (hp : Function.Periodic y (N:ℤ)) :
    Function.Periodic (cubicInverse y) (N:ℤ) := by
  intro j
  unfold cubicInverse
  rw [← (Equiv.addRight (N:ℤ)).tsum_eq (fun k : ℤ=>cubicGreen (j+(N:ℤ)-k)*y k)]
  congr 1
  funext k
  change cubicGreen (j+(N:ℤ)-(k+(N:ℤ)))*y (k+(N:ℤ))=cubicGreen (j-k)*y k
  rw [hp k,show j+(N:ℤ)-(k+(N:ℤ))=j-k by ring]

def cubicAFourier (c : ℤ→ℂ) (j : ℤ) : ℂ := (c (j-1)+4*c j+c (j+1))/6

def cubicMode (θ : ℝ) (j : ℤ) : ℂ := Complex.exp ((θ:ℂ)*(j:ℂ)*Complex.I)

theorem cubic_fourier_step (θ : ℝ) (j k : ℤ) :
    cubicMode θ (j+k)=cubicMode θ j*cubicMode θ k := by
  unfold cubicMode
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem cubic_fourier_eigen (θ : ℝ) (j : ℤ) :
    cubicAFourier (cubicMode θ) j=((2+Real.cos θ)/3:ℝ)*cubicMode θ j := by
  unfold cubicAFourier
  rw [sub_eq_add_neg,cubic_fourier_step,cubic_fourier_step]
  have hneg : cubicMode θ (-1)=Complex.exp ((-(θ:ℝ):ℂ)*Complex.I) := by simp [cubicMode]
  have hpos : cubicMode θ 1=Complex.exp ((θ:ℂ)*Complex.I) := by simp [cubicMode]
  rw [hneg,hpos,Complex.exp_mul_I,Complex.exp_mul_I]
  rw [← Complex.ofReal_neg,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_neg,Real.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  ring

def cubicAngle (N m : ℕ) : ℝ := 2*Real.pi*m/N

def cubicFourierEigenvalue (N m : ℕ) : ℝ := (2+Real.cos (cubicAngle N m))/3

theorem cubic_mode_periodic (N : ℕ) (hN : 0<N) (m : ℕ) :
    Function.Periodic (cubicMode (cubicAngle N m)) (N:ℤ) := by
  intro j
  rw [cubic_fourier_step]
  have he : cubicMode (cubicAngle N m) (N:ℤ)=1 := by
    unfold cubicMode cubicAngle
    push_cast
    rw [show ((2:ℂ)*(Real.pi:ℂ)*(m:ℂ)/(N:ℂ))*(N:ℂ)*Complex.I=
      (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by
      field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']]
    rw [Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
  rw [he,mul_one]

theorem cubic_fourier_eigenvalue_bound (N m : ℕ) :
    1/3≤cubicFourierEigenvalue N m ∧ cubicFourierEigenvalue N m≤1 := by
  unfold cubicFourierEigenvalue
  constructor <;> linarith [Real.neg_one_le_cos (cubicAngle N m),Real.cos_le_one (cubicAngle N m)]

theorem cubic_eigenvalue_min_iff (N m : ℕ) (hN : 0<N) (hm : m<N) :
    cubicFourierEigenvalue N m=1/3 ↔ 2*m=N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hm' : (m:ℝ)<N := by exact_mod_cast hm
  have ha1 : 0≤cubicAngle N m := by unfold cubicAngle; positivity
  have ha2 : cubicAngle N m<2*Real.pi := by
    unfold cubicAngle
    apply (div_lt_iff₀ hn).mpr
    exact mul_lt_mul_of_pos_left hm' (by positivity)
  have hc : cubicFourierEigenvalue N m=1/3 ↔ Real.cos (cubicAngle N m)= -1 := by
    unfold cubicFourierEigenvalue
    constructor <;> intro h <;> linarith
  rw [hc,Real.cos_eq_neg_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    have h0 : k=0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · have hh : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (k:ℝ)+1≤0 by linarith) Real.pi_pos.le]
      · have hh : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
        nlinarith [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) Real.pi_pos.le]
    subst k
    simp at hk
    unfold cubicAngle at hk
    have hh := (eq_div_iff hn.ne').mp hk
    have he : (Real.pi)*(2*(m:ℝ)-(N:ℝ))=0 := by linarith
    have hh2 := (mul_eq_zero.mp he).resolve_left Real.pi_pos.ne'
    exact_mod_cast (show 2*(m:ℝ)=(N:ℝ) by linarith)
  · intro h
    refine ⟨0,?_⟩
    have he : (2:ℝ)*(m:ℝ)=N := by exact_mod_cast h
    simp [cubicAngle]
    apply (eq_div_iff hn.ne').mpr
    nlinarith

/-- Math Workspace anchor: h-0f4cf75814402a1c
两格周期三对角方程显式 4c0+2c1=6y0、2c0+4c1=6y1，精确逆 c0=2y0−y1,c1=2y1−y0；(1,−1) 得 (3,−3)。 -/
theorem cubic_period_two (c y : ℤ→ℝ) (hc : Function.Periodic c 2) (hA : ∀ j,cubicA c j=y j) :
    4*c 0+2*c 1=6*y 0 ∧ 2*c 0+4*c 1=6*y 1 ∧
    c 0=2*y 0-y 1 ∧ c 1=2*y 1-y 0 ∧
    (y 0=1 → y 1= -1 → c 0=3 ∧ c 1= -3) := by
  have hm : c (-1)=c 1 := by simpa using (hc (-1)).symm
  have hp : c 2=c 0 := by simpa using hc 0
  have h0 := hA 0
  have h1 := hA 1
  norm_num [cubicA] at h0 h1
  rw [hm] at h0
  rw [hp] at h1
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  intro h0' h1'
  constructor <;> linarith

def cubicA3 (x : Fin 3→ℝ) (i : Fin 3) : ℝ :=
  x i/2+(∑ j,x j)/6

def cubicInv3 (x : Fin 3→ℝ) (i : Fin 3) : ℝ :=
  2*x i-(∑ j,x j)/3

def cubicEnergy3 (x : Fin 3→ℝ) : ℝ := ∑ j,x j^2

theorem cubic_period_three_matrix (c : ℤ→ℝ) (hc : Function.Periodic c 3) (i : Fin 3) :
    cubicA c (i.val:ℤ)=cubicA3 (fun j : Fin 3=>c (j.val:ℤ)) i := by
  have hm : c (-1)=c 2 := by simpa using (hc (-1)).symm
  have hp : c 3=c 0 := by simpa using hc 0
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [cubicA,cubicA3,Fin.sum_univ_three,hm,hp] <;> linarith

theorem cubic_three_inverse (x : Fin 3→ℝ) :
    cubicA3 (cubicInv3 x)=x ∧ cubicInv3 (cubicA3 x)=x := by
  constructor <;> funext i <;> rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    simp [cubicA3,cubicInv3,Fin.sum_univ_three] <;> ring

@[local simp] theorem cubic_fin3_ne_01 : (0:Fin 3)≠1 := by decide
@[local simp] theorem cubic_fin3_ne_02 : (0:Fin 3)≠2 := by decide
@[local simp] theorem cubic_fin3_ne_10 : (1:Fin 3)≠0 := by decide
@[local simp] theorem cubic_fin3_ne_12 : (1:Fin 3)≠2 := by decide
@[local simp] theorem cubic_fin3_ne_20 : (2:Fin 3)≠0 := by decide
@[local simp] theorem cubic_fin3_ne_21 : (2:Fin 3)≠1 := by decide

def cubicConst3 : Fin 3→ℝ := fun _=>1

def cubicDiff3 : Fin 3→ℝ := fun i=>if i=0 then 1 else if i=1 then -1 else 0

def cubicDiff3b : Fin 3→ℝ := fun i=>if i=0 then 1 else if i=2 then -1 else 0

theorem cubic_three_eigenbasis :
    cubicA3 cubicConst3=cubicConst3 ∧
    cubicA3 cubicDiff3=(1/2:ℝ)•cubicDiff3 ∧
    cubicA3 cubicDiff3b=(1/2:ℝ)•cubicDiff3b ∧
    ∀ x : Fin 3→ℝ, ∃ a b c : ℝ,
      x=a•cubicConst3+b•cubicDiff3+c•cubicDiff3b ∧
      ∀ a' b' c' : ℝ,x=a'•cubicConst3+b'•cubicDiff3+c'•cubicDiff3b →
        a'=a ∧ b'=b ∧ c'=c := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i; rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [cubicA3,cubicConst3,Fin.sum_univ_three]
  · funext i; rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [cubicA3,cubicDiff3,Fin.sum_univ_three,Pi.smul_apply]
  · funext i; rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [cubicA3,cubicDiff3b,Fin.sum_univ_three,Pi.smul_apply]
  · intro x
    let a := (x 0+x 1+x 2)/3
    refine ⟨a,a-x 1,a-x 2,?_,?_⟩
    · funext i
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · simp [a,cubicConst3,cubicDiff3,cubicDiff3b]; ring
      · simp [a,cubicConst3,cubicDiff3,cubicDiff3b]
      · simp [a,cubicConst3,cubicDiff3,cubicDiff3b]
    · intro a' b' c' he
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      have h2 := congrFun he 2
      norm_num [cubicConst3,cubicDiff3,cubicDiff3b,Pi.smul_apply] at h0 h1 h2
      dsimp [a]
      exact ⟨by linarith,by linarith,by linarith⟩

theorem cubic_three_energy_bounds (x : Fin 3→ℝ) :
    cubicEnergy3 x/4≤cubicEnergy3 (cubicA3 x) ∧
    cubicEnergy3 (cubicA3 x)≤cubicEnergy3 x ∧
    cubicEnergy3 x≤cubicEnergy3 (cubicInv3 x) ∧
    cubicEnergy3 (cubicInv3 x)≤4*cubicEnergy3 x := by
  have hA : cubicEnergy3 (cubicA3 x)=cubicEnergy3 x/4+(∑ j,x j)^2/4 := by
    simp [cubicEnergy3,cubicA3,Fin.sum_univ_three]; ring
  have hI : cubicEnergy3 (cubicInv3 x)=4*cubicEnergy3 x-(∑ j,x j)^2 := by
    simp [cubicEnergy3,cubicInv3,Fin.sum_univ_three]; ring
  have hS : (∑ j,x j)^2≤3*cubicEnergy3 x := by
    simp [cubicEnergy3,Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 0-x 2),sq_nonneg (x 1-x 2)]
  rw [hA,hI]
  exact ⟨by linarith [sq_nonneg (∑ j,x j)],by linarith,by linarith,by linarith [sq_nonneg (∑ j,x j)]⟩

/-- Math Workspace anchor: h-d69b5aa0b6840c65
N=3 真周期算子为1/2 I+1/6 J，基上特征值1,1/2,1/2；真实欧氏范数和逆范数分别1、2且可达，条件数2；实际逆2I−1/3 J、对角5/3非对角−1/3，真实最大范数7/3且每行符号可达。 -/
theorem cubic_three_euclidean_condition :
    (∀ x : Fin 3→ℝ, Real.sqrt (cubicEnergy3 (cubicA3 x))≤Real.sqrt (cubicEnergy3 x)) ∧
    (∀ x : Fin 3→ℝ, Real.sqrt (cubicEnergy3 (cubicInv3 x))≤2*Real.sqrt (cubicEnergy3 x)) ∧
    (0<Real.sqrt (cubicEnergy3 cubicConst3) ∧
      Real.sqrt (cubicEnergy3 (cubicA3 cubicConst3))=Real.sqrt (cubicEnergy3 cubicConst3)) ∧
    (0<Real.sqrt (cubicEnergy3 cubicDiff3) ∧
      Real.sqrt (cubicEnergy3 (cubicInv3 cubicDiff3))=2*Real.sqrt (cubicEnergy3 cubicDiff3)) := by
  refine ⟨fun x=>Real.sqrt_le_sqrt (cubic_three_energy_bounds x).2.1,?_,?_,?_⟩
  · intro x
    have he := Real.sqrt_le_sqrt (cubic_three_energy_bounds x).2.2.2
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at he
  · rw [cubic_three_eigenbasis.1]
    refine ⟨Real.sqrt_pos_of_pos ?_,rfl⟩
    norm_num [cubicEnergy3,cubicConst3,Fin.sum_univ_three]
  · have he : cubicEnergy3 cubicDiff3=2 := by norm_num [cubicEnergy3,cubicDiff3,Fin.sum_univ_three]
    have hi : cubicEnergy3 (cubicInv3 cubicDiff3)=8 := by norm_num [cubicEnergy3,cubicInv3,cubicDiff3,Fin.sum_univ_three]
    rw [he,hi,show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
    exact ⟨by positivity,rfl⟩

theorem cubic_three_infinity_bound (x : Fin 3→ℝ) (M : ℝ) (hx : ∀ i,|x i|≤M) (i : Fin 3) :
    |cubicInv3 x i|≤(7/3)*M := by
  have h0 := abs_le.mp (hx 0)
  have h1 := abs_le.mp (hx 1)
  have h2 := abs_le.mp (hx 2)
  apply abs_le.mpr
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [cubicInv3,Fin.sum_univ_three] <;>
    constructor <;> linarith

theorem cubic_three_inv_entries (i j : Fin 3) :
    cubicInv3 (fun k=>if k=j then 1 else 0) i=if i=j then 5/3 else -1/3 := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> norm_num [cubicInv3,Fin.sum_univ_three]

theorem cubic_three_infinity_sharp :
    ∀ i : Fin 3, let x : Fin 3→ℝ := fun j=>if j=i then 1 else -1
      (∀ j,|x j|=1) ∧ cubicInv3 x i=7/3 := by
  intro i
  dsimp only
  constructor
  · intro j; split <;> norm_num
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [cubicInv3,Fin.sum_univ_three]

def cubicOuterRoot : ℝ := -cubicQ⁻¹

theorem cubic_outer_root_properties :
    cubicOuterRoot^2+4*cubicOuterRoot+1=0 ∧ 1 < abs cubicOuterRoot := by
  have h := cubic_q_properties.2.2
  have hp := cubic_q_properties.1
  have hlt := cubic_q_properties.2.1
  constructor
  · unfold cubicOuterRoot
    field_simp [hp.ne']
    nlinarith
  · rw [cubicOuterRoot,abs_neg,abs_inv,abs_of_pos hp]
    exact (one_lt_inv₀ hp).mpr hlt

theorem cubic_outer_root_ne_zero : cubicOuterRoot≠0 :=
  fun h=>by have he := cubic_outer_root_properties.2; rw [h,abs_zero] at he; norm_num at he

def cubicOuterData (j : ℤ) : ℝ := cubicOuterRoot^j

theorem cubic_outer_homogeneous (j : ℤ) : cubicA cubicOuterData j=0 := by
  unfold cubicA cubicOuterData
  rw [zpow_sub₀ cubic_outer_root_ne_zero,zpow_add₀ cubic_outer_root_ne_zero]
  simp only [zpow_one]
  field_simp [cubic_outer_root_ne_zero]
  calc
    _ = cubicOuterRoot^j*(cubicOuterRoot^2+4*cubicOuterRoot+1) := by ring
    _ = cubicOuterRoot*6*0 := by rw [cubic_outer_root_properties.1,mul_zero,mul_zero]

theorem cubic_kernel_derivative (x : ℝ) :
    HasDerivAt (centeredSpline 3) (centeredSpline 2 (x+1/2)-centeredSpline 2 (x-1/2)) x := by
  have h := (cardinal_spline_derivative 2 (cardinal_spline_smooth 1).continuous (x+2)).comp x
    ((hasDerivAt_id x).add_const 2)
  convert h using 1
  · funext z
    norm_num [centeredSpline]
  · unfold centeredSpline
    norm_num
    rw [show x+1/2+3/2=x+2 by ring,show x-1/2+3/2=x+2-1 by ring]

theorem cubic_kernel_derivative_integer (k : ℤ) :
    deriv (centeredSpline 3) k=if k= -1 then 1/2 else if k=1 then -1/2 else 0 := by
  rw [(cubic_kernel_derivative _).deriv]
  by_cases hk : -2≤k ∧ k≤2
  · have he : k= -2 ∨ k= -1 ∨ k=0 ∨ k=1 ∨ k=2 := by omega
    rcases he with rfl|rfl|rfl|rfl|rfl <;> norm_num [centered_spline_three]
  · have h1 : ((2:ℝ)+1)/2 < abs ((k:ℝ)+1/2) := by
      rcases le_or_gt k (-3) with h|h
      · have hh : (k:ℝ)≤ -3 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hh : (3:ℝ)≤k := by exact_mod_cast (show 3≤k by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : ((2:ℝ)+1)/2 < abs ((k:ℝ)-1/2) := by
      rcases le_or_gt k (-3) with h|h
      · have hh : (k:ℝ)≤ -3 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hh : (3:ℝ)≤k := by exact_mod_cast (show 3≤k by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    rw [centered_spline_zero_outside 2 _ (by exact h1),centered_spline_zero_outside 2 _ (by exact h2),
      if_neg (by omega),if_neg (by omega),sub_self]

theorem cubic_spline_derivative_zero (c : ℤ→ℝ) : deriv (splineData 3 c) 0=(c 1-c (-1))/2 := by
  let S := splineBand 3 0
  have hf (k : ℤ) : HasDerivAt (fun t=>c k*centeredSpline 3 (t-(k:ℝ)))
      (c k*deriv (centeredSpline 3) (-(k:ℝ))) 0 := by
    have h0 : HasDerivAt (fun t : ℝ=>t-(k:ℝ)) 1 0 := (hasDerivAt_id (0:ℝ)).sub_const _
    have h := (cubic_kernel_derivative ((fun t : ℝ=>t-(k:ℝ)) 0)).comp 0 h0
    rw [← (cubic_kernel_derivative _).deriv] at h
    simpa using h.const_mul (c k)
  have hsum := HasDerivAt.fun_sum (u:=S) (fun k _=>hf k)
  have he : (splineData 3 c) =ᶠ[𝓝 (0:ℝ)] (fun t=>∑ k∈S,c k*centeredSpline 3 (t-(k:ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)] with t ht
    have hdist : |t|<1/2 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    have hh := spline_data_local_finset 3 c 0 (-t) (by simpa using hdist.le)
    simpa [S] using hh
  rw [(hsum.congr_of_eventuallyEq he).deriv]
  simp_rw [← Int.cast_neg,cubic_kernel_derivative_integer]
  let T : Finset ℤ := {-1,1}
  rw [← Finset.sum_subset (s₁:=T) (s₂:=S)]
  · simp [T]
    ring
  · intro k hk
    simp [T] at hk
    rcases hk with rfl|rfl <;> norm_num [S,splineBand]
  · intro k _ hk
    have h1 : k≠ -1 := by intro h; apply hk; simp [T,h]
    have h2 : k≠1 := by intro h; apply hk; simp [T,h]
    rw [if_neg (by omega),if_neg (by omega),mul_zero]

def cubicOuterSpline (h x : ℝ) : ℝ := splineData 3 cubicOuterData (x/h)

theorem cubic_outer_spline_nodes (h : ℝ) (hh : 0<h) (j : ℤ) : cubicOuterSpline h ((j:ℝ)*h)=0 := by
  rw [cubicOuterSpline,mul_div_cancel_right₀ _ hh.ne',cubic_spline_node,cubic_outer_homogeneous]

theorem cubic_outer_spline_derivative (h : ℝ) (hh : 0<h) :
    deriv (cubicOuterSpline h) 0=(cubicOuterRoot-cubicOuterRoot⁻¹)/(2*h) ∧ deriv (cubicOuterSpline h) 0≠0 := by
  have hs := ((cubic_spline_raw_smooth cubicOuterData).differentiable (by norm_num) 0).hasDerivAt
  rw [cubic_spline_derivative_zero] at hs
  have hc : HasDerivAt (fun t : ℝ=>t/h) (1/h) 0 := (hasDerivAt_id (0:ℝ)).div_const h
  have hs' : HasDerivAt (splineData 3 cubicOuterData) ((cubicOuterData 1-cubicOuterData (-1))/2) ((fun t : ℝ=>t/h) 0) := by simpa using hs
  have he := hs'.comp 0 hc
  have h1 : deriv (cubicOuterSpline h) 0=(cubicOuterRoot-cubicOuterRoot⁻¹)/(2*h) := by
    convert he.deriv using 1
    norm_num [cubicOuterData]
    ring
  refine ⟨h1,?_⟩
  rw [h1]
  apply div_ne_zero _ (by positivity)
  intro heq
  have hroot : cubicOuterRoot=cubicOuterRoot⁻¹ := sub_eq_zero.mp heq
  have ha := congrArg abs hroot
  rw [abs_inv] at ha
  have hn := cubic_outer_root_properties.2
  have hmul : abs cubicOuterRoot * abs cubicOuterRoot=1 := by
    calc
      _ = (abs cubicOuterRoot)⁻¹ * abs cubicOuterRoot := congrArg (fun a=>a*abs cubicOuterRoot) ha
      _ = 1 := inv_mul_cancel₀ (by linarith)
  nlinarith

theorem cubic_outer_spline_shift (h : ℝ) (hh : 0<h) (x : ℝ) (j : ℤ) :
    cubicOuterSpline h (x+(j:ℝ)*h)=cubicOuterRoot^j*cubicOuterSpline h x := by
  unfold cubicOuterSpline splineData
  rw [show (x+(j:ℝ)*h)/h=x/h+(j:ℝ) by field_simp,
    ← (Equiv.addRight j).tsum_eq (fun k : ℤ=>cubicOuterData k*centeredSpline 3 (x/h+(j:ℝ)-(k:ℝ))),
    ← tsum_mul_left]
  congr 1
  funext k
  change cubicOuterData (k+j)*centeredSpline 3 (x/h+(j:ℝ)-((k+j:ℤ):ℝ))=
    cubicOuterRoot^j*(cubicOuterData k*centeredSpline 3 (x/h-(k:ℝ)))
  rw [Int.cast_add,show x/h+(j:ℝ)-((k:ℝ)+(j:ℝ))=x/h-(k:ℝ) by ring,cubicOuterData,
    zpow_add₀ cubic_outer_root_ne_zero,cubicOuterData]
  ring

/-- Math Workspace anchor: h-3fedf04df9b0894e
实际外根 r=−q⁻¹ 满足特征式且|r|>1，由任意整数 zpow 数据 c_j=r^j 与真实 B 平移合成 C² 分段三次样条；全节点值0，但在0导数 (r−r⁻¹)/(2h)≠0，且 s(x+jh)=r^j s(x)，函数不恒零并无界。 -/
theorem cubic_outer_spline_nonzero_unbounded (h : ℝ) (hh : 0<h) :
    CubicPiecewise h (cubicOuterSpline h) ∧ (∀ j : ℤ,cubicOuterSpline h ((j:ℝ)*h)=0) ∧
    cubicOuterSpline h≠0 ∧ ¬∃ M : ℝ,∀ x, |cubicOuterSpline h x|≤M := by
  have hp : CubicPiecewise h (cubicOuterSpline h) := by
    have hs : ContDiff ℝ 2 (cubicOuterSpline h) := (cubic_spline_raw_smooth _).comp (contDiff_id.div_const h)
    refine ⟨hs,?_⟩
    intro j
    obtain ⟨p,hp,he⟩ := spline_data_piece 3 (by norm_num) (j+2) cubicOuterData
    refine ⟨p.comp (C h⁻¹*X),?_,?_⟩
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hp ((natDegree_C_mul_le _ _).trans (by simp))).trans_eq (Nat.mul_one _))
    · intro x hx
      unfold cubicOuterSpline
      have h1 := (le_div_iff₀ hh).mpr hx.1
      have h2 := (div_le_iff₀ hh).mpr hx.2
      rw [he (x/h) (by push_cast; norm_num; linarith) (by push_cast; norm_num; linarith),
        Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      congr 1; ring
  have hne : cubicOuterSpline h≠0 := by
    intro he
    have hd := (cubic_outer_spline_derivative h hh).2
    rw [he] at hd
    exact hd (by simp)
  refine ⟨hp,cubic_outer_spline_nodes h hh,hne,?_⟩
  rintro ⟨M,hM⟩
  obtain ⟨x,hx⟩ : ∃ x,cubicOuterSpline h x≠0 := by
    by_contra! h
    exact hne (funext h)
  have ht := tendsto_pow_atTop_atTop_of_one_lt cubic_outer_root_properties.2
  have hr := (eventually_ge_atTop (M / |cubicOuterSpline h x| + 1) : ∀ᶠ z in atTop, M / |cubicOuterSpline h x| + 1≤z)
  have he := ht.eventually hr
  obtain ⟨n,hn⟩ := he.exists
  have hb := hM (x+((n:ℤ):ℝ)*h)
  rw [cubic_outer_spline_shift h hh,abs_mul,abs_zpow,zpow_natCast] at hb
  have hpos : 0 < abs (cubicOuterSpline h x) := abs_pos.mpr hx
  have hi' : M + |cubicOuterSpline h x| ≤ |cubicOuterRoot|^n * |cubicOuterSpline h x| := by
    have hmul := mul_le_mul_of_nonneg_right hn hpos.le
    rwa [add_mul,div_mul_cancel₀ _ hpos.ne',one_mul] at hmul
  linarith


theorem cubic_even_minimum (N : ℕ) (hN : 0<N) (he : Even N) :
    ∃ m : Fin N,cubicFourierEigenvalue N m.val=1/3 := by
  obtain ⟨k,hk⟩ := he
  have h : k<N := by omega
  exact ⟨⟨k,h⟩,(cubic_eigenvalue_min_iff N k hN h).mpr (by omega)⟩

theorem cubic_odd_strict_minimum (N : ℕ) (hN : 0<N) (ho : Odd N) (m : Fin N) :
    1/3<cubicFourierEigenvalue N m.val := by
  apply lt_of_le_of_ne (cubic_fourier_eigenvalue_bound N m.val).1
  intro he
  have hh := (cubic_eigenvalue_min_iff N m.val hN m.isLt).mp he.symm
  obtain ⟨k,hk⟩ := ho
  omega

theorem cubic_period_one (c : ℤ→ℝ) (hp : Function.Periodic c 1) (j : ℤ) : cubicA c j=c j := by
  have hh : c (j-1)=c j := by simpa using (hp (j-1)).symm
  rw [cubicA,hh,hp]
  ring

section FourierBasis
variable (N : ℕ) [NeZero N]

theorem cubic_mode_character (m : ZMod N) (j : ℤ) :
    cubicMode (cubicAngle N m.val) j = ZMod.stdAddChar (m*(j:ZMod N)) := by
  have he : m*(j:ZMod N)=(((m.val:ℤ)*j:ℤ):ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [he,ZMod.stdAddChar_coe]
  unfold cubicMode cubicAngle
  push_cast
  congr 1
  ring

def cubicFourierVector (m : ZMod N) (j : ZMod N) : ℂ :=
  cubicMode (cubicAngle N m.val) (j.val:ℤ)

theorem cubic_fourier_vector_character (m j : ZMod N) :
    cubicFourierVector N m j=ZMod.stdAddChar (m*j) := by
  rw [cubicFourierVector,cubic_mode_character]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem cubic_fourier_basis (x : ZMod N→ℂ) :
    ∃ a : ZMod N→ℂ, (∀ j,x j=∑ m,cubicFourierVector N m j*a m) ∧
      ∀ b : ZMod N→ℂ, (∀ j,x j=∑ m,cubicFourierVector N m j*b m) → b=a := by
  let d : (ZMod N→ℂ) ≃ₗ[ℂ] (ZMod N→ℂ) := ZMod.dft
  have hn : (N:ℂ)≠0 := by exact_mod_cast (NeZero.ne N)
  let a : ZMod N→ℂ := fun m=>(N:ℂ)⁻¹*d x m
  refine ⟨a,?_,?_⟩
  · intro j
    have he := congrFun (d.symm_apply_apply x).symm j
    change x j=ZMod.dft.symm (d x) j at he
    rw [ZMod.invDFT_apply] at he
    simp_rw [cubic_fourier_vector_character]
    rw [he,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [a]
    ring
  · intro b hb
    have he : x=d.symm (fun m=>(N:ℂ)*b m) := by
      funext j
      change x j=ZMod.dft.symm (fun m=>(N:ℂ)*b m) j
      rw [ZMod.invDFT_apply,smul_eq_mul,Finset.mul_sum,hb]
      apply Finset.sum_congr rfl
      intro m _
      rw [cubic_fourier_vector_character,smul_eq_mul]
      field_simp
    have hh := congrArg d he
    rw [d.apply_symm_apply] at hh
    funext m
    have hc := congrFun hh m
    change b m=(N:ℂ)⁻¹*d x m
    rw [hc,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

def cubicAFinite (c : ZMod N→ℂ) (j : ZMod N) : ℂ := (c (j-1)+4*c j+c (j+1))/6

/-- Math Workspace anchor: h-065d6518c3cd3961
任意 N≥1 的有限周期矩阵真实 Fourier 基对角化，特征值 a_m=(2+cos(2πm/N))/3 均∈[1/3,1]；偶周期精确最小值1/3，奇周期每值严格大于1/3；N=1、2 重合邻点仍保留双方。 -/
theorem cubic_fourier_vector_eigen (m j : ZMod N) :
    cubicAFinite N (cubicFourierVector N m) j=
      (cubicFourierEigenvalue N m.val:ℂ)*cubicFourierVector N m j := by
  have he := cubic_fourier_eigen (cubicAngle N m.val) (j.val:ℤ)
  unfold cubicAFourier at he
  simp_rw [cubic_mode_character N m] at he
  push_cast at he
  rw [ZMod.natCast_zmod_val] at he
  simpa only [cubicAFinite,cubic_fourier_vector_character,cubicFourierEigenvalue,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_cos] using he

end FourierBasis

theorem cubic_periodic_bounded (N : ℕ) (hN : 0<N) (c : ℤ→ℝ) (hp : Function.Periodic c (N:ℤ)) :
    ∃ M : ℝ,∀ j,|c j|≤M := by
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨∑ r : Fin N, |c (r.val:ℤ)|,?_⟩
  intro j
  let p := (Int.divModEquiv N) j
  have he : p.1*(N:ℤ)+(p.2.val:ℤ)=j := (Int.divModEquiv N).symm_apply_apply j
  have hc : c j=c (p.2.val:ℤ) := by
    rw [← he,add_comm]
    exact hp.int_mul p.1 _
  rw [hc]
  exact Finset.single_le_sum (fun r _=>abs_nonneg (c (r.val:ℤ))) (Finset.mem_univ p.2)

theorem cubic_periodic_solution_unique (N : ℕ) (hN : 0<N) (y c : ℤ→ℝ)
    (hy : Function.Periodic y (N:ℤ)) (hc : Function.Periodic c (N:ℤ))
    (hA : ∀ j,cubicA c j=y j) : c=cubicInverse y := by
  obtain ⟨M,hM⟩ := cubic_periodic_bounded N hN y hy
  obtain ⟨C,hC⟩ := cubic_periodic_bounded N hN c hc
  exact cubic_inverse_unique y c M C hM hC hA

theorem cubic_raw_piecewise (h : ℝ) (hh : 0<h) (c : ℤ→ℝ) :
    CubicPiecewise h (fun x=>splineData 3 c (x/h)) := by
  refine ⟨(cubic_spline_raw_smooth c).comp (contDiff_id.div_const h),?_⟩
  intro j
  obtain ⟨p,hp,he⟩ := spline_data_piece 3 (by norm_num) (j+2) c
  refine ⟨p.comp (C h⁻¹*X),?_,?_⟩
  · exact natDegree_comp_le.trans ((Nat.mul_le_mul hp ((natDegree_C_mul_le _ _).trans (by simp))).trans_eq (Nat.mul_one _))
  · intro x hx
    change splineData 3 c (x/h)=_
    have h1 := (le_div_iff₀ hh).mpr hx.1
    have h2 := (div_le_iff₀ hh).mpr hx.2
    rw [he (x/h) (by push_cast; norm_num; linarith) (by push_cast; norm_num; linarith),
      Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    congr 1
    ring

end
end MathLibrary.ApproximationTheory
