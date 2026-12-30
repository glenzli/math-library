import MathLibrary.ApproximationTheory.SmolyakMixedSeries
import MathLibrary.ApproximationTheory.SmolyakDyadicMode
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.SmolyakLayerBound
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open scoped BigOperators
noncomputable section

def yZeta (s:ℝ):ℝ:=∑' m:ℕ+,((m:ℕ):ℝ)^(-s)
def yLayer (s:ℝ)(l:ℕ)(k:ℤ):ℝ:=zW s k*‖xDelta l (xMode k)‖
def yB (s:ℝ)(l:ℕ):ℝ:=∑' k:ℤ,yLayer s l k
def yFilter (s:ℝ)(N:ℕ)(k:ℤ):ℝ:=if (N:ℤ)∣k ∧ k≠0 then zW s k else 0
def yMultiple (s:ℝ)(N:ℕ)(m:ℤ):ℝ:=if m=0 then 0 else zW s (m*(N:ℤ))
def yC (s:ℝ):ℝ:=max (1+2*yZeta s) ((2:ℝ)^(s+1)*yZeta s)

theorem y_zeta_summable {s:ℝ}(hs:1<s):Summable (fun m:ℕ+=>((m:ℕ):ℝ)^(-s)):=
  (Real.summable_nat_rpow.mpr (show -s< -1 by linarith)).comp_injective Subtype.val_injective

theorem y_zeta_nonneg (s:ℝ):0≤yZeta s:=by unfold yZeta;exact tsum_nonneg (fun _=>by positivity)

theorem y_delta_norm_le (l:ℕ)(k:ℤ):‖xDelta l (xMode k)‖≤1:=by
  cases l with
  | zero => rw [x_delta_zero,norm_one]
  | succ l =>
    by_cases h:k=0
    · rw [h,x_delta_zero_frequency,norm_zero];norm_num
    · rw [x_delta_unique h];split_ifs <;> simp

theorem y_layer_nonneg (s:ℝ)(l:ℕ)(k:ℤ):0≤yLayer s l k:=
  mul_nonneg (z_weight_nonneg s k) (norm_nonneg _)

theorem y_layer_le (s:ℝ)(l:ℕ)(k:ℤ):yLayer s l k≤zW s k:=
  (mul_le_mul_of_nonneg_left (y_delta_norm_le l k) (z_weight_nonneg s k)).trans_eq (mul_one _)

theorem y_layer_summable {s:ℝ}(hs:1<s)(l:ℕ):Summable (yLayer s l):=
  Summable.of_nonneg_of_le (y_layer_nonneg s l) (y_layer_le s l) (z_weight_summable hs)

theorem y_B_nonneg (s:ℝ)(l:ℕ):0≤yB s l:=tsum_nonneg (y_layer_nonneg s l)

theorem y_weight_pnat (s:ℝ)(m:ℕ+):zW s ((m:ℕ):ℤ)=(1+((m:ℕ):ℝ))^(-s):=by
  simp [zW]

theorem y_zero_exact {s:ℝ}(hs:1<s):
    yB s 0=1+2*(∑' m:ℕ+,(1+((m:ℕ):ℝ))^(-s)):=by
  have H:∀ k,yLayer s 0 k=zW s k:=by intro k;simp [yLayer,x_delta_zero]
  unfold yB
  simp_rw [H]
  have hE:Function.Even (zW s):=by intro k;simp [zW]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hE (z_weight_summable hs),two_nsmul]
  simp only [y_weight_pnat]
  simp [zW]
  ring

theorem y_zero_bound {s:ℝ}(hs:1<s):yB s 0≤1+2*yZeta s:=by
  rw [y_zero_exact hs]
  have Hle:∀ m:ℕ+,(1+((m:ℕ):ℝ))^(-s)≤((m:ℕ):ℝ)^(-s):=by
    intro m
    exact Real.rpow_le_rpow_of_nonpos (show 0<((m:ℕ):ℝ) by exact_mod_cast m.property) (by linarith) (by linarith)
  have hS:Summable (fun m:ℕ+=>(1+((m:ℕ):ℝ))^(-s)):=
    Summable.of_nonneg_of_le (fun _=>by positivity) Hle (y_zeta_summable hs)
  have H:=hS.tsum_le_tsum Hle (y_zeta_summable hs)
  unfold yZeta
  linarith

theorem y_succ_support (s:ℝ)(l:ℕ)(k:ℤ):yLayer s (l+1) k≤yFilter s (2^l) k:=by
  by_cases hk:k=0
  · subst k
    simp [yLayer,yFilter,x_delta_zero_frequency]
  · rw [yLayer,x_delta_unique hk]
    by_cases h:l=xV k
    · have hd:((2^l:ℕ):ℤ)∣k:=(x_dvd_valuation hk l).mpr h.le
      rw [if_pos h,norm_neg,norm_one,mul_one,yFilter,if_pos ⟨hd,hk⟩]
    · rw [if_neg h,norm_zero,mul_zero]
      unfold yFilter
      split_ifs <;> simp [z_weight_nonneg]

theorem y_filter_summable {s:ℝ}(hs:1<s)(N:ℕ):Summable (yFilter s N):=by
  apply Summable.of_nonneg_of_le _ _ (z_weight_summable hs)
  · intro k;unfold yFilter;split_ifs <;> simp [z_weight_nonneg]
  · intro k;unfold yFilter;split_ifs <;> simp [z_weight_nonneg]

theorem y_multiple_summable {s:ℝ}(hs:1<s){N:ℕ}(hN:0<N):Summable (yMultiple s N):=by
  have H:Summable (fun m:ℤ=>zW s (m*(N:ℤ))) :=
    (z_weight_summable hs).comp_injective (fun x y h=>mul_right_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') h)
  apply Summable.of_nonneg_of_le _ _ H
  · intro m;unfold yMultiple;split_ifs <;> simp [z_weight_nonneg]
  · intro m;unfold yMultiple;split_ifs <;> simp [z_weight_nonneg]

theorem y_filter_reindex (s:ℝ){N:ℕ}(hN:0<N):
    (∑' k:ℤ,yFilter s N k)=∑' m:ℤ,yMultiple s N m:=by
  classical
  let F:ℤ→ℝ:=fun k=>if k=0 then 0 else zW s k
  have hsub:(∑' k:{k:ℤ // (N:ℤ)∣k},F k.val)=∑' k:ℤ,yFilter s N k:=by
    refine (tsum_subtype {k:ℤ | (N:ℤ)∣k} F).trans ?_
    apply tsum_congr
    intro k
    by_cases hd:(N:ℤ)∣k <;> by_cases hk:k=0 <;> simp [F,yFilter,hd,hk]
  rw [←hsub,←(qMultipleEquiv N hN).tsum_eq]
  apply tsum_congr
  intro m
  change F (m*(N:ℤ))=yMultiple s N m
  simp [F,yMultiple,mul_eq_zero,hN.ne']

theorem y_multiple_pnat (s:ℝ){N:ℕ}(_hN:0<N)(m:ℕ+):
    yMultiple s N ((m:ℕ):ℤ)=(1+(N:ℝ)*((m:ℕ):ℝ))^(-s):=by
  have hm:((m:ℕ):ℤ)≠0:=by exact_mod_cast m.property.ne'
  rw [yMultiple,if_neg hm,zW,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.cast_mul,mul_comm ((m:ℕ):ℝ) (N:ℝ)]

theorem y_multiple_total {s:ℝ}(hs:1<s){N:ℕ}(hN:0<N):
    (∑' m:ℤ,yMultiple s N m)=2*∑' m:ℕ+,(1+(N:ℝ)*((m:ℕ):ℝ))^(-s):=by
  have hE:Function.Even (yMultiple s N):=by
    intro m
    simp [yMultiple,zW,Int.natAbs_mul]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hE (y_multiple_summable hs hN),two_nsmul]
  have hzero:yMultiple s N 0=0:=by simp [yMultiple]
  rw [hzero,zero_add]
  simp_rw [y_multiple_pnat s hN]
  ring

theorem y_succ_first {s:ℝ}(hs:1<s)(l:ℕ):
    yB s (l+1)≤2*∑' m:ℕ+,(1+((2^l:ℕ):ℝ)*((m:ℕ):ℝ))^(-s):=by
  unfold yB
  calc
    _≤∑' k:ℤ,yFilter s (2^l) k:=(y_layer_summable hs _).tsum_le_tsum (y_succ_support s l) (y_filter_summable hs _)
    _=_:=by rw [y_filter_reindex s (by positivity:0<(2^l:ℕ)),y_multiple_total hs (by positivity)]

theorem y_pos_tail_bound {s:ℝ}(hs:1<s){N:ℕ}(hN:0<N):
    (∑' m:ℕ+,(1+(N:ℝ)*((m:ℕ):ℝ))^(-s))≤(N:ℝ)^(-s)*yZeta s:=by
  have hS:Summable (fun m:ℕ+=> (N:ℝ)^(-s)*((m:ℕ):ℝ)^(-s)):=(y_zeta_summable hs).mul_left _
  have H:∀ m:ℕ+,(1+(N:ℝ)*((m:ℕ):ℝ))^(-s)≤(N:ℝ)^(-s)*((m:ℕ):ℝ)^(-s):=by
    have hNr:0<(N:ℝ):=Nat.cast_pos.mpr hN
    intro m
    have hm:0<((m:ℕ):ℝ):=by exact_mod_cast m.property
    rw [←Real.mul_rpow hNr.le hm.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hNr hm) (by linarith) (by linarith)
  have hF:Summable (fun m:ℕ+=>(1+(N:ℝ)*((m:ℕ):ℝ))^(-s)):=
    Summable.of_nonneg_of_le (fun _=>by positivity) H hS
  unfold yZeta
  rw [←tsum_mul_left]
  exact hF.tsum_le_tsum H hS

theorem y_dyadic_factor (s:ℝ)(l:ℕ):
    2*((((2^l:ℕ):ℝ))^(-s))=(2:ℝ)^(s+1)*(2:ℝ)^(-s*((l+1:ℕ):ℝ)):=by
  have he:(((2^l:ℕ):ℝ))^(-s)=(2:ℝ)^((l:ℝ)*(-s)):=by
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
  rw [he,←Real.rpow_add (by norm_num:0<(2:ℝ))]
  have h:s+1+-s*((l+1:ℕ):ℝ)=1+(l:ℝ)*(-s):=by push_cast;ring
  rw [h,Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_one]

theorem y_succ_bound {s:ℝ}(hs:1<s)(l:ℕ):
    yB s (l+1)≤(2:ℝ)^(s+1)*yZeta s*(2:ℝ)^(-s*((l+1:ℕ):ℝ)):=by
  calc
    _≤2*(∑' m:ℕ+,(1+((2^l:ℕ):ℝ)*((m:ℕ):ℝ))^(-s)):=y_succ_first hs l
    _≤2*((((2^l:ℕ):ℝ))^(-s)*yZeta s):=mul_le_mul_of_nonneg_left (y_pos_tail_bound hs (by positivity)) (by norm_num)
    _=2*((((2^l:ℕ):ℝ))^(-s))*yZeta s:=by ring
    _=_:=by rw [y_dyadic_factor];ring

theorem y_uniform_layer {s:ℝ}(hs:1<s)(l:ℕ):
    yB s l≤yC s*(2:ℝ)^(-s*(l:ℝ)):=by
  cases l with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one]
    exact (y_zero_bound hs).trans (le_max_left _ _)
  | succ l =>
    exact (y_succ_bound hs l).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _))

/-- Math Workspace anchor: h-909fd87ab2edc83b
真实逐层 b_l=∑_k(1+|k|)^(−s)|Δ_l e_k|，零层精确 1+2∑_{k≥1}(1+k)^−s≤1+2ζ(s)，正层精确支撑被非零 2^(l−1) 整数倍包含，严格重索引的双边和与原上界 2^(s+1)ζ(s)2^(−s l)，并给统一 C_s 指数控制。 -/
theorem y_layer_bounds {s:ℝ}(hs:1<s):
    (∀ l,Summable (yLayer s l)) ∧
    yB s 0=1+2*(∑' m:ℕ+,(1+((m:ℕ):ℝ))^(-s)) ∧ yB s 0≤1+2*yZeta s ∧
    (∀ l,yB s (l+1)≤2*∑' m:ℕ+,(1+((2^l:ℕ):ℝ)*((m:ℕ):ℝ))^(-s)) ∧
    (∀ l,yB s (l+1)≤(2:ℝ)^(s+1)*yZeta s*(2:ℝ)^(-s*((l+1:ℕ):ℝ))) ∧
    (∀ l,yB s l≤yC s*(2:ℝ)^(-s*(l:ℝ))):=
  ⟨y_layer_summable hs,y_zero_exact hs,y_zero_bound hs,y_succ_first hs,y_succ_bound hs,y_uniform_layer hs⟩

end
end MathLibrary.ApproximationTheory.SmolyakLayerBound
