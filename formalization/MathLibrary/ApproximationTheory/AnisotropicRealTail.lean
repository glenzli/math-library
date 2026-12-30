import MathLibrary.ApproximationTheory.SmolyakRate
import Mathlib.Algebra.Order.Floor.Semiring

namespace MathLibrary.ApproximationTheory.AnisotropicRealTail
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakRate
open Set Function
open scoped BigOperators Classical
noncomputable section

def kKernel (m:ℕ)(s:ℝ)(n:ℕ):ℝ:=(oCount m n:ℝ)*mDecay s n
def kH (m:ℕ)(s T:ℝ):ℝ:=∑' n:{n:ℕ // T<(n:ℝ)},kKernel m s n
def kTotal (m:ℕ)(s:ℝ):ℝ:=∑' n:ℕ,kKernel m s n
def kPosConstant (m:ℕ)(s:ℝ):ℝ:=
  (m:ℝ)^(m-1)/((m-1).factorial:ℝ)*(2:ℝ)^s*(∑' j:{j:ℕ // 0<j},pTerm m s j)
def kConstant (m:ℕ)(s:ℝ):ℝ:=1+kTotal m s+kPosConstant m s

theorem k_kernel_nonneg (m:ℕ)(s:ℝ)(n:ℕ):0≤kKernel m s n:=
  mul_nonneg (by positivity) (m_decay_nonneg s n)

theorem k_kernel_summable {m:ℕ}{s:ℝ}(hm:0<m)(hs:1<s):Summable (kKernel m s):=by
  apply Summable.of_nonneg_of_le (k_kernel_nonneg m s) _ ((p_term_summable m hs).mul_left (pFactor m 0 s))
  intro n
  simpa only [kKernel,Nat.zero_add] using p_shift_bound hm 0 n s

theorem k_tail_summable {m:ℕ}{s:ℝ}(hm:0<m)(hs:1<s)(T:ℝ):
    Summable (fun n:{n:ℕ // T<(n:ℝ)}=>kKernel m s n):=
  (k_kernel_summable hm hs).subtype _

theorem k_tail_nonneg (m:ℕ)(s T:ℝ):0≤kH m s T:=
  tsum_nonneg (fun n=>k_kernel_nonneg m s n)

theorem k_total_nonneg (m:ℕ)(s:ℝ):0≤kTotal m s:=
  tsum_nonneg (k_kernel_nonneg m s)

theorem k_pos_constant_nonneg (m:ℕ)(s:ℝ):0≤kPosConstant m s:=by
  unfold kPosConstant
  exact mul_nonneg (by positivity) (tsum_nonneg fun j=>p_term_nonneg m s j)

theorem k_constant_pos (m:ℕ)(s:ℝ):0<kConstant m s:=by
  unfold kConstant
  linarith [k_total_nonneg m s,k_pos_constant_nonneg m s]

theorem k_negative_threshold (m:ℕ)(s T:ℝ)(hT:T<0):kH m s T=kTotal m s:=by
  let e:{n:ℕ // T<(n:ℝ)}≃ℕ:=Equiv.subtypeUnivEquiv (fun n=>hT.trans_le (Nat.cast_nonneg n))
  exact e.tsum_eq (kKernel m s)

theorem k_nonnegative_threshold (m:ℕ)(s T:ℝ)(hT:0≤T):kH m s T=oTail m ⌊T⌋₊ s:=by
  let e:{n:ℕ // T<(n:ℝ)}≃{n:ℕ // ⌊T⌋₊<n}:=
    Equiv.subtypeEquivRight (fun _=>(Nat.floor_lt hT).symm)
  exact e.tsum_eq (fun n:{n:ℕ // ⌊T⌋₊<n}=>kKernel m s n)

theorem k_floor_polynomial {m:ℕ}(hm:0<m){T:ℝ}(hT:0≤T):
    ((⌊T⌋₊+m:ℕ):ℝ)^(m-1)≤(m:ℝ)^(m-1)*(1+T)^(m-1):=by
  have hm1:1≤(m:ℝ):=by exact_mod_cast hm
  have hfloor:((⌊T⌋₊:ℕ):ℝ)≤T:=Nat.floor_le hT
  have hmul:=mul_le_mul_of_nonneg_right hm1 hT
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith

theorem k_floor_decay {s:ℝ}(hs:1<s)(T:ℝ):
    mDecay s ⌊T⌋₊≤(2:ℝ)^s*(2:ℝ)^(-s*T):=by
  unfold mDecay
  rw [←Real.rpow_add (by norm_num:0<(2:ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h:=Nat.lt_floor_add_one T
  have h' := mul_le_mul_of_nonneg_left h.le (show 0≤s by linarith)
  nlinarith

theorem k_positive_bound {m:ℕ}{s T:ℝ}(hm:0<m)(hs:1<s)(hT:0≤T):
    kH m s T≤kPosConstant m s*(1+T)^(m-1)*(2:ℝ)^(-s*T):=by
  rw [k_nonnegative_threshold m s T hT]
  have hpol:=div_le_div_of_nonneg_right (k_floor_polynomial hm hT)
    (show 0≤((m-1).factorial:ℝ) by positivity)
  have hfac:pFactor m ⌊T⌋₊ s≤
      ((m:ℝ)^(m-1)*(1+T)^(m-1)/((m-1).factorial:ℝ))*
        ((2:ℝ)^s*(2:ℝ)^(-s*T)):=by
    unfold pFactor
    exact mul_le_mul hpol (k_floor_decay hs T) (m_decay_nonneg _ _) (by positivity)
  calc
    _≤pFactor m ⌊T⌋₊ s*(∑' j:{j:ℕ // 0<j},pTerm m s j):=p_tail_est hm hs
    _≤(((m:ℝ)^(m-1)*(1+T)^(m-1)/((m-1).factorial:ℝ))*
        ((2:ℝ)^s*(2:ℝ)^(-s*T)))*(∑' j:{j:ℕ // 0<j},pTerm m s j):=
      mul_le_mul_of_nonneg_right hfac (tsum_nonneg fun j:{j:ℕ // 0<j}=>p_term_nonneg m s j)
    _=_:=by unfold kPosConstant;ring

theorem k_threshold_bound {m:ℕ}{s:ℝ}(hm:0<m)(hs:1<s)(T:ℝ):
    kH m s T≤kConstant m s*(1+max T 0)^(m-1)*(2:ℝ)^(-s*max T 0):=by
  by_cases hT:0≤T
  · rw [max_eq_left hT]
    have hc:kPosConstant m s≤kConstant m s:=by
      unfold kConstant
      linarith [k_total_nonneg m s]
    exact (k_positive_bound hm hs hT).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  · have hT':T<0:=lt_of_not_ge hT
    rw [max_eq_right hT'.le,k_negative_threshold m s T hT']
    simp only [add_zero,one_pow,mul_one,mul_zero,Real.rpow_zero]
    unfold kConstant
    linarith [k_pos_constant_nonneg m s]

/-- Math Workspace anchor: h-190145d5c8818e6b
真实实阈值尾 H(T)=Σ_{n∈ℕ,n>T} binom(n+m−1,m−1)2^(−sn)，任意 m≥1,s>1 绝对可和；T<0 精确等于全级数，T≥0 精确等于整数阈值⌊T⌋尾，证明仅依 m,s 的显式正 C，使 H(T)≤C(1+max(T,0))^(m−1)2^(−s max(T,0)) 对一切实 T 成立。 -/
theorem k_real_threshold {m:ℕ}{s:ℝ}(hm:0<m)(hs:1<s):
    (∀ T:ℝ,Summable (fun n:{n:ℕ // T<(n:ℝ)}=>kKernel m s n)) ∧
    (∀ T:ℝ,0≤T→kH m s T=oTail m ⌊T⌋₊ s) ∧
    (∀ T:ℝ,T<0→kH m s T=kTotal m s) ∧
    Summable (kKernel m s) ∧
    (0<kConstant m s ∧ ∀ T:ℝ,
      kH m s T≤kConstant m s*(1+max T 0)^(m-1)*(2:ℝ)^(-s*max T 0)):=
  ⟨k_tail_summable hm hs,k_nonnegative_threshold m s,k_negative_threshold m s,
    k_kernel_summable hm hs,k_constant_pos m s,k_threshold_bound hm hs⟩

end
end MathLibrary.ApproximationTheory.AnisotropicRealTail
