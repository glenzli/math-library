import MathLibrary.ApproximationTheory.StripJointMinimax
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripRateThreshold
open MathLibrary.ApproximationTheory.StripMinimaxNoise
open MathLibrary.ApproximationTheory.StripSamplingMinimax
open MathLibrary.ApproximationTheory.StripTruncationBound
open MathLibrary.ApproximationTheory.StripJointMinimax
open scoped ENNReal
noncomputable section

def wNoise (M δ:ℝ):ℝ:=yRate M δ 2 1
def wSample (M N:ℝ):ℝ:=M*Real.exp (-N/2)
def wFirstHalf (M δ:ℝ):ℕ:=max 1 ⌈Real.log (M/δ)/2⌉₊
def wFirstN (M δ:ℝ):ℕ:=2*wFirstHalf M δ

theorem w_theta:yTheta 2 1=1/2:=by norm_num [yTheta]

theorem w_noise_sqrt {M δ:ℝ}(hM:0≤M)(hδ:0≤δ):wNoise M δ=Real.sqrt (M*δ):=by
  rw [wNoise,yRate,w_theta,show (1:ℝ)-1/2=1/2 by norm_num,Real.sqrt_eq_rpow,Real.mul_rpow hM hδ]

theorem w_noise_log {M δ:ℝ}(hM:0<M)(hδ:0<δ):
    wNoise M δ=M*Real.exp (-(Real.log (M/δ))/2):=by
  rw [wNoise,y_rate_identity hM hδ (by norm_num:0<(2:ℝ)),yL,show -(2-1:ℝ)*(2⁻¹*Real.log (M/δ))=-(Real.log (M/δ))/2 by ring]

theorem w_sampling_eq (M:ℝ)(m:ℕ):
    zRate M 2 1 m=M*Real.exp (-(m:ℝ)) ∧ zRate M 2 1 m=wSample M (2*(m:ℝ)):=by
  rw [zRate,show (2:ℝ)-1=1 by norm_num,mul_one]
  constructor
  · rfl
  · unfold wSample
    rw [show -(2*(m:ℝ))/2=-(m:ℝ) by ring]

theorem w_equal_threshold {M δ:ℝ}(hM:0<M)(hδ:0<δ)(N:ℝ):
    wSample M N=wNoise M δ ↔ N=Real.log (M/δ):=by
  rw [wNoise,wSample,show yRate M δ 2 1=M*Real.exp (-(Real.log (M/δ))/2) from w_noise_log hM hδ]
  constructor
  · intro H
    have H':=Real.exp_injective (mul_left_cancel₀ hM.ne' H)
    linarith
  · intro H
    rw [H]

theorem w_sampling_threshold {M δ:ℝ}(hM:0<M)(hδ:0<δ)(N:ℝ):
    wSample M N≤wNoise M δ ↔ Real.log (M/δ)≤N:=by
  rw [wSample,w_noise_log hM hδ]
  constructor
  · intro H
    have h:=Real.exp_le_exp.mp (le_of_mul_le_mul_left H hM)
    linarith
  · intro H
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM.le

theorem w_first_positive_even {M δ:ℝ}(hM:0<M)(hδ:0<δ):
    0<wFirstHalf M δ ∧ wFirstN M δ=2*wFirstHalf M δ ∧
    wSample M (wFirstN M δ)≤wNoise M δ ∧
    ∀ m:ℕ,0<m→wSample M (2*(m:ℝ))≤wNoise M δ→wFirstN M δ≤2*m:=by
  have hp:0<wFirstHalf M δ:=(by norm_num:0<1).trans_le (le_max_left _ _)
  have hc:Real.log (M/δ)/2≤(wFirstHalf M δ:ℝ):=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.log (M/δ)/2⌉₊)
  refine ⟨hp,rfl,(w_sampling_threshold hM hδ _).mpr ?_,?_⟩
  · unfold wFirstN
    push_cast
    linarith
  · intro m hm h
    have H:= (w_sampling_threshold hM hδ _).mp h
    have hf:⌈Real.log (M/δ)/2⌉₊≤m:=(Nat.ceil_le).mpr (by linarith)
    unfold wFirstN wFirstHalf
    exact Nat.mul_le_mul_left 2 (max_le (by omega) hf)

theorem w_example_log {M:ℝ}(hM:0<M):
    Real.log (M/(M*Real.exp (-10)))=10:=by
  rw [show M/(M*Real.exp (-10))=Real.exp 10 by
    rw [Real.exp_neg]
    field_simp [hM.ne',Real.exp_ne_zero _],Real.log_exp]

theorem w_example_rates {M:ℝ}(hM:0<M):
    wFirstN M (M*Real.exp (-10))=10 ∧
    wNoise M (M*Real.exp (-10))=M*Real.exp (-5) ∧
    wSample M 10=M*Real.exp (-5) ∧ wSample M 40=M*Real.exp (-20) ∧
    wSample M 40<wNoise M (M*Real.exp (-10)):=by
  have hδ:0<M*Real.exp (-10):=by positivity
  have hlog:=w_example_log hM
  have hn:wNoise M (M*Real.exp (-10))=M*Real.exp (-5):=by
    rw [w_noise_log hM hδ,hlog]
    norm_num
  have hs10:wSample M 10=M*Real.exp (-5):=by norm_num [wSample]
  have hs40:wSample M 40=M*Real.exp (-20):=by norm_num [wSample]
  refine ⟨?_,hn,hs10,hs40,?_⟩
  · simp only [wFirstN,wFirstHalf,hlog,show (10:ℝ)/2=5 by norm_num,Nat.ceil_ofNat]
    norm_num
  · rw [hs40,hn]
    apply mul_lt_mul_of_pos_left _ hM
    exact Real.exp_lt_exp.mpr (by norm_num)

/-- Math Workspace anchor: h-5bd2c0b7ed1de066
a=2,b=1 时 θ=1/2，真实噪声率 √(Mδ)，采样率 M exp(−N/2)；0<δ≤M 时相等阈值 iff N=log(M/δ)，最小正偶数阈值显式给出并证明最小性。δ=M exp(−10) 时阈值 N=10，N=40 的采样率降为 M exp(−20)，噪声率 M exp(−5) 不变。 -/
theorem w_example_minimax {M:ℝ}(hM:0<M){m:ℕ}(hm:5≤m):
    uJoint M (M*Real.exp (-10)) 2 1 m=M*Real.exp (-5) ∧
    ENNReal.ofReal (Real.exp (-1)*(M*Real.exp (-5)))≤yMinimax M 2 1 (M*Real.exp (-10)) (2*m) ∧
    yMinimax M 2 1 (M*Real.exp (-10)) (2*m)≤ENNReal.ofReal (2*vC 2 1*(M*Real.exp (-5))):=by
  have hδ:0<M*Real.exp (-10):=by positivity
  have hδM:M*Real.exp (-10)≤M:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by norm_num:-(10:ℝ)≤0)) hM.le
  have hm':0<m:=by omega
  have hN:yRate M (M*Real.exp (-10)) 2 1=M*Real.exp (-5):=(w_example_rates hM).2.1
  have hZ:zRate M 2 1 m≤M*Real.exp (-5):=by
    rw [(w_sampling_eq M m).1]
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply Real.exp_le_exp.mpr
    have : (5:ℝ)≤m:=by exact_mod_cast hm
    linarith
  have hJ:uJoint M (M*Real.exp (-10)) 2 1 m=M*Real.exp (-5):=by rw [uJoint,hN,max_eq_left hZ]
  refine ⟨hJ,?_⟩
  have H:=u_joint_minimax hM hδ.le hδM (by norm_num:0<(1:ℝ)) (by norm_num:(1:ℝ)<2) hm'
  rw [hJ] at H
  norm_num only [show (2:ℝ)-1=1 by norm_num] at H
  exact H

end
end MathLibrary.ApproximationTheory.StripRateThreshold
