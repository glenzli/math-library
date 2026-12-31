import MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

namespace MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open Set Function
open scoped BigOperators Classical
noncomputable section

def nTermConst (d:ℕ):ℝ:=(2:ℝ)^(d-1)*(d:ℝ)^(d-1)*(2:ℝ)^(d-1)
def nC (d:ℕ):ℝ:=(d:ℝ)*nTermConst d

theorem n_term_const_pos {d:ℕ}(hd:0<d):0<nTermConst d:=by
  have H:0<(d:ℝ):=Nat.cast_pos.mpr hd
  unfold nTermConst
  positivity

theorem n_C_pos {d:ℕ}(hd:0<d):0<nC d:=by
  exact mul_pos (Nat.cast_pos.mpr hd) (n_term_const_pos hd)

theorem n_half_shift {t k:ℕ}(hk:k≤t):
    (1/2:ℝ)^(t-k)=(2:ℝ)^k*(1/2:ℝ)^t:=by
  symm
  calc
    _=(2:ℝ)^k*((1/2:ℝ)^k*(1/2:ℝ)^(t-k)):=by rw [←pow_add,Nat.add_sub_of_le hk]
    _=_:=by rw [←mul_assoc,←mul_pow];norm_num

theorem n_choose_bound {d t k:ℕ}(hd:0<d):
    ((t-k+d-1).choose (d-1):ℝ)≤(d:ℝ)^(d-1)*(1+(t:ℝ))^(d-1):=by
  have H:t≤d*t:=by simpa using Nat.mul_le_mul_right t (show 1≤d by omega)
  have hN:t-k+d-1≤d*(t+1):=by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hchoose:(t-k+d-1).choose (d-1)≤(d*(t+1))^(d-1):=
    (Nat.choose_le_pow (t-k+d-1) (d-1)).trans (Nat.pow_le_pow_left hN _)
  have H':((t-k+d-1).choose (d-1):ℝ)≤((d:ℝ)*((t:ℝ)+1))^(d-1):=by exact_mod_cast hchoose
  simpa only [mul_pow,add_comm (t:ℝ) 1] using H'

theorem n_term_bound {d t k:ℕ}(hd:0<d)(hkt:k≤t)(hkd:k≤d-1):
    |mTerm d t k|≤nTermConst d*(1+(t:ℝ))^(d-1)*(1/2:ℝ)^t:=by
  have h1:((d-1).choose k:ℝ)≤(2:ℝ)^(d-1):=by exact_mod_cast Nat.choose_le_two_pow (d-1) k
  have h2:=n_choose_bound (t:=t) (k:=k) hd
  have h3:(1/2:ℝ)^(t-k)≤(2:ℝ)^(d-1)*(1/2:ℝ)^t:=by
    rw [n_half_shift hkt]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkd) (by positivity)
  have ha1:0≤((d-1).choose k:ℝ):=Nat.cast_nonneg _
  have ha2:0≤((t-k+d-1).choose (d-1):ℝ):=Nat.cast_nonneg _
  calc
    _=((d-1).choose k:ℝ)*((t-k+d-1).choose (d-1):ℝ)*(1/2:ℝ)^(t-k):=by
      simp only [mTerm,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg ha1,
        abs_of_nonneg ha2,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
    _≤((2:ℝ)^(d-1)*((d:ℝ)^(d-1)*(1+(t:ℝ))^(d-1)))*((2:ℝ)^(d-1)*(1/2:ℝ)^t):=
      mul_le_mul (mul_le_mul h1 h2 ha2 (by positivity)) h3 (by positivity) (by positivity)
    _=_:=by unfold nTermConst;ring

theorem n_coeff_bound {d:ℕ}(hd:0<d)(t:ℕ):
    |kCoeff d t|≤nC d*(1+(t:ℝ))^(d-1)*(1/2:ℝ)^t:=by
  let A:=nTermConst d*(1+(t:ℝ))^(d-1)*(1/2:ℝ)^t
  have hA:0≤A:=by unfold A;have H:=n_term_const_pos hd;positivity
  rw [m_finite_formula hd t]
  calc
    _≤∑ k∈Finset.range (min t (d-1)+1),|mTerm d t k|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _∈Finset.range (min t (d-1)+1),A:=by
      apply Finset.sum_le_sum
      intro k hk
      have H:k<min t (d-1)+1:=Finset.mem_range.mp hk
      exact n_term_bound hd (by omega) (by omega)
    _=(((min t (d-1)+1:ℕ):ℝ))*A:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _≤(d:ℝ)*A:=mul_le_mul_of_nonneg_right (by exact_mod_cast (show min t (d-1)+1≤d by omega)) hA
    _=_:=by unfold nC A;ring

theorem n_geo_poly (k:ℕ):Summable (fun t:ℕ=>(1+(t:ℝ))^k*(1/2:ℝ)^t):=by
  have H:=summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_eq_abs];norm_num:‖(1/2:ℝ)‖<1)
  have H':Summable (fun t:ℕ=>((t+1:ℕ):ℝ)^k*(1/2:ℝ)^(t+1)):=
    H.comp_injective (i:=fun t:ℕ=>t+1) (by intro a b h;change a+1=b+1 at h;omega)
  apply (H'.mul_right (2:ℝ)).congr
  intro t
  rw [Nat.cast_succ,pow_succ,add_comm (t:ℝ) 1]
  ring

theorem n_coeff_abs_summable {d:ℕ}(hd:0<d):Summable (fun t:ℕ=>|kCoeff d t|):=by
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (n_coeff_bound hd)
  apply ((n_geo_poly (d-1)).mul_left (nC d)).congr
  intro t
  ring

theorem n_square_bound {d:ℕ}(hd:0<d)(t:ℕ):
    (2:ℝ)^t*kCoeff d t^2≤nC d^2*(1+(t:ℝ))^((d-1)*2)*(1/2:ℝ)^t:=by
  have H:=pow_le_pow_left₀ (abs_nonneg (kCoeff d t)) (n_coeff_bound hd t) 2
  rw [sq_abs] at H
  have hdec:(2:ℝ)^t*((1/2:ℝ)^t)^2=(1/2:ℝ)^t:=by
    rw [pow_two,←mul_assoc,←mul_pow]
    norm_num
  calc
    _≤(2:ℝ)^t*(nC d*(1+(t:ℝ))^(d-1)*(1/2:ℝ)^t)^2:=
      mul_le_mul_of_nonneg_left H (by positivity)
    _=nC d^2*(1+(t:ℝ))^((d-1)*2)*((2:ℝ)^t*((1/2:ℝ)^t)^2):=by rw [pow_mul];ring
    _=_:=by rw [hdec]

theorem n_square_summable {d:ℕ}(hd:0<d):Summable (fun t:ℕ=>(2:ℝ)^t*kCoeff d t^2):=by
  apply Summable.of_nonneg_of_le (fun _=>by positivity) (n_square_bound hd)
  apply ((n_geo_poly ((d-1)*2)).mul_left (nC d^2)).congr
  intro t
  ring

/-- Math Workspace anchor: h-be56815e506a3f3d
真实kCoeff d t的有限二项式系数，固定d>0，各项binom(d−1,k)≤2^(d−1)，内binom(t−k+d−1,d−1)≤d^(d−1)(1+t)^(d−1)，2^k≤2^(d−1)，至多d项；显式正常数C_d，原真实|c_dt|≤C_d(1+t)^(d−1)2^(−t)；真实Σ|c|与Σ2^t c²都Summable。 -/
theorem n_decay_complete {d:ℕ}(hd:0<d):
    0<nC d ∧
    (∀ t k:ℕ,k≤t→k≤d-1→|mTerm d t k|≤nTermConst d*(1+(t:ℝ))^(d-1)*(1/2:ℝ)^t) ∧
    (∀ t:ℕ,|kCoeff d t|≤nC d*(1+(t:ℝ))^(d-1)*(1/2:ℝ)^t) ∧
    Summable (fun t:ℕ=>|kCoeff d t|) ∧
    (∀ t:ℕ,(2:ℝ)^t*kCoeff d t^2≤nC d^2*(1+(t:ℝ))^((d-1)*2)*(1/2:ℝ)^t) ∧
    Summable (fun t:ℕ=>(2:ℝ)^t*kCoeff d t^2):=
  ⟨n_C_pos hd,fun _ _ ht hk=>n_term_bound hd ht hk,n_coeff_bound hd,n_coeff_abs_summable hd,
    n_square_bound hd,n_square_summable hd⟩

/-- Math Workspace anchor: h-cae4ade5186e8458
完整配答2：真实最小层点权重、真实归一有限累积权重c_{d,t}、V^d的系数累计和与实际形式C_d(z)=(1−z)^(d−1)/(1−z/2)^d，有限二项式卷积和、真实指数衰减与可和性。 -/
theorem n_ex2 {d:ℕ}(hd:0<d):
    (∀ (L:ℕ) (j:Fin d→ℕ) (x:Fin d→ℝ),(∀ i,x i∈rH (j i))→mLevel j≤L→
      bWeight L x=(1/2:ℝ)^(mLevel j)*kCoeff d (L-mLevel j)) ∧
    (∀ (j l:Fin d→ℕ) (x:Fin d→ℝ),(∀ i,x i∈rH (j i))→
      (x∈mGrid l↔∀ i,j i≤l i)) ∧
    (∀ t:ℕ,kCoeff d t=∑ n∈Finset.range (t+1),PowerSeries.coeff n (gSeries^d)) ∧
    (∀ t:ℕ,PowerSeries.coeff t (mCSeries d)=kCoeff d t) ∧
    mCSeries d=gSeries^d*(1-PowerSeries.X)⁻¹ ∧
    mCSeries d=(1-PowerSeries.X)^(d-1)*(gDen⁻¹)^d ∧
    (∀ t:ℕ,kCoeff d t=∑ k∈Finset.range (min t (d-1)+1),
      (-1:ℝ)^k*((d-1).choose k:ℝ)*((t-k+d-1).choose (d-1):ℝ)*(1/2:ℝ)^(t-k)) ∧
    0<nC d ∧ (∀ t:ℕ,|kCoeff d t|≤nC d*(1+(t:ℝ))^(d-1)*(1/2:ℝ)^t) ∧
    Summable (fun t:ℕ=>|kCoeff d t|) ∧ Summable (fun t:ℕ=>(2:ℝ)^t*kCoeff d t^2):=
  ⟨fun _ _ _ hx hj=>k_actual_weight hx hj,fun _ l _ hx=>k_tensor_mem hx l,
    m_cumulative d,fun t=>PowerSeries.coeff_mk t (kCoeff d),(m_coeff_series_complete hd).2.2.2.1,
    m_cseries_rational hd,m_finite_formula hd,n_C_pos hd,n_coeff_bound hd,n_coeff_abs_summable hd,n_square_summable hd⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
