import MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Coeff

namespace MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open Set Function
open scoped BigOperators Classical
noncomputable section

def mCSeries (d:ℕ):PowerSeries ℝ:=PowerSeries.mk (kCoeff d)
def mExact (d n:ℕ):Finset (Fin d→ℕ):=rLayerFin d n n
def mGeo:PowerSeries ℝ:=PowerSeries.mk 1
def mTerm (d t k:ℕ):ℝ:=
  (-1:ℝ)^k*((d-1).choose k:ℝ)*((t-k+d-1).choose (d-1):ℝ)*(1/2:ℝ)^(t-k)

theorem m_exact_mem {d n:ℕ}(u:Fin d→ℕ):u∈mExact d n↔mLevel u=n:=
  r_layer_fin_mem le_rfl u

theorem m_coeff_layer (d n:ℕ):
    PowerSeries.coeff n (gSeries^d)=∑ u∈mExact d n,∏ i,gV (u i):=by
  have he:(∏ _ :Fin d,gSeries)=gSeries^d:=by simp
  rw [←he,PowerSeries.coeff_prod (fun _ :Fin d=>gSeries) n Finset.univ]
  simp_rw [g_coeff]
  refine Finset.sum_bij' (fun l _=>(l:Fin d→ℕ))
    (fun u _=>Finsupp.equivFunOnFinite.symm u) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    exact (m_exact_mem (l:Fin d→ℕ)).mpr (Finset.mem_finsuppAntidiag.mp hl).1
  · intro u hu
    apply Finset.mem_finsuppAntidiag.mpr
    exact ⟨(m_exact_mem u).mp hu,Finset.subset_univ _⟩
  · intro l _
    exact Finsupp.equivFunOnFinite_symm_coe l
  · intro u _
    exact Finsupp.coe_equivFunOnFinite_symm u
  · intro l _
    rfl

theorem m_cumulative (d t:ℕ):
    kCoeff d t=∑ n∈Finset.range (t+1),PowerSeries.coeff n (gSeries^d):=by
  have hm:∀ u∈oSparse d t,mLevel u∈Finset.range (t+1):=fun u hu=>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((o_sparse_mem u).mp hu))
  unfold kCoeff
  calc
    _=∑ n∈Finset.range (t+1),∑ u∈(oSparse d t).filter (fun u=>mLevel u=n),∏ i,gV (u i):=
      (Finset.sum_fiberwise_of_maps_to hm (fun u=>∏ i,gV (u i))).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro n hn
      have hnt:n≤t:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have H:(oSparse d t).filter (fun u=>mLevel u=n)=mExact d n:=by
        ext u
        exact (r_layer_fin_mem hnt u).trans (m_exact_mem u).symm
      rw [H,←m_coeff_layer]

theorem m_cseries_product (d:ℕ):mCSeries d=gSeries^d*mGeo:=by
  ext n
  rw [mCSeries,PowerSeries.coeff_mk,m_cumulative,PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>PowerSeries.coeff a (gSeries^d)*PowerSeries.coeff b mGeo) n]
  simp [mGeo,PowerSeries.coeff_mk]

theorem m_geo_inv:mGeo=(1-PowerSeries.X)⁻¹:=by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp : PowerSeries.constantCoeff (1-PowerSeries.X:PowerSeries ℝ)≠0)).mpr
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℝ

theorem m_cseries_rational {d:ℕ}(hd:0<d):
    mCSeries d=(1-PowerSeries.X)^(d-1)*(gDen⁻¹)^d:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [m_cseries_product,g_formal_fraction,m_geo_inv,mul_pow]
  have H:(1-PowerSeries.X:PowerSeries ℝ)*(1-PowerSeries.X)⁻¹=1:=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc
    _=(1-PowerSeries.X)^k*(gDen⁻¹)^(k+1)*((1-PowerSeries.X)*(1-PowerSeries.X)⁻¹):=by
      simp only [pow_succ]
      ring
    _=_:=by rw [H,mul_one,Nat.succ_sub_one]

theorem m_den_inv:gDen⁻¹=PowerSeries.rescale (1/2:ℝ) mGeo:=by
  have h:PowerSeries.constantCoeff gDen≠0:=by rw [g_den_constant];norm_num
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one h).mpr
  have H:=congrArg (PowerSeries.rescale (1/2:ℝ)) (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)
  simpa only [mGeo,gDen,map_mul,map_sub,map_one,PowerSeries.rescale_X] using H

theorem m_num_coeff (m k:ℕ):
    PowerSeries.coeff k ((1-PowerSeries.X:PowerSeries ℝ)^m)=(-1:ℝ)^k*(m.choose k:ℝ):=by
  have he:(1-PowerSeries.X:PowerSeries ℝ)^m=
      PowerSeries.rescale (-1:ℝ) ((1+PowerSeries.X:PowerSeries ℝ)^m):=by
    rw [map_pow,map_add,map_one,PowerSeries.rescale_neg_one_X,sub_eq_add_neg]
  have hp:((1+PowerSeries.X:PowerSeries ℝ)^m)=
      ((((1:Polynomial ℝ)+Polynomial.X)^m:Polynomial ℝ):PowerSeries ℝ):=by simp
  rw [he,PowerSeries.coeff_rescale,hp,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

theorem m_den_pow_coeff {d:ℕ}(hd:0<d)(n:ℕ):
    PowerSeries.coeff n ((gDen⁻¹)^d)=((n+d-1).choose (d-1):ℝ)*(1/2:ℝ)^n:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [m_den_inv,←map_pow,mGeo,PowerSeries.mk_one_pow_eq_mk_choose_add,PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk,Nat.succ_sub_one,show n+(k+1)-1=k+n by omega,mul_comm]

theorem m_finite_full {d:ℕ}(hd:0<d)(t:ℕ):
    kCoeff d t=∑ k∈Finset.range (t+1),mTerm d t k:=by
  rw [←PowerSeries.coeff_mk t (kCoeff d)]
  change PowerSeries.coeff t (mCSeries d)=_
  rw [m_cseries_rational hd,PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>PowerSeries.coeff a ((1-PowerSeries.X:PowerSeries ℝ)^(d-1))*PowerSeries.coeff b ((gDen⁻¹)^d)) t]
  simp_rw [m_num_coeff,m_den_pow_coeff hd]
  simp only [mTerm]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem m_finite_formula {d:ℕ}(hd:0<d)(t:ℕ):
    kCoeff d t=∑ k∈Finset.range (min t (d-1)+1),mTerm d t k:=by
  rw [m_finite_full hd t]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hn
  have hk':k<t+1:=Finset.mem_range.mp hk
  have hn':¬k<min t (d-1)+1:=fun H=>hn (Finset.mem_range.mpr H)
  have hzero:d-1<k:=by omega
  simp [mTerm,Nat.choose_eq_zero_of_lt hzero]

theorem m_coeff_zero {d:ℕ}(hd:0<d):kCoeff d 0=1:=by
  rw [m_finite_formula hd 0]
  simp [mTerm]

/-- Math Workspace anchor: h-66ba1161beea8c5f
实际累积多维权重kCoeff d t的真实形式生成函数CSeries，V^d的每一系数精确是总层n的全部实际张量归一权重和，累计和得到C_d=V^d/(1−X)=(1−X)^(d−1)/(1−X/2)^d；实际逆分母的正整数幂精确系数binom(n+d−1,d−1)2^(−n)，c_{d,0}=1；有限卷积c_{d,t}=Σ_{k≤min(t,d−1)}(−1)^k binom(d−1,k)binom(t−k+d−1,d−1)2^(−(t−k))。 -/
theorem m_coeff_series_complete {d:ℕ}(hd:0<d):
    (∀ n:ℕ,PowerSeries.coeff n (gSeries^d)=∑ u∈mExact d n,∏ i,gV (u i)) ∧
    (∀ t:ℕ,kCoeff d t=∑ n∈Finset.range (t+1),PowerSeries.coeff n (gSeries^d)) ∧
    (∀ t:ℕ,PowerSeries.coeff t (mCSeries d)=kCoeff d t) ∧
    mCSeries d=gSeries^d*(1-PowerSeries.X)⁻¹ ∧
    mCSeries d=(1-PowerSeries.X)^(d-1)*(gDen⁻¹)^d ∧
    (∀ t:ℕ,PowerSeries.coeff t ((gDen⁻¹)^d)=((t+d-1).choose (d-1):ℝ)*(1/2:ℝ)^t) ∧
    (∀ t:ℕ,kCoeff d t=∑ k∈Finset.range (min t (d-1)+1),
      (-1:ℝ)^k*((d-1).choose k:ℝ)*((t-k+d-1).choose (d-1):ℝ)*(1/2:ℝ)^(t-k)) ∧
    kCoeff d 0=1:=by
  refine ⟨m_coeff_layer d,m_cumulative d,fun t=>PowerSeries.coeff_mk t (kCoeff d),?_,
    m_cseries_rational hd,m_den_pow_coeff hd,m_finite_formula hd,m_coeff_zero hd⟩
  rw [m_cseries_product,m_geo_inv]

end
end MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
