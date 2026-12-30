import MathLibrary.ApproximationTheory.SparseCombinationNoise

namespace MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseCombinationExample
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open Set Function
open scoped BigOperators Classical
noncomputable section

def bQWeight (l:ℕ)(x:ℝ):ℝ:=if x∈xGrid l then ((2^l:ℕ):ℝ)⁻¹ else 0

def bDWeight : ℕ→ℝ→ℝ
  | 0,x=>bQWeight 0 x
  | l+1,x=>bQWeight (l+1) x-bQWeight l x

def bWeight {d:ℕ}(L:ℕ)(x:Fin d→ℝ):ℝ:=
  ∑ l∈oSparse d L,∏ i,bDWeight (l i) (x i)

theorem b_Q_cast (l:ℕ)(x:ℝ):(bQWeight l x:ℂ)=nQW l x:=by
  unfold bQWeight nQW
  split_ifs <;> simp [mQWeight]

theorem b_D_cast (l:ℕ)(x:ℝ):(bDWeight l x:ℂ)=nDW l x:=by
  cases l with
  | zero=>exact b_Q_cast 0 x
  | succ l=>simp only [bDWeight,nDW,Complex.ofReal_sub,b_Q_cast]

theorem b_weight_cast {d:ℕ}(L:ℕ)(x:Fin d→ℝ):
    (bWeight L x:ℂ)=sWeight L x:=by
  simp only [bWeight,sWeight,Complex.ofReal_sum,Complex.ofReal_prod,b_D_cast]

def bGain (d L:ℕ):ℝ:=∑ x∈rGrid d L,‖sWeight L x‖

def bSign {d:ℕ}(L:ℕ)(x:Fin d→ℝ):ℝ:=if 0≤bWeight L x then 1 else -1

def bNoise {d:ℕ}(L:ℕ)(δ:ℝ)(x:Fin d→ℝ):ℂ:=(δ*bSign L x:ℝ)

theorem b_sign_abs {d:ℕ}(L:ℕ)(x:Fin d→ℝ):
    bWeight L x*bSign L x=|bWeight L x|:=by
  unfold bSign
  split_ifs with h
  · rw [mul_one,abs_of_nonneg h]
  · rw [mul_neg,mul_one,abs_of_nonpos (le_of_not_ge h)]

theorem b_sign_norm {d:ℕ}(L:ℕ)(x:Fin d→ℝ):|bSign L x|=1:=by
  unfold bSign
  split_ifs <;> norm_num

theorem b_noise_norm {d:ℕ}(L:ℕ){δ:ℝ}(hδ:0≤δ)(x:Fin d→ℝ):
    ‖bNoise L δ x‖=δ:=by
  rw [bNoise,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hδ,b_sign_norm,mul_one]

theorem b_weight_sum {d:ℕ}(L:ℕ):
    (∑ x∈rGrid d L,sWeight L x)=1:=by
  have h:=e_A_const (d:=d) L
  rw [s_merged_weights] at h
  simpa only [mul_one] using h

theorem b_real_weight_sum (d L:ℕ):
    (∑ x∈rGrid d L,bWeight L x)=1:=by
  have h:=b_weight_sum (d:=d) L
  simp_rw [←b_weight_cast] at h
  exact_mod_cast h

theorem b_gain_ge_one (d L:ℕ):1≤bGain d L:=by
  calc
    1=‖∑ x∈rGrid d L,sWeight L x‖:=by rw [b_weight_sum,norm_one]
    _≤bGain d L:=norm_sum_le _ _

theorem b_error_identity {d:ℕ}(L:ℕ)(f η:(Fin d→ℝ)→ℂ):
    oA L (fun x=>f x+η x)-oA L f=∑ x∈rGrid d L,sWeight L x*η x:=by
  rw [s_merged_weights L (fun x=>f x+η x),s_merged_weights L f,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem b_noise_upper {d:ℕ}(L:ℕ)(f η:(Fin d→ℝ)→ℂ)
    {δ:ℝ}(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    ‖oA L (fun x=>f x+η x)-oA L f‖≤δ*bGain d L:=by
  rw [b_error_identity]
  calc
    _≤∑ x∈rGrid d L,‖sWeight L x*η x‖:=norm_sum_le _ _
    _=∑ x∈rGrid d L,‖sWeight L x‖*‖η x‖:=by simp only [norm_mul]
    _≤∑ x∈rGrid d L,‖sWeight L x‖*δ:=
      Finset.sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hη x hx) (norm_nonneg _))
    _=δ*bGain d L:=by rw [bGain,←Finset.sum_mul,mul_comm]

theorem b_attain_term {d:ℕ}(L:ℕ)(δ:ℝ)(x:Fin d→ℝ):
    sWeight L x*bNoise L δ x=(δ*‖sWeight L x‖:ℝ):=by
  rw [←b_weight_cast,bNoise,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
  congr 1
  calc
    _=δ*(bWeight L x*bSign L x):=by ring
    _=_:=by rw [b_sign_abs]

theorem b_gain_nonneg (d L:ℕ):0≤bGain d L:=le_trans (by norm_num) (b_gain_ge_one d L)

theorem b_noise_attained {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ)
    {δ:ℝ}(hδ:0≤δ):
    ‖oA L (fun x=>f x+bNoise L δ x)-oA L f‖=δ*bGain d L:=by
  rw [b_error_identity]
  have H:(∑ x∈rGrid d L,sWeight L x*bNoise L δ x)=(δ*bGain d L:ℝ):=by
    rw [bGain,Finset.mul_sum,Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun x _=>b_attain_term L δ x)
  rw [H,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hδ (b_gain_nonneg d L))]

def bErrors {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ)(δ:ℝ):Set ℝ:=
  {e | ∃ η:(Fin d→ℝ)→ℂ,(∀ x∈rGrid d L,‖η x‖≤δ) ∧
    e=‖oA L (fun x=>f x+η x)-oA L f‖}

theorem b_error_maximum {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    IsGreatest (bErrors L f δ) (δ*bGain d L):=by
  refine ⟨⟨bNoise L δ,fun x _=>(b_noise_norm L hδ x).le,(b_noise_attained L f hδ).symm⟩,?_⟩
  rintro e ⟨η,hη,rfl⟩
  exact b_noise_upper L f η hη

/-- Math Workspace anchor: h-aee42e02ca948924
对真实合并权重 w_x（存在显式实权重表示），实际噪声差等于公共网格加权和；绝对权重和给严格上界 δΣ|w_x|，实符号噪声逐点达到上界，零权重取任一符号，全部可达误差集存在精确最大值；常数响应给权重总和1及放大倍数至少1。 -/
theorem b_exact_noise_gain (d L:ℕ)(f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    (∀ x:Fin d→ℝ,(bWeight L x:ℂ)=sWeight L x) ∧
    (∑ x∈rGrid d L,sWeight L x)=1 ∧
    (∑ x∈rGrid d L,bWeight L x)=1 ∧
    1≤bGain d L ∧
    (∀ η:(Fin d→ℝ)→ℂ,(∀ x∈rGrid d L,‖η x‖≤δ)→
       ‖oA L (fun x=>f x+η x)-oA L f‖≤δ*bGain d L) ∧
    (∀ x:Fin d→ℝ,‖bNoise L δ x‖=δ) ∧
    ‖oA L (fun x=>f x+bNoise L δ x)-oA L f‖=δ*bGain d L ∧
    IsGreatest (bErrors L f δ) (δ*bGain d L):=
  ⟨b_weight_cast L,b_weight_sum L,b_real_weight_sum d L,b_gain_ge_one d L,
    fun η hη=>b_noise_upper L f η hη,b_noise_norm L hδ,
    b_noise_attained L f hδ,b_error_maximum L f hδ⟩

end
end MathLibrary.ApproximationTheory.SparseMergedNoiseGain
