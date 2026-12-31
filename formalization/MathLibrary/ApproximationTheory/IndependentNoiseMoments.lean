import MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
import Mathlib.Probability.Moments.Variance

namespace MathLibrary.ApproximationTheory.IndependentNoiseMoments
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MeasureTheory ProbabilityTheory Set Function
open scoped BigOperators Classical ProbabilityTheory
noncomputable section

def wS (d L:ℕ):ℝ:=∑ x∈rGrid d L,(bWeight L x)^2
def wRule {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℝ):ℝ:=
  ∑ x∈rGrid d L,bWeight L x*f x
def wError {d:ℕ}{Ω:Type*}(L:ℕ)(ξ:(Fin d→ℝ)→Ω→ℝ)(ω:Ω):ℝ:=
  ∑ x∈rGrid d L,bWeight L x*ξ x ω
def wObserved {d:ℕ}{Ω:Type*}(L:ℕ)(f:(Fin d→ℝ)→ℝ)(ξ:(Fin d→ℝ)→Ω→ℝ)(ω:Ω):ℝ:=
  wRule L (fun x=>f x+ξ x ω)

theorem w_rule_actual {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℝ):
    (wRule L f:ℂ)=oA L (fun x=>(f x:ℂ)):=by
  rw [k_actual_rule]
  simp only [wRule,Complex.ofReal_sum,Complex.ofReal_mul]

theorem w_observation_identity {d:ℕ}{Ω:Type*}(L:ℕ)(f:(Fin d→ℝ)→ℝ)
    (ξ:(Fin d→ℝ)→Ω→ℝ)(ω:Ω):wObserved L f ξ ω=wRule L f+wError L ξ ω:=by
  simp only [wObserved,wRule,wError,mul_add,Finset.sum_add_distrib]

theorem w_S_nonneg (d L:ℕ):0≤wS d L:=by unfold wS; exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)

section Probability
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {d:ℕ} {L:ℕ} {ξ:(Fin d→ℝ)→Ω→ℝ}

omit [IsProbabilityMeasure μ] in
theorem w_error_memLp (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ):
    MemLp (wError L ξ) 2 μ:=by
  unfold wError
  exact memLp_finset_sum _ (fun x hx=>(hLp x hx).const_mul (bWeight L x))

theorem w_error_mean (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hc:∀ x∈rGrid d L,(∫ ω,ξ x ω ∂μ)=0):
    (∫ ω,wError L ξ ω ∂μ)=0:=by
  unfold wError
  rw [integral_finset_sum _ (fun x hx=>((hLp x hx).const_mul _).integrable (by norm_num))]
  apply Finset.sum_eq_zero
  intro x hx
  rw [integral_const_mul,hc x hx,mul_zero]

omit [IsProbabilityMeasure μ] in
theorem w_cov_of_indep (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hind:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→IndepFun (ξ x) (ξ y) μ):
    ∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→covariance (ξ x) (ξ y) μ=0:=by
  intro x hx y hy hxy
  exact (hind x hx y hy hxy).covariance_eq_zero (hLp x hx) (hLp y hy)

theorem w_error_variance (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hcov:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→covariance (ξ x) (ξ y) μ=0):
    variance (wError L ξ) μ=∑ x∈rGrid d L,(bWeight L x)^2*variance (ξ x) μ:=by
  unfold wError
  rw [variance_fun_sum' (X:=fun x ω=>bWeight L x*ξ x ω)
    (fun x hx=>(hLp x hx).const_mul (bWeight L x))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single_of_mem x hx (fun y hy hyx=>by
    rw [covariance_const_mul_left,covariance_const_mul_right,hcov x hx y hy hyx.symm,mul_zero,mul_zero])]
  rw [covariance_self ((hLp x hx).const_mul _).aemeasurable,variance_const_mul]

theorem w_observed_mean (f:(Fin d→ℝ)→ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hc:∀ x∈rGrid d L,(∫ ω,ξ x ω ∂μ)=0):
    (∫ ω,wObserved L f ξ ω ∂μ)=wRule L f:=by
  simp_rw [w_observation_identity]
  rw [integral_add (integrable_const _) ((w_error_memLp hLp).integrable (by norm_num)),
    integral_const,probReal_univ,one_smul,w_error_mean hLp hc,add_zero]

theorem w_observed_variance (f:(Fin d→ℝ)→ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hcov:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→covariance (ξ x) (ξ y) μ=0):
    variance (wObserved L f ξ) μ=∑ x∈rGrid d L,(bWeight L x)^2*variance (ξ x) μ:=by
  have he:wObserved L f ξ=(fun ω=>wRule L f+wError L ξ ω):=funext (w_observation_identity L f ξ)
  rw [he,variance_const_add (w_error_memLp hLp).aestronglyMeasurable,w_error_variance hLp hcov]

theorem w_variance_equal (f:(Fin d→ℝ)→ℝ)(σ:ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hcov:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→covariance (ξ x) (ξ y) μ=0)
    (hv:∀ x∈rGrid d L,variance (ξ x) μ=σ^2):
    variance (wObserved L f ξ) μ=σ^2*wS d L:=by
  rw [w_observed_variance f hLp hcov,wS,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [hv x hx,mul_comm]

theorem w_variance_bound (f:(Fin d→ℝ)→ℝ)(σ:ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hcov:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→covariance (ξ x) (ξ y) μ=0)
    (hv:∀ x∈rGrid d L,variance (ξ x) μ≤σ^2):
    variance (wObserved L f ξ) μ≤σ^2*wS d L:=by
  rw [w_observed_variance f hLp hcov,wS,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  exact (mul_le_mul_of_nonneg_left (hv x hx) (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem w_moments_uncorrelated_complete (f:(Fin d→ℝ)→ℝ)(σ:ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hc:∀ x∈rGrid d L,(∫ ω,ξ x ω ∂μ)=0)
    (hcov:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→covariance (ξ x) (ξ y) μ=0):
    (wRule L f:ℂ)=oA L (fun x=>(f x:ℂ)) ∧
    (∀ ω,wObserved L f ξ ω=wRule L f+wError L ξ ω) ∧
    (∫ ω,wError L ξ ω ∂μ)=0 ∧
    (∫ ω,wObserved L f ξ ω ∂μ)=wRule L f ∧
    wS d L=(∑ x∈rGrid d L,(bWeight L x)^2) ∧
    variance (wError L ξ) μ=(∑ x∈rGrid d L,(bWeight L x)^2*variance (ξ x) μ) ∧
    variance (wObserved L f ξ) μ=(∑ x∈rGrid d L,(bWeight L x)^2*variance (ξ x) μ) ∧
    ((∀ x∈rGrid d L,variance (ξ x) μ=σ^2)→ variance (wObserved L f ξ) μ=σ^2*wS d L) ∧
    ((∀ x∈rGrid d L,variance (ξ x) μ≤σ^2)→ variance (wObserved L f ξ) μ≤σ^2*wS d L):=
  ⟨w_rule_actual L f,w_observation_identity L f ξ,w_error_mean hLp hc,w_observed_mean f hLp hc,
    rfl,w_error_variance hLp hcov,w_observed_variance f hLp hcov,w_variance_equal f σ hLp hcov,
    w_variance_bound f σ hLp hcov⟩

/-- Math Workspace anchor: h-575194d2b2d0ffcc
任意真实概率测度、每个真实公共网格不同节点复用一份二阶可积实中心噪声；同原真实稀疏规则实权重观测均值为原规则，方差=Σ a_x² Var ξ_x（两两不相关充分；真实两两独立推出不相关），同方差σ²即σ² S_{d,L}，各方差≤σ²给上界。 -/
theorem w_moments_independent_complete (f:(Fin d→ℝ)→ℝ)(σ:ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hc:∀ x∈rGrid d L,(∫ ω,ξ x ω ∂μ)=0)
    (hind:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→IndepFun (ξ x) (ξ y) μ):
    (∫ ω,wObserved L f ξ ω ∂μ)=wRule L f ∧
    variance (wObserved L f ξ) μ=(∑ x∈rGrid d L,(bWeight L x)^2*variance (ξ x) μ) ∧
    ((∀ x∈rGrid d L,variance (ξ x) μ=σ^2)→ variance (wObserved L f ξ) μ=σ^2*wS d L) ∧
    ((∀ x∈rGrid d L,variance (ξ x) μ≤σ^2)→ variance (wObserved L f ξ) μ≤σ^2*wS d L):=
  ⟨w_observed_mean f hLp hc,w_observed_variance f hLp (w_cov_of_indep hLp hind),
    w_variance_equal f σ hLp (w_cov_of_indep hLp hind),
    w_variance_bound f σ hLp (w_cov_of_indep hLp hind)⟩

end Probability
end
end MathLibrary.ApproximationTheory.IndependentNoiseMoments
