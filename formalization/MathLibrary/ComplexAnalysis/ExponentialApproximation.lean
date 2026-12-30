import MathLibrary.ComplexAnalysis.MontelNormalFamilies
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology BigOperators ENNReal

noncomputable section

/-- Math Workspace anchor: h-23a74f270e2be97e -/
def exponentialApprox (n : ℕ) (z : ℂ) : ℂ :=
  (1+z/((n:ℂ)+1))^(n+1)

private theorem expApprox_nat_denom (n : ℕ) : (n:ℂ)+1≠0 := by
  exact_mod_cast (show n+1≠0 by omega)

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_entire (n : ℕ) : Differentiable ℂ (exponentialApprox n) := by
  unfold exponentialApprox
  fun_prop

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_bound (n : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖≤R) :
    ‖exponentialApprox n z‖≤Real.exp R := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hnorm : ‖(n:ℂ)+1‖=(n:ℝ)+1 := by
    rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
  rw [exponentialApprox,norm_pow]
  have hh : ‖1+z/((n:ℂ)+1)‖≤1+R/((n:ℝ)+1) := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖z/((n:ℂ)+1)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one,norm_div,hnorm]; exact add_le_add_right (div_le_div_of_nonneg_right hz hn.le) _
  calc
    _ ≤ (1+R/((n:ℝ)+1))^(n+1) := pow_le_pow_left₀ (norm_nonneg _) hh _
    _ ≤ (Real.exp (R/((n:ℝ)+1)))^(n+1) := by
      apply pow_le_pow_left₀ ((norm_nonneg _).trans hh)
      linarith [Real.add_one_le_exp (R/((n:ℝ)+1))]
    _ = _ := by
      rw [← Real.exp_nat_mul,Nat.cast_succ]
      congr 1
      field_simp [hn.ne']

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_family_bounded :
    IsLocallyUniformlyBoundedFamily (Set.range exponentialApprox) (univ : Set ℂ) := by
  intro K hne _ hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuous_id.continuousOn
  refine ⟨Real.exp R,?_⟩
  intro g hg z hz
  obtain ⟨n,rfl⟩ := hg
  exact exponentialApprox_bound n (hR z hz)

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_origin_derivative (n k : ℕ) :
    iteratedDeriv k (exponentialApprox n) 0 =
      ((n+1).descFactorial k:ℂ)*(((n:ℂ)+1)⁻¹)^k := by
  have he : exponentialApprox n = fun z => (fun x : ℂ => (1+x)^(n+1)) (((n:ℂ)+1)⁻¹*z) := by
    funext z
    simp [exponentialApprox,div_eq_mul_inv,mul_comm]
  rw [he]
  have hc : ContDiff ℂ k (fun x : ℂ => (1+x)^(n+1)) := by fun_prop
  calc
    _ = (((n:ℂ)+1)⁻¹)^k * iteratedDeriv k (fun x : ℂ => (1+x)^(n+1)) (((n:ℂ)+1)⁻¹*0) :=
      congrFun (iteratedDeriv_comp_const_mul hc (((n:ℂ)+1)⁻¹)) 0
    _ = _ := by
      rw [mul_zero]
      have hh := congrFun (iteratedDeriv_comp_const_add (n:=k) (f := fun x : ℂ => x^(n+1)) (s:=1)) (0:ℂ)
      rw [hh,add_zero,iteratedDeriv_pow,one_pow,mul_one,mul_comm]

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_origin_choose (n k : ℕ) :
    iteratedDeriv k (exponentialApprox n) 0 =
      (Nat.factorial k:ℂ)*((n+1).choose k:ℂ)*(((n:ℂ)+1)⁻¹)^k := by
  rw [exponentialApprox_origin_derivative,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_origin_product {n k : ℕ} (hk : k≤n+1) :
    iteratedDeriv k (exponentialApprox n) 0 =
      ∏ j ∈ Finset.range k, (1-(j:ℂ)/((n:ℂ)+1)) := by
  rw [exponentialApprox_origin_derivative,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  have he : (((n:ℂ)+1)⁻¹)^k = ∏ _j ∈ Finset.range k, ((n:ℂ)+1)⁻¹ := by simp
  rw [he,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega : j≤n+1),Nat.cast_succ]
  field_simp [expApprox_nat_denom n]

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_origin_derivative_limit (k : ℕ) :
    Tendsto (fun n => iteratedDeriv k (exponentialApprox n) 0) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range k, (1-(j:ℂ)/((n:ℂ)+1))) atTop (𝓝 1) := by
    have hp : ∀ j∈Finset.range k, Tendsto (fun n : ℕ => 1-(j:ℂ)/((n:ℂ)+1)) atTop (𝓝 1) := by
      intro j _
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).const_mul (j:ℂ)
      have h' : Tendsto (fun n : ℕ => (j:ℂ)/((n:ℂ)+1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv,mul_assoc] using h
      simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub h'
    simpa using tendsto_finset_prod (Finset.range k) hp
  apply ht.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (exponentialApprox_origin_product (by omega : k≤n+1)).symm

private theorem entire_equal_exp_of_origin_jet {f : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hjet : ∀ k, iteratedDeriv k f 0=1) :
    f=Complex.exp := by
  let d := fun z : ℂ => f z-Complex.exp z
  have ha : ∀ z, AnalyticAt ℂ d z := fun z =>
    (hf.analyticAt z).sub ((Complex.differentiable_exp : Differentiable ℂ Complex.exp).analyticAt z)
  have hd : ∀ k, iteratedDeriv k d 0=0 := by
    intro k
    have he : iteratedDeriv k Complex.exp 0=1 := by
      rw [iteratedDeriv_eq_iterate,Complex.iter_deriv_exp,Complex.exp_zero]
    rw [show d = (fun z => f z-Complex.exp z) from rfl,
      iteratedDeriv_fun_sub (hf.analyticAt 0).contDiffAt ((Complex.differentiable_exp : Differentiable ℂ Complex.exp).analyticAt 0).contDiffAt,
      hjet k,he,sub_self]
  have htop : analyticOrderAt d 0=⊤ := by
    apply top_unique
    apply ENat.forall_natCast_le_iff_le.mp
    intro j _
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr (fun i _ => hd i)
  have hz : d=0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 ha).mp htop
  funext z
  have h := congrFun hz z
  exact sub_eq_zero.mp h

/-- Math Workspace anchor: h-23a74f270e2be97e -/
theorem exponentialApprox_locally_uniform_to_exp :
    TendstoLocallyUniformlyOn exponentialApprox Complex.exp atTop (univ : Set ℂ) := by
  rw [locallyUniformlyOn_iff_compact_sup_error isOpen_univ]
  intro K hne hKU hK
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hHol : ∀ g ∈ Set.range exponentialApprox, DifferentiableOn ℂ g (univ : Set ℂ) := by
    intro g hg
    obtain ⟨n,rfl⟩ := hg
    exact (exponentialApprox_entire n).differentiableOn
  obtain ⟨f,φ,hφ,ht,hf⟩ := finite_montel_holomorphic_subsequence isOpen_univ hHol
    exponentialApprox_family_bounded (exponentialApprox ∘ ns) (fun n => ⟨ns n,rfl⟩)
  have hfd : Differentiable ℂ f := differentiableOn_univ.mp hf
  have hj : ∀ k, iteratedDeriv k f 0=1 := by
    intro k
    have hder := (holomorphic_locally_uniform_limit_all_orders isOpen_univ
      (fun n => (exponentialApprox_entire (ns (φ n))).differentiableOn) ht).2 k
    have h0 := hder.tendsto_at (mem_univ (0:ℂ))
    have h1 := (exponentialApprox_origin_derivative_limit k).comp (hns.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h0 h1
  have he := entire_equal_exp_of_origin_jet hfd hj
  subst f
  refine ⟨φ,?_⟩
  exact (locallyUniformlyOn_iff_compact_sup_error isOpen_univ _ _).mp ht K hne hKU hK

end
end MathLibrary.ComplexAnalysis
