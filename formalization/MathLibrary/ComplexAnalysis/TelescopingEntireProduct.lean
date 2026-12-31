import MathLibrary.ComplexAnalysis.NormalInfiniteProducts
import Mathlib.Analysis.PSeries

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators Classical

noncomputable section

/-- Math Workspace anchor: h-5a5f58c0f8cac1f1 -/
def telescopingProductDeviation (n : ℕ) (z : ℂ) : ℂ :=
  z / (((n:ℂ)+1)*((n:ℂ)+2))

/-- Math Workspace anchor: h-5a5f58c0f8cac1f1 -/
def telescopingEntireProduct (z : ℂ) : ℂ := normalProductLimit telescopingProductDeviation z

private theorem telescope_coefficient {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n : ℕ) :
    1/(((n:𝕜)+1)*((n:𝕜)+2)) = 1/((n:𝕜)+1)-1/((n:𝕜)+2) := by
  have h1 : (n:𝕜)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n:𝕜)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  field_simp
  ring

private theorem telescope_sum {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (N : ℕ) :
    (∑ n ∈ Finset.range N, 1/(((n:𝕜)+1)*((n:𝕜)+2))) = 1-1/((N:𝕜)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,telescope_coefficient]
    push_cast
    ring

private theorem telescope_summable : Summable (fun n : ℕ => 1/(((n:ℝ)+1)*((n:ℝ)+2))) := by
  have H : HasSum (fun n : ℕ => 1/(((n:ℝ)+1)*((n:ℝ)+2))) 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) 1).2
    simp_rw [telescope_sum]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact H.summable

private theorem telescope_dev_entire (n : ℕ) : Differentiable ℂ (telescopingProductDeviation n) := by
  unfold telescopingProductDeviation
  fun_prop

private theorem telescope_dev_bound {n : ℕ} {z : ℂ} {R : ℝ} (hz : ‖z‖≤R) :
    ‖telescopingProductDeviation n z‖ ≤ R/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  have h1 : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    simp
  have h2 : ‖(n:ℂ)+2‖ = (n:ℝ)+2 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, Complex.norm_natCast]
    simp
  rw [telescopingProductDeviation,norm_div,norm_mul,h1,h2]
  exact div_le_div_of_nonneg_right hz (by positivity)

private theorem telescope_normal : NormallySummableDeviation univ telescopingProductDeviation := by
  intro K hK hn _
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
  let R := ‖x‖
  apply (telescope_summable.mul_left R).of_norm_bounded
  intro n
  have hcont : ContinuousOn (fun z => ‖telescopingProductDeviation n z‖) K :=
    (telescope_dev_entire n).continuous.continuousOn.norm
  have hn0 : 0≤compactDeviationSup telescopingProductDeviation K n :=
    (norm_nonneg _).trans (le_csSup (hK.bddAbove_image hcont) (mem_image_of_mem _ hx))
  rw [Real.norm_eq_abs,abs_of_nonneg hn0,compactDeviationSup,mul_one_div]
  apply csSup_le (hn.image _)
  rintro _ ⟨z,hz,rfl⟩
  exact telescope_dev_bound (hmax hz)

/-- Math Workspace anchor: h-5a5f58c0f8cac1f1 -/
theorem telescopingEntireProduct_converges :
    TendstoLocallyUniformlyOn (fun N z => ∏ n ∈ Finset.range N,
      (1+z/(((n:ℂ)+1)*((n:ℂ)+2)))) telescopingEntireProduct atTop univ ∧
    Differentiable ℂ telescopingEntireProduct := by
  have hu : ∀ n, DifferentiableOn ℂ (telescopingProductDeviation n) univ :=
    fun n => (telescope_dev_entire n).differentiableOn
  exact ⟨normalProduct_locally_uniform isOpen_univ hu telescope_normal,
    differentiableOn_univ.mp (normalProduct_holomorphic isOpen_univ hu telescope_normal)⟩

private theorem telescope_factor_zero (n : ℕ) (z : ℂ) :
    1+telescopingProductDeviation n z=0 ↔ z= -(((n:ℂ)+1)*((n:ℂ)+2)) := by
  have hn1 : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n:ℂ)+2≠0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  unfold telescopingProductDeviation
  constructor
  · intro h
    have h' : z/(((n:ℂ)+1)*((n:ℂ)+2)) = -1 := by linear_combination h
    have h'' := (div_eq_iff (mul_ne_zero hn1 hn2)).mp h'
    simpa using h''
  · intro h
    rw [h,neg_div,div_self (mul_ne_zero hn1 hn2)]
    simp

private theorem telescope_factor_derivative (n : ℕ) (z : ℂ) :
    deriv (fun w => 1+telescopingProductDeviation n w) z =
      1/(((n:ℂ)+1)*((n:ℂ)+2)) := by
  simp [telescopingProductDeviation]

private theorem telescope_factor_order (n : ℕ) (z : ℂ) :
    analyticOrderAt (fun w => 1+telescopingProductDeviation n w) z =
      if 1+telescopingProductDeviation n z=0 then 1 else 0 := by
  have hf : Differentiable ℂ (fun w => 1+telescopingProductDeviation n w) :=
    (telescope_dev_entire n).const_add 1
  have ha := (hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  split_ifs with h
  · apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h
    rw [telescope_factor_derivative]
    exact one_div_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      (by exact_mod_cast Nat.succ_ne_zero (n+1)))
  · exact ha.analyticOrderAt_eq_zero.mpr h

private theorem telescope_factor_distinct {n k : ℕ} {z : ℂ}
    (hn : 1+telescopingProductDeviation n z=0) (hk : 1+telescopingProductDeviation k z=0) : n=k := by
  have E := congrArg Complex.re (((telescope_factor_zero n z).mp hn).symm.trans ((telescope_factor_zero k z).mp hk))
  simp [Complex.mul_re] at E
  rcases lt_trichotomy n k with h|h|h
  · have h' : (n:ℝ)<(k:ℝ) := by exact_mod_cast h
    nlinarith [mul_pos (show 0<(k:ℝ)-(n:ℝ) by linarith) (show 0<(k:ℝ)+(n:ℝ)+3 by positivity)]
  · exact h
  · have h' : (k:ℝ)<(n:ℝ) := by exact_mod_cast h
    nlinarith [mul_pos (show 0<(n:ℝ)-(k:ℝ) by linarith) (show 0<(k:ℝ)+(n:ℝ)+3 by positivity)]

private theorem telescope_factor_nontrivial (n : ℕ) :
    ¬ EqOn (fun z => 1+telescopingProductDeviation n z) 0 univ := by
  intro h
  have he := h (mem_univ (0:ℂ))
  simp [telescopingProductDeviation] at he

/-- Math Workspace anchor: h-5a5f58c0f8cac1f1 -/
theorem telescopingEntireProduct_order (z : ℂ) :
    analyticOrderAt telescopingEntireProduct z =
      if ∃ n : ℕ, z= -(((n:ℂ)+1)*((n:ℂ)+2)) then 1 else 0 := by
  classical
  obtain ⟨N,hN,ho,_,_⟩ := normalProduct_zero_orders isOpen_univ isConnected_univ
    (fun n => (telescope_dev_entire n).differentiableOn) telescope_factor_nontrivial telescope_normal (mem_univ z)
  change analyticOrderAt (normalProductLimit telescopingProductDeviation) z = _
  rw [ho]
  simp_rw [telescope_factor_order]
  split_ifs with h
  · obtain ⟨n,hn'⟩ := h
    have hn := (telescope_factor_zero n z).mpr hn'
    have hm : n∈Finset.range N := Finset.mem_range.mpr (lt_of_not_ge fun h' => hN n h' hn)
    rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro k hk hne
      exact if_neg (fun hk' => hne (telescope_factor_distinct hk' hn))
    · intro h; exact (h hm).elim
  · push Not at h
    have hh : ∀ n : ℕ, 1+telescopingProductDeviation n z≠0 :=
      fun n hn => h n ((telescope_factor_zero n z).mp hn)
    simp [hh]

/-- Math Workspace anchor: h-5a5f58c0f8cac1f1 -/
theorem telescopingEntireProduct_zero_iff (z : ℂ) :
    telescopingEntireProduct z=0 ↔ ∃ n : ℕ, z= -(((n:ℂ)+1)*((n:ℂ)+2)) := by
  unfold telescopingEntireProduct
  rw [normalProduct_zero_iff isOpen_univ isConnected_univ
    (fun n => (telescope_dev_entire n).differentiableOn) telescope_factor_nontrivial telescope_normal (mem_univ z)]
  simp_rw [telescope_factor_zero]

/-- Math Workspace anchor: h-5a5f58c0f8cac1f1 -/
theorem telescopingPartial_derivative (N : ℕ) :
    deriv (normalProductPartial telescopingProductDeviation N) 0 = 1-1/((N:ℂ)+1) := by
  have he : ∀ N : ℕ, normalProductPartial telescopingProductDeviation N 0=1 := by
    intro N; simp [normalProductPartial,telescopingProductDeviation]
  have hD : ∀ N : ℕ, Differentiable ℂ (normalProductPartial telescopingProductDeviation N) := by
    intro N; unfold normalProductPartial; exact Differentiable.fun_finset_prod (fun n _ => (telescope_dev_entire n).const_add 1)
  have H : ∀ N : ℕ, deriv (normalProductPartial telescopingProductDeviation N) 0 =
      ∑ n ∈ Finset.range N, 1/(((n:ℂ)+1)*((n:ℂ)+2)) := by
    intro N
    induction N with
    | zero =>
      rw [show normalProductPartial telescopingProductDeviation 0 = (fun _ : ℂ => (1:ℂ)) by
        funext z; simp [normalProductPartial]]
      simp
    | succ N ih =>
      have hh : normalProductPartial telescopingProductDeviation (N+1) =
          (normalProductPartial telescopingProductDeviation N)*(fun z => 1+telescopingProductDeviation N z) := by
        funext z; simp [normalProductPartial,Finset.prod_range_succ]
      rw [hh,deriv_mul (hD N).differentiableAt ((telescope_dev_entire N).const_add 1).differentiableAt,
        ih,telescope_factor_derivative,he,Finset.sum_range_succ]
      simp [telescopingProductDeviation]
  rw [H,telescope_sum]

/-- Math Workspace anchor: h-5a5f58c0f8cac1f1 -/
theorem telescopingEntireProduct_origin : telescopingEntireProduct 0=1 ∧ deriv telescopingEntireProduct 0=1 := by
  constructor
  · simp [telescopingEntireProduct,normalProductLimit,telescopingProductDeviation]
  have hF : ∀ N : ℕ, DifferentiableOn ℂ (normalProductPartial telescopingProductDeviation N) univ := by
    intro N; unfold normalProductPartial; exact DifferentiableOn.fun_finset_prod fun n _ => ((telescope_dev_entire n).const_add 1).differentiableOn
  have h := normalProduct_locally_uniform isOpen_univ
    (fun n => (telescope_dev_entire n).differentiableOn) telescope_normal
  have hd := (h.deriv (Filter.Eventually.of_forall hF) isOpen_univ).tendsto_at (mem_univ (0:ℂ))
  change Tendsto (fun N => deriv (normalProductPartial telescopingProductDeviation N) 0) atTop (𝓝 (deriv telescopingEntireProduct 0)) at hd
  simp_rw [telescopingPartial_derivative] at hd
  have ht : Tendsto (fun N : ℕ => (1:ℂ)-1/((N:ℂ)+1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ))
  exact tendsto_nhds_unique hd ht

end
end MathLibrary.ComplexAnalysis
