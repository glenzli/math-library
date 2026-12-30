import MathLibrary.ComplexAnalysis.LocallyUniformHolomorphicLimits
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
def diskPowerFamily (n : ℕ) (z : ℂ) : ℂ := z^n

private theorem compact_unit_disk_positive_radius {K : Set ℂ}
    (hne : K.Nonempty) (hK : IsCompact K) (hKU : K ⊆ ball (0:ℂ) 1) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ z∈K, ‖z‖≤r := by
  obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have ha1 := mem_ball_zero_iff.mp (hKU ha)
  refine ⟨(‖a‖+1)/2,by positivity,by linarith,?_⟩
  intro z hz
  exact (hmax hz).trans (by linarith)

private theorem scaled_power_open_disk_sup (c : ℝ) (hc : 0≤c) (m : ℕ) :
    sSup (Set.range (fun z : ball (0:ℂ) 1 => c*‖(z:ℂ)‖^m))=c := by
  let R := Set.range (fun z : ball (0:ℂ) 1 => c*‖(z:ℂ)‖^m)
  have hn : R.Nonempty := ⟨_,⟨⟨0,mem_ball_self zero_lt_one⟩,rfl⟩⟩
  have hu : ∀ x∈R, x≤c := by
    rintro _ ⟨z,rfl⟩
    have hz := mem_ball_zero_iff.mp z.property
    calc
      _ ≤ c*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz.le) hc
      _ = _ := mul_one _
  have hb : BddAbove R := ⟨c,hu⟩
  change sSup R=c
  apply le_antisymm (csSup_le hn hu)
  have hcont : ContinuousAt (fun t : ℝ => c*t^m) 1 := by fun_prop
  have hlim : Tendsto (fun t : ℝ => c*t^m) (𝓝[<] (1:ℝ)) (𝓝 c) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with t ht
  have htz : (t:ℂ)∈ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact ht.2
  apply le_csSup hb
  refine ⟨⟨(t:ℂ),htz⟩,?_⟩
  change c*‖(t:ℂ)‖^m=c*t^m
  rw [norm_real,Real.norm_eq_abs,abs_of_pos ht.1]

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_sup (n : ℕ) :
    sSup (Set.range (fun z : ball (0:ℂ) 1 => ‖diskPowerFamily n z‖))=1 := by
  simpa only [diskPowerFamily,norm_pow,one_mul] using
    scaled_power_open_disk_sup 1 zero_le_one n

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_derivative_formula (n k : ℕ) (z : ℂ) :
    iteratedDeriv k (diskPowerFamily n) z=(n.descFactorial k:ℂ)*z^(n-k) :=
  iteratedDeriv_pow n k

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_derivative_sup (n k : ℕ) :
    sSup (Set.range (fun z : ball (0:ℂ) 1 => ‖iteratedDeriv k (diskPowerFamily n) z‖))=
      (n.descFactorial k:ℝ) := by
  simpa only [diskPowerFamily_derivative_formula,norm_mul,Complex.norm_natCast,norm_pow] using
    scaled_power_open_disk_sup (n.descFactorial k:ℝ) (Nat.cast_nonneg _) (n-k)

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_derivative_closed_disk_bound {n k : ℕ} {z : ℂ} {r : ℝ}
    (hz : ‖z‖≤r) :
    ‖iteratedDeriv k (diskPowerFamily n) z‖ ≤ (n:ℝ)^k * r^(n-k) := by
  rw [diskPowerFamily_derivative_formula,norm_mul,norm_pow,Complex.norm_natCast]
  have hcoef : (n.descFactorial k:ℝ)≤(n:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
  exact mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_derivatives_locally_uniform (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (diskPowerFamily n))
      (fun _ : ℂ => (0:ℂ)) atTop (ball (0:ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hne : K.Nonempty
  · obtain ⟨r,hr,hr1,hrK⟩ := compact_unit_disk_positive_radius hne hK hKU
    have ht0 := tendsto_pow_const_mul_const_pow_of_lt_one k hr.le hr1
    have ht1 : Tendsto (fun n : ℕ => (n:ℝ)^k*r^(n-k)) atTop (𝓝 0) := by
      have ht := ht0.mul_const ((r^k)⁻¹)
      have ht' : Tendsto (fun n : ℕ => ((n:ℝ)^k*r^n)*(r^k)⁻¹) atTop (𝓝 0) := by simpa using ht
      apply ht'.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [pow_sub₀ r hr.ne' hn,mul_assoc]
    filter_upwards [ht1.eventually (Iio_mem_nhds hε)] with n hn z hz
    rw [dist_eq_norm,zero_sub,norm_neg]
    exact (diskPowerFamily_derivative_closed_disk_bound (hrK z hz)).trans_lt hn
  · exact Filter.Eventually.of_forall fun _ z hz => (hne ⟨z,hz⟩).elim

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_locally_uniform :
    TendstoLocallyUniformlyOn diskPowerFamily (fun _ : ℂ => (0:ℂ)) atTop (ball (0:ℂ) 1) := by
  simpa only [iteratedDeriv_zero] using diskPowerFamily_derivatives_locally_uniform 0

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_not_uniform :
    ¬ TendstoUniformlyOn diskPowerFamily (fun _ : ℂ => (0:ℂ)) atTop (ball (0:ℂ) 1) := by
  intro h
  have he := Metric.tendstoUniformlyOn_iff.mp h (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := he.exists
  have hb : sSup (Set.range (fun z : ball (0:ℂ) 1 => ‖diskPowerFamily n z‖))≤(1/2:ℝ) := by
    apply csSup_le
    · exact ⟨_,⟨⟨0,mem_ball_self zero_lt_one⟩,rfl⟩⟩
    · rintro _ ⟨z,rfl⟩
      have hh := hn z z.property
      rw [dist_eq_norm,zero_sub,norm_neg] at hh
      exact hh.le
  rw [diskPowerFamily_sup] at hb
  linarith

/-- Math Workspace anchor: h-32f7f895acadf5a2 -/
theorem diskPowerFamily_derivative_constant_at_equal (n : ℕ) (z : ℂ) :
    iteratedDeriv n (diskPowerFamily n) z=((Nat.factorial n):ℂ) := by
  rw [diskPowerFamily_derivative_formula,Nat.sub_self,pow_zero,mul_one,Nat.descFactorial_self]

end
end MathLibrary.ComplexAnalysis
