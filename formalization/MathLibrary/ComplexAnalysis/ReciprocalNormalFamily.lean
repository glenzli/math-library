import MathLibrary.ComplexAnalysis.MontelNormalFamilies
import Mathlib.Topology.Order.Compact

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-b87c7169517b9bad -/
def reciprocalNormalFunction (a z : ℂ) : ℂ := (1-a*z)⁻¹

/-- Math Workspace anchor: h-b87c7169517b9bad -/
def reciprocalNormalFamily : Set (ℂ→ℂ) :=
  Set.range (fun a : ball (0:ℂ) 1 => reciprocalNormalFunction a)

private theorem reciprocal_denom_bound {a z : ℂ} {r : ℝ} (ha : ‖a‖≤1) (hz : ‖z‖≤r) :
    1-r≤‖1-a*z‖ := by
  have hm : ‖a*z‖ ≤ r := by
    rw [norm_mul]
    calc
      _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ ≤ _ := by simpa using hz
  have ht := norm_sub_norm_le (1:ℂ) (a*z)
  rw [norm_one] at ht
  linarith

private theorem reciprocal_denom_ne {a z : ℂ} (ha : ‖a‖≤1) (hz : ‖z‖<1) :
    1-a*z ≠ 0 := by
  have h := reciprocal_denom_bound (r:=‖z‖) ha le_rfl
  exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hz) h))

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFunction_holomorphic {a : ℂ} (ha : ‖a‖≤1) :
    DifferentiableOn ℂ (reciprocalNormalFunction a) (ball (0:ℂ) 1) := by
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  have hd : DifferentiableAt ℂ (fun w : ℂ => (1:ℂ)-a*w) z := by fun_prop
  exact (hd.inv (reciprocal_denom_ne ha hz')).differentiableWithinAt

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFunction_bound {a z : ℂ} {r : ℝ}
    (ha : ‖a‖≤1) (hz : ‖z‖≤r) (hr : r<1) :
    ‖reciprocalNormalFunction a z‖ ≤ (1-r)⁻¹ := by
  rw [reciprocalNormalFunction,norm_inv]
  exact (inv_le_inv₀ ((sub_pos.mpr hr).trans_le (reciprocal_denom_bound ha hz)) (sub_pos.mpr hr)).mpr
    (reciprocal_denom_bound ha hz)

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFamily_compact_radius_bound {K : Set ℂ} (hne : K.Nonempty)
    (hK : IsCompact K) (hsub : K ⊆ ball (0:ℂ) 1) :
    ∃ r : ℝ, 0≤r ∧ r<1 ∧ (∃ z∈K,‖z‖=r) ∧
      (∀ z∈K,‖z‖≤r) ∧ ∀ g∈reciprocalNormalFamily, ∀ z∈K, ‖g z‖≤(1-r)⁻¹ := by
  obtain ⟨w,hw,hm⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨‖w‖,norm_nonneg _,mem_ball_zero_iff.mp (hsub hw),⟨w,hw,rfl⟩,fun z hz => hm hz,?_⟩
  intro g hg z hz
  obtain ⟨a,rfl⟩ := hg
  exact reciprocalNormalFunction_bound (mem_ball_zero_iff.mp a.property).le (hm hz)
    (mem_ball_zero_iff.mp (hsub hw))

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFamily_normal :
    IsFiniteNormalFamily reciprocalNormalFamily (ball (0:ℂ) 1) := by
  have hHol : ∀ g∈reciprocalNormalFamily, DifferentiableOn ℂ g (ball (0:ℂ) 1) := by
    intro g hg
    obtain ⟨a,rfl⟩ := hg
    exact reciprocalNormalFunction_holomorphic (mem_ball_zero_iff.mp a.property).le
  apply (finite_montel_normal_iff_bounded isOpen_ball hHol).mpr
  intro K hne hsub hK
  obtain ⟨r,_,_,_,_,hb⟩ := reciprocalNormalFamily_compact_radius_bound hne hK hsub
  exact ⟨(1-r)⁻¹,hb⟩

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFunction_real_diagonal_value (t : ℝ) :
    reciprocalNormalFunction (t:ℂ) (t:ℂ)=(((1-t^2)⁻¹:ℝ):ℂ) := by
  simp [reciprocalNormalFunction,pow_two]

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFunction_real_diagonal {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    ‖reciprocalNormalFunction (t:ℂ) (t:ℂ)‖=(1-t^2)⁻¹ := by
  have hp : 0 ≤ 1-t*t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
  rw [reciprocalNormalFunction,← ofReal_one,← ofReal_mul,← ofReal_sub,← ofReal_inv,norm_real,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp)]
  ring

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFamily_unbounded :
    ∀ M : ℝ, ∃ t : ℝ, 0<t ∧ t<1 ∧
      ‖reciprocalNormalFunction (t:ℂ) (t:ℂ)‖>M := by
  intro M
  let m := max M 0 + 1
  have hm : 0<m := by dsimp [m]; linarith [le_max_right M 0]
  have hm1 : 1≤m := by dsimp [m]; linarith [le_max_right M 0]
  let t := 1-(2*m)⁻¹
  have ht1 : t<1 := by dsimp [t]; linarith [inv_pos.mpr (show 0<2*m by positivity)]
  have ht : 0<t := by
    have hi : (2*m)⁻¹ ≤ (2:ℝ)⁻¹ :=
      (inv_le_inv₀ (by positivity : 0<2*m) (by norm_num : 0<(2:ℝ))).mpr (by linarith)
    dsimp [t]
    rw [show (2:ℝ)⁻¹=1/2 by norm_num] at hi
    linarith
  refine ⟨t,ht,ht1,?_⟩
  rw [reciprocalNormalFunction_real_diagonal ht ht1]
  have hd : 0<1-t^2 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
  have hrel : (1-t)*(2*m)=1 := by dsimp [t]; field_simp [hm.ne']; ring
  have hh : (1-t^2)*m<1 := by
    have h := mul_pos (sq_pos_of_pos (sub_pos.mpr ht1)) hm
    nlinarith
  have hgt : m < (1-t^2)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hd).mpr (by linarith [mul_comm m (1-t^2)])
  have hM : M<m := by dsimp [m]; linarith [le_max_left M 0]
  exact hM.trans hgt

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFamily_error_bound {a z : ℂ} {r : ℝ}
    (ha : ‖a‖≤1) (hr : r<1) (hz : ‖z‖≤r) :
    ‖reciprocalNormalFunction a z-reciprocalNormalFunction 1 z‖ ≤
      r*‖a-1‖/(1-r)^2 := by
  have hza : 1-a*z≠0 := reciprocal_denom_ne ha (hz.trans_lt hr)
  have hz1 : 1-(1:ℂ)*z≠0 := reciprocal_denom_ne (by simp) (hz.trans_lt hr)
  have he : reciprocalNormalFunction a z-reciprocalNormalFunction 1 z =
      (a-1)*z/((1-a*z)*(1-(1:ℂ)*z)) := by
    unfold reciprocalNormalFunction
    have hz1' : 1-z≠0 := by simpa using hz1
    field_simp [hza,hz1,hz1']; ring
  rw [he,norm_div,norm_mul,norm_mul]
  have hd1 := reciprocal_denom_bound ha hz
  have hd2 := reciprocal_denom_bound (show ‖(1:ℂ)‖≤1 by simp) hz
  have hpos := sub_pos.mpr hr
  have hden : (1-r)^2 ≤ ‖1-a*z‖*‖1-(1:ℂ)*z‖ := by
    simpa [pow_two] using mul_le_mul hd1 hd2 hpos.le (norm_nonneg _)
  calc
    _ ≤ (‖a-1‖*‖z‖)/(1-r)^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) hden
    _ ≤ _ := (div_le_div_iff_of_pos_right (sq_pos_of_pos hpos)).mpr (by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _))

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFamily_sup_error {a : ℂ} {r : ℝ} (ha : ‖a‖≤1) (hr0 : 0≤r) (hr : r<1) :
    sSup (Set.range (fun z : closedBall (0:ℂ) r =>
      ‖reciprocalNormalFunction a z-reciprocalNormalFunction 1 z‖)) ≤
      r*‖a-1‖/(1-r)^2 := by
  apply csSup_le
  · exact ⟨_,⟨⟨0,mem_closedBall_self hr0⟩,rfl⟩⟩
  · rintro _ ⟨z,rfl⟩
    exact reciprocalNormalFamily_error_bound ha hr (mem_closedBall_zero_iff.mp z.property)

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFamily_limit {A : ℕ→ℂ} (hA : ∀ n, ‖A n‖≤1)
    (hlim : Tendsto A atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn (fun n => reciprocalNormalFunction (A n))
      (reciprocalNormalFunction 1) atTop (ball (0:ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hne : K.Nonempty
  · obtain ⟨r,_,hr,_,hbound,_⟩ := reciprocalNormalFamily_compact_radius_bound hne hK hKU
    have hnorm : Tendsto (fun n => ‖A n-1‖) atTop (𝓝 0) := by
      simpa using (hlim.sub (tendsto_const_nhds (x:=(1:ℂ)))).norm
    have herr : Tendsto (fun n => r*‖A n-1‖/(1-r)^2) atTop (𝓝 0) := by
      simpa using (hnorm.const_mul r).div_const ((1-r)^2)
    filter_upwards [herr.eventually (Iio_mem_nhds hε)] with n hn z hz
    rw [dist_comm,dist_eq_norm]
    exact (reciprocalNormalFamily_error_bound (hA n) hr (hbound z hz)).trans_lt hn
  · exact Filter.Eventually.of_forall fun _ z hz => (hne ⟨z,hz⟩).elim

/-- Math Workspace anchor: h-b87c7169517b9bad -/
theorem reciprocalNormalFamily_limit_not_member :
    ¬ ∃ g∈reciprocalNormalFamily, EqOn g (reciprocalNormalFunction 1) (ball (0:ℂ) 1) := by
  rintro ⟨g,hg,he⟩
  obtain ⟨a,rfl⟩ := hg
  have hz : (1/2:ℂ)∈ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    norm_num [norm_div]
  have hh := he hz
  change (1-(a:ℂ)*(1/2))⁻¹=(1-(1:ℂ)*(1/2))⁻¹ at hh
  have ha1 : (a:ℂ)=1 := by
    have h := inv_injective hh
    linear_combination -2*h
  have h := mem_ball_zero_iff.mp a.property
  rw [ha1,norm_one] at h
  exact (lt_irrefl 1 h)

end
end MathLibrary.ComplexAnalysis
