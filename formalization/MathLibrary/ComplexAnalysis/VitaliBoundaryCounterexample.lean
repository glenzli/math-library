import MathLibrary.ComplexAnalysis.MontelNormalFamilies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology ENNReal

noncomputable section

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem vitali_locally_uniform_of_interior_accumulation {U E : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hEU : E ⊆ U)
    {a : ℂ} (ha : a ∈ U) (hacc : AccPt a (𝓟 E))
    {F : ℕ→ℂ→ℂ} (hHol : ∀ n, DifferentiableOn ℂ (F n) U)
    (hB : IsLocallyUniformlyBoundedFamily (Set.range F) U)
    (hE : ∀ z∈E, ∃ l : ℂ, Tendsto (fun n => F n z) atTop (𝓝 l)) :
    ∃ f : ℂ→ℂ, DifferentiableOn ℂ f U ∧ TendstoLocallyUniformlyOn F f atTop U := by
  have hfamily : ∀ g∈Set.range F, DifferentiableOn ℂ g U := by
    rintro _ ⟨n,rfl⟩
    exact hHol n
  obtain ⟨f,φ,hφ,hf,hfd⟩ := finite_montel_holomorphic_subsequence hU hfamily hB F
    (fun n => ⟨n,rfl⟩)
  refine ⟨f,hfd,?_⟩
  rw [locallyUniformlyOn_iff_compact_sup_error hU]
  intro K hne hKU hK
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨g,ψ,hψ,hg,hgd⟩ := finite_montel_holomorphic_subsequence hU hfamily hB (F ∘ ns)
    (fun n => ⟨ns n,rfl⟩)
  have heq : EqOn g f E := by
    intro z hz
    obtain ⟨l,hl⟩ := hE z hz
    have h1 := tendsto_nhds_unique (hf.tendsto_at (hEU hz)) (hl.comp hφ.tendsto_atTop)
    have h2 := tendsto_nhds_unique (hg.tendsto_at (hEU hz)) (hl.comp (hns.comp hψ.tendsto_atTop))
    exact h2.trans h1.symm
  have hfg : EqOn g f U := (hgd.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hfd.analyticOnNhd hU) hc.isPreconnected ha
    ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz => heq hz)
  refine ⟨ψ,?_⟩
  have hloc := hg.congr_right (fun z hz => hfg hz)
  exact (locallyUniformlyOn_iff_compact_sup_error hU _ _).mp hloc K hne hKU hK

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
def oscillatoryDiskBase (z : ℂ) : ℂ := Complex.sin (1/(1-z))

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
def oscillatoryDiskFamily (n : ℕ) (z : ℂ) : ℂ := (-1:ℂ)^n*oscillatoryDiskBase z

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
def oscillatoryDiskZero (k : ℕ) : ℂ :=
  (1-1/(((k:ℝ)+1)*Real.pi):ℝ)

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
def oscillatoryDiskTest : ℂ := (1-2/Real.pi:ℝ)

private theorem one_minus_disk_ne {z : ℂ} (hz : z∈ball (0:ℂ) 1) : 1-z≠0 := by
  intro h
  have he : z=1 := by linear_combination -h
  rw [he,mem_ball_zero_iff,norm_one] at hz
  exact (lt_irrefl 1 hz)

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskBase_holomorphic :
    DifferentiableOn ℂ oscillatoryDiskBase (ball (0:ℂ) 1) := by
  unfold oscillatoryDiskBase
  have hd : DifferentiableOn ℂ (fun z : ℂ => 1/(1-z)) (ball (0:ℂ) 1) :=
    (differentiableOn_const (1:ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) (ball 0 1)).div ((differentiableOn_const (1:ℂ)).sub differentiableOn_id) (fun _ hz => one_minus_disk_ne hz)
  exact Complex.differentiable_sin.comp_differentiableOn hd

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskFamily_holomorphic (n : ℕ) :
    DifferentiableOn ℂ (oscillatoryDiskFamily n) (ball (0:ℂ) 1) :=
  oscillatoryDiskBase_holomorphic.const_mul _

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskFamily_bounded :
    IsLocallyUniformlyBoundedFamily (Set.range oscillatoryDiskFamily) (ball (0:ℂ) 1) := by
  intro K hne hKU hK
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (oscillatoryDiskBase_holomorphic.continuousOn.mono hKU)
  refine ⟨M,?_⟩
  intro g hg z hz
  obtain ⟨n,rfl⟩ := hg
  rw [oscillatoryDiskFamily,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact hM z hz

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskZero_inside (k : ℕ) : oscillatoryDiskZero k∈ball (0:ℂ) 1 := by
  have hd : 0<((k:ℝ)+1)*Real.pi := by positivity
  have hd1 : 1≤((k:ℝ)+1)*Real.pi := by
    nlinarith [Real.pi_gt_three,Nat.cast_nonneg (α:=ℝ) k,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) Real.pi_pos.le]
  have hp : 0<1/(((k:ℝ)+1)*Real.pi) := by positivity
  have hle : 1/(((k:ℝ)+1)*Real.pi)≤1 := (div_le_iff₀ hd).mpr (by linarith)
  apply mem_ball_zero_iff.mpr
  rw [oscillatoryDiskZero,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskZero_injective : Injective oscillatoryDiskZero := by
  intro i j h
  unfold oscillatoryDiskZero at h
  have h' := Complex.ofReal_injective h
  have he : (1:ℝ)/(((i:ℝ)+1)*Real.pi)=1/(((j:ℝ)+1)*Real.pi) := by linarith
  have hh : ((i:ℝ)+1)*Real.pi=((j:ℝ)+1)*Real.pi := inv_injective (by simpa [one_div] using he)
  have hc : (i:ℝ)+1=(j:ℝ)+1 := mul_right_cancel₀ Real.pi_pos.ne' hh
  exact_mod_cast (show (i:ℝ)=(j:ℝ) by linarith)

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskZero_limit : Tendsto oscillatoryDiskZero atTop (𝓝 1) := by
  have hr : Tendsto (fun k : ℕ => 1/(((k:ℝ)+1)*Real.pi)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const Real.pi
    simpa [div_eq_mul_inv, mul_inv_rev, mul_comm] using h
  have he : Tendsto (fun k : ℕ => (1:ℝ)-1/(((k:ℝ)+1)*Real.pi)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hr
  have hh := (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.comp he
  simpa only [Function.comp_def, ofReal_one] using hh

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskZero_annihilates (k : ℕ) :
    oscillatoryDiskBase (oscillatoryDiskZero k)=0 := by
  have hq : (((k:ℝ)+1)*Real.pi)≠0 := by positivity
  have he : 1/(1-oscillatoryDiskZero k)=((k+1:ℕ):ℂ)*(Real.pi:ℂ) := by
    rw [oscillatoryDiskZero,← ofReal_one,← ofReal_sub,← ofReal_div]
    push_cast
    field_simp [hq,Real.pi_pos.ne']
    ring
  rw [oscillatoryDiskBase,he,Complex.sin_nat_mul_pi]

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskTest_inside : oscillatoryDiskTest∈ball (0:ℂ) 1 := by
  have hp : 0<2/Real.pi := by positivity
  have hl : 2/Real.pi≤1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  apply mem_ball_zero_iff.mpr
  rw [oscillatoryDiskTest,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskTest_value : oscillatoryDiskBase oscillatoryDiskTest=1 := by
  have he : 1/(1-oscillatoryDiskTest)=(Real.pi:ℂ)/2 := by
    rw [oscillatoryDiskTest,← ofReal_one,← ofReal_sub,← ofReal_div]
    push_cast
    field_simp [Real.pi_pos.ne']
    ring
  rw [oscillatoryDiskBase,he,Complex.sin_pi_div_two]

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskZeroSet_no_interior_accumulation :
    ∀ a∈ball (0:ℂ) 1, ¬AccPt a (𝓟 (Set.range oscillatoryDiskZero)) := by
  intro a ha hacc
  have he : EqOn oscillatoryDiskBase (fun _ => (0:ℂ)) (ball (0:ℂ) 1) :=
    (oscillatoryDiskBase_holomorphic.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball (0:ℂ) 1).isPreconnected ha
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz => by
        obtain ⟨k,rfl⟩ := hz
        exact oscillatoryDiskZero_annihilates k)
  have h := he oscillatoryDiskTest_inside
  rw [oscillatoryDiskTest_value] at h
  exact one_ne_zero h

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskFamily_pointwise_zero_on_infinite_set :
    (Set.range oscillatoryDiskZero).Infinite ∧ Set.range oscillatoryDiskZero ⊆ ball (0:ℂ) 1 ∧
      ∀ z∈Set.range oscillatoryDiskZero, Tendsto (fun n => oscillatoryDiskFamily n z) atTop (𝓝 0) := by
  refine ⟨Set.infinite_range_of_injective oscillatoryDiskZero_injective,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact oscillatoryDiskZero_inside k
  · rintro _ ⟨k,rfl⟩
    have he : (fun n : ℕ => oscillatoryDiskFamily n (oscillatoryDiskZero k))=fun _=>0 := by
      funext n
      simp [oscillatoryDiskFamily,oscillatoryDiskZero_annihilates]
    rw [he]
    exact tendsto_const_nhds

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskFamily_test_not_convergent :
    ¬∃ l : ℂ, Tendsto (fun n => oscillatoryDiskFamily n oscillatoryDiskTest) atTop (𝓝 l) := by
  rintro ⟨l,h⟩
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have h1 : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 l) := by
    have hh := h.comp he
    apply hh.congr'
    exact Filter.Eventually.of_forall fun n => by
      simp [oscillatoryDiskFamily,oscillatoryDiskTest_value,Even.neg_one_pow (show Even (2*n) from ⟨n,by omega⟩)]
  have h2 : Tendsto (fun _ : ℕ => (-1:ℂ)) atTop (𝓝 l) := by
    have hh := h.comp ho
    apply hh.congr'
    exact Filter.Eventually.of_forall fun n => by
      simp [oscillatoryDiskFamily,oscillatoryDiskTest_value,Odd.neg_one_pow (show Odd (2*n+1) from ⟨n,by omega⟩)]
  have h1' := tendsto_nhds_unique h1 (tendsto_const_nhds (x:=(1:ℂ)))
  have h2' := tendsto_nhds_unique h2 (tendsto_const_nhds (x:=(-1:ℂ)))
  have hc := h2'.symm.trans h1'
  norm_num at hc

/-- Math Workspace anchor: h-a1f899f4128dd2dc -/
theorem oscillatoryDiskFamily_no_local_uniform_limit :
    ¬∃ f : ℂ→ℂ, TendstoLocallyUniformlyOn oscillatoryDiskFamily f atTop (ball (0:ℂ) 1) := by
  rintro ⟨f,hf⟩
  exact oscillatoryDiskFamily_test_not_convergent ⟨f oscillatoryDiskTest,hf.tendsto_at oscillatoryDiskTest_inside⟩

end
end MathLibrary.ComplexAnalysis
