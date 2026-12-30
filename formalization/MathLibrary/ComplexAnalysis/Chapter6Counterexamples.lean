import MathLibrary.ComplexAnalysis.Chapter6Singularities
import MathLibrary.ComplexAnalysis.ComplexDerivativeBasics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Accumulating punctures and direction-dependent singular behavior -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-- Math Workspace anchor: h-7a55f5ea0d65f23c
The actual domain of the reciprocal of `sin(1/z)`. -/
def reciprocalSineInvDomain : Set ℂ := {z | z ≠ 0 ∧ Complex.sin z⁻¹ ≠ 0}

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
noncomputable def reciprocalSineInv (z : ℂ) : ℂ := (Complex.sin z⁻¹)⁻¹

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
noncomputable def reciprocalSineHole (n : ℕ) : ℂ := ((n : ℂ) * (Real.pi : ℂ))⁻¹

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
noncomputable def reciprocalSineHoleApproach (n : ℕ) (t : ℝ) : ℂ :=
  ((n : ℂ) * (Real.pi : ℂ) + (t : ℂ))⁻¹

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineInv_holomorphic :
    IsOpen reciprocalSineInvDomain ∧ DifferentiableOn ℂ reciprocalSineInv reciprocalSineInvDomain := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.sin z⁻¹) ({0}ᶜ : Set ℂ) :=
    Complex.differentiable_sin.comp_differentiableOn (differentiableOn_id.inv fun _ hz => hz)
  refine ⟨?_, (hd.mono (fun _ hz => hz.1)).inv fun _ hz => hz.2⟩
  exact hd.continuousOn.isOpen_inter_preimage isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineHole_nonzero_not_mem {n : ℕ} (hn : 0 < n) :
    reciprocalSineHole n ≠ 0 ∧ reciprocalSineHole n ∉ reciprocalSineInvDomain := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hπ), fun h => h.2 ?_⟩
  rw [reciprocalSineHole, inv_inv]
  exact Complex.sin_eq_zero_iff.mpr ⟨n, by push_cast; rfl⟩

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineHole_tendsto : Tendsto reciprocalSineHole atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℂ) * (Real.pi : ℂ))⁻¹) atTop (𝓝 0)
  simpa only [mul_inv, zero_mul] using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).mul
      (tendsto_const_nhds (x := (Real.pi : ℂ)⁻¹))

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineInv_not_isolated : ¬ IsolatedSingularityOn reciprocalSineInv reciprocalSineInvDomain 0 := by
  rintro ⟨_, _, r, hr, hsub, _⟩
  obtain ⟨n, hn, hball⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (reciprocalSineHole_tendsto.eventually (ball_mem_nhds _ hr))).exists
  have ⟨hne, hnot⟩ := reciprocalSineHole_nonzero_not_mem (zero_lt_one.trans_le hn)
  exact hnot (hsub ⟨hball, hne⟩)

private theorem sin_inv_holeApproach (n : ℕ) (t : ℝ) :
    Complex.sin (reciprocalSineHoleApproach n t)⁻¹ = (((-1 : ℝ) ^ n * Real.sin t : ℝ) : ℂ) := by
  rw [reciprocalSineHoleApproach, inv_inv,
    show (n : ℂ) * (Real.pi : ℂ) + (t : ℂ) = ((t + n * Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_sin, Real.sin_add_nat_mul_pi]

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineHoleApproach_mem_and_norm (n : ℕ) {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi) :
    reciprocalSineHoleApproach n t ∈ reciprocalSineInvDomain ∧
      ‖reciprocalSineInv (reciprocalSineHoleApproach n t)‖ = (Real.sin t)⁻¹ := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have hden : ((n : ℂ) * (Real.pi : ℂ) + (t : ℂ)) ≠ 0 := by
    exact_mod_cast (show 0 < (n : ℝ) * Real.pi + t by positivity).ne'
  refine ⟨⟨inv_ne_zero hden, ?_⟩, ?_⟩
  · rw [sin_inv_holeApproach]
    exact ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hsin.ne')
  · rw [reciprocalSineInv, sin_inv_holeApproach, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hsin]

private theorem eventually_positive_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < r :=
  (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr))

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineHoleApproach_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (reciprocalSineHoleApproach n) (𝓝[>] (0 : ℝ)) (𝓝 (reciprocalSineHole n)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : ContinuousAt (reciprocalSineHoleApproach n) (0 : ℝ) := by
    exact (continuous_const.add continuous_ofReal).continuousAt.inv₀
      (by simpa using mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hπ)
  simpa [reciprocalSineHoleApproach, reciprocalSineHole] using hc.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineHoleApproach_norm_tendsto (n : ℕ) :
    Tendsto (fun t : ℝ => ‖reciprocalSineInv (reciprocalSineHoleApproach n t)‖) (𝓝[>] 0) atTop := by
  have hs₀ : Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sin_zero] using (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hs : Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs₀, (eventually_positive_lt Real.pi_pos).mono fun _ h =>
      Real.sin_pos_of_pos_of_lt_pi h.1 h.2⟩
  refine (tendsto_inv_nhdsGT_zero.comp hs).congr' ?_
  filter_upwards [eventually_positive_lt Real.pi_pos] with t ht
  exact (reciprocalSineHoleApproach_mem_and_norm n ht.1 ht.2).2.symm

/-- Math Workspace anchor: h-7a55f5ea0d65f23c -/
theorem reciprocalSineHole_no_continuous_extension {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ G : ℂ → ℂ, ContinuousAt G (reciprocalSineHole n) ∧
      EqOn G reciprocalSineInv (reciprocalSineInvDomain ∩ ball (reciprocalSineHole n) r) := by
  rintro ⟨G, hG, he⟩
  have ht := reciprocalSineHoleApproach_tendsto hn
  have hfinite := hG.tendsto.norm.comp ht
  have heq : (fun t => ‖reciprocalSineInv (reciprocalSineHoleApproach n t)‖) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => ‖G (reciprocalSineHoleApproach n t)‖) := by
    filter_upwards [eventually_positive_lt Real.pi_pos, ht.eventually (ball_mem_nhds _ hr)] with t hp hb
    rw [he ⟨(reciprocalSineHoleApproach_mem_and_norm n hp.1 hp.2).1, hb⟩]
  exact not_tendsto_nhds_of_tendsto_atTop ((reciprocalSineHoleApproach_norm_tendsto n).congr' heq) _ hfinite

private theorem real_axis_tendsto_zero_punctured : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ofReal_ne_zero.mpr ht

private theorem real_positive_axis_tendsto_zero_punctured : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
  real_axis_tendsto_zero_punctured.mono_left (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)

private theorem real_negative_axis_tendsto_zero_punctured : Tendsto (fun t : ℝ => (-t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ => (-(t : ℂ))) 0 := continuous_ofReal.neg.continuousAt
    simpa only [ofReal_zero, neg_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (ne_of_gt ht))

private theorem not_removable_of_norm_tendsto_atTop_along {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    {u : ℝ → ℂ} {l : Filter ℝ} [NeBot l] (hu : Tendsto u l (𝓝[≠] a))
    (h : Tendsto (fun t => ‖f (u t)‖) l atTop) : ¬ RemovableInDisk f a R := by
  rintro ⟨F, hF⟩
  exact not_tendsto_nhds_of_tendsto_atTop h _ (hF.tendsto.norm.comp hu)

/-- Math Workspace anchor: h-5094cdb97cf65448
Both exact real-axis norm formulas for the function `exp(1/z)`. -/
theorem expReciprocal_norm_axes (t : ℝ) :
    ‖Complex.exp (1 / (t : ℂ))‖ = Real.exp (1 / t) ∧
      ‖Complex.exp (1 / (-(t : ℂ)))‖ = Real.exp (-(1 / t)) := by
  have he : 1 / (t : ℂ) = ((1 / t : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rw [Complex.norm_exp, he, Complex.ofReal_re]
  · rw [Complex.norm_exp, div_neg, he, Complex.neg_re, Complex.ofReal_re]

/-- Math Workspace anchor: h-5094cdb97cf65448 -/
theorem expReciprocal_norm_limits :
    Tendsto (fun t : ℝ => ‖Complex.exp (1 / (t : ℂ))‖) (𝓝[>] 0) atTop ∧
      Tendsto (fun t : ℝ => ‖Complex.exp (1 / (-(t : ℂ)))‖) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 1 / t) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact ⟨(Real.tendsto_exp_atTop.comp ht).congr fun _ => (expReciprocal_norm_axes _).1.symm,
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).congr fun _ =>
      (expReciprocal_norm_axes _).2.symm⟩

/-- Math Workspace anchor: h-5094cdb97cf65448 -/
theorem expReciprocal_essential {R : ℝ} (hR : 0 < R) :
    EssentialInDisk (fun z : ℂ => Complex.exp (1 / z)) 0 R := by
  refine ⟨hR, Complex.differentiable_exp.comp_differentiableOn
    ((differentiableOn_const (1 : ℂ)).div differentiableOn_id fun _ hz => hz.2), ?_, ?_⟩
  · exact not_removable_of_norm_tendsto_atTop_along real_positive_axis_tendsto_zero_punctured
      expReciprocal_norm_limits.1
  · rintro ⟨m, hm⟩
    exact not_tendsto_nhds_of_tendsto_atTop (hm.tendsto_norm_atTop.comp real_negative_axis_tendsto_zero_punctured)
      0 expReciprocal_norm_limits.2

/-- Math Workspace anchor: h-93da94724eb26e1a -/
theorem conjugate_not_removable {R : ℝ} (hR : 0 < R) : ¬ RemovableInDisk (conj : ℂ → ℂ) 0 R := by
  rintro ⟨F, hF⟩
  have hct : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [map_zero] using (continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hcenter := tendsto_nhds_unique hF.tendsto hct
  have ⟨hFa, he⟩ := (holomorphicExtensionInDisk_iff_eventuallyEq hR).mp hF
  have hfull : (conj : ℂ → ℂ) =ᶠ[𝓝 0] F := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
    by_cases h : z = 0
    · simp [h, hcenter]
    · exact (hz h).symm
  exact not_differentiableAt_complex_conjugate 0 (hFa.differentiableAt.congr_of_eventuallyEq hfull)

/-- Math Workspace anchor: h-93da94724eb26e1a -/
theorem conjugate_bounded_continuous_not_removable :
    ContinuousOn (conj : ℂ → ℂ) (puncturedDisk 0 1) ∧
      (∀ z ∈ puncturedDisk (0 : ℂ) 1, ‖conj z‖ < 1) ∧ ¬ RemovableInDisk (conj : ℂ → ℂ) 0 1 := by
  refine ⟨continuous_conj.continuousOn, fun z hz => ?_, conjugate_not_removable zero_lt_one⟩
  simpa using (mem_puncturedDisk_iff.mp hz).2

private theorem real_inverse_square_tendsto_atTop :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[≠] 0) atTop := by
  have hc : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sq_pos_of_ne_zero ht

private theorem imaginary_axis_tendsto_zero_punctured :
    Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hc : ContinuousAt (fun t : ℝ => I * (t : ℂ)) 0 := by fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [ofReal_zero, mul_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht)

/-- Math Workspace anchor: h-93da94724eb26e1a
The exact function used to separate the real-axis limit from the complex limit. -/
noncomputable def expNegativeInverseSquare (z : ℂ) : ℂ := Complex.exp (-(z ^ 2)⁻¹)

/-- Math Workspace anchor: h-93da94724eb26e1a -/
theorem expNegativeInverseSquare_axes (t : ℝ) :
    expNegativeInverseSquare t = (Real.exp (-(t ^ 2)⁻¹) : ℂ) ∧
      ‖expNegativeInverseSquare (I * (t : ℂ))‖ = Real.exp ((t ^ 2)⁻¹) := by
  constructor
  · simp [expNegativeInverseSquare, ofReal_exp]
  · rw [expNegativeInverseSquare, mul_pow, I_sq, neg_one_mul, inv_neg, neg_neg, norm_exp]
    exact congrArg Real.exp (by simp only [← ofReal_pow, ← ofReal_inv, ofReal_re])

/-- Math Workspace anchor: h-93da94724eb26e1a -/
theorem expNegativeInverseSquare_realLimit_not_removable :
    DifferentiableOn ℂ expNegativeInverseSquare (puncturedDisk 0 1) ∧
      Tendsto (fun t : ℝ => expNegativeInverseSquare t) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ => ‖expNegativeInverseSquare (I * (t : ℂ))‖) (𝓝[≠] 0) atTop ∧
      ¬ RemovableInDisk expNegativeInverseSquare 0 1 := by
  have him := (Real.tendsto_exp_atTop.comp real_inverse_square_tendsto_atTop).congr
    fun t => (expNegativeInverseSquare_axes t).2.symm
  have hinv : DifferentiableOn ℂ (fun z : ℂ => (z ^ 2)⁻¹) (puncturedDisk 0 1) :=
    (differentiable_id.pow 2).differentiableOn.inv fun _ hz => pow_ne_zero _ hz.2
  refine ⟨Complex.differentiable_exp.comp_differentiableOn hinv.neg, ?_, him,
    not_removable_of_norm_tendsto_atTop_along imaginary_axis_tendsto_zero_punctured him⟩
  have hr := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp real_inverse_square_tendsto_atTop)
  simpa only [ofReal_zero] using (tendsto_ofReal_iff.mpr hr).congr fun t =>
    (expNegativeInverseSquare_axes t).1.symm

end MathLibrary.ComplexAnalysis
