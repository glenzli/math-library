import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory Set
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth compactly supported scalar tests with pointwise absolute value at most one. -/
def BVL1TestAdmissible (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x, |φ x| ≤ 1

private def regularizedSign (δ t : ℝ) : ℝ :=
  t / Real.sqrt (t ^ 2 + δ ^ 2)

private theorem regularizedSign_contDiff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (regularizedSign δ) := by
  unfold regularizedSign
  have hSq : ContDiff ℝ ∞ (fun t : ℝ => t ^ 2 + δ ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact contDiff_id.div (hSq.sqrt fun _ => by positivity) fun _ => by positivity

private theorem regularizedSign_estimates {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |regularizedSign δ t| ≤ 1 ∧ |t| - t * regularizedSign δ t ≤ δ := by
  let a := Real.sqrt (t ^ 2 + δ ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hLower : |t| ≤ a := calc
    _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
    _ ≤ a := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have hUpper : a ≤ |t| + δ := by
    dsimp [a]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg t) hδ.le]
  have hDiv : |t| / a ≤ 1 := (div_le_one ha).mpr hLower
  constructor
  · change |t / a| ≤ 1
    rwa [abs_div, abs_of_pos ha]
  · change |t| - t * (t / a) ≤ δ
    have hIdentity : |t| - t * (t / a) = (|t| / a) * (a - |t|) := by
      field_simp [ha.ne']
      nlinarith [sq_abs t]
    rw [hIdentity]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hLower) hDiv).trans
      (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hUpper))

private theorem abs_pairing_le {φ : E → ℝ} (hφ : BVL1TestAdmissible φ) (x : E) (c : ℝ) :
    |c * φ x| ≤ |c| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg c) (hφ.2.2 x)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

private theorem integrable_bv_test_pairing {f φ : E → ℝ} (hf : Integrable f μ) (hφ : BVL1TestAdmissible φ) :
    Integrable (fun x => f x * φ x) μ :=
  hf.abs.mono' (hf.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_pairing_le hφ x (f x))

variable [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ]

/-- The smooth real test pairings approximate the actual L¹ integral from below. -/
theorem exists_bv_l1_test_pairing_approx {f : E → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, BVL1TestAdmissible φ ∧
      (∫ x, |f x| ∂μ) - ε ≤ ∫ x, f x * φ x ∂μ := by
  obtain ⟨g, hgSupport, hgSmooth, hgApprox⟩ :=
    (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
      (show 0 < ε / 4 by positivity)
  have hgInt : Integrable g μ := hgSmooth.continuous.integrable_of_hasCompactSupport hgSupport
  have hDiff : Integrable (f - g) μ := hf.sub hgInt
  have hApprox : (∫ x, |f x - g x| ∂μ) ≤ ε / 4 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 4)).mp
    have hNorm : ENNReal.ofReal (∫ x, ‖(f - g) x‖ ∂μ) = eLpNorm (f - g) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact ofReal_integral_norm_eq_lintegral_enorm hDiff
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hNorm.le.trans hgApprox
  let K := tsupport g
  let δ := ε / 2 / (μ.real K + 1)
  have hK : IsCompact K := hgSupport
  have hKFinite : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hKRealNonneg : 0 ≤ μ.real K := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδMass : μ.real K * δ ≤ ε / 2 := calc
    _ ≤ (μ.real K + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = _ := by
      dsimp [δ]
      field_simp [show μ.real K + 1 ≠ 0 by positivity]
  let φ := regularizedSign δ ∘ g
  have hφ : BVL1TestAdmissible φ :=
    ⟨(regularizedSign_contDiff hδ).comp hgSmooth,
      hgSupport.comp_left (by simp [regularizedSign]),
      fun x => (regularizedSign_estimates hδ (g x)).1⟩
  have hLoss (x : E) : |g x| - g x * φ x ≤ K.indicator (fun _ => δ) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (regularizedSign_estimates hδ (g x)).2
    · have hxZero : g x = 0 := notMem_support.mp fun hs => hx (subset_tsupport g hs)
      rw [indicator_of_notMem hx, hxZero, abs_zero, zero_mul, sub_zero]
  have hPoint (x : E) : |f x| ≤ f x * φ x + 2 * |f x - g x| + K.indicator (fun _ => δ) x := by
    have hTri : |f x| ≤ |g x| + |f x - g x| := by
      have h := abs_add_le (f x - g x) (g x)
      rw [sub_add_cancel] at h
      linarith
    have hPair : (g x - f x) * φ x ≤ |f x - g x| := calc
      _ ≤ |(g x - f x) * φ x| := le_abs_self _
      _ ≤ |f x - g x| := by simpa only [abs_sub_comm (g x) (f x)] using abs_pairing_le hφ x (g x - f x)
    rw [sub_mul] at hPair
    linarith [hTri, hLoss x, hPair]
  have hPairInt := integrable_bv_test_pairing hf hφ
  have hErrorInt : Integrable (fun x => (2 : ℝ) * |f x - g x|) μ := hDiff.abs.const_mul 2
  have hGapInt : Integrable (K.indicator (fun _ => δ)) μ :=
    (integrableOn_const hKFinite).integrable_indicator hK.measurableSet
  have hIntegral :
      (∫ x, |f x| ∂μ) ≤ (∫ x, f x * φ x ∂μ) + 2 * (∫ x, |f x - g x| ∂μ) + μ.real K * δ := calc
    _ ≤ ∫ x, f x * φ x + 2 * |f x - g x| + K.indicator (fun _ => δ) x ∂μ :=
      integral_mono hf.abs ((hPairInt.add hErrorInt).add hGapInt) hPoint
    _ = (∫ x, f x * φ x + 2 * |f x - g x| ∂μ) + (∫ x, K.indicator (fun _ => δ) x ∂μ) :=
      integral_add (hPairInt.add hErrorInt) hGapInt
    _ = (∫ x, f x * φ x ∂μ) + (∫ x, 2 * |f x - g x| ∂μ) + (∫ x, K.indicator (fun _ => δ) x ∂μ) :=
      congrArg (fun a : ℝ => a + (∫ x, K.indicator (fun _ => δ) x ∂μ)) (integral_add hPairInt hErrorInt)
    _ = _ := by rw [integral_const_mul, integral_indicator_const δ hK.measurableSet, smul_eq_mul]
  exact ⟨φ, hφ, by linarith [hApprox, hδMass]⟩

/-- Any common bound for the signed smooth test pairings bounds the actual L¹ integral. -/
theorem bv_integral_abs_le_of_test_pairings_le {f : E → ℝ} (hf : Integrable f μ) {C : ℝ}
    (hC : ∀ φ : E → ℝ, BVL1TestAdmissible φ → (∫ x, f x * φ x ∂μ) ≤ C) :
    (∫ x, |f x| ∂μ) ≤ C := by
  by_contra hNo
  have hGap : 0 < ((∫ x, |f x| ∂μ) - C) / 2 := by
    exact div_pos (sub_pos.mpr (lt_of_not_ge hNo)) (by norm_num)
  obtain ⟨φ, hφ, hφClose⟩ := exists_bv_l1_test_pairing_approx hf hGap
  linarith [hC φ hφ]

/-- The actual L¹ integral is the supremum of the smooth compactly supported test pairings. -/
theorem bv_l1_norm_eq_test_sup {f : E → ℝ} (hf : Integrable f μ) :
    (⨆ φ : {φ : E → ℝ // BVL1TestAdmissible φ},
      ENNReal.ofReal (∫ x, f x * φ.val x ∂μ)) = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  let T := ⨆ φ : {φ : E → ℝ // BVL1TestAdmissible φ}, ENNReal.ofReal (∫ x, f x * φ.val x ∂μ)
  have hUpper : T ≤ ENNReal.ofReal (∫ x, |f x| ∂μ) := by
    refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
    exact integral_mono (integrable_bv_test_pairing hf φ.property) hf.abs fun x =>
      (le_abs_self _).trans (abs_pairing_le φ.property x (f x))
  have hFinite : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
  refine le_antisymm hUpper ?_
  have hReal : (∫ x, |f x| ∂μ) ≤ T.toReal := by
    refine bv_integral_abs_le_of_test_pairings_le hf fun φ hφ => ?_
    have hInside : ENNReal.ofReal (∫ x, f x * φ x ∂μ) ≤ T :=
      le_iSup (fun ψ : {ψ : E → ℝ // BVL1TestAdmissible ψ} =>
        ENNReal.ofReal (∫ x, f x * ψ.val x ∂μ)) ⟨φ, hφ⟩
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hInside.trans_eq (ENNReal.ofReal_toReal hFinite).symm)
  exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (ENNReal.ofReal_toReal hFinite)

end MathLibrary.GeometricMeasureTheory
