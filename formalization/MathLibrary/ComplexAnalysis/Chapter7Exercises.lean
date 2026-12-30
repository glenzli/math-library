import MathLibrary.ComplexAnalysis.Chapter7Singularities
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Growth, inversion symmetry, and primitives of Laurent series -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Function Metric Real Set
open scoped ENNReal NNReal Topology

/-- The exact coefficient bound from Exercise 7.2, at every admissible small radius. -/
theorem laurentGrowth_coefficient_bound {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℤ → ℂ}
    {ε ρ : ℝ≥0} {M σ : ℝ} (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hε : (ε : ℝ≥0∞) < R)
    (hM : ∀ z ∈ puncturedDisk a ε, ‖f z‖ ≤ M * ‖z - a‖ ^ (-σ))
    (hρ : 0 < ρ) (hρε : ρ < ε) (m : ℕ) :
    ‖c (-(m : ℤ))‖ ≤ M * (ρ : ℝ) ^ ((m : ℝ) - σ) := by
  have hρR := (ENNReal.coe_lt_coe.mpr hρε).trans hε
  have hρ' := NNReal.coe_pos.mpr hρ
  have hB : ∀ z ∈ sphere a ρ, ‖f z‖ ≤ M * (ρ : ℝ) ^ (-σ) := by
    intro z hz
    have hr := mem_sphere_iff_norm.mp hz
    exact hr ▸ hM z (mem_puncturedDisk_iff.mpr ⟨by rwa [hr], by rwa [hr, NNReal.coe_lt_coe]⟩)
  rw [← laurentCircleCoefficient_eq_of_represents hc hρ hρR]
  convert laurentCircleCoefficient_norm_le hρ' hB (-(m : ℤ)) using 1
  rw [neg_neg, ← Real.rpow_intCast, Int.cast_natCast, mul_assoc, ← Real.rpow_add hρ',
    show (m : ℝ) - σ = -σ + m by ring]

/-- The limiting coefficient inequality excludes every integer exponent below `-σ`. -/
theorem laurentGrowth_coefficient_zero {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℤ → ℂ}
    {ε : ℝ≥0} {M σ : ℝ} (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hε₀ : 0 < ε) (hε : (ε : ℝ≥0∞) < R)
    (hM : ∀ z ∈ puncturedDisk a ε, ‖f z‖ ≤ M * ‖z - a‖ ^ (-σ))
    {m : ℕ} (hm : σ < m) :
    c (-(m : ℤ)) = 0 := by
  have hlim : Tendsto (fun ρ : ℝ≥0 => M * (ρ : ℝ) ^ ((m : ℝ) - σ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 ((m : ℝ) - σ) (Or.inr (sub_nonneg.mpr hm.le))).tendsto
    have hu : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ)) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      (continuous_subtype_val.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (sub_pos.mpr hm).ne'] using (h.comp hu).const_mul M
  have hs : ∀ᶠ ρ : ℝ≥0 in 𝓝[>] 0, ρ < ε :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₀)
  have hle : ‖c (-(m : ℤ))‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [self_mem_nhdsWithin, hs] with ρ hρ hρε
    exact laurentGrowth_coefficient_bound hc hε hM hρ hρε m
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Math Workspace anchor: h-6ec8c1fff8736884
A nonnegative real exponent in the growth estimate bounds any pole order by its floor. -/
theorem laurentGrowth_classification {f : ℂ → ℂ} {a : ℂ} {R ε : ℝ≥0} {c : ℤ → ℂ}
    {M σ : ℝ} (hε₀ : 0 < ε) (hε : ε < R) (hσ : 0 ≤ σ)
    (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hM : ∀ z ∈ puncturedDisk a ε, ‖f z‖ ≤ M * ‖z - a‖ ^ (-σ)) :
    RemovableInDisk f a R ∨ ∃ p : ℕ, p ≤ ⌊σ⌋₊ ∧ PoleOrderInDisk f a R p := by
  classical
  have hR := hε₀.trans hε
  have hzero (m : ℕ) (hm : ⌊σ⌋₊ < m) : c (-(m : ℤ)) = 0 :=
    laurentGrowth_coefficient_zero hc hε₀ (ENNReal.coe_lt_coe.mpr hε) hM (Nat.floor_lt hσ |>.mp hm)
  by_cases hall : ∀ n < 0, c n = 0
  · obtain ⟨g, hg, he⟩ := (laurent_removable_iff (ENNReal.coe_pos.mpr hR) hc).2 hall
    exact Or.inl ⟨g, (holomorphicExtensionInDisk_iff_eventuallyEq (NNReal.coe_pos.mpr hR)).2 ⟨hg, he⟩⟩
  · push Not at hall
    obtain ⟨n, hn, hnz⟩ := hall
    let m := (-n).toNat
    have hm : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hmp : 0 < m := by omega
    have hm₀ : c (-(m : ℤ)) ≠ 0 := by simpa [hm] using hnz
    have hmb : m ≤ ⌊σ⌋₊ := le_of_not_gt fun h => hm₀ (hzero m h)
    let p := Nat.findGreatest (fun q => c (-(q : ℤ)) ≠ 0) ⌊σ⌋₊
    have hp : 0 < p := hmp.trans_le (Nat.le_findGreatest hmb hm₀)
    refine Or.inr ⟨p, Nat.findGreatest_le _, (laurent_poleOrderInDisk_iff hR hc hp).2
      ⟨Nat.findGreatest_spec (P := fun q : ℕ => c (-(q : ℤ)) ≠ 0) hmb hm₀, ?_⟩⟩
    intro k hk
    let q := (-k).toNat
    have hq : (q : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hqp : p < q := by omega
    by_cases hqb : ⌊σ⌋₊ < q
    · simpa [hq] using hzero q hqb
    · by_contra hne
      exact hqp.not_ge (Nat.le_findGreatest (le_of_not_gt hqb) (by simpa [hq] using hne))

/-- The same local classification holds for any outer radius, including infinity. -/
theorem laurentGrowth_classification_at_center {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞}
    {ε : ℝ≥0} {c : ℤ → ℂ} {M σ : ℝ} (hε₀ : 0 < ε) (hε : (ε : ℝ≥0∞) < R) (hσ : 0 ≤ σ)
    (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hM : ∀ z ∈ puncturedDisk a ε, ‖f z‖ ≤ M * ‖z - a‖ ^ (-σ)) :
    (∃ g, AnalyticAt ℂ g a ∧ g =ᶠ[𝓝[≠] a] f) ∨
      ∃ p : ℕ, 0 < p ∧ p ≤ ⌊σ⌋₊ ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] a, f z = (z - a) ^ (-(p : ℤ)) * g z := by
  obtain ⟨S, hεS, hSR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hεS' : ε < S := ENNReal.coe_lt_coe.mp hεS
  have hS : (0 : ℝ) < S := NNReal.coe_pos.mpr (hε₀.trans hεS')
  have hcS : LaurentRepresents f a (centeredAnnulus a 0 (S : ℝ≥0∞)) c := by
    intro z hz
    obtain ⟨hinner, houter⟩ := mem_centeredAnnulus.mp hz
    exact hc z (mem_centeredAnnulus.mpr ⟨hinner, houter.trans hSR⟩)
  rcases laurentGrowth_classification hε₀ hεS' hσ hcS hM with ⟨g, hg⟩ | ⟨p, hp, hPole⟩
  · exact Or.inl ⟨g, (holomorphicExtensionInDisk_iff_eventuallyEq hS).mp hg⟩
  · obtain ⟨hp₀, hfactor⟩ := (poleOrderInDisk_iff_eventuallyEq hS).mp hPole
    exact Or.inr ⟨p, hp₀, hp, hfactor⟩

/-- The actual negative monomial attains the bound in Exercise 7.2. -/
theorem laurentGrowth_sharp {a : ℂ} {R : ℝ} {σ : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ)
    (hp : 0 < ⌊σ⌋₊) :
    let p := ⌊σ⌋₊
    let f := fun z : ℂ => (z - a) ^ (-(p : ℤ))
    PoleOrderInDisk f a R p ∧ DifferentiableOn ℂ f (puncturedDisk a R) ∧
      ∃ ε ∈ Ioo 0 R, ∀ z ∈ puncturedDisk a ε, ‖f z‖ ≤ ‖z - a‖ ^ (-σ) := by
  intro p f
  have hdiff : DifferentiableOn ℂ f (puncturedDisk a R) :=
    ((differentiable_id.sub_const a).differentiableOn).zpow
      (Or.inl fun z hz => sub_ne_zero.mpr hz.2)
  refine ⟨⟨hp, R, ⟨hR, le_rfl⟩, fun _ => 1, differentiableOn_const 1, one_ne_zero, ?_⟩, hdiff, ?_⟩
  · intro z _
    change f z = (z - a) ^ (-(p : ℤ)) * 1
    rw [mul_one]
  · obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hR (show (0 : ℝ) < 1 by norm_num))
    refine ⟨ε, ⟨hε, hε'.trans_le (min_le_left _ _)⟩, ?_⟩
    intro z hz
    obtain ⟨hz₀, hzε⟩ := mem_puncturedDisk_iff.mp hz
    change ‖(z - a) ^ (-(p : ℤ))‖ ≤ _
    rw [norm_zpow, ← Real.rpow_intCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_ge hz₀ (hzε.trans hε' |>.le.trans (min_le_right _ _))
      (neg_le_neg (Nat.floor_le hσ))

/-- The inversion annulus of Exercise 7.3. -/
def laurentInversionAnnulus : Set ℂ := centeredAnnulus 0 (1 / 2) 2

theorem mem_laurentInversionAnnulus {z : ℂ} :
    z ∈ laurentInversionAnnulus ↔ 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 := by
  simp [laurentInversionAnnulus, mem_centeredAnnulus, ← ENNReal.coe_ofNat, ← NNReal.coe_lt_coe]

theorem inv_mem_laurentInversionAnnulus {z : ℂ} (hz : z ∈ laurentInversionAnnulus) :
    z⁻¹ ∈ laurentInversionAnnulus := by
  obtain ⟨h₁, h₂⟩ := mem_laurentInversionAnnulus.mp hz
  have hz₀ : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans h₁
  refine mem_laurentInversionAnnulus.mpr ⟨?_, ?_⟩
  · simpa only [norm_inv, one_div] using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) hz₀).2 h₂
  · have h := (inv_lt_inv₀ hz₀ (by norm_num : (0 : ℝ) < 1 / 2)).2 h₁
    simpa [norm_inv] using h

/-- Math Workspace anchor: h-d7b5889601a65337
The symmetry of the original function exchanges its two halves in the Laurent expansion. -/
theorem laurentInversion_coefficients_even {f : ℂ → ℂ} {c : ℤ → ℂ}
    (hc : LaurentRepresents f 0 laurentInversionAnnulus c)
    (he : ∀ z ∈ laurentInversionAnnulus, f z⁻¹ = f z) (n : ℤ) :
    c n = c (-n) := by
  have hsym : LaurentRepresents f 0 laurentInversionAnnulus (fun k => c (-k)) := by
    intro z hz
    have hs := hc.hasSum (inv_mem_laurentInversionAnnulus hz)
    rw [he z hz] at hs
    let e : ℤ ≃ ℤ := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
    have hs' := e.hasSum_iff.mpr hs
    apply LaurentSumsAt.of_hasSum
    refine hs'.congr_fun fun k => ?_
    symm
    change laurentTerm 0 c z⁻¹ (-k) = laurentTerm 0 (fun k => c (-k)) z k
    simp [laurentTerm, zpow_neg]
  have h₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have h₂ : ((1 : ℝ≥0) : ℝ≥0∞) < 2 := by norm_num
  exact (laurentCircleCoefficient_eq_of_represents hc h₁ h₂ n).symm.trans
    (laurentCircleCoefficient_eq_of_represents hsym h₁ h₂ n)

/-- A holomorphic extension through the inner hole forces an inversion-symmetric function
to be the constant Laurent term. -/
theorem laurentInversion_constant_of_holomorphicExtension {f g : ℂ → ℂ} {c : ℤ → ℂ}
    (hc : LaurentRepresents f 0 laurentInversionAnnulus c)
    (hs : ∀ z ∈ laurentInversionAnnulus, f z⁻¹ = f z)
    (hg : DifferentiableOn ℂ g (ball 0 2)) (he : EqOn f g laurentInversionAnnulus) :
    EqOn f (fun _ => c 0) laurentInversionAnnulus := by
  have h₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have h₂ : ((1 : ℝ≥0) : ℝ≥0∞) < 2 := by norm_num
  have hlow (n : ℤ) (hn : n < 0) : c n = 0 := by
    let k := (-n - 1).toNat
    have hk : (k : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
    have hsphere : sphere (0 : ℂ) 1 ⊆ laurentInversionAnnulus := by
      simpa [laurentInversionAnnulus] using (sphere_subset_centeredAnnulus (a := (0 : ℂ)) h₁ h₂)
    rw [← laurentCircleCoefficient_eq_of_represents hc h₁ h₂ n, laurentCircleCoefficient, ← hk]
    simp only [zpow_natCast]
    rw [NNReal.coe_one, circleIntegral.integral_congr zero_le_one
      (g := fun ζ => g ζ * (ζ - 0) ^ k) (fun ζ hz => by simp only [he (hsphere hz)])]
    have hd : DifferentiableOn ℂ (fun z => g z * (z - 0) ^ k) (closedBall 0 1) :=
      (hg.mono (closedBall_subset_ball (by norm_num))).mul (((differentiable_id.sub_const 0).pow k).differentiableOn)
    rw [(hd.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero (by norm_num), smul_zero]
  have hzero (n : ℤ) (hn : n ≠ 0) : c n = 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact hlow n h
    · rw [laurentInversion_coefficients_even hc hs n]
      exact hlow _ (neg_lt_zero.mpr h)
  intro z hz
  have hzsum := hc.hasSum hz
  have hz' : HasSum (laurentTerm 0 c z) (c 0) := by
    simpa [laurentTerm] using (hasSum_single (f := laurentTerm 0 c z) 0
      (fun n hn => by simp [laurentTerm, hzero n hn]))
  exact hzsum.unique hz'

/-- The actual nonconstant example without the extension hypothesis. -/
theorem laurentInversion_nonconstant_example :
    let f := fun z : ℂ => z + z⁻¹
    DifferentiableOn ℂ f laurentInversionAnnulus ∧
      (∀ z ∈ laurentInversionAnnulus, f z⁻¹ = f z) ∧
      ¬ ∃ w, EqOn f (fun _ => w) laurentInversionAnnulus := by
  intro f
  refine ⟨differentiableOn_id.add (differentiableOn_id.inv ?_), fun z _ => by simp [f, add_comm], ?_⟩
  · intro z hz h
    change z = 0 at h
    subst z
    norm_num at hz ⊢
    have hb := (mem_laurentInversionAnnulus.mp hz).1
    norm_num at hb
  · rintro ⟨w, hw⟩
    have h₁ : (1 : ℂ) ∈ laurentInversionAnnulus := mem_laurentInversionAnnulus.mpr (by norm_num)
    have h₂ : (-1 : ℂ) ∈ laurentInversionAnnulus := mem_laurentInversionAnnulus.mpr (by norm_num)
    have he := (hw h₁).trans (hw h₂).symm
    norm_num [f] at he

/-- The integrated Laurent term. The value for exponent -1 is zero by the convention
for division by zero, so there is no logarithmic term. -/
noncomputable def laurentPrimitiveTerm (a : ℂ) (c : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  c n / ((n + 1 : ℤ) : ℂ) * (z - a) ^ (n + 1)

private theorem laurentPrimitiveTerm_hasDerivAt {a z : ℂ} {c : ℤ → ℂ}
    (h : c (-1) = 0) (hz : z ≠ a) (n : ℤ) :
    HasDerivAt (laurentPrimitiveTerm a c n) (laurentTerm a c z n) z := by
  by_cases hn : n = -1
  · subst n
    have he : laurentPrimitiveTerm a c (-1) = fun _ => 0 := funext fun w => by simp [laurentPrimitiveTerm, h]
    rw [he]
    simpa [laurentTerm, h] using hasDerivAt_const z (0 : ℂ)
  · have hnn : n + 1 ≠ 0 := by omega
    have hn' : ((n + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnn
    have hD := (hasDerivAt_zpow (n + 1) (z - a) (Or.inl (sub_ne_zero.mpr hz))).comp z
      ((hasDerivAt_id z).sub_const a)
    have hmul := hD.const_mul (c n / ((n + 1 : ℤ) : ℂ))
    change HasDerivAt (laurentPrimitiveTerm a c n)
      (c n / ((n + 1 : ℤ) : ℂ) * (((n + 1 : ℤ) : ℂ) * (z - a) ^ (n + 1 - 1) * 1)) z at hmul
    rw [mul_one, add_sub_cancel_right, ← mul_assoc, div_mul_cancel₀ _ hn'] at hmul
    exact hmul

private theorem laurentPrimitiveTerm_norm_le {a : ℂ} {c : ℤ → ℂ} (n : ℤ) (z : ℂ) (hz : z ≠ a) :
    ‖laurentPrimitiveTerm a c n z‖ ≤ ‖z - a‖ * ‖laurentTerm a c z n‖ := by
  by_cases hn : n + 1 = 0
  · simp [laurentPrimitiveTerm, hn, mul_nonneg]
  · have hnorm : 1 ≤ ‖((n + 1 : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
    rw [laurentPrimitiveTerm, laurentTerm, zpow_add₀ (sub_ne_zero.mpr hz), zpow_one]
    simp only [norm_mul, norm_div]
    calc
      _ ≤ ‖c n‖ * (‖(z - a) ^ n‖ * ‖z - a‖) :=
        mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hnorm) (by positivity)
      _ = _ := by ring

theorem laurentPrimitive_hasDerivAt {f : ℂ → ℂ} {a z : ℂ} {r : ℝ≥0} {R : ℝ≥0∞} {c : ℤ → ℂ}
    (hc : LaurentRepresents f a (centeredAnnulus a r R) c) (hzero : c (-1) = 0)
    (hz : z ∈ centeredAnnulus a r R) :
    HasDerivAt (fun w => ∑' n : ℤ, laurentPrimitiveTerm a c n w) (f z) z := by
  obtain ⟨α, β, hα, hαz, hzβ, hβ⟩ := exists_laurent_inner_outer_radii hz
  have hαβ : α ≤ β := (NNReal.coe_lt_coe.mp (hαz.trans hzβ)).le
  have hmem : z ∈ centeredAnnulus a α (β : ℝ≥0∞) :=
    mem_centeredAnnulus.mpr ⟨hαz, ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hzβ)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_centeredAnnulus a α β) z hmem
  obtain ⟨bPlus, bMinus, hPlus, hMinus, hb⟩ := laurentRepresents_geometric_bounds hc hα hαβ hβ
  let B : ℤ → ℝ
    | Int.ofNat k => bPlus k
    | Int.negSucc k => bMinus k
  have hB : Summable B := Summable.of_nat_of_neg_add_one hPlus hMinus
  have hb' (k : ℤ) (w : ℂ) (hw : w ∈ ball z δ) : ‖laurentTerm a c w k‖ ≤ B k := by
    have hw' := mem_centeredAnnulus.mp (hball hw)
    have hw'' : w ∈ closedBall a β \ ball a α := by
      refine ⟨?_, fun hw => hw'.1.not_ge (mem_ball_iff_norm.mp hw).le⟩
      rw [mem_closedBall, dist_eq_norm]
      exact (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hw'.2)).le
    cases k with
    | ofNat k => exact (hb k w hw'').1
    | negSucc k => exact (hb k w hw'').2
  have hne (w : ℂ) (hw : w ∈ ball z δ) : w ≠ a :=
    ne_of_mem_of_not_mem (hball hw) (center_not_mem_centeredAnnulus a α β)
  have hs : Summable (fun n : ℤ => laurentPrimitiveTerm a c n z) :=
    .of_norm_bounded (hB.mul_left ‖z - a‖) fun n =>
      (laurentPrimitiveTerm_norm_le n z (hne z (mem_ball_self hδ))).trans
        (mul_le_mul_of_nonneg_left (hb' n z (mem_ball_self hδ)) (norm_nonneg _))
  have hd := hasDerivAt_tsum_of_isPreconnected (g := laurentPrimitiveTerm a c)
    (g' := fun n w => laurentTerm a c w n) hB isOpen_ball (convex_ball z δ).isPreconnected
    (fun n w hw => laurentPrimitiveTerm_hasDerivAt hzero (hne w hw) n) hb' (mem_ball_self hδ) hs (mem_ball_self hδ)
  rwa [(hc.hasSum hz).tsum_eq] at hd

/-- Math Workspace anchor: h-a51846a0a820bb1a
A global primitive exists precisely when the coefficient of exponent -1 vanishes. -/
theorem laurentPrimitive_exists_iff {f : ℂ → ℂ} {a : ℂ} {r : ℝ≥0} {R : ℝ≥0∞} {c : ℤ → ℂ}
    (hr : (r : ℝ≥0∞) < R) (hc : LaurentRepresents f a (centeredAnnulus a r R) c) :
    (∃ F : ℂ → ℂ, ∀ z ∈ centeredAnnulus a r R, HasDerivAt F (f z) z) ↔ c (-1) = 0 := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨ρ, hρ₁, hρ₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hρ := ENNReal.coe_lt_coe.mp hρ₁
    have hzero := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (NNReal.coe_nonneg ρ)
      (fun z hz => (hF z (sphere_subset_centeredAnnulus hρ hρ₂ hz)).hasDerivWithinAt)
    rw [← laurentCircleCoefficient_eq_of_represents hc hρ hρ₂, laurentCircleCoefficient]
    simpa using hzero
  · exact fun h => ⟨_, fun _ hz => laurentPrimitive_hasDerivAt hc h hz⟩

end MathLibrary.ComplexAnalysis
