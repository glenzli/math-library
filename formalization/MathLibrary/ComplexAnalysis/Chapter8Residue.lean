import MathLibrary.ComplexAnalysis.Chapter7Singularities

/-! # The local residue and its computation on a circle -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal NNReal Topology

/-- The coefficient of exponent `-1` in a Laurent representation on a punctured disk.
For functions without any such representation the totalized definition takes value zero. -/
noncomputable def complexResidue (f : ℂ → ℂ) (a : ℂ) : ℂ := by
  classical
  exact if h : ∃ R > (0 : ℝ≥0∞), ∃ c, LaurentRepresents f a (centeredAnnulus a 0 R) c
    then (Classical.choose (Classical.choose_spec h).2) (-1)
    else 0

private theorem laurentCoefficients_eq_on_punctured_overlap {f g : ℂ → ℂ} {a : ℂ}
    {R S : ℝ≥0∞} {c d : ℤ → ℂ} (hR : 0 < R) (hS : 0 < S)
    (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hd : LaurentRepresents g a (centeredAnnulus a 0 S) d)
    (he : EqOn f g (centeredAnnulus a 0 (min R S))) :
    c = d := by
  obtain ⟨ρ, hρ₀, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hR hS)
  have hρ₀' : 0 < ρ := ENNReal.coe_pos.mp hρ₀
  have hρR := hρ.trans_le (min_le_left R S)
  have hρS := hρ.trans_le (min_le_right R S)
  funext n
  rw [← laurentCircleCoefficient_eq_of_represents hc hρ₀' hρR,
    ← laurentCircleCoefficient_eq_of_represents hd hρ₀' hρS]
  unfold laurentCircleCoefficient
  rw [circleIntegral.integral_congr (NNReal.coe_nonneg ρ)
    (fun z hz => by rw [he (sphere_subset_centeredAnnulus hρ₀' hρ hz)])]

/-- Every admissible Laurent representation gives the same residue, including after
restricting to a smaller punctured disk. -/
theorem complexResidue_eq_laurentCoefficient {f : ℂ → ℂ} {a : ℂ}
    {R : ℝ≥0∞} {c : ℤ → ℂ} (hR : 0 < R)
    (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c) :
    complexResidue f a = c (-1) := by
  classical
  have h : ∃ S > (0 : ℝ≥0∞), ∃ d, LaurentRepresents f a (centeredAnnulus a 0 S) d :=
    ⟨R, hR, c, hc⟩
  simp only [complexResidue, dif_pos h]
  exact congrFun (laurentCoefficients_eq_on_punctured_overlap (Classical.choose_spec h).1 hR
    (Classical.choose_spec (Classical.choose_spec h).2) hc (fun _ _ => rfl)) (-1)

/-- Agreement on a punctured disk suffices to identify the residues. -/
theorem complexResidue_congr_puncturedDisk {f g : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (puncturedDisk a R))
    (he : EqOn f g (puncturedDisk a R)) :
    complexResidue f a = complexResidue g a := by
  have hR' := ENNReal.coe_pos.mpr hR
  rw [← centeredAnnulus_zero_eq_puncturedDisk] at hf he
  obtain ⟨c, hc, _⟩ := laurentExpansion_on_annulus hR' hf
  have hg : LaurentRepresents g a (centeredAnnulus a 0 (R : ℝ≥0∞)) c :=
    fun z hz => he hz ▸ hc.1 z hz
  rw [complexResidue_eq_laurentCoefficient hR' hc.1, complexResidue_eq_laurentCoefficient hR' hg]

/-- The residue equals the normalized integral on any positive circle in the punctured disk. -/
theorem complexResidue_eq_normalizedCircleIntegral {f : ℂ → ℂ} {a : ℂ} {r R : ℝ≥0}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (puncturedDisk a R)) :
    complexResidue f a = (2 * π * I : ℂ)⁻¹ • ∮ z in C(a, (r : ℝ)), f z := by
  have hR := ENNReal.coe_pos.mpr (hr.trans hrR)
  rw [← centeredAnnulus_zero_eq_puncturedDisk] at hf
  obtain ⟨c, hc, _⟩ := laurentExpansion_on_annulus hR hf
  rw [complexResidue_eq_laurentCoefficient hR hc.1,
    ← laurentCircleCoefficient_eq_of_represents hc.1 hr (ENNReal.coe_lt_coe.mpr hrR)]
  simp [laurentCircleCoefficient]

/-- Math Workspace anchor: h-b283d740a7540304
A positively oriented small circle integral is `2πi` times the residue. -/
theorem circleIntegral_puncturedDisk_eq_residue {f : ℂ → ℂ} {a : ℂ} {r R : ℝ≥0}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (puncturedDisk a R)) :
    (∮ z in C(a, (r : ℝ)), f z) = (2 * π * I : ℂ) • complexResidue f a := by
  rw [complexResidue_eq_normalizedCircleIntegral hr hrR hf,
    smul_inv_smul₀ Complex.two_pi_I_ne_zero]

/-- Math Workspace anchor: h-b283d740a7540304
A removable singularity contributes zero residue. -/
theorem complexResidue_eq_zero_of_removable {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (puncturedDisk a R))
    (hrem : RemovableInDisk f a R) :
    complexResidue f a = 0 := by
  have hR' := ENNReal.coe_pos.mpr hR
  rw [← centeredAnnulus_zero_eq_puncturedDisk] at hf
  obtain ⟨c, hc, _⟩ := laurentExpansion_on_annulus hR' hf
  obtain ⟨g, hg⟩ := hrem
  have he := (holomorphicExtensionInDisk_iff_eventuallyEq (NNReal.coe_pos.mpr hR)).mp hg
  rw [complexResidue_eq_laurentCoefficient hR' hc.1]
  exact (laurent_removable_iff hR' hc.1).mp ⟨g, he⟩ (-1) (by decide)

private theorem differentiableOn_puncturedDisk_div_center_pow {f g : ℂ → ℂ} {a : ℂ}
    {R : ℝ≥0} {m : ℕ} (hg : DifferentiableOn ℂ g (ball a R))
    (he : EqOn f (fun z => g z / (z - a) ^ m) (puncturedDisk a R)) :
    DifferentiableOn ℂ f (puncturedDisk a R) :=
  ((hg.mono diff_subset).div (((differentiable_id.sub_const a).pow m).differentiableOn)
    (fun _ hz => pow_ne_zero m (sub_ne_zero.mpr hz.2))).congr he

/-- Math Workspace anchor: h-b3474e6d316c487f
Dividing a holomorphic factor by the `m`th centered power makes its Taylor coefficient
of degree `m - 1` the residue. A nonzero center value gives pole order `m`. -/
theorem complexResidue_div_center_pow {f g : ℂ → ℂ} {a : ℂ} {R : ℝ≥0} {m : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hg : DifferentiableOn ℂ g (ball a R))
    (he : EqOn f (fun z => g z / (z - a) ^ m) (puncturedDisk a R)) :
    complexResidue f a = iteratedDeriv (m - 1) g a / (m - 1).factorial ∧
      (g a ≠ 0 → PoleOrderInDisk f a R m) := by
  constructor
  · obtain ⟨r, hr, hrR⟩ := exists_between hR
    have hr' := NNReal.coe_pos.mpr hr
    have hclosed : closedBall a r ⊆ ball a R :=
      closedBall_subset_ball (NNReal.coe_lt_coe.mpr hrR)
    have hsphere : sphere a r ⊆ puncturedDisk a R := by
      rw [← centeredAnnulus_zero_eq_puncturedDisk]
      exact sphere_subset_centeredAnnulus hr (ENNReal.coe_lt_coe.mpr hrR)
    have hdeg : m - 1 + 1 = m := by omega
    change complexResidue f a = centeredTaylorCoefficient g a (m - 1)
    rw [complexResidue_eq_normalizedCircleIntegral hr hrR
      (differentiableOn_puncturedDisk_div_center_pow hg he),
      ← cauchyCircleCoefficient_eq_centeredTaylorCoefficient (hg.mono hclosed) hr',
      cauchyCircleCoefficient, hdeg,
      circleIntegral.integral_congr hr'.le (fun z hz => he (hsphere hz))]
  · intro hga
    refine ⟨hm, R, ⟨NNReal.coe_pos.mpr hR, le_rfl⟩, g, hg, hga, ?_⟩
    intro z hz
    rw [he hz]
    change g z / (z - a) ^ m = (z - a) ^ (-(m : ℤ)) * g z
    rw [zpow_neg, zpow_natCast, div_eq_inv_mul]

/-- Math Workspace anchor: h-b3474e6d316c487f
At exponent one, the normalized factor tends to the residue at the center. -/
theorem tendsto_center_mul_residue_of_div_center {f g : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball a R))
    (he : EqOn f (fun z => g z / (z - a)) (puncturedDisk a R)) :
    Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 (complexResidue f a)) := by
  have hR' := NNReal.coe_pos.mpr hR
  have hres := (complexResidue_div_center_pow (m := 1) hR Nat.one_pos hg
    (fun z hz => by simpa only [pow_one] using he hz)).1
  have hres' : complexResidue f a = g a := by simpa using hres
  have hcont := (hg.continuousOn.continuousAt (ball_mem_nhds a hR')).tendsto
  rw [hres']
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [puncturedDisk_mem_nhdsNE a hR'] with z hz
  rw [he hz, ← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz.2)]

/-- Math Workspace anchor: h-b283d740a7540304
The centered inverse square has zero residue and a genuine second-order pole. -/
theorem complexResidue_inverse_square {a : ℂ} {R : ℝ≥0} (hR : 0 < R) :
    complexResidue (fun z : ℂ => 1 / (z - a) ^ 2) a = 0 ∧
      PoleOrderInDisk (fun z : ℂ => 1 / (z - a) ^ 2) a R 2 := by
  obtain ⟨hres, hpole⟩ := complexResidue_div_center_pow (m := 2) hR (by decide)
    (differentiableOn_const (1 : ℂ))
    (fun _ _ => rfl : EqOn (fun z : ℂ => 1 / (z - a) ^ 2)
      (fun z : ℂ => 1 / (z - a) ^ 2) (puncturedDisk a R))
  exact ⟨by simpa using hres, hpole one_ne_zero⟩

end MathLibrary.ComplexAnalysis
