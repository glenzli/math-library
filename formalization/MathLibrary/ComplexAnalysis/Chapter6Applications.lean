import MathLibrary.ComplexAnalysis.Chapter6Counterexamples
import MathLibrary.ComplexAnalysis.Chapter6Examples
import MathLibrary.ComplexAnalysis.Chapter6Quotients

/-! # Subtraction of a simple pole after scaling -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped Topology

/-- Math Workspace anchor: h-3cafc234d079b6e1
The holomorphic factor of a pole extends the product by the appropriate positive power. -/
theorem PoleOrderInDisk.regularizedExtension {f : ℂ → ℂ} {a : ℂ} {R : ℝ} {m : ℕ}
    (hp : PoleOrderInDisk f a R m) :
    ∃ g, HolomorphicExtensionInDisk (fun z => (z - a) ^ m * f z) g a R ∧ g a ≠ 0 := by
  obtain ⟨_, r, hr, g, hg, hg₀, he⟩ := hp
  refine ⟨g, ⟨r, hr, hg, fun z hz => ?_⟩, hg₀⟩
  change g z = (z - a) ^ m * f z
  rw [he hz]
  dsimp only
  rw [zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hz.2)), one_mul]

/-- Math Workspace anchor: h-3cafc234d079b6e1
The actual difference whose removability selects the coefficient `b`. -/
noncomputable def simplePoleSubtraction (f : ℂ → ℂ) (a : ℂ) (m : ℕ) (b z : ℂ) : ℂ :=
  (z - a) ^ (m - 1) * f z - b / (z - a)

/-- Math Workspace anchor: h-3cafc234d079b6e1 -/
theorem simplePoleSubtraction_eq_differenceQuotient {f g : ℂ → ℂ} {a : ℂ} {R : ℝ} {m : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hg : HolomorphicExtensionInDisk (fun z => (z - a) ^ m * f z) g a R)
    (b : ℂ) : ∀ᶠ z in 𝓝[≠] a, simplePoleSubtraction f a m b z = (g z - b) / (z - a) := by
  have he := (holomorphicExtensionInDisk_iff_eventuallyEq hR).mp hg |>.2
  filter_upwards [he, self_mem_nhdsWithin] with z hz hza
  have hza' := sub_ne_zero.mpr hza
  have hpow : (z - a) ^ m = (z - a) ^ (m - 1) * (z - a) := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  change g z = (z - a) ^ m * f z at hz
  rw [simplePoleSubtraction, hz, hpow, sub_div]
  field_simp

/-- Math Workspace anchor: h-3cafc234d079b6e1
For every `b`, removability is equivalent to `b = g(a)`. The extension for that choice has
center value `g'(a)`. -/
theorem simplePoleSubtraction_removable_iff {f g : ℂ → ℂ} {a : ℂ} {R : ℝ} {m : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hg : HolomorphicExtensionInDisk (fun z => (z - a) ^ m * f z) g a R) :
    (∀ b : ℂ, RemovableInDisk (simplePoleSubtraction f a m b) a R ↔ b = g a) ∧
      HolomorphicExtensionInDisk (simplePoleSubtraction f a m (g a)) (dslope g a) a R ∧
      dslope g a a = deriv g a := by
  have hga := (holomorphicExtensionInDisk_iff_eventuallyEq hR).mp hg |>.1
  have hds : AnalyticAt ℂ (dslope g a) a := by
    obtain ⟨p, hp⟩ := hga
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hrem : HolomorphicExtensionInDisk (simplePoleSubtraction f a m (g a)) (dslope g a) a R := by
    refine (holomorphicExtensionInDisk_iff_eventuallyEq hR).mpr ⟨hds, ?_⟩
    filter_upwards [simplePoleSubtraction_eq_differenceQuotient hR hm hg (g a), self_mem_nhdsWithin] with z hz hza
    rw [hz, dslope_of_ne g hza, slope_fun_def_field]
  refine ⟨fun b => ⟨?_, ?_⟩, hrem, dslope_same _ _⟩
  · rintro ⟨F, hF⟩
    have hlin : Tendsto (fun z : ℂ => z - a) (𝓝[≠] a) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => z - a) a := by fun_prop
      simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({a} : Set ℂ)ᶜ))
    have hz : Tendsto (fun z => (z - a) * simplePoleSubtraction f a m b z) (𝓝[≠] a) (𝓝 0) := by
      simpa only [zero_mul] using hlin.mul hF.tendsto
    have he : (fun z => (z - a) * simplePoleSubtraction f a m b z) =ᶠ[𝓝[≠] a] fun z => g z - b := by
      filter_upwards [simplePoleSubtraction_eq_differenceQuotient hR hm hg b, self_mem_nhdsWithin] with z hz hza
      rw [hz, mul_div_cancel₀ _ (sub_ne_zero.mpr hza)]
    have ht : Tendsto (fun z => g z - b) (𝓝[≠] a) (𝓝 (g a - b)) :=
      (hga.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    exact (sub_eq_zero.mp (tendsto_nhds_unique ht (hz.congr' he))).symm
  · rintro rfl
    exact ⟨_, hrem⟩

/-- Math Workspace anchor: h-3cafc234d079b6e1 -/
theorem PoleOrderInDisk.simplePoleSubtraction_unique {f : ℂ → ℂ} {a : ℂ} {R : ℝ} {m : ℕ}
    (hR : 0 < R) (hp : PoleOrderInDisk f a R m) :
    ∃ g, HolomorphicExtensionInDisk (fun z => (z - a) ^ m * f z) g a R ∧ g a ≠ 0 ∧
      (∀ b, RemovableInDisk (simplePoleSubtraction f a m b) a R ↔ b = g a) ∧
      (∃! b, RemovableInDisk (simplePoleSubtraction f a m b) a R) ∧
      ∃ F, HolomorphicExtensionInDisk (simplePoleSubtraction f a m (g a)) F a R ∧ F a = deriv g a := by
  obtain ⟨g, hg, hg₀⟩ := hp.regularizedExtension
  obtain ⟨he, hF, hval⟩ := simplePoleSubtraction_removable_iff hR hp.1 hg
  exact ⟨g, hg, hg₀, he, ⟨g a, (he _).mpr rfl, fun b hb => (he b).mp hb⟩, _, hF, hval⟩

end MathLibrary.ComplexAnalysis
