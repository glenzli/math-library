import MathLibrary.ComplexAnalysis.Chapter6Singularities

/-! # Singularities of quotients from the two Taylor orders -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped ENat NNReal Topology

private theorem finiteAnalyticOrder_Taylor_factor {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R)) (hfinite : analyticOrderAt f a ≠ ⊤) :
    let n := analyticOrderNatAt f a
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ EqOn f (fun z => (z - a) ^ n * g z) (ball a R) ∧
      g a = centeredTaylorCoefficient f a n ∧ g a ≠ 0 := by
  let n := analyticOrderNatAt f a
  have hfa := hf.analyticAt (ball_mem_nhds _ hR)
  have ⟨hn, hl⟩ := (analyticOrderAt_eq_firstTaylorCoefficient hfa n).mp (Nat.cast_analyticOrderNatAt hfinite).symm
  have ⟨han, he, hc, _⟩ := centeredTaylor_first_factor hR hf hn hl
  exact ⟨_, han a (mem_ball_self hR), he, hc, hc.symm ▸ hn⟩

/-- Math Workspace anchor: h-df1529f458b1ea03
A denominator with a finite local order is nonzero on some punctured subdisk. -/
theorem holomorphic_quotient_nonvanishing_disk {p q : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hp : DifferentiableOn ℂ p (ball a R)) (hq : DifferentiableOn ℂ q (ball a R))
    (hq₀ : ¬ ∀ᶠ z in 𝓝 a, q z = 0) :
    ∃ r ∈ Ioc 0 (R : ℝ), (∀ z ∈ puncturedDisk a r, q z ≠ 0) ∧
      DifferentiableOn ℂ (fun z => p z / q z) (puncturedDisk a r) := by
  obtain ⟨g, hg, he, _, hg₀⟩ := finiteAnalyticOrder_Taylor_factor hR hq (mt analyticOrderAt_eq_top.mp hq₀)
  have hball : ∀ᶠ z in 𝓝[≠] a, z ∈ ball a R := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)
  have hne : ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 := (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ z in 𝓝[≠] a, q z ≠ 0 := by
    filter_upwards [hball, self_mem_nhdsWithin, hne] with z hz hza hn
    rw [he hz]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hza)) hn
  obtain ⟨r, hr, h⟩ := exists_puncturedSubdisk_of_eventually hR hall
  have hsub : puncturedDisk a r ⊆ ball a R := fun _ hz => ball_subset_ball hr.2 hz.1
  exact ⟨r, hr, h, (hp.mono hsub).div (hq.mono hsub) h⟩

/-- Math Workspace anchor: h-df1529f458b1ea03 -/
theorem quotient_of_locally_zero_numerator {p q : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hp₀ : ∀ᶠ z in 𝓝 a, p z = 0) : HolomorphicExtensionInDisk (fun z => p z / q z) 0 a R := by
  refine (holomorphicExtensionInDisk_iff_eventuallyEq hR).mpr ⟨analyticAt_const, ?_⟩
  exact (hp₀.filter_mono nhdsWithin_le_nhds).mono fun z hz => by simp [hz]

/-- Math Workspace anchor: h-df1529f458b1ea03
For finite orders `m` and `n`, the quotient has exponent `m-n` and a nonvanishing analytic
factor whose value is the ratio of the two leading Taylor coefficients. -/
theorem holomorphic_quotient_finite_order_factor {p q : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hp : DifferentiableOn ℂ p (ball a R)) (hq : DifferentiableOn ℂ q (ball a R))
    (hp₀ : ¬ ∀ᶠ z in 𝓝 a, p z = 0) (hq₀ : ¬ ∀ᶠ z in 𝓝 a, q z = 0) :
    let m := analyticOrderNatAt p a
    let n := analyticOrderNatAt q a
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w a ∧ w a ≠ 0 ∧
      w a = centeredTaylorCoefficient p a m / centeredTaylorCoefficient q a n ∧
      ∀ᶠ z in 𝓝[≠] a, p z / q z = (z - a) ^ ((m : ℤ) - (n : ℤ)) * w z := by
  intro m n
  obtain ⟨u, hu, he₁, h₁, hu₀⟩ := finiteAnalyticOrder_Taylor_factor hR hp (mt analyticOrderAt_eq_top.mp hp₀)
  obtain ⟨v, hv, he₂, h₂, hv₀⟩ := finiteAnalyticOrder_Taylor_factor hR hq (mt analyticOrderAt_eq_top.mp hq₀)
  have hball : ∀ᶠ z in 𝓝[≠] a, z ∈ ball a R := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)
  refine ⟨fun z => u z / v z, hu.div hv hv₀, div_ne_zero hu₀ hv₀, ?_, ?_⟩
  · change u a / v a = _
    rw [h₁, h₂]
  · filter_upwards [hball, self_mem_nhdsWithin] with z hz hza
    rw [he₁ hz, he₂ hz, zpow_sub₀ (sub_ne_zero.mpr hza), zpow_natCast, zpow_natCast, div_mul_div_comm]

/-- Math Workspace anchor: h-df1529f458b1ea03
The comparison of finite Taylor orders gives the exact extension value or pole order. -/
theorem holomorphic_quotient_finite_order_classification {p q : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hp : DifferentiableOn ℂ p (ball a R)) (hq : DifferentiableOn ℂ q (ball a R))
    (hp₀ : ¬ ∀ᶠ z in 𝓝 a, p z = 0) (hq₀ : ¬ ∀ᶠ z in 𝓝 a, q z = 0) :
    let m := analyticOrderNatAt p a
    let n := analyticOrderNatAt q a
    let f := fun z => p z / q z
    (n < m → ∃ F, HolomorphicExtensionInDisk f F a R ∧ F a = 0) ∧
      (m = n → ∃ F, HolomorphicExtensionInDisk f F a R ∧
        F a = centeredTaylorCoefficient p a m / centeredTaylorCoefficient q a n) ∧
      (m < n → PoleOrderInDisk f a R (n - m)) := by
  intro m n f
  obtain ⟨w, hw, hw₀, hval, heq⟩ := holomorphic_quotient_finite_order_factor hR hp hq hp₀ hq₀
  have heq' : ∀ᶠ z in 𝓝[≠] a, f z = (z - a) ^ ((m : ℤ) - (n : ℤ)) * w z := heq
  refine ⟨?_, ?_, ?_⟩
  · intro hmn
    let F := fun z => (z - a) ^ (m - n) * w z
    have hFa : AnalyticAt ℂ F a := ((analyticAt_id.sub analyticAt_const).pow _).mul hw
    refine ⟨F, (holomorphicExtensionInDisk_iff_eventuallyEq hR).mpr ⟨hFa, ?_⟩, ?_⟩
    · have he : (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ) := by omega
      filter_upwards [heq'] with z hz
      simpa only [F, he, zpow_natCast] using hz.symm
    · simp [F, zero_pow (Nat.sub_ne_zero_of_lt hmn)]
  · intro hmn
    refine ⟨w, (holomorphicExtensionInDisk_iff_eventuallyEq hR).mpr ⟨hw, ?_⟩, hval⟩
    have he : (m : ℤ) - (n : ℤ) = 0 := by omega
    filter_upwards [heq'] with z hz
    simpa only [he, zpow_zero, one_mul] using hz.symm
  · intro hmn
    refine (poleOrderInDisk_iff_eventuallyEq hR).mpr ⟨Nat.sub_pos_of_lt hmn, w, hw, hw₀, ?_⟩
    have he : (m : ℤ) - (n : ℤ) = -((n - m : ℕ) : ℤ) := by omega
    simpa only [he] using heq'

end MathLibrary.ComplexAnalysis
