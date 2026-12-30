import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Identity from a sequence and the necessity of connectedness -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped Topology

/-- Math Workspace anchor: h-f2c2860f25e13ffc
A sequence of points of `E`, eventually distinct from its limit, witnesses accumulation. -/
theorem accPt_of_eventually_mem_ne_tendsto {E : Set ℂ} {a : ℂ} {u : ℕ → ℂ}
    (h : Tendsto u atTop (𝓝 a)) (he : ∀ᶠ n in atTop, u n ∈ E) (hn : ∀ᶠ n in atTop, u n ≠ a) :
    AccPt a (𝓟 E) := by
  have ht : Tendsto u atTop (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr ⟨h, hn⟩
  exact accPt_iff_frequently_nhdsNE.mpr (ht.frequently he.frequently)

/-- Math Workspace anchor: h-f2c2860f25e13ffc
The identity theorem applied to the eventual agreement of a sequence in an open domain. -/
theorem holomorphic_eqOn_of_tendsto_eventually_eq {f g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {u : ℕ → ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (ha : a ∈ U) (ht : Tendsto u atTop (𝓝 a)) (hne : ∀ᶠ n in atTop, u n ≠ a)
    (he : ∀ᶠ n in atTop, u n ∈ U ∧ f (u n) = g (u n)) : EqOn f g U := by
  have hacc : AccPt a (𝓟 {z ∈ U | f z = g z}) := accPt_of_eventually_mem_ne_tendsto ht he hne
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hc ha
    ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hz => hz.2)

private theorem inv_natCast_mem_unitDisk {n : ℕ} (hn : 1 < n) :
    (n : ℂ)⁻¹ ∈ ball 0 1 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  rw [mem_ball_zero_iff, norm_inv, Complex.norm_natCast, inv_lt_one₀ (zero_lt_one.trans hn')]
  exact hn'

private theorem inv_natCast_eventually_ne_zero : ∀ᶠ n : ℕ in atTop, (n : ℂ)⁻¹ ≠ 0 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- Math Workspace anchor: h-f2c2860f25e13ffc
The sampled values determine the actual quadratic throughout the disk, in particular at `I`. -/
theorem disk_eq_quadratic_of_reciprocal_nat {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2))
    (h : ∀ n : ℕ, 2 ≤ n → f ((n : ℂ)⁻¹) = 1 - ((n : ℂ) ^ 2)⁻¹) :
    EqOn f (fun z => 1 - z ^ 2) (ball 0 2) ∧ f I = 2 := by
  have hg : DifferentiableOn ℂ (fun z : ℂ => 1 - z ^ 2) (ball 0 2) :=
    ((differentiable_id.pow 2).const_sub 1).differentiableOn
  have he : EqOn f (fun z => 1 - z ^ 2) (ball 0 2) := by
    apply holomorphic_eqOn_of_tendsto_eventually_eq (a := 0) (u := fun n : ℕ => (n : ℂ)⁻¹)
      isOpen_ball (convex_ball _ _).isPreconnected hf hg (mem_ball_self (by norm_num))
      tendsto_inv_atTop_nhds_zero_nat inv_natCast_eventually_ne_zero
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    refine ⟨ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (inv_natCast_mem_unitDisk (by omega)), ?_⟩
    simpa only [inv_pow] using h n hn
  refine ⟨he, ?_⟩
  have hi : I ∈ ball (0 : ℂ) 2 := by norm_num [mem_ball_zero_iff]
  rw [he hi]
  change 1 - I ^ 2 = 2
  rw [I_sq]
  ring

/-- Math Workspace anchor: h-f5c8a484a0366995
The two disjoint unit disks with centers `0` and `3`. -/
def disconnectedUnitDisks : Set ℂ := ball 0 1 ∪ ball 3 1

/-- Math Workspace anchor: h-f5c8a484a0366995
On these disks the first component has value `0`, and the second has value `1`. -/
noncomputable def disconnectedDiskFunction (z : ℂ) : ℂ := by
  classical
  exact if z ∈ ball 0 1 then 0 else 1

private theorem disconnectedUnitDisks_disjoint : Disjoint (ball (0 : ℂ) 1) (ball 3 1) := by
  apply Set.disjoint_left.mpr
  intro z hz₀ hz₃
  rw [mem_ball_zero_iff] at hz₀
  rw [mem_ball, dist_eq_norm] at hz₃
  have h := norm_add_le z (3 - z)
  rw [show z + (3 - z) = (3 : ℂ) by ring, norm_sub_rev, Complex.norm_ofNat] at h
  linarith

/-- Math Workspace anchor: h-f5c8a484a0366995 -/
theorem disconnectedUnitDisks_not_connected : ¬ IsConnected disconnectedUnitDisks := by
  intro h
  have h₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have h₃ : (3 : ℂ) ∈ ball 3 1 := mem_ball_self zero_lt_one
  have hs : disconnectedUnitDisks ⊆ ball 0 1 :=
    h.isPreconnected.subset_left_of_subset_union isOpen_ball isOpen_ball disconnectedUnitDisks_disjoint
      Subset.rfl ⟨0, Or.inl h₀, h₀⟩
  exact Set.disjoint_left.mp disconnectedUnitDisks_disjoint (hs (Or.inr h₃)) h₃

/-- Math Workspace anchor: h-f5c8a484a0366995 -/
theorem disconnectedDiskFunction_holomorphic : DifferentiableOn ℂ disconnectedDiskFunction disconnectedUnitDisks := by
  intro z hz
  obtain hz | hz := hz
  · refine ((differentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [disconnectedDiskFunction, hw]
  · refine ((differentiableAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hn := fun h => Set.disjoint_left.mp disconnectedUnitDisks_disjoint h hw
    simp only [disconnectedDiskFunction, if_neg hn]

/-- Math Workspace anchor: h-f5c8a484a0366995 -/
theorem disconnectedDiskFunction_values :
    (∀ z ∈ ball (0 : ℂ) 1, disconnectedDiskFunction z = 0) ∧
      (∀ z ∈ ball (3 : ℂ) 1, disconnectedDiskFunction z = 1) := by
  refine ⟨fun z hz => by simp [disconnectedDiskFunction, hz], fun z hz => ?_⟩
  have hn := fun h => Set.disjoint_left.mp disconnectedUnitDisks_disjoint h hz
  simp only [disconnectedDiskFunction, if_neg hn]

/-- Math Workspace anchor: h-f5c8a484a0366995 -/
theorem disconnectedDiskFunction_identity_counterexample :
    IsOpen disconnectedUnitDisks ∧ ¬ IsConnected disconnectedUnitDisks ∧
      DifferentiableOn ℂ disconnectedDiskFunction disconnectedUnitDisks ∧
      AccPt 0 (𝓟 {z ∈ disconnectedUnitDisks | disconnectedDiskFunction z = 0}) ∧
      (0 : ℂ) ∈ disconnectedUnitDisks ∧ (3 : ℂ) ∈ disconnectedUnitDisks ∧ disconnectedDiskFunction 3 = 1 := by
  have h₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have h₃ : (3 : ℂ) ∈ ball 3 1 := mem_ball_self zero_lt_one
  refine ⟨isOpen_ball.union isOpen_ball, disconnectedUnitDisks_not_connected,
    disconnectedDiskFunction_holomorphic, ?_, Or.inl h₀, Or.inr h₃, disconnectedDiskFunction_values.2 _ h₃⟩
  apply accPt_of_eventually_mem_ne_tendsto (u := fun n : ℕ => (n : ℂ)⁻¹) tendsto_inv_atTop_nhds_zero_nat
    ?_ inv_natCast_eventually_ne_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hz := inv_natCast_mem_unitDisk (n := n) (by omega)
  exact ⟨Or.inl hz, disconnectedDiskFunction_values.1 _ hz⟩

/-- Math Workspace anchor: h-73a5a005ff113661
Clearing the denominator creates a holomorphic function on the entire disk and exposes the
contradiction at `I`. -/
theorem no_disk_holomorphic_reciprocal_quadratic_samples :
    ¬ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 2) ∧
      ∀ n : ℕ, 0 < n → f ((n : ℂ)⁻¹) = (n : ℂ) ^ 2 / ((n : ℂ) ^ 2 + 1) := by
  rintro ⟨f, hf, h⟩
  let H := fun z : ℂ => (1 + z ^ 2) * f z - 1
  have hH : DifferentiableOn ℂ H (ball 0 2) :=
    (((differentiable_id.pow 2).const_add 1).differentiableOn.mul hf).sub_const 1
  have he : EqOn H 0 (ball 0 2) := by
    apply holomorphic_eqOn_of_tendsto_eventually_eq (a := 0) (u := fun n : ℕ => (n : ℂ)⁻¹)
      isOpen_ball (convex_ball _ _).isPreconnected hH (differentiableOn_const (0 : ℂ))
      (mem_ball_self (by norm_num))
      tendsto_inv_atTop_nhds_zero_nat inv_natCast_eventually_ne_zero
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    refine ⟨ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (inv_natCast_mem_unitDisk (by omega)), ?_⟩
    have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn₁ : (n : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 1).ne'
    change (1 + ((n : ℂ)⁻¹) ^ 2) * f ((n : ℂ)⁻¹) - 1 = 0
    rw [h n (by omega)]
    field_simp
    exact sub_self _
  have hi : I ∈ ball (0 : ℂ) 2 := by norm_num [mem_ball_zero_iff]
  have hc := he hi
  change (1 + I ^ 2) * f I - 1 = 0 at hc
  simp [I_sq] at hc

end MathLibrary.ComplexAnalysis
