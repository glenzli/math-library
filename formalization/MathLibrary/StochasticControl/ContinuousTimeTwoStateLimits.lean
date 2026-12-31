import MathLibrary.StochasticControl.ContinuousTimeAbelLimit
import MathLibrary.StochasticControl.ContinuousTimeResidualExample

/-! The original one-action example's average equation and its exact discounts. -/

open scoped BigOperators Topology
open Filter Set

namespace MathLibrary.StochasticControl.ContinuousTime.ResidualExample

noncomputable section

/-- Math Workspace anchor: h-76b16eda419069f9

The original bias table is normalized at state zero. -/
def singleActionBias (i : Fin 2) : ℝ := if i = 0 then 0 else 1 / 3

/-- Math Workspace anchor: h-76b16eda419069f9

The exact bias and unit-time gain solve both original generator equations. -/
theorem singleAction_average_equation :
    singleActionBias 0 = 0 ∧ ∀ i, (2 / 3 : ℝ) = singleActionRates.generatorMinimum singleActionBias i := by
  refine ⟨by norm_num [singleActionBias], ?_⟩
  obtain ⟨h₀, h₁⟩ := singleAction_generator_rows singleActionBias
  intro i
  fin_cases i
  · change _ = singleActionRates.generatorMinimum singleActionBias 0
    rw [h₀]
    norm_num [singleActionBias]
  · change _ = singleActionRates.generatorMinimum singleActionBias 1
    rw [h₁]
    norm_num [singleActionBias]

/-- Math Workspace anchor: h-76b16eda419069f9

Any reference-normalized solution has the stated numeric gain and bias. -/
theorem singleAction_average_components (g : ℝ) (h : Fin 2 → ℝ) (hz : h 0 = 0)
    (hh : ∀ i, g = singleActionRates.generatorMinimum h i) : g = 2 / 3 ∧ h 1 = 1 / 3 := by
  obtain ⟨h₀, h₁⟩ := singleAction_generator_rows h
  have he₀ := hh 0
  have he₁ := hh 1
  rw [h₀, hz] at he₀
  rw [h₁, hz] at he₁
  exact ⟨by linarith only [he₀, he₁], by linarith only [he₀, he₁]⟩

/-- Math Workspace anchor: h-76b16eda419069f9

The original invariant probabilities are represented as a finite probability distribution. -/
def singleActionStationaryLaw : Distribution (Fin 2) where
  weight i := if i = 0 then 1 / 3 else 2 / 3
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_two]; norm_num

/-- Math Workspace anchor: h-76b16eda419069f9

The invariant weights give identical flow in both directions and the stated stationary cost. -/
theorem singleActionStationaryLaw_flow :
    singleActionStationaryLaw.weight 0 * singleActionRates.rate 0 PUnit.unit 1 =
      singleActionStationaryLaw.weight 1 * singleActionRates.rate 1 PUnit.unit 0 ∧
        singleActionStationaryLaw.mean (fun i => singleActionRates.cost i PUnit.unit) = 2 / 3 := by
  constructor
  · change (1 / 3 : ℝ) * 2 = (2 / 3) * 1
    norm_num
  · rw [Distribution.mean, Fin.sum_univ_two]
    change (1 / 3 : ℝ) * 0 + (2 / 3) * 1 = 2 / 3
    norm_num

/-- Math Workspace anchor: h-ed0bcffc9bb1faa9

The actual source value table is represented by the two stated rational expressions. -/
def singleActionValueAt (ρ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 2 / (ρ * (ρ + 3)) else (ρ + 2) / (ρ * (ρ + 3))

private theorem singleActionValueAt_zero (ρ : ℝ) : singleActionValueAt ρ 0 = 2 / (ρ * (ρ + 3)) := by
  simp [singleActionValueAt]

private theorem singleActionValueAt_one (ρ : ℝ) : singleActionValueAt ρ 1 = (ρ + 2) / (ρ * (ρ + 3)) := by
  simp [singleActionValueAt]

/-- Math Workspace anchor: h-ed0bcffc9bb1faa9

The original generator equations hold for the explicit expression at every positive discount. -/
theorem singleActionValueAt_solves {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 2) :
    ρ * singleActionValueAt ρ i = singleActionRates.generatorMinimum (singleActionValueAt ρ) i := by
  have hsum : 0 < ρ + 3 := by positivity
  obtain ⟨h₀, h₁⟩ := singleAction_generator_rows (singleActionValueAt ρ)
  fin_cases i
  · change ρ * singleActionValueAt ρ 0 = singleActionRates.generatorMinimum (singleActionValueAt ρ) 0
    rw [h₀, singleActionValueAt_zero, singleActionValueAt_one]
    field_simp [hρ.ne', hsum.ne']
    ring
  · change ρ * singleActionValueAt ρ 1 = singleActionRates.generatorMinimum (singleActionValueAt ρ) 1
    rw [h₁, singleActionValueAt_zero, singleActionValueAt_one]
    field_simp [hρ.ne', hsum.ne']
    ring

/-- Math Workspace anchor: h-ed0bcffc9bb1faa9

Any solution of the original discounted generator equations is the explicit table. -/
theorem singleActionValueAt_unique {ρ : ℝ} (hρ : 0 < ρ) (v : Fin 2 → ℝ)
    (hv : ∀ i, ρ * v i = singleActionRates.generatorMinimum v i) : v = singleActionValueAt ρ := by
  let w := singleActionValueAt ρ
  obtain ⟨h₀, h₁⟩ := singleAction_generator_rows v
  obtain ⟨k₀, k₁⟩ := singleAction_generator_rows w
  have hv₀ := (hv 0).trans h₀
  have hv₁ := (hv 1).trans h₁
  have hw₀ := (singleActionValueAt_solves hρ 0).trans k₀
  have hw₁ := (singleActionValueAt_solves hρ 1).trans k₁
  change ρ * w 0 = 2 * (w 1 - w 0) at hw₀
  change ρ * w 1 = 1 + w 0 - w 1 at hw₁
  have ha : (ρ + 2) * (v 0 - w 0) = 2 * (v 1 - w 1) := by nlinarith only [hv₀, hw₀]
  have hb : (ρ + 1) * (v 1 - w 1) = v 0 - w 0 := by nlinarith only [hv₁, hw₁]
  have hp : 0 < ρ * (ρ + 3) := by positivity
  have hc : (ρ * (ρ + 3)) * (v 1 - w 1) = 0 := by
    calc
      _ = (ρ + 2) * ((ρ + 1) * (v 1 - w 1)) - 2 * (v 1 - w 1) := by ring
      _ = _ := by rw [hb, ha, sub_self]
  have hz₁ := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hp.ne')
  have hz₀ : v 0 = w 0 := by
    rw [hz₁, sub_self, mul_zero] at hb
    exact (sub_eq_zero.mp hb.symm)
  funext i
  fin_cases i
  · exact hz₀
  · exact hz₁

private theorem singleAction_rational_identities {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * singleActionValueAt ρ 0 = 2 / (ρ + 3) ∧
      ρ * singleActionValueAt ρ 1 = (ρ + 2) / (ρ + 3) ∧
      singleActionValueAt ρ 1 - singleActionValueAt ρ 0 = 1 / (ρ + 3) ∧
      singleActionValueAt ρ 0 - (2 / 3) / ρ = -2 / (3 * (ρ + 3)) := by
  have hsum : 0 < ρ + 3 := by positivity
  simp only [singleActionValueAt_zero, singleActionValueAt_one]
  constructor
  · field_simp [hρ.ne', hsum.ne']
  · constructor
    · field_simp [hρ.ne', hsum.ne']
    · constructor <;> field_simp [hρ.ne', hsum.ne'] <;> ring

/-- Math Workspace anchor: h-ed0bcffc9bb1faa9

The four source limits hold, including the nonzero scalar-centered limit. -/
theorem singleAction_discount_limits :
    let atZero := 𝓝[Ioi 0] (0 : ℝ)
    Tendsto (fun ρ => ρ * singleActionValueAt ρ 0) atZero (𝓝 (2 / 3)) ∧
      Tendsto (fun ρ => ρ * singleActionValueAt ρ 1) atZero (𝓝 (2 / 3)) ∧
      Tendsto (fun ρ => singleActionValueAt ρ 1 - singleActionValueAt ρ 0) atZero (𝓝 (1 / 3)) ∧
      Tendsto (fun ρ => singleActionValueAt ρ 0 - (2 / 3) / ρ) atZero (𝓝 (-(2 / 9))) ∧
      ¬Tendsto (fun ρ => singleActionValueAt ρ 0 - (2 / 3) / ρ) atZero (𝓝 0) := by
  let L := 𝓝[Ioi 0] (0 : ℝ)
  have hpos : ∀ᶠ ρ in L, 0 < ρ := self_mem_nhdsWithin
  have hd : Continuous (fun ρ : ℝ => ρ + 3) := by fun_prop
  have h₀ : Tendsto (fun ρ : ℝ => 2 / (ρ + 3)) L (𝓝 (2 / 3)) := by
    have hc : ContinuousAt (fun _ : ℝ => (2 : ℝ)) 0 := continuousAt_const
    have ht : ContinuousAt (fun ρ : ℝ => 2 / (ρ + 3)) 0 := hc.div hd.continuousAt (by norm_num)
    have hlim : Tendsto (fun ρ : ℝ => 2 / (ρ + 3)) L (𝓝 (2 / (0 + 3))) := ht.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using hlim
  have h₁ : Tendsto (fun ρ : ℝ => (ρ + 2) / (ρ + 3)) L (𝓝 (2 / 3)) := by
    have hc : Continuous (fun ρ : ℝ => ρ + 2) := by fun_prop
    have ht : ContinuousAt (fun ρ : ℝ => (ρ + 2) / (ρ + 3)) 0 :=
      hc.continuousAt.div hd.continuousAt (by norm_num)
    have hlim : Tendsto (fun ρ : ℝ => (ρ + 2) / (ρ + 3)) L (𝓝 ((0 + 2) / (0 + 3))) :=
      ht.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using hlim
  have h₂ : Tendsto (fun ρ : ℝ => 1 / (ρ + 3)) L (𝓝 (1 / 3)) := by
    have hc : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0 := continuousAt_const
    have ht : ContinuousAt (fun ρ : ℝ => 1 / (ρ + 3)) 0 := hc.div hd.continuousAt (by norm_num)
    have hlim : Tendsto (fun ρ : ℝ => 1 / (ρ + 3)) L (𝓝 (1 / (0 + 3))) := ht.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using hlim
  have h₃ : Tendsto (fun ρ : ℝ => -2 / (3 * (ρ + 3))) L (𝓝 (-(2 / 9))) := by
    have hc : Continuous (fun ρ : ℝ => 3 * (ρ + 3)) := by fun_prop
    have hn : ContinuousAt (fun _ : ℝ => (-2 : ℝ)) 0 := continuousAt_const
    have ht : ContinuousAt (fun ρ : ℝ => -2 / (3 * (ρ + 3))) 0 := hn.div hc.continuousAt (by norm_num)
    have hlim : Tendsto (fun ρ : ℝ => -2 / (3 * (ρ + 3))) L (𝓝 (-2 / (3 * (0 + 3)))) :=
      ht.tendsto.mono_left nhdsWithin_le_nhds
    convert hlim using 1
    norm_num
  have hshift := h₃.congr' (hpos.mono fun ρ hρ => (singleAction_rational_identities hρ).2.2.2.symm)
  refine ⟨h₀.congr' (hpos.mono fun ρ hρ => (singleAction_rational_identities hρ).1.symm),
    h₁.congr' (hpos.mono fun ρ hρ => (singleAction_rational_identities hρ).2.1.symm),
    h₂.congr' (hpos.mono fun ρ hρ => (singleAction_rational_identities hρ).2.2.1.symm),
    hshift, ?_⟩
  intro hz
  have he := tendsto_nhds_unique hshift hz
  norm_num at he

end

end MathLibrary.StochasticControl.ContinuousTime.ResidualExample
