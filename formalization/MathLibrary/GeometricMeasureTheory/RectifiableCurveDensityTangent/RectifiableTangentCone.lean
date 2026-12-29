import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The closed double cone from the text, with vertex x and linear direction L. -/
def rectifiableTangentCone {n : ℕ} (x : 𝔼[n]) (L : Submodule ℝ 𝔼[n]) (α : ℝ) : Set 𝔼[n] :=
  {y | Metric.infDist (y - x) (L : Set 𝔼[n]) ≤ α * ‖y - x‖}

/-- One-dimensional Hausdorff mass in the true open ball, divided by its diameter. -/
noncomputable def rectifiableLengthDensity {n : ℕ} (E : Set 𝔼[n]) (x : 𝔼[n]) (r : ℝ) : ℝ :=
  ((Measure.hausdorffMeasure 1 : Measure 𝔼[n]).restrict E).real (ball x r) / (2*r)

/-- Positive lower length density and asymptotically null mass outside
each cone around the one-dimensional direction. -/
def IsApproximateTangentLine {n : ℕ} (E : Set 𝔼[n]) (x : 𝔼[n])
    (L : Submodule ℝ 𝔼[n]) : Prop :=
  Module.finrank ℝ L = 1 ∧ 0 < liminf (rectifiableLengthDensity E x) (𝓝[>] 0) ∧
    ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun r : ℝ => ((Measure.hausdorffMeasure 1 : Measure 𝔼[n]).restrict E).real
          (ball x r \ rectifiableTangentCone x L α) / r) (𝓝[>] 0) (𝓝 0)

private theorem scaled_submodule_eq {n : ℕ} (L : Submodule ℝ 𝔼[n]) {c : ℝ} (hc : c ≠ 0) :
    c • (L : Set 𝔼[n]) = (L : Set 𝔼[n]) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact L.smul_mem c hw
  · intro hz
    exact ⟨c⁻¹ • z, L.smul_mem c⁻¹ hz, smul_inv_smul₀ hc z⟩

private theorem rectifiable_infDist_normalized {n : ℕ} (L : Submodule ℝ 𝔼[n])
    {v : 𝔼[n]} (hv : v ≠ 0) :
    infDist (‖v‖⁻¹ • v) (L : Set 𝔼[n]) = ‖v‖⁻¹ * infDist v (L : Set 𝔼[n]) := by
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnInv : ‖v‖⁻¹ ≠ 0 := inv_ne_zero hnorm.ne'
  have h := infDist_smul₀ hnInv (L : Set 𝔼[n]) v
  rw [scaled_submodule_eq L hnInv, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le)] at h
  exact h

private theorem rectifiableLines_inf_eq_bot {n : ℕ} {L M : Submodule ℝ 𝔼[n]}
    (hL : Module.finrank ℝ L = 1) (hM : Module.finrank ℝ M = 1) (hne : L ≠ M) :
    L ⊓ M = ⊥ := by
  by_contra h
  haveI : Nontrivial (L ⊓ M : Submodule ℝ 𝔼[n]) := Submodule.nontrivial_iff_ne_bot.mpr h
  have hPos : 0 < Module.finrank ℝ (L ⊓ M : Submodule ℝ 𝔼[n]) := Module.finrank_pos
  exact hne ((Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [hL]; omega)).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [hM]; omega)))

/-- Two distinct one-dimensional directions have a common cone aperture
strictly between zero and one for which the only shared point is the vertex. -/
theorem rectifiableTangentCone_inter_subset_singleton {n : ℕ} {L M : Submodule ℝ 𝔼[n]}
    (hL : Module.finrank ℝ L = 1) (hM : Module.finrank ℝ M = 1) (hne : L ≠ M) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ x : 𝔼[n],
      rectifiableTangentCone x L α ∩ rectifiableTangentCone x M α ⊆ {x} := by
  let S := sphere (0 : 𝔼[n]) 1
  have normalize (v : 𝔼[n]) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    change ‖v‖⁻¹ • v ∈ sphere (0 : 𝔼[n]) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  by_cases hS : S.Nonempty
  · let F (v : 𝔼[n]) := max (infDist v (L : Set 𝔼[n])) (infDist v (M : Set 𝔼[n]))
    have hF : Continuous F := (continuous_infDist_pt (L : Set 𝔼[n])).max
      (continuous_infDist_pt (M : Set 𝔼[n]))
    obtain ⟨z, hz, hzMin⟩ := IsCompact.exists_isMinOn (isCompact_sphere (0 : 𝔼[n]) (1 : ℝ)) hS hF.continuousOn
    have hzPos : 0 < F z := by
      by_contra! h0
      have hzl : infDist z (L : Set 𝔼[n]) = 0 :=
        le_antisymm ((le_max_left _ _).trans h0) infDist_nonneg
      have hzm : infDist z (M : Set 𝔼[n]) = 0 :=
        le_antisymm ((le_max_right _ _).trans h0) infDist_nonneg
      have hzIn : z ∈ L ⊓ M :=
        ⟨(L.closed_of_finiteDimensional.mem_iff_infDist_zero ⟨0,L.zero_mem⟩).mpr hzl,
         (M.closed_of_finiteDimensional.mem_iff_infDist_zero ⟨0,M.zero_mem⟩).mpr hzm⟩
      rw [rectifiableLines_inf_eq_bot hL hM hne, Submodule.mem_bot] at hzIn
      exact zero_lt_one.ne (by simpa only [S, mem_sphere_zero_iff_norm, hzIn, norm_zero] using hz)
    let α := min (1/2 : ℝ) (F z/2)
    have hα : 0 < α := lt_min (by norm_num) (by positivity)
    have hLt : α < F z := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hzPos])
    refine ⟨α, hα, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    intro x y hy
    by_contra! hyx
    have hv : y-x ≠ 0 := sub_ne_zero.mpr (by simpa only [mem_singleton_iff] using hyx)
    let v := y-x
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ S := normalize v hv
    have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hEach (N : Submodule ℝ 𝔼[n]) (hCone : y ∈ rectifiableTangentCone x N α) :
        infDist u (N : Set 𝔼[n]) ≤ α := by
      have hRaw : infDist v (N : Set 𝔼[n]) ≤ α * ‖v‖ := hCone
      calc
        _ = ‖v‖⁻¹ * infDist v (N : Set 𝔼[n]) := rectifiable_infDist_normalized N hv
        _ ≤ ‖v‖⁻¹ * (α * ‖v‖) := mul_le_mul_of_nonneg_left hRaw (inv_nonneg.mpr hNorm.le)
        _ = _ := by field_simp
    have hUpper : F u ≤ α := max_le (hEach L hy.1) (hEach M hy.2)
    exact hLt.not_ge ((hzMin hu).trans hUpper)
  · refine ⟨1/2, by norm_num, by norm_num, fun x y _ => ?_⟩
    by_contra! hyx
    exact hS ⟨_, normalize (y-x) (sub_ne_zero.mpr (by simpa only [mem_singleton_iff] using hyx))⟩

/-- Positive lower density makes the actual approximate tangent line
unique whenever the curve measure is locally finite at the point. -/
theorem approximateTangentLine_unique {n : ℕ} {E : Set 𝔼[n]} {x : 𝔼[n]}
    {L M : Submodule ℝ 𝔼[n]}
    (hFinite : ∀ r > 0, ((Measure.hausdorffMeasure 1 : Measure 𝔼[n]).restrict E) (ball x r) ≠ ∞)
    (hL : IsApproximateTangentLine E x L) (hM : IsApproximateTangentLine E x M) :
    L = M := by
  by_contra hNe
  obtain ⟨α, hα0, hα1, hCones⟩ := rectifiableTangentCone_inter_subset_singleton hL.1 hM.1 hNe
  let H : Measure 𝔼[n] := Measure.hausdorffMeasure 1
  let μ := H.restrict E
  let outside (N : Submodule ℝ 𝔼[n]) (r : ℝ) :=
    μ.real (ball x r \ rectifiableTangentCone x N α) / r
  have hLeft : Tendsto (outside L) (𝓝[>] 0) (𝓝 0) := hL.2.2 α hα0 hα1
  have hRight : Tendsto (outside M) (𝓝[>] 0) (𝓝 0) := hM.2.2 α hα0 hα1
  have hHigh : Tendsto (fun r => (outside L r + outside M r)/2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero, zero_div] using (hLeft.add hRight).div_const (2 : ℝ)
  have hSingle : μ.real {x} = 0 := by
    letI : NoAtoms H := Measure.noAtoms_hausdorff _ (by norm_num)
    have hZero : μ {x} = 0 := measure_mono_null (subset_refl _) (measure_singleton x)
    exact congrArg ENNReal.toReal hZero
  have hUpper : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      rectifiableLengthDensity E x r ≤ (outside L r + outside M r)/2 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    let B := ball x r
    let R := B \ rectifiableTangentCone x L α
    let S := B \ rectifiableTangentCone x M α
    let U := (R ∪ S) ∪ {x}
    have hCover : B ⊆ U := by
      intro y hy
      by_cases hInL : y ∈ rectifiableTangentCone x L α
      · by_cases hInM : y ∈ rectifiableTangentCone x M α
        · exact Or.inr (hCones x ⟨hInL,hInM⟩)
        · exact Or.inl (Or.inr ⟨hy,hInM⟩)
      · exact Or.inl (Or.inl ⟨hy,hInL⟩)
    have hSub : U ⊆ B := union_subset (union_subset diff_subset diff_subset)
      (singleton_subset_iff.mpr (mem_ball_self hr))
    have hUFin : μ U ≠ ∞ := ne_top_of_le_ne_top (hFinite r hr) (measure_mono hSub)
    have hMass : μ.real B ≤ μ.real R + μ.real S := by
      calc
        _ ≤ μ.real U := measureReal_mono hCover hUFin
        _ ≤ μ.real (R ∪ S) + μ.real {x} := measureReal_union_le _ _
        _ = μ.real (R ∪ S) := by rw [hSingle, add_zero]
        _ ≤ _ := measureReal_union_le _ _
    have hr0 : 0 < r := hr
    change μ.real B / (2*r) ≤ (μ.real R / r + μ.real S / r)/2
    calc
      _ ≤ (μ.real R + μ.real S) / (2*r) := div_le_div_of_nonneg_right hMass (mul_nonneg (by norm_num) hr0.le)
      _ = _ := by field_simp
  have hLower : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ rectifiableLengthDensity E x r := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    exact div_nonneg measureReal_nonneg (mul_nonneg (by norm_num) hr.le)
  have hZero : Tendsto (rectifiableLengthDensity E x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHigh hLower hUpper
  have hPositive := hL.2.1
  rw [hZero.liminf_eq] at hPositive
  exact (lt_irrefl (0 : ℝ)) hPositive

end MathLibrary.GeometricMeasureTheory
