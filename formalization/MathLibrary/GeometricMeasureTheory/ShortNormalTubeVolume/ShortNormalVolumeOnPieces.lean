import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalChartArea
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalChartVolume
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalUniformInjectivity

/-! # Normal-coordinate change of variables, from chart pieces to the full band -/

open Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {M : Set V[m + 1]} {ν : M → V[m + 1]}

private theorem chart_preimage_piece {x : M} (c : ShortNormalEmbeddedChart m M ν x)
    {P : Set M} (hP : MeasurableSet P) (hPtarget : P ⊆ c.coordinates.target) :
    MeasurableSet (c.coordinates.source ∩ c.coordinates ⁻¹' P) ∧
      c.coordinates '' (c.coordinates.source ∩ c.coordinates ⁻¹' P) = P := by
  have hmeas : Measurable (c.coordinates.source.restrict c.coordinates) :=
    (continuousOn_iff_continuous_restrict.mp c.coordinates.continuousOn).measurable
  have hM : MeasurableEmbedding (Subtype.val : c.coordinates.source → V[m]) :=
    MeasurableEmbedding.subtype_coe c.coordinates.open_source.measurableSet
  refine ⟨?_, ?_⟩
  · convert hM.measurableSet_image' (hmeas hP) using 1
    ext u
    exact ⟨fun hu => ⟨⟨u, hu.1⟩, hu.2, rfl⟩, fun ⟨v, hv, heq⟩ => heq ▸ ⟨v.property, hv⟩⟩
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu.2
    · intro hy
      have he := c.coordinates.right_inv (hPtarget hy)
      have hyP : c.coordinates (c.coordinates.symm y) ∈ P := by rw [he]; exact hy
      exact ⟨c.coordinates.symm y, ⟨c.coordinates.symm_mapsTo (hPtarget hy), hyP⟩, he⟩

private theorem short_normal_volume_on_chart_piece {x : M}
    (c : ShortNormalEmbeddedChart m M ν x) (hM : MeasurableSet M)
    (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1)
    {P : Set M} (hP : MeasurableSet P) (hPtarget : P ⊆ c.coordinates.target)
    {I : Set ℝ} (hI : MeasurableSet I)
    (hinj : InjOn (shortNormalMap ν) (univ ×ˢ I))
    {K : M × ℝ → ℝ≥0∞} (hK : Measurable K)
    (hfactor : ∀ u ∈ c.coordinates.source, ∀ t ∈ I,
      shortNormalChartVolumeDensity c.position c.normal (u, t) =
        rectifiableAreaDensity c.position u * K (c.coordinates u, t)) :
    MeasurableSet (shortNormalMap ν '' (P ×ˢ I)) ∧
      volume (shortNormalMap ν '' (P ×ˢ I)) =
        ∫⁻ y in P, (∫⁻ t in I, K (y, t)) ∂(normalizedHausdorffMeasure m : Measure M) := by
  let S := c.coordinates.source ∩ c.coordinates ⁻¹' P
  obtain ⟨hS, hImage⟩ := chart_preimage_piece c hP hPtarget
  have hSsub : S ⊆ c.coordinates.source := inter_subset_left
  have hinjChart : InjOn (shortNormalChartMap c.position c.normal) (S ×ˢ I) := by
    rintro ⟨u, a⟩ hu ⟨v, b⟩ hv heq
    have hpair : (c.coordinates u, a) = (c.coordinates v, b) :=
      hinj ⟨mem_univ _, hu.2⟩ ⟨mem_univ _, hv.2⟩ heq
    exact Prod.ext (c.coordinates.injOn (hSsub hu.1) (hSsub hv.1)
      (congrArg Prod.fst hpair)) (congrArg (Prod.snd : M × ℝ → ℝ) hpair)
  have hf (u : V[m]) (hu : u ∈ S) : DifferentiableAt ℝ c.position u :=
    ((c.recenter u (hSsub hu)).smooth).differentiableAt (by norm_num)
  have hn (u : V[m]) (hu : u ∈ S) : DifferentiableAt ℝ c.normal u :=
    ((c.recenter u (hSsub hu)).normal_contDiffAt hν hunit).differentiableAt one_ne_zero
  have hsame : shortNormalChartMap c.position c.normal '' (S ×ˢ I) =
      shortNormalMap ν '' (P ×ˢ I) := by
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, hu, rfl⟩
      exact ⟨(c.coordinates u, t), ⟨hu.1.2, hu.2⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, hy, rfl⟩
      obtain ⟨u, hu, heu⟩ := hImage.symm ▸ hy.1
      exact ⟨(u, t), ⟨hu, hy.2⟩, congrArg (fun y' : M => shortNormalMap ν (y', t)) heu⟩
  obtain ⟨hMeas, hVol⟩ := short_normal_chart_volume hS hI hf hn hinjChart
  rw [hsame] at hMeas hVol
  refine ⟨hMeas, hVol.trans ?_⟩
  let g (y : M) := ∫⁻ t in I, K (y, t)
  have hg : Measurable g := hK.lintegral_prod_right'
  change (∫⁻ u in S, ∫⁻ t in I, shortNormalChartVolumeDensity c.position c.normal (u, t)) =
    ∫⁻ y in P, g y ∂(normalizedHausdorffMeasure m : Measure M)
  have hArea := short_normal_chart_area_weighted c hM hS hSsub hg
  rw [hImage] at hArea
  rw [hArea]
  apply setLIntegral_congr_fun hS
  intro u hu
  calc
    _ = ∫⁻ t in I, rectifiableAreaDensity c.position u * K (c.coordinates u, t) :=
      setLIntegral_congr_fun hI (fun t ht => hfactor u (hSsub hu) t ht)
    _ = _ := by
      have hKt : Measurable (fun t : ℝ => K (c.coordinates u, t)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      have hmul := lintegral_const_mul (μ := (volume : Measure ℝ).restrict I)
        (rectifiableAreaDensity c.position u) hKt
      exact hmul.trans (mul_comm _ _)

/-- Assemble the true normal-band volume from measurable chart pieces. The
geometric input is the pointwise Jacobian factor in each genuine chart. -/
theorem short_normal_volume_from_chart_factors
    (hM : IsCompact M) (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1)
    {I : Set ℝ} (hI : MeasurableSet I)
    (hinj : InjOn (shortNormalMap ν) (univ ×ˢ I))
    {K : M × ℝ → ℝ≥0∞} (hK : Measurable K)
    (hfactor : ∀ (x : M) (c : ShortNormalEmbeddedChart m M ν x) u,
      u ∈ c.coordinates.source → ∀ t ∈ I,
        shortNormalChartVolumeDensity c.position c.normal (u, t) =
          rectifiableAreaDensity c.position u * K (c.coordinates u, t)) :
    MeasurableSet (shortNormalMap ν '' (univ ×ˢ I)) ∧
      volume (shortNormalMap ν '' (univ ×ˢ I)) =
        ∫⁻ y, (∫⁻ t in I, K (y, t)) ∂(normalizedHausdorffMeasure m : Measure M) := by
  classical
  let c (x : M) : ShortNormalEmbeddedChart m M ν x := (charts x).some
  let U (x : M) : Set M := (c x).coordinates.target
  let V (P : Set M) := shortNormalMap ν '' (P ×ˢ I)
  let g (y : M) := ∫⁻ t in I, K (y, t)
  let μ : Measure M := normalizedHausdorffMeasure m
  have hUopen (x : M) : IsOpen (U x) := (c x).coordinates.open_target
  have hU : (univ : Set M) ⊆ ⋃ x, U x := by
    intro x _
    have hu : (c x).coordinates (c x).center ∈ U x := (c x).coordinates.mapsTo (c x).center_mem
    have hx : x ∈ U x := by simpa only [(c x).center_eq] using hu
    exact mem_iUnion.2 ⟨x, hx⟩
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hUopen hU
  have hPieces (J₀ : Finset M) (P : Set M) (hP : MeasurableSet P)
      (hPU : P ⊆ ⋃ x ∈ J₀, U x) :
      MeasurableSet (V P) ∧ volume (V P) = ∫⁻ y in P, g y ∂μ := by
    induction J₀ using Finset.induction_on generalizing P with
    | empty =>
      have hPE : P = ∅ := subset_empty_iff.mp (by simpa using hPU)
      simp [hPE, V]
    | insert x J₀ hx ih =>
      let P₁ := P ∩ U x
      let P₂ := P \ U x
      have h₁ : MeasurableSet P₁ := hP.inter (hUopen x).measurableSet
      have h₂ : MeasurableSet P₂ := hP.diff (hUopen x).measurableSet
      have hcover₂ : P₂ ⊆ ⋃ y ∈ J₀, U y := by
        intro y hy
        have := hPU hy.1
        simpa [Finset.set_biUnion_insert, hy.2] using this
      obtain ⟨hm₁, hv₁⟩ := short_normal_volume_on_chart_piece (c x) hM.isClosed.measurableSet
        hν hunit h₁ inter_subset_right hI hinj hK (hfactor x (c x))
      obtain ⟨hm₂, hv₂⟩ := ih P₂ h₂ hcover₂
      have hdisj : Disjoint P₁ P₂ := disjoint_left.mpr fun _ ha hb => hb.2 ha.2
      have hUnion : P₁ ∪ P₂ = P := inter_union_diff _ _
      have hVUnion : V P₁ ∪ V P₂ = V P := by simp only [V, ← image_union, ← union_prod, hUnion]
      have hVdisj : Disjoint (V P₁) (V P₂) := by
        apply Disjoint.image _ hinj (prod_mono (subset_univ _) Subset.rfl) (prod_mono (subset_univ _) Subset.rfl)
        exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp hdisj ha.1 hb.1
      refine ⟨hVUnion ▸ hm₁.union hm₂, ?_⟩
      rw [← hVUnion, measure_union hVdisj hm₂, hv₁, hv₂, ← lintegral_union h₂ hdisj, hUnion]
  simpa only [V, g, Measure.restrict_univ] using hPieces J univ MeasurableSet.univ hJ

end MathLibrary.GeometricMeasureTheory
