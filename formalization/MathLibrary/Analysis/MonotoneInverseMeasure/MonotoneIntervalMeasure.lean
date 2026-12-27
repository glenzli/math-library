import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

open MeasureTheory Set

namespace MathLibrary.Analysis

/-- The forward interval map is a homeomorphism onto the interval with its endpoint values. -/
noncomputable def monotoneIntervalHomeomorph {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    Icc a b ≃ₜ Icc (f a) (f b) := by
  have hImage := hf.image_Icc_of_monotoneOn hab hm.monotoneOn
  have hmem (x : Icc a b) : f x ∈ Icc (f a) (f b) :=
    hImage ▸ mem_image_of_mem f x.property
  let forward (x : Icc a b) : Icc (f a) (f b) := ⟨f x, hmem x⟩
  have hBij : Function.Bijective forward := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hm.injOn x.property y.property (congrArg Subtype.val hxy))
    · intro y
      have hy : (y : ℝ) ∈ f '' Icc a b := hImage.symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hContinuous : Continuous (Equiv.ofBijective forward hBij) :=
    hf.restrict.subtype_mk hmem
  exact hContinuous.homeoOfEquivCompactToT2

@[simp]
theorem monotoneIntervalHomeomorph_apply_coe {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (x : Icc a b) : (monotoneIntervalHomeomorph hab hf hm x : ℝ) = f x := rfl

/-- The Lebesgue measure of the target interval, transported by the actual interval inverse. -/
noncomputable def monotoneIntervalMeasure {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) : Measure ℝ :=
  Measure.map (fun y : Icc (f a) (f b) => ((monotoneIntervalHomeomorph hab hf hm).symm y : ℝ))
    ((volume : Measure ℝ).comap (Subtype.val : Icc (f a) (f b) → ℝ))

/-- In ambient coordinates this is the pushforward of restricted Lebesgue measure by
any measurable extension of the interval inverse. A continuous one is `Set.IccExtend`. -/
theorem monotoneIntervalMeasure_eq_map_restrict {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (hg : Measurable g)
    (hInv : ∀ y : Icc (f a) (f b), g y = ((monotoneIntervalHomeomorph hab hf hm).symm y : ℝ)) :
    monotoneIntervalMeasure hab hf hm = Measure.map g (volume.restrict (Icc (f a) (f b))) := by
  rw [← map_comap_subtype_coe measurableSet_Icc (volume : Measure ℝ),
    Measure.map_map hg measurable_subtype_coe]
  unfold monotoneIntervalMeasure
  congr 1
  funext y
  exact (hInv y).symm

/-- The interval inverse extends continuously to the line by its endpoint values and
pushes restricted Lebesgue measure forward to the image-length measure. -/
theorem exists_continuous_inverse_pushforward {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ LeftInvOn g f (Icc a b) ∧
      monotoneIntervalMeasure hab hf hm = Measure.map g (volume.restrict (Icc (f a) (f b))) := by
  let e := monotoneIntervalHomeomorph hab hf hm
  have hcd : f a ≤ f b := hm.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  let g := IccExtend hcd (fun y => (e.symm y : ℝ))
  have hg : Continuous g :=
    continuous_IccExtend_iff.mpr (continuous_subtype_val.comp e.symm.continuous)
  have hEval (y : Icc (f a) (f b)) : g y = (e.symm y : ℝ) := IccExtend_val hcd _ y
  refine ⟨g, hg, ?_, monotoneIntervalMeasure_eq_map_restrict hab hf hm hg.measurable hEval⟩
  intro x hx
  let x' : Icc a b := ⟨x, hx⟩
  change g (e x' : ℝ) = (x' : ℝ)
  rw [hEval, e.symm_apply_apply]

private theorem image_eq_subtype_image {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    {E : Set ℝ} (hE : E ⊆ Icc a b) :
    (Subtype.val : Icc (f a) (f b) → ℝ) ''
      ((monotoneIntervalHomeomorph hab hf hm) '' ((Subtype.val : Icc a b → ℝ) ⁻¹' E)) =
        f '' E := by
  rw [image_image]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hE hx⟩, hx, rfl⟩

/-- The image of a Borel subset of the source interval is Borel in the ambient line. -/
theorem measurableSet_monotoneInterval_image {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    {E : Set ℝ} (hE : E ⊆ Icc a b) (hMeas : MeasurableSet E) : MeasurableSet (f '' E) := by
  rw [← image_eq_subtype_image hab hf hm hE]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image'
    ((monotoneIntervalHomeomorph hab hf hm).toMeasurableEquiv.measurableSet_image.mpr
      (measurable_subtype_coe hMeas))

/-- The inverse pushforward has the image-length formula on the source interval.

Math Workspace anchor: h-e84ef622893911a7
-/
theorem monotoneIntervalMeasure_apply {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    {E : Set ℝ} (hE : E ⊆ Icc a b) : monotoneIntervalMeasure hab hf hm E = volume (f '' E) := by
  let e := monotoneIntervalHomeomorph hab hf hm
  have hEmb : MeasurableEmbedding (fun y : Icc (f a) (f b) => (e.symm y : ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
      e.symm.toMeasurableEquiv.measurableEmbedding
  unfold monotoneIntervalMeasure
  rw [hEmb.map_apply, comap_subtype_coe_apply measurableSet_Icc,
    ← image_eq_subtype_image hab hf hm hE]
  congr 1
  congr 1
  change e.symm ⁻¹' ((Subtype.val : Icc a b → ℝ) ⁻¹' E) =
    e '' ((Subtype.val : Icc a b → ℝ) ⁻¹' E)
  exact (Equiv.image_eq_preimage_symm e.toEquiv _).symm

/-- The total transported measure is the length of the range interval. -/
theorem monotoneIntervalMeasure_univ {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    monotoneIntervalMeasure hab hf hm univ = ENNReal.ofReal (f b - f a) := by
  let e := monotoneIntervalHomeomorph hab hf hm
  have hMeas : Measurable (fun y : Icc (f a) (f b) => (e.symm y : ℝ)) :=
    (continuous_subtype_val.comp e.symm.continuous).measurable
  unfold monotoneIntervalMeasure
  rw [Measure.map_apply hMeas MeasurableSet.univ, preimage_univ,
    comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe, Real.volume_Icc]

/-- On ordered half-open subintervals the transported measure is the genuine increment.

Math Workspace anchor: h-e84ef622893911a7
-/
theorem monotoneIntervalMeasure_Ioc {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    monotoneIntervalMeasure hab hf hm (Ioc s t) = ENNReal.ofReal (f t - f s) := by
  have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hStrict := hm.mono hSub
  have hImage : f '' Ioc s t = Ioc (f s) (f t) := by
    apply hStrict.image_Ioc_subset.antisymm
    intro y hy
    have hy' : y ∈ Icc (f s) (f t) := ⟨hy.1.le, hy.2⟩
    rw [← (hf.mono hSub).image_Icc_of_monotoneOn hst hStrict.monotoneOn] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => hy.1.ne (congrArg f h), hx.2⟩, rfl⟩
  rw [monotoneIntervalMeasure_apply hab hf hm (Ioc_subset_Icc_self.trans hSub), hImage,
    Real.volume_Ioc]

/-- The left endpoint carries no atom. -/
theorem monotoneIntervalMeasure_left_endpoint {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    monotoneIntervalMeasure hab hf hm {a} = 0 := by
  rw [monotoneIntervalMeasure_apply hab hf hm (singleton_subset_iff.mpr ⟨le_rfl, hab⟩),
    image_singleton, measure_singleton]

end MathLibrary.Analysis
