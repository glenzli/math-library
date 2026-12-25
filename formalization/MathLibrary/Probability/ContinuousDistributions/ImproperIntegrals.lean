import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.ContinuousDistributions

/-- The upper truncation of a nonnegative real-line integral exhausts the upper half-line,
with convergence in the extended nonnegative reals. -/
theorem lintegral_Ioc_tendsto_Ioi (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a : ℝ) :
    Tendsto (fun b : ℝ => ∫⁻ x in Ioc a b, f x) atTop (𝓝 (∫⁻ x in Ioi a, f x)) := by
  let ν := (volume : Measure ℝ).restrict (Ioi a)
  have hcover : AECover ν atTop (fun b : ℝ => Iic b) := aecover_Iic tendsto_id
  refine (hcover.lintegral_tendsto_of_countably_generated hf.aemeasurable).congr ?_
  intro b
  rw [show ν = (volume : Measure ℝ).restrict (Ioi a) from rfl,
    Measure.restrict_restrict measurableSet_Iic, inter_comm]
  rfl

/-- Lower truncations to negative infinity exhaust the lower half-line. -/
theorem lintegral_Ioc_tendsto_Iic (f : ℝ → ℝ≥0∞) (hf : Measurable f) (b : ℝ) :
    Tendsto (fun a : ℝ => ∫⁻ x in Ioc a b, f x) atBot (𝓝 (∫⁻ x in Iic b, f x)) := by
  let ν := (volume : Measure ℝ).restrict (Iic b)
  have hcover : AECover ν atBot (fun a : ℝ => Ioi a) := aecover_Ioi tendsto_id
  refine (hcover.lintegral_tendsto_of_countably_generated hf.aemeasurable).congr ?_
  intro a
  rw [show ν = (volume : Measure ℝ).restrict (Iic b) from rfl,
    Measure.restrict_restrict measurableSet_Ioi]
  rfl

/-- When the lower endpoint is singular, truncations approaching it from within the interval
converge to the same nonnegative integral. -/
theorem lintegral_Ioc_tendsto_left_endpoint (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a b : ℝ) :
    Tendsto (fun t : ℝ => ∫⁻ x in Ioc t b, f x) (𝓝[>] a) (𝓝 (∫⁻ x in Ioc a b, f x)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hcover : AECover ν (𝓝[>] a) (fun t : ℝ => Ioi t) := by
    refine ⟨?_, fun _ => measurableSet_Ioi⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact nhdsWithin_le_nhds (Iio_mem_nhds hx.1)
  refine (hcover.lintegral_tendsto_of_countably_generated hf.aemeasurable).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hset : Ioi t ∩ Ioc a b = Ioc t b := by
    ext x
    change (t < x ∧ a < x ∧ x ≤ b) ↔ t < x ∧ x ≤ b
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,ht.trans h.1,h.2⟩⟩
  rw [show ν = (volume : Measure ℝ).restrict (Ioc a b) from rfl,
    Measure.restrict_restrict measurableSet_Ioi, hset]

/-- At a singular right endpoint, its singleton has zero Lebesgue mass, so lower truncations
also converge to the integral over the whole interval. -/
theorem lintegral_Ioc_tendsto_right_endpoint (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a b : ℝ) :
    Tendsto (fun t : ℝ => ∫⁻ x in Ioc a t, f x) (𝓝[<] b) (𝓝 (∫⁻ x in Ioc a b, f x)) := by
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  have hcover : AECover ν (𝓝[<] b) (fun t : ℝ => Iic t) := by
    refine ⟨?_, fun _ => measurableSet_Iic⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    apply nhdsWithin_le_nhds
    exact Filter.mem_of_superset (Ioi_mem_nhds hx.2)
      (fun y (hy : x < y) => show x ≤ y from hy.le)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  refine (hcover.lintegral_tendsto_of_countably_generated hf.aemeasurable).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hset : Iic t ∩ Ioo a b = Ioc a t := by
    ext x
    change (x ≤ t ∧ a < x ∧ x < b) ↔ a < x ∧ x ≤ t
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_lt ht⟩⟩
  rw [show ν = (volume : Measure ℝ).restrict (Ioo a b) from rfl,
    Measure.restrict_restrict measurableSet_Iic, hset]

/-- Cutting at an interior point preserves the total nonnegative mass, even when it is infinite. -/
theorem lintegral_Ioc_split (f : ℝ → ℝ≥0∞) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (∫⁻ x in Ioc a c, f x) + (∫⁻ x in Ioc c b, f x) = ∫⁻ x in Ioc a b, f x := by
  have hDisj : Disjoint (Ioc a c) (Ioc c b) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => not_lt_of_ge (mem_Ioc.mp hx).2 (mem_Ioc.mp hy).1
  rw [← lintegral_union measurableSet_Ioc hDisj, Ioc_union_Ioc_eq_Ioc hac hcb]

/-- The lower and upper improper limits at any cut sum to the full nonnegative integral. -/
theorem lintegral_two_sided_improper (f : ℝ → ℝ≥0∞) (hf : Measurable f) (c : ℝ) :
    Tendsto (fun ab : ℝ × ℝ => (∫⁻ x in Ioc ab.1 c, f x) + (∫⁻ x in Ioc c ab.2, f x))
      ((atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 (∫⁻ x, f x)) := by
  rw [← lintegral_add_compl f (measurableSet_Iic (a := c)), compl_Iic]
  exact ((lintegral_Ioc_tendsto_Iic f hf c).comp tendsto_fst).add
    ((lintegral_Ioc_tendsto_Ioi f hf c).comp tendsto_snd)

/-- For a bounded nonnegative measurable function, a Riemann integral on a closed box equals
its nonnegative Lebesgue integral. The Riemann sum tags include the boundary; Lebesgue measure
can use the corresponding half-open box. -/
theorem lintegral_eq_riemann_on_box {ι : Type*} [Fintype ι] (I : BoxIntegral.Box ι)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hn : ∀ x ∈ I.Icc, 0 ≤ f x)
    {M y : ℝ} (hb : ∀ x ∈ I.Icc, |f x| ≤ M)
    (hr : BoxIntegral.HasIntegral I .Riemann f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul y) :
    (∫⁻ x in (I : Set (ι → ℝ)), ENNReal.ofReal (f x)) = ENNReal.ofReal y := by
  let μ := (volume : Measure (ι → ℝ)).restrict I
  letI : Fact ((volume : Measure (ι → ℝ)) I < ∞) := ⟨I.measure_coe_lt_top _⟩
  have hB : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_coe] with x hx
    simpa only [Real.norm_eq_abs] using hb x (I.coe_subset_Icc hx)
  have hN : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_coe] with x hx
    exact hn x (I.coe_subset_Icc hx)
  have hInt : IntegrableOn f I := (memLp_top_of_bound hf.aestronglyMeasurable M hB).integrable (by simp)
  have hH : BoxIntegral.IntegrationParams.Henstock ≤ .Riemann := by decide
  have hy := (hr.mono hH).unique (hInt.hasBoxIntegral .Henstock rfl)
  rw [hy, integral_eq_lintegral_of_nonneg_ae hN hf.aestronglyMeasurable,
    ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal hN).mp hInt.2).ne]

/-- In one dimension the box Riemann integral is the ordinary integral on `[a,b]`,
and the Lebesgue value is the same whether the endpoints are included or excluded. -/
theorem lintegral_eq_riemann_on_interval {a b y M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Measurable f) (hn : ∀ x ∈ Icc a b, 0 ≤ f x) (hb : ∀ x ∈ Icc a b, |f x| ≤ M)
    (hr : BoxIntegral.HasIntegral (⟨fun _ => a, fun _ => b, fun _ => hab⟩ : BoxIntegral.Box Unit)
      .Riemann (fun x => f (x ())) (volume : Measure (Unit → ℝ)).toBoxAdditive.toSMul y) :
    (∫⁻ x in Icc a b, ENNReal.ofReal (f x)) = ENNReal.ofReal y := by
  let I : BoxIntegral.Box Unit := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  let e := MeasurableEquiv.funUnique Unit ℝ
  have hPre : e ⁻¹' Ioc a b = (I : Set (Unit → ℝ)) := by
    ext x
    change x () ∈ Ioc a b ↔ ∀ i : Unit, x i ∈ Ioc a b
    exact ⟨fun h i => by cases i; exact h, fun h => h ()⟩
  have he := (volume_preserving_funUnique Unit ℝ).setLIntegral_comp_preimage
    (s := Ioc a b) measurableSet_Ioc hf.ennreal_ofReal
  change (∫⁻ x in e ⁻¹' Ioc a b, ENNReal.ofReal (f (x ()))) = _ at he
  rw [hPre] at he
  have hF : Measurable (fun x : Unit → ℝ => f (x ())) := hf.comp (measurable_pi_apply ())
  have hN : ∀ x ∈ I.Icc, 0 ≤ f (x ()) := fun x hx => hn _ ⟨hx.1 (),hx.2 ()⟩
  have hB : ∀ x ∈ I.Icc, |f (x ())| ≤ M := fun x hx => hb _ ⟨hx.1 (),hx.2 ()⟩
  rw [← restrict_Ioc_eq_restrict_Icc, ← he]
  exact lintegral_eq_riemann_on_box I hF hN hB hr

end MathLibrary.Probability.ContinuousDistributions
