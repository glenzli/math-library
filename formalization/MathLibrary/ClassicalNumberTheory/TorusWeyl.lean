import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Fourier averages and uniform distribution on a finite torus -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset MeasureTheory ProbabilityTheory UnitAddTorus
open scoped BigOperators Topology ENNReal

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1)))

variable {d : Type*} [Fintype d]

/-- The normalized Haar probability measure on the finite torus.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
def torusHaarProbability : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨volume, inferInstance⟩

/-- Exponentiation with period one, in the sign convention of Weyl's criterion.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
def weylExp (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- The torus monomial in real representatives is the exponential of the integer dot product.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
theorem torusFourier_apply_coe (k : d → ℤ) (y : d → ℝ) :
    mFourier k (fun i => (y i : UnitAddCircle)) = weylExp (∑ i, (k i : ℝ) * y i) := by
  rw [mFourier, ContinuousMap.coe_mk, weylExp]
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private def torusSamplePMF (N : ℕ) : PMF (Fin (max 1 N)) :=
  haveI : Nonempty (Fin (max 1 N)) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  PMF.uniformOfFintype _

/-- The empirical law of the samples numbered from one through the sample size.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
def torusEmpiricalLaw (x : ℕ → UnitAddTorus d) (N : ℕ) : ProbabilityMeasure (UnitAddTorus d) :=
  let μ := (torusSamplePMF N).toMeasure
  let f (n : Fin (max 1 N)) := x (n.1 + 1)
  ⟨μ.map f, Measure.isProbabilityMeasure_map (Measurable.of_discrete : Measurable f).aemeasurable⟩

omit [Fintype d] in
/-- The empirical integral is the arithmetic average over the positive sample indices.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
theorem torusEmpiricalLaw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : ℕ → UnitAddTorus d) {N : ℕ} (hN : 0 < N)
    (g : UnitAddTorus d → E) (hg : AEStronglyMeasurable g (torusEmpiricalLaw x N : Measure _)) :
    (∫ t, g t ∂(torusEmpiricalLaw x N : Measure _)) =
      (N : ℝ)⁻¹ • ∑ n ∈ range N, g (x (n + 1)) := by
  let f (n : Fin (max 1 N)) := x (n.1 + 1)
  let μ := (torusSamplePMF N).toMeasure
  change (∫ t, g t ∂μ.map f) = _
  change AEStronglyMeasurable g (μ.map f) at hg
  rw [integral_map (Measurable.of_discrete : Measurable f).aemeasurable hg, PMF.integral_eq_sum]
  have hp (n : Fin (max 1 N)) : ((torusSamplePMF N) n).toReal = (N : ℝ)⁻¹ := by
    haveI : Nonempty (Fin (max 1 N)) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
    simp [torusSamplePMF, PMF.uniformOfFintype_apply, max_eq_right (Nat.succ_le_of_lt hN)]
  simp_rw [hp]
  rw [← Finset.smul_sum]
  congr 1
  simpa only [f, max_eq_right (Nat.succ_le_of_lt hN)] using
    (Fin.sum_univ_eq_sum_range (fun n => g (x (n + 1))) (n := max 1 N))

/-- Weyl's Fourier mean over the first positive sample indices.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
def torusFourierMean (x : ℕ → UnitAddTorus d) (k : d → ℤ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ range N, mFourier k (x (n + 1))

/-- Haar integration kills every nonzero Fourier mode.
Math Workspace anchor: h-433daaa2f58b3d34 -/
theorem torus_integral_fourier_of_ne_zero {k : d → ℤ} (hk : k ≠ 0) :
    (∫ t : UnitAddTorus d, mFourier k t) = 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) 0 k
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, neg_zero, mFourier_zero,
    ContinuousMap.one_apply, map_one, mul_one, if_neg hk.symm] using h

private theorem continuousMap_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f : C(X, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem probabilityIntegral_sub_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) (f g : C(X, ℂ)) :
    ‖(∫ t, f t ∂(μ : Measure X)) - ∫ t, g t ∂(μ : Measure X)‖ ≤ ‖f - g‖ := by
  rw [← integral_sub (continuousMap_integrable f) (continuousMap_integrable g)]
  simpa only [probReal_univ, mul_one, ContinuousMap.sub_apply] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (Eventually.of_forall (fun t => (f - g).norm_coe_le_norm t))

/-- Convergence against nonzero Fourier modes characterizes weak convergence to Haar probability.
Math Workspace anchor: h-433daaa2f58b3d34 -/
theorem torus_probabilityMeasure_tendsto_iff_fourier (μ : ℕ → ProbabilityMeasure (UnitAddTorus d)) :
    Tendsto μ atTop (𝓝 (torusHaarProbability (d := d))) ↔
      ∀ k : d → ℤ, k ≠ 0 →
        Tendsto (fun N => ∫ t, mFourier k t ∂(μ N : Measure _)) atTop (𝓝 0) := by
  let ν := torusHaarProbability (d := d)
  change Tendsto μ atTop (𝓝 ν) ↔ _
  have hvol : (ν : Measure (UnitAddTorus d)) = volume := rfl
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  constructor
  · intro h k hk
    have hf := h (BoundedContinuousFunction.mkOfCompact (mFourier k))
    change Tendsto (fun N => ∫ t, mFourier k t ∂(μ N : Measure _)) atTop
      (𝓝 (∫ t, mFourier k t ∂(ν : Measure _))) at hf
    simpa only [hvol, torus_integral_fourier_of_ne_zero hk] using hf
  · intro h f
    let L := Submodule.span ℂ (Set.range (mFourier (d := d)))
    let P (g : C(UnitAddTorus d, ℂ)) :=
      Tendsto (fun N => ∫ t, g t ∂(μ N : Measure _)) atTop (𝓝 (∫ t, g t ∂(ν : Measure _)))
    have hspan (g : C(UnitAddTorus d, ℂ)) (hg : g ∈ L) : P g := by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨k, rfl⟩ := hg
        by_cases hk : k = 0
        · subst k
          simp [P, mFourier_zero, integral_const, probReal_univ]
        · simpa only [P, hvol, torus_integral_fourier_of_ne_zero hk] using h k hk
      | zero => simp [P]
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        simpa only [P, ContinuousMap.add_apply,
          integral_add (continuousMap_integrable g₁) (continuousMap_integrable g₂)] using ih₁.add ih₂
      | smul c g _ ih =>
        simpa only [P, ContinuousMap.smul_apply, integral_smul] using ih.const_smul c
    let f₀ : C(UnitAddTorus d, ℂ) := f.toContinuousMap
    change P f₀
    dsimp only [P]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdense : f₀ ∈ closure (L : Set C(UnitAddTorus d, ℂ)) := by
      change f₀ ∈ L.topologicalClosure
      rw [show L.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
      exact Submodule.mem_top
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hdense (ε / 4) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hspan g hg) (ε / 4) (by positivity)] with N hNg
    have h₁ := probabilityIntegral_sub_bound (μ N) f₀ g
    have h₂ := probabilityIntegral_sub_bound ν f₀ g
    have hnorm : ‖f₀ - g‖ < ε / 4 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hfg
    have chain (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖c - b‖ := by
      simpa only [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (a - b) (b - c)
    rw [dist_eq_norm] at hNg ⊢
    exact (chain _ (∫ t, g t ∂(μ N : Measure _)) _).trans_lt (by
      have ht := chain (∫ t, f₀ t ∂(ν : Measure _)) (∫ t, g t ∂(ν : Measure _)) (∫ t, g t ∂(μ N : Measure _))
      linarith)

/-- The empirical Haar limit is equivalent to vanishing nonzero Fourier means.
Math Workspace anchor: h-433daaa2f58b3d34 -/
theorem torus_empirical_tendsto_iff_fourier (x : ℕ → UnitAddTorus d) :
    Tendsto (torusEmpiricalLaw x) atTop (𝓝 torusHaarProbability) ↔
      ∀ k : d → ℤ, k ≠ 0 → Tendsto (torusFourierMean x k) atTop (𝓝 0) := by
  rw [torus_probabilityMeasure_tendsto_iff_fourier]
  have he (k : d → ℤ) : (fun N => ∫ t, mFourier k t ∂(torusEmpiricalLaw x N : Measure _)) =ᶠ[atTop]
      torusFourierMean x k := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [torusEmpiricalLaw_integral x hN _ (mFourier k).continuous.aestronglyMeasurable]
    simpa only [torusFourierMean, Complex.ofReal_inv, Complex.ofReal_natCast] using
      (Complex.real_smul (x := (N : ℝ)⁻¹) (z := ∑ n ∈ range N, mFourier k (x (n + 1))))
  exact ⟨fun h k hk => (h k hk).congr' (he k), fun h k hk => (h k hk).congr' (he k).symm⟩

/-- The representative of a point of the circle in the half-open interval from zero to one.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
def unitCircleRepresentative (x : UnitAddCircle) : ℝ :=
  ↑(AddCircle.equivIco 1 0 x)

/-- The chosen representative lies in the half-open unit interval.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
theorem unitCircleRepresentative_mem (x : UnitAddCircle) :
    unitCircleRepresentative x ∈ Set.Ico (0 : ℝ) 1 := by
  simpa only [zero_add] using (AddCircle.equivIco 1 0 x).property

/-- A real number already in the unit interval represents itself.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
theorem unitCircleRepresentative_coe {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    unitCircleRepresentative (r : UnitAddCircle) = r := by
  unfold unitCircleRepresentative
  rw [AddCircle.equivIco_coe_eq (by simpa only [zero_add] using hr)]

private theorem coe_unitCircleRepresentative (x : UnitAddCircle) :
    (unitCircleRepresentative x : UnitAddCircle) = x :=
  (AddCircle.equivIco 1 0).symm_apply_apply x

private theorem measurable_unitCircleRepresentative : Measurable unitCircleRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

private theorem volume_representative_preimage {s : Set ℝ} (hs : MeasurableSet s) :
    volume (unitCircleRepresentative ⁻¹' s) = volume (s ∩ Set.Ico (0 : ℝ) 1) := by
  let q : ℝ → UnitAddCircle := fun r => r
  have hμ : (volume.restrict (Set.Ico (0 : ℝ) 1)).map q = volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hp := (UnitAddCircle.measurePreserving_mk 0).map_eq
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hp
    simpa only [zero_add] using hp
  nth_rw 1 [← hμ]
  rw [Measure.map_apply AddCircle.measurable_mk' (measurable_unitCircleRepresentative hs),
    Measure.restrict_apply (AddCircle.measurable_mk' (measurable_unitCircleRepresentative hs))]
  congr 1
  ext r
  by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
  · simp [hr, unitCircleRepresentative_coe hr]
  · simp [hr]

private theorem volume_circle_singleton (x : UnitAddCircle) : volume ({x} : Set UnitAddCircle) = 0 := by
  have he : ({x} : Set UnitAddCircle) = unitCircleRepresentative ⁻¹' {unitCircleRepresentative x} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨congrArg unitCircleRepresentative, fun h => by
      simpa only [coe_unitCircleRepresentative] using congrArg (fun r : ℝ => (r : UnitAddCircle)) h⟩
  rw [he, volume_representative_preimage (MeasurableSet.singleton _)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton _)

private def unitCircleArc (a b : ℝ) : Set UnitAddCircle :=
  unitCircleRepresentative ⁻¹' Set.Ico a b

private theorem measurableSet_unitCircleArc (a b : ℝ) : MeasurableSet (unitCircleArc a b) :=
  measurable_unitCircleRepresentative measurableSet_Ico

private theorem volume_unitCircleArc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    volume (unitCircleArc a b) = ENNReal.ofReal (b - a) := by
  rw [unitCircleArc, volume_representative_preimage measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico ha hb), Real.volume_Ico]

private theorem unitCircleArc_frontier_null (a b : ℝ) : volume (frontier (unitCircleArc a b)) = 0 := by
  have hsub : frontier (unitCircleArc a b) ⊆
      ({0} : Set UnitAddCircle) ∪ ({(a : UnitAddCircle)} ∪ {(b : UnitAddCircle)}) := by
    intro x hx
    by_contra h
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
    have hc : ContinuousAt unitCircleRepresentative x :=
      continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 0 (by simpa using h.1))
    have hxa : unitCircleRepresentative x ≠ a := fun h' => h.2.1 (by
      rw [← h', coe_unitCircleRepresentative])
    have hxb : unitCircleRepresentative x ≠ b := fun h' => h.2.2 (by
      rw [← h', coe_unitCircleRepresentative])
    rw [frontier_eq_inter_compl_interior] at hx
    by_cases ha : a < unitCircleRepresentative x
    · by_cases hb : unitCircleRepresentative x < b
      · have hu : unitCircleArc a b ∈ 𝓝 x :=
          (hc.eventually (Ioo_mem_nhds ha hb)).mono fun _ hy => ⟨hy.1.le, hy.2⟩
        exact hx.1 (mem_interior_iff_mem_nhds.mpr hu)
      · have hu : (unitCircleArc a b)ᶜ ∈ 𝓝 x :=
          (hc.eventually (Ioi_mem_nhds ((le_of_not_gt hb).lt_of_ne hxb.symm))).mono
            fun _ hy hz => (not_lt.mpr hy.le) hz.2
        exact hx.2 (mem_interior_iff_mem_nhds.mpr hu)
    · have hu : (unitCircleArc a b)ᶜ ∈ 𝓝 x :=
        (hc.eventually (Iio_mem_nhds ((le_of_not_gt ha).lt_of_ne hxa))).mono
          fun _ hy hz => (not_le.mpr hy) hz.1
      exact hx.2 (mem_interior_iff_mem_nhds.mpr hu)
  exact measure_mono_null hsub (measure_union_null (volume_circle_singleton 0)
    (measure_union_null (volume_circle_singleton a) (volume_circle_singleton b)))

/-- The half-open box in the torus cut out by the actual representatives in the unit intervals.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
def torusHalfOpenBox (a b : d → ℝ) : Set (UnitAddTorus d) :=
  Set.pi Set.univ (fun i => unitCircleArc (a i) (b i))

/-- A half-open torus box is measurable.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
theorem measurableSet_torusHalfOpenBox (a b : d → ℝ) : MeasurableSet (torusHalfOpenBox a b) := by
  convert MeasurableSet.univ_pi' (fun i => measurableSet_unitCircleArc (a i) (b i)) using 1
  ext x
  simp [torusHalfOpenBox, Set.mem_pi]

/-- Haar measure on a half-open box is the product of the side lengths.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
theorem volume_torusHalfOpenBox {a b : d → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1) :
    volume (torusHalfOpenBox a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  change Measure.pi (fun _ : d => (volume : Measure UnitAddCircle))
    (Set.pi Set.univ (fun i => unitCircleArc (a i) (b i))) = _
  rw [Measure.pi_pi]
  exact prod_congr rfl fun i _ => volume_unitCircleArc (ha i) (hb i)

/-- The half-open box boundary has Haar measure zero.
Math Workspace anchor: h-433daaa2f58b3d34 -/
theorem volume_frontier_torusHalfOpenBox (a b : d → ℝ) :
    volume (frontier (torusHalfOpenBox a b)) = 0 := by
  classical
  have hs : frontier (torusHalfOpenBox a b) ⊆
      ⋃ i, (Function.eval i) ⁻¹' frontier (unitCircleArc (a i) (b i)) := by
    intro x hx
    by_contra hn
    have hsome (i : d) : x i ∈ interior (unitCircleArc (a i) (b i)) ∨
        x i ∈ interior (unitCircleArc (a i) (b i))ᶜ := by
      have hi : x i ∉ frontier (unitCircleArc (a i) (b i)) :=
        fun h => hn (Set.mem_iUnion.mpr ⟨i, h⟩)
      rwa [← Set.mem_compl_iff, compl_frontier_eq_union_interior, Set.mem_union] at hi
    have he (i : d) : ∀ᶠ y in 𝓝 x, y i ∈ unitCircleArc (a i) (b i) ↔
        x i ∈ unitCircleArc (a i) (b i) := by
      have hc : Continuous (Function.eval i : UnitAddTorus d → UnitAddCircle) := continuous_apply i
      rcases hsome i with hn | hn
      · have hmem := interior_subset hn
        exact (hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hn)).mono
          fun _ hy => iff_of_true hy hmem
      · have hmem := interior_subset hn
        exact (hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hn)).mono
          fun _ hy => iff_of_false hy hmem
    have he' : ∀ᶠ y in 𝓝 x, y ∈ torusHalfOpenBox a b ↔ x ∈ torusHalfOpenBox a b := by
      filter_upwards [eventually_all.mpr he] with y hy
      simp only [torusHalfOpenBox, Set.mem_pi, Set.mem_univ, forall_const]
      exact forall_congr' hy
    rw [frontier_eq_inter_compl_interior] at hx
    by_cases hmem : x ∈ torusHalfOpenBox a b
    · exact hx.1 (mem_interior_iff_mem_nhds.mpr (he'.mono fun _ hy => hy.mpr hmem))
    · exact hx.2 (mem_interior_iff_mem_nhds.mpr (he'.mono fun _ hy hn' => hmem (hy.mp hn')))
  refine measure_mono_null hs (measure_iUnion_null fun i => ?_)
  exact Measure.pi_eval_preimage_null (fun _ : d => (volume : Measure UnitAddCircle))
    (unitCircleArc_frontier_null (a i) (b i))

/-- The observed frequency in a box, counting the indices from one through the sample size.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
def torusBoxFrequency (x : ℕ → UnitAddTorus d) (a b : d → ℝ) (N : ℕ) : ℝ := by
  classical
  exact ((range N).filter (fun n => x (n + 1) ∈ torusHalfOpenBox a b)).card / (N : ℝ)

/-- The empirical law of a half-open box equals its sample proportion.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
theorem torusEmpiricalLaw_box {N : ℕ} (hN : 0 < N) (x : ℕ → UnitAddTorus d) (a b : d → ℝ) :
    (torusEmpiricalLaw x N : Measure (UnitAddTorus d)).real (torusHalfOpenBox a b) =
      torusBoxFrequency x a b N := by
  classical
  let B := torusHalfOpenBox a b
  let f := B.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator (measurableSet_torusHalfOpenBox a b)
  have he : (∫ t, f t ∂(torusEmpiricalLaw x N : Measure _)) =
      (torusEmpiricalLaw x N : Measure _).real B := by
    rw [show f = B.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator (measurableSet_torusHalfOpenBox _ _), setIntegral_const, smul_eq_mul, mul_one]
  rw [← he, torusEmpiricalLaw_integral x hN f hf.aestronglyMeasurable]
  simp only [f, Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul, torusBoxFrequency, div_eq_inv_mul, B]

/-- Uniform distribution in the sense of the half-open box criterion in the chapter.
Math Workspace anchor: h-82dbb3a66fe2e018 -/
def TorusUniformlyDistributed (x : ℕ → UnitAddTorus d) : Prop :=
  ∀ (a b : d → ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) →
    Tendsto (torusBoxFrequency x a b) atTop (𝓝 (∏ i, (b i - a i)))

/-- The empirical Haar limit gives all the half-open box frequencies.
Math Workspace anchor: h-433daaa2f58b3d34 -/
theorem torusUniformlyDistributed_of_empirical_tendsto (x : ℕ → UnitAddTorus d)
    (h : Tendsto (torusEmpiricalLaw x) atTop (𝓝 torusHaarProbability)) :
    TorusUniformlyDistributed x := by
  intro a b ha hab hb
  let B := torusHalfOpenBox a b
  have hnull : ((torusHaarProbability (d := d) : ProbabilityMeasure (UnitAddTorus d)) : Measure (UnitAddTorus d)) (frontier B) = 0 := by
    change volume (frontier (torusHalfOpenBox a b)) = 0
    exact volume_frontier_torusHalfOpenBox a b
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hnull
  have htoReal := (ENNReal.continuousAt_toReal (measure_ne_top
    ((torusHaarProbability (d := d) : ProbabilityMeasure (UnitAddTorus d)) : Measure (UnitAddTorus d)) B)).tendsto.comp ht
  have hvol : (((torusHaarProbability (d := d) : ProbabilityMeasure (UnitAddTorus d)) : Measure (UnitAddTorus d)) B).toReal = ∏ i, (b i - a i) := by
    change (volume (torusHalfOpenBox a b)).toReal = _
    rw [volume_torusHalfOpenBox ha hb, ENNReal.toReal_prod]
    exact prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))
  rw [hvol] at htoReal
  exact htoReal.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun N hN => torusEmpiricalLaw_box hN x a b)

private def torusGridIndex (m : ℕ) (x : UnitAddTorus d) (i : d) : Fin (m + 1) :=
  ⟨⌊((m : ℝ) + 1) * unitCircleRepresentative (x i)⌋₊, by
    have hx := (unitCircleRepresentative_mem (x i)).2
    apply (Nat.floor_lt (mul_nonneg (by positivity) (unitCircleRepresentative_mem (x i)).1)).mpr
    simpa only [Nat.cast_add, Nat.cast_one, mul_one] using
      (mul_lt_mul_of_pos_left hx (by positivity : (0 : ℝ) < m + 1))⟩

private def torusGridLower {m : ℕ} (j : d → Fin (m + 1)) (i : d) : ℝ :=
  (j i : ℕ) / ((m : ℝ) + 1)

private def torusGridUpper {m : ℕ} (j : d → Fin (m + 1)) (i : d) : ℝ :=
  ((j i : ℕ) + 1 : ℝ) / ((m : ℝ) + 1)

omit [Fintype d] in
private theorem torusGrid_box_iff {m : ℕ} (x : UnitAddTorus d) (j : d → Fin (m + 1)) :
    x ∈ torusHalfOpenBox (torusGridLower j) (torusGridUpper j) ↔ j = torusGridIndex m x := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hfloor (i : d) : (torusGridIndex m x i : ℕ) = ⌊((m : ℝ) + 1) * unitCircleRepresentative (x i)⌋₊ :=
    rfl
  constructor
  · intro hx
    funext i
    apply Fin.ext
    rw [hfloor]
    symm
    have hh := hx i (Set.mem_univ i)
    change torusGridLower j i ≤ unitCircleRepresentative (x i) ∧
      unitCircleRepresentative (x i) < torusGridUpper j i at hh
    refine (Nat.floor_eq_iff (mul_nonneg hm.le (unitCircleRepresentative_mem (x i)).1)).mpr ⟨?_, ?_⟩
    · simpa only [mul_comm (unitCircleRepresentative (x i))] using (div_le_iff₀ hm).mp hh.1
    · simpa only [mul_comm (unitCircleRepresentative (x i))] using (lt_div_iff₀ hm).mp hh.2
  · rintro rfl i _
    have hh := (Nat.floor_eq_iff (mul_nonneg hm.le
      (unitCircleRepresentative_mem (x i)).1)).mp (hfloor i).symm
    change torusGridLower (torusGridIndex m x) i ≤ unitCircleRepresentative (x i) ∧
      unitCircleRepresentative (x i) < torusGridUpper (torusGridIndex m x) i
    exact ⟨(div_le_iff₀ hm).mpr (by simpa only [mul_comm] using hh.1),
      (lt_div_iff₀ hm).mpr (by simpa only [mul_comm] using hh.2)⟩

omit [Fintype d] in
private theorem torusGrid_lower_mem_cube {m : ℕ} (j : d → Fin (m + 1)) :
    torusGridLower j ∈ Set.Icc (0 : d → ℝ) 1 := by
  constructor
  · intro i
    change 0 ≤ torusGridLower j i
    dsimp only [torusGridLower]
    positivity
  · intro i
    have hi : (j i : ℕ) ≤ m := Nat.le_of_lt_succ (j i).isLt
    change torusGridLower j i ≤ 1
    exact (div_le_one₀ (by positivity)).mpr ((Nat.cast_le.mpr hi).trans (by linarith))

omit [Fintype d] in
private theorem torusGrid_upper_le_one {m : ℕ} (j : d → Fin (m + 1)) (i : d) :
    torusGridUpper j i ≤ 1 := by
  apply (div_le_one₀ (by positivity)).mpr
  have hi : (j i : ℕ) < m + 1 := (j i).isLt
  exact_mod_cast (show (j i : ℕ) + 1 ≤ m + 1 by omega)

private theorem torusGrid_step_distance (m : ℕ) (x : UnitAddTorus d) :
    dist (fun i => unitCircleRepresentative (x i)) (torusGridLower (torusGridIndex m x)) ≤
      1 / ((m : ℝ) + 1) := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have hj := (torusGrid_box_iff x (torusGridIndex m x)).mpr rfl
  have hi := hj i (Set.mem_univ i)
  change torusGridLower (torusGridIndex m x) i ≤ unitCircleRepresentative (x i) ∧
    unitCircleRepresentative (x i) < torusGridUpper (torusGridIndex m x) i at hi
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1)]
  refine (sub_le_sub_right hi.2.le _).trans_eq ?_
  simp only [torusGridUpper, torusGridLower, ← sub_div, add_sub_cancel_left]

/-- Convergence of all half-open box frequencies implies weak convergence to Haar measure.
Math Workspace anchor: h-433daaa2f58b3d34 -/
theorem torus_empirical_tendsto_of_uniform (x : ℕ → UnitAddTorus d)
    (h : TorusUniformlyDistributed x) :
    Tendsto (torusEmpiricalLaw x) atTop (𝓝 (torusHaarProbability (d := d))) := by
  classical
  let ν := torusHaarProbability (d := d)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : (d → ℝ) → UnitAddTorus d := fun y i => (y i : UnitAddCircle)
  let g : (d → ℝ) → ℂ := fun y => f (q y)
  let K := Set.Icc (0 : d → ℝ) 1
  have hq : Continuous q := continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have huc : UniformContinuousOn g K := isCompact_Icc.uniformContinuousOn_of_continuous
    (f.continuous.comp hq).continuousOn
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let B (j : d → Fin (m + 1)) := torusHalfOpenBox (torusGridLower j) (torusGridUpper j)
  let c (j : d → Fin (m + 1)) := g (torusGridLower j)
  let s (t : UnitAddTorus d) := ∑ j : d → Fin (m + 1), (B j).indicator (fun _ => c j) t
  have hstep (t : UnitAddTorus d) : s t = c (torusGridIndex m t) := by
    unfold s
    rw [Finset.sum_eq_single (torusGridIndex m t)]
    · rw [Set.indicator_of_mem ((torusGrid_box_iff t _).mpr rfl)]
    · exact fun j _ hj => Set.indicator_of_notMem (fun ht => hj ((torusGrid_box_iff t j).mp ht)) _
    · simp
  have hclose (t : UnitAddTorus d) : ‖f t - s t‖ < ε / 4 := by
    let y (i : d) := unitCircleRepresentative (t i)
    have hy : y ∈ K := ⟨fun i => (unitCircleRepresentative_mem (t i)).1,
      fun i => (unitCircleRepresentative_mem (t i)).2.le⟩
    have ht : q y = t := funext fun i => coe_unitCircleRepresentative (t i)
    rw [hstep, ← dist_eq_norm]
    change dist (f t) (g (torusGridLower (torusGridIndex m t))) < _
    have hc := hsmall y hy _ (torusGrid_lower_mem_cube (torusGridIndex m t))
      ((torusGrid_step_distance m t).trans_lt hm)
    change dist (f (q y)) (g (torusGridLower (torusGridIndex m t))) < _ at hc
    rwa [ht] at hc
  have hI (μ : ProbabilityMeasure (UnitAddTorus d)) (j : d → Fin (m + 1)) :
      Integrable ((B j).indicator (fun _ => c j)) (μ : Measure _) :=
    (integrable_const _).indicator (measurableSet_torusHalfOpenBox _ _)
  have hS (μ : ProbabilityMeasure (UnitAddTorus d)) : Integrable s (μ : Measure _) :=
    integrable_finset_sum _ (fun j _ => hI μ j)
  have hsum (μ : ProbabilityMeasure (UnitAddTorus d)) :
      (∫ t, s t ∂(μ : Measure _)) = ∑ j, (μ : Measure _).real (B j) • c j := by
    rw [show s = _ from rfl, integral_finset_sum _ (fun j _ => hI μ j)]
    exact sum_congr rfl fun j _ => by
      unfold B
      rw [integral_indicator (measurableSet_torusHalfOpenBox _ _), setIntegral_const]
      rfl
  have hcell (j : d → Fin (m + 1)) :
      Tendsto (fun N => (torusEmpiricalLaw x N : Measure _).real (B j)) atTop
        (𝓝 ((ν : Measure _).real (B j))) := by
    have ha (i : d) : 0 ≤ torusGridLower j i := (torusGrid_lower_mem_cube j).1 i
    have hb (i : d) : torusGridUpper j i ≤ 1 := torusGrid_upper_le_one j i
    have hab (i : d) : torusGridLower j i ≤ torusGridUpper j i :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hv : (ν : Measure _).real (B j) = ∏ i, (torusGridUpper j i - torusGridLower j i) := by
      change (volume (torusHalfOpenBox _ _)).toReal = _
      rw [volume_torusHalfOpenBox ha hb, ENNReal.toReal_prod]
      exact prod_congr rfl (fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i)))
    rw [hv]
    exact (h _ _ ha hab hb).congr' ((eventually_gt_atTop (0 : ℕ)).mono
      (fun N hN => (torusEmpiricalLaw_box hN x _ _).symm))
  have hconv : Tendsto (fun N => ∫ t, s t ∂(torusEmpiricalLaw x N : Measure _)) atTop
      (𝓝 (∫ t, s t ∂(ν : Measure _))) := by
    simp_rw [hsum]
    refine tendsto_finset_sum _ fun j _ => ?_
    simpa only [Complex.real_smul] using
      ((Complex.continuous_ofReal.tendsto _).comp (hcell j)).mul_const (c j)
  have happrox (μ : ProbabilityMeasure (UnitAddTorus d)) :
      ‖(∫ t, f t ∂(μ : Measure _)) - ∫ t, s t ∂(μ : Measure _)‖ ≤ ε / 4 := by
    have hf : Integrable f (μ : Measure _) := continuousMap_integrable f.toContinuousMap
    rw [← integral_sub hf (hS μ)]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := (μ : Measure _)) (Eventually.of_forall fun t => (hclose t).le)
  filter_upwards [Metric.tendsto_nhds.mp hconv (ε / 4) (by positivity)] with N hN
  rw [dist_eq_norm] at hN ⊢
  have chain (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
  have hl := happrox (torusEmpiricalLaw x N)
  have hr := happrox ν
  rw [norm_sub_rev] at hr
  have h₁ := chain (∫ t, f t ∂(torusEmpiricalLaw x N : Measure _))
    (∫ t, s t ∂(torusEmpiricalLaw x N : Measure _)) (∫ t, f t ∂(ν : Measure _))
  have h₂ := chain (∫ t, s t ∂(torusEmpiricalLaw x N : Measure _)) (∫ t, s t ∂(ν : Measure _))
    (∫ t, f t ∂(ν : Measure _))
  exact h₁.trans_lt ((add_le_add hl h₂).trans_lt
    ((add_lt_add_of_le_of_lt le_rfl (add_lt_add_of_lt_of_le hN hr)).trans (by linarith)))

/-- Theorem 11.1, Weyl's criterion for all half-open torus boxes.
Math Workspace anchor: h-433daaa2f58b3d34 -/
theorem torus_weyl_criterion (x : ℕ → UnitAddTorus d) :
    TorusUniformlyDistributed x ↔
      ∀ k : d → ℤ, k ≠ 0 → Tendsto (torusFourierMean x k) atTop (𝓝 0) :=
  ⟨fun h => (torus_empirical_tendsto_iff_fourier x).mp (torus_empirical_tendsto_of_uniform x h),
    fun h => torusUniformlyDistributed_of_empirical_tendsto x ((torus_empirical_tendsto_iff_fourier x).mpr h)⟩

end

end MathLibrary.ClassicalNumberTheory
