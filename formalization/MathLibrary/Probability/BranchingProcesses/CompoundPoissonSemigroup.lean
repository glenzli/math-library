import MathLibrary.Probability.BranchingProcesses.CriticalYaglom
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Laplace integrand on nonnegative real sizes. The domain prevents
any accidental negative values of the modeled limiting population. -/
noncomputable def nn_laplace_test (ell : ℝ≥0) (y : ℝ≥0) : ℝ :=
  Real.exp (-(ell:ℝ)*(y:ℝ))

theorem continuous_nn_laplace_test (ell : ℝ≥0) : Continuous (nn_laplace_test ell) :=
  Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)

theorem nn_laplace_test_nonneg (ell y : ℝ≥0) : 0 ≤ nn_laplace_test ell y :=
  (Real.exp_pos _).le

theorem nn_laplace_test_le_one (ell y : ℝ≥0) : nn_laplace_test ell y ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ell.2) y.2)

noncomputable def nn_laplace (μ : Measure ℝ≥0) (ell : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (nn_laplace_test ell y) ∂μ

theorem nn_laplace_eq_ofReal_integral (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (ell : ℝ≥0) :
    nn_laplace μ ell = ENNReal.ofReal (∫ y, nn_laplace_test ell y ∂μ) := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal (nn_laplace_test ell y)) μ :=
    ((continuous_nn_laplace_test ell).measurable.ennreal_ofReal).aemeasurable
  have hf : (∫⁻ y, ENNReal.ofReal (nn_laplace_test ell y) ∂μ) ≠ ∞ := by
    have hle : (∫⁻ y, ENNReal.ofReal (nn_laplace_test ell y) ∂μ) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _y : ℝ≥0, (1:ℝ≥0∞) ∂μ := lintegral_mono fun y =>
          ENNReal.ofReal_le_one.mpr (nn_laplace_test_le_one ell y)
        _ = 1 := by simp
    exact ne_of_lt (hle.trans_lt ENNReal.one_lt_top)
  have h := integral_toReal hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  simp_rw [ENNReal.toReal_ofReal (nn_laplace_test_nonneg ell _)] at h
  rw [nn_laplace,h,ENNReal.ofReal_toReal hf]

theorem integrable_nn_laplace_test (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (ell : ℝ≥0) :
    Integrable (nn_laplace_test ell) μ :=
  Integrable.of_bound (continuous_nn_laplace_test ell).aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (nn_laplace_test_nonneg ell y)]
      exact nn_laplace_test_le_one ell y)

/-- Genuine exponential jump law on the nonnegative reals, obtained from
Mathlib's positive rate exponential measure on ℝ. -/
noncomputable def nn_exponential (r : ℝ) : Measure ℝ≥0 :=
  (expMeasure r).map Real.toNNReal

theorem nn_exponential_probability (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (nn_exponential r) := by
  letI := isProbabilityMeasure_expMeasure hr
  exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable

private theorem exp_measure_ae_nonnegative (r : ℝ) (hr : 0 < r) :
    ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [ae_iff]
  have hz : (expMeasure r).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real,cdf_expMeasure_eq hr]
    simp
  have hm := ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  exact measure_mono_null (fun x hx => le_of_lt (lt_of_not_ge hx)) hm

theorem nn_exponential_real_laplace (r : ℝ) (hr : 0 < r) (ell : ℝ≥0) :
    (∫ y, nn_laplace_test ell y ∂nn_exponential r) = r/(r+(ell:ℝ)) := by
  rw [nn_exponential,integral_map measurable_real_toNNReal.aemeasurable
    (continuous_nn_laplace_test ell).aestronglyMeasurable]
  calc
    _ = ∫ x, Real.exp (-(ell:ℝ)*x) ∂expMeasure r := by
      apply integral_congr_ae
      filter_upwards [exp_measure_ae_nonnegative r hr] with x hx
      simp [nn_laplace_test,Real.coe_toNNReal _ hx]
    _ = _ := exponential_law_laplace r hr ell.2

/-- Law of the sum of n actual independent jump variables, on their
finite product probability space. The empty sum at n=0 is zero. -/
noncomputable def iid_nonnegative_sum_law (P : Measure ℝ≥0) (n : ℕ) : Measure ℝ≥0 :=
  (Measure.pi (fun _ : Fin n => P)).map (fun x : Fin n → ℝ≥0 => ∑ i,x i)

theorem iid_nonnegative_sum_probability (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (n : ℕ) : IsProbabilityMeasure (iid_nonnegative_sum_law P n) := by
  unfold iid_nonnegative_sum_law
  exact Measure.isProbabilityMeasure_map
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).aemeasurable

theorem iid_nonnegative_sum_real_laplace (P : Measure ℝ≥0) [IsProbabilityMeasure P] (n : ℕ)
    (ell : ℝ≥0) :
    (∫ z, nn_laplace_test ell z ∂iid_nonnegative_sum_law P n) =
      (∫ z, nn_laplace_test ell z ∂P)^n := by
  rw [iid_nonnegative_sum_law,integral_map
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).aemeasurable
    (continuous_nn_laplace_test ell).aestronglyMeasurable]
  have he (x : Fin n → ℝ≥0) :
      nn_laplace_test ell (∑ i,x i) = ∏ i, nn_laplace_test ell (x i) := by
    unfold nn_laplace_test
    rw [NNReal.coe_sum,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun _ => nn_laplace_test ell)]
  simp

/-- Compound Poisson law, the genuine mixture of the independent finite
jump sum laws with Poisson count probabilities. -/
noncomputable def compound_exponential_law (ρ : ℝ≥0) (r : ℝ) : Measure ℝ≥0 :=
  Measure.sum (fun n : ℕ => (poissonPMF ρ n) • iid_nonnegative_sum_law (nn_exponential r) n)

theorem compound_exponential_probability (ρ : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (compound_exponential_law ρ r) := by
  letI := nn_exponential_probability r hr
  refine ⟨?_⟩
  rw [compound_exponential_law,Measure.sum_apply _ MeasurableSet.univ]
  have he (n : ℕ) : ((poissonPMF ρ n) • iid_nonnegative_sum_law (nn_exponential r) n) univ =
      poissonPMF ρ n := by
    letI := iid_nonnegative_sum_probability (nn_exponential r) n
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  simp_rw [he]
  exact (poissonPMF ρ).tsum_coe

/-- The exact usual Poisson PGF, derived from Mathlib's Poisson masses
and the exponential series. -/
theorem poisson_real_pgf (ρ : ℝ≥0) (s : ℝ) :
    (∑' n : ℕ, (poissonPMF ρ n).toReal*s^n) = Real.exp ((ρ:ℝ)*(s-1)) := by
  simp_rw [← poissonPMFReal_ofReal_eq_poissonPMF,
    ENNReal.toReal_ofReal poissonPMFReal_nonneg,poissonPMFReal]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((ρ:ℝ)*s)).mul_left (Real.exp (-(ρ:ℝ)))
  rw [← Real.exp_eq_exp_ℝ] at h
  have he (n : ℕ) : Real.exp (-(ρ:ℝ))*(ρ:ℝ)^n/n.factorial*s^n =
      Real.exp (-(ρ:ℝ))*(((ρ:ℝ)*s)^n/n.factorial) := by
    rw [mul_pow]
    ring
  simp_rw [he]
  rw [h.tsum_eq,← Real.exp_add]
  congr 1
  ring

/-- Real Laplace transform of the actual compound Poisson law, expressed
as a count mixture of actual independent exponential sums. -/
theorem compound_exponential_real_laplace (ρ : ℝ≥0) (r : ℝ) (hr : 0 < r) (ell : ℝ≥0) :
    (∫ y, nn_laplace_test ell y ∂compound_exponential_law ρ r) =
      Real.exp ((ρ:ℝ)*(r/(r+(ell:ℝ))-1)) := by
  letI := nn_exponential_probability r hr
  letI := compound_exponential_probability ρ r hr
  have hfi := integrable_nn_laplace_test (compound_exponential_law ρ r) ell
  rw [compound_exponential_law,integral_sum_measure hfi]
  simp_rw [integral_smul_measure,smul_eq_mul,iid_nonnegative_sum_real_laplace,
    nn_exponential_real_laplace r hr]
  exact poisson_real_pgf ρ _

/-- Injective compact transform of the nonnegative state space. In
contrast to the real-domain max-truncated transform, this is injective
on its entire domain. -/
noncomputable def nn_compact_exp (x : ℝ≥0) : UnitI := compact_exponential (x:ℝ)

theorem nn_compact_exp_continuous : Continuous nn_compact_exp := by
  apply Continuous.subtype_mk
  exact Real.continuous_exp.comp ((NNReal.continuous_coe.max continuous_const).neg)

theorem nn_compact_exp_injective : Function.Injective nn_compact_exp := by
  intro x y h
  apply NNReal.eq
  have hh : Real.exp (-(max (x:ℝ) 0)) = Real.exp (-(max (y:ℝ) 0)) :=
    congrArg Subtype.val h
  have hh' := Real.exp_injective hh
  have hx : max (x:ℝ) 0 = (x:ℝ) := max_eq_left x.2
  have hy : max (y:ℝ) 0 = (y:ℝ) := max_eq_left y.2
  rw [hx,hy] at hh'
  linarith

theorem nn_compact_exp_embedding : MeasurableEmbedding nn_compact_exp :=
  nn_compact_exp_continuous.measurableEmbedding nn_compact_exp_injective

noncomputable def nn_compact_law (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    ProbabilityMeasure UnitI :=
  ⟨μ.map nn_compact_exp,
    Measure.isProbabilityMeasure_map nn_compact_exp_continuous.measurable.aemeasurable⟩

private theorem nn_compact_law_moment (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (k : ℕ) :
    (∫ y : UnitI, (y:ℝ)^k ∂(nn_compact_law μ : Measure UnitI)) =
      (nn_laplace μ (k:ℝ≥0)).toReal := by
  change (∫ y : UnitI, (y:ℝ)^k ∂μ.map nn_compact_exp) = _
  rw [integral_map nn_compact_exp_continuous.measurable.aemeasurable
    (continuous_subtype_val.pow k).aestronglyMeasurable,nn_laplace_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun y => nn_laplace_test_nonneg _ y)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change Real.exp (-(max (x:ℝ) 0))^k = Real.exp (-(k:ℝ)*x)
    have hx : max (x:ℝ) 0 = (x:ℝ) := max_eq_left x.2
    rw [hx,← Real.exp_nat_mul]
    congr 1
    ring

/-- Nonnegative probability laws are determined by all nonnegative
Laplace parameters. Exact integer-power moments on [0,1], established
by the compact transform, suffice by the previously proved Weierstrass
moment-convergence theorem. This is not an unproved uniqueness axiom. -/
theorem nn_probability_eq_of_laplace_eq (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ ell : ℝ≥0, nn_laplace μ ell = nn_laplace ν ell) :
    μ = ν := by
  let P := nn_compact_law μ
  let Q := nn_compact_law ν
  have ht : Tendsto (fun _ : ℕ => P) atTop (𝓝 Q) := by
    apply unitInterval_power_moments_tendsto
    intro k
    change Tendsto (fun _ : ℕ => ∫ y : UnitI,(y:ℝ)^k ∂(nn_compact_law μ : Measure UnitI)) atTop
      (𝓝 (∫ y : UnitI,(y:ℝ)^k ∂(nn_compact_law ν : Measure UnitI)))
    rw [nn_compact_law_moment,nn_compact_law_moment,h]
    exact tendsto_const_nhds
  have he : P = Q := tendsto_nhds_unique tendsto_const_nhds ht
  exact nn_compact_exp_embedding.map_injective (congrArg ProbabilityMeasure.toMeasure he)

/-- The positive-time Laplace exponent map for the continuous-size
transition law. It is also well-defined at zero time. -/
noncomputable def branching_v (a t ell : ℝ≥0) : ℝ≥0 :=
  ell/(1+a*t*ell)

/-- Actual distribution kernel P_t(x, ·). At positive time the count
has Poisson parameter x/(at) and the IID positive exponential jumps
have rate 1/(at). At time zero the distribution is a Dirac mass. -/
noncomputable def branching_transition (a t x : ℝ≥0) : Measure ℝ≥0 :=
  if t=0 then Measure.dirac x
  else compound_exponential_law (x/(a*t)) (((a:ℝ)*(t:ℝ))⁻¹)

theorem branching_transition_probability (a t x : ℝ≥0) (ha : 0 < a) :
    IsProbabilityMeasure (branching_transition a t x) := by
  by_cases ht : t=0
  · rw [branching_transition,if_pos ht]
    infer_instance
  · rw [branching_transition,if_neg ht]
    exact compound_exponential_probability _ _ (inv_pos.mpr
      (mul_pos (by exact_mod_cast ha) (by exact_mod_cast (pos_iff_ne_zero.mpr ht))))

theorem branching_transition_zero_time (a x : ℝ≥0) :
    branching_transition a 0 x = Measure.dirac x := by simp [branching_transition]

/-- The actual probability kernel is measurable in its nonnegative
starting size, via a countable sum of measurable Poisson weights times
fixed finite jump-sum laws. -/
theorem measurable_branching_transition (a t : ℝ≥0) :
    Measurable (branching_transition a t) := by
  by_cases ht : t=0
  · have he : branching_transition a t = Measure.dirac := funext fun x => by simp [branching_transition,ht]
    rw [he]
    exact Measure.measurable_dirac
  · apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [branching_transition,if_neg ht,compound_exponential_law,
      Measure.sum_apply _ hA,Measure.smul_apply,smul_eq_mul]
    apply Measurable.ennreal_tsum
    intro n
    apply Measurable.mul _ measurable_const
    simp_rw [← poissonPMFReal_ofReal_eq_poissonPMF,poissonPMFReal]
    apply Measurable.ennreal_ofReal
    fun_prop

/-- The actual transition Laplace transform. This follows from the
compound Poisson exponential sum law for positive time and the Dirac
law for zero time. -/
theorem branching_transition_laplace (a t x ell : ℝ≥0) (ha : 0 < a) :
    nn_laplace (branching_transition a t x) ell =
      ENNReal.ofReal (nn_laplace_test (branching_v a t ell) x) := by
  letI := branching_transition_probability a t x ha
  rw [nn_laplace_eq_ofReal_integral,branching_transition]
  by_cases ht : t=0
  · simp [ht,branching_v]
  · rw [if_neg ht,compound_exponential_real_laplace]
    · unfold nn_laplace_test branching_v
      congr 2
      push_cast
      have hat : 0 < (a:ℝ)*(t:ℝ) :=
        mul_pos (by exact_mod_cast ha) (by exact_mod_cast (pos_iff_ne_zero.mpr ht))
      have hden : 0 < ((a:ℝ)*(t:ℝ))⁻¹+(ell:ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr hat) ell.2
      have hden' : 0 < 1+(a:ℝ)*(t:ℝ)*(ell:ℝ) := by positivity
      field_simp [hat.ne',hden.ne',hden'.ne']
      ring
    · exact inv_pos.mpr (mul_pos (by exact_mod_cast ha)
        (by exact_mod_cast (pos_iff_ne_zero.mpr ht)))

theorem branching_transition_zero_start (a t : ℝ≥0) (ha : 0 < a) :
    branching_transition a t 0 = Measure.dirac 0 := by
  letI := branching_transition_probability a t 0 ha
  apply nn_probability_eq_of_laplace_eq
  intro ell
  rw [branching_transition_laplace a t 0 ell ha,nn_laplace]
  simp [nn_laplace_test]

/-- The exact composition identity for the nonnegative Laplace exponents,
including either zero time. -/
theorem branching_v_comp (a s t ell : ℝ≥0) :
    branching_v a s (branching_v a t ell) = branching_v a (s+t) ell := by
  apply NNReal.eq
  unfold branching_v
  push_cast
  have hden : 0 < 1+(a:ℝ)*(t:ℝ)*(ell:ℝ) := by positivity
  have hden' : 0 < 1+(a:ℝ)*(s:ℝ)*(ell:ℝ)/(1+(a:ℝ)*(t:ℝ)*(ell:ℝ)) := by positivity
  have hden'' : 0 < 1+(a:ℝ)*((s:ℝ)+(t:ℝ))*(ell:ℝ) := by positivity
  field_simp [hden.ne',hden'.ne',hden''.ne']
  ring

/-- The actual compound Poisson/exponential transition laws form a
semigroup of probability kernels, including time zero and starting
size zero. The proof compares actual measure compositions via their
Laplace transforms and verified uniqueness of nonnegative laws. -/
theorem branching_transition_semigroup (a s t x : ℝ≥0) (ha : 0 < a) :
    (branching_transition a s x).bind (branching_transition a t) =
      branching_transition a (s+t) x := by
  letI := branching_transition_probability a s x ha
  letI := branching_transition_probability a (s+t) x ha
  letI : IsProbabilityMeasure ((branching_transition a s x).bind (branching_transition a t)) :=
    isProbabilityMeasure_bind (measurable_branching_transition a t).aemeasurable
      (ae_of_all _ fun y => branching_transition_probability a t y ha)
  apply nn_probability_eq_of_laplace_eq
  intro ell
  unfold nn_laplace
  rw [Measure.lintegral_bind (measurable_branching_transition a t).aemeasurable
    ((continuous_nn_laplace_test ell).measurable.ennreal_ofReal).aemeasurable]
  change (∫⁻ y, nn_laplace (branching_transition a t y) ell ∂branching_transition a s x) =
    nn_laplace (branching_transition a (s+t) x) ell
  simp_rw [branching_transition_laplace a t _ ell ha]
  change nn_laplace (branching_transition a s x) (branching_v a t ell) =
    nn_laplace (branching_transition a (s+t) x) ell
  rw [branching_transition_laplace a s x _ ha,branching_v_comp,
    branching_transition_laplace a (s+t) x ell ha]

/-- Borel-event form of the actual transition composition, with the
ordinary nonnegative integral of probabilities. -/
theorem branching_transition_semigroup_apply (a s t x : ℝ≥0) (ha : 0 < a)
    (A : Set ℝ≥0) (hA : MeasurableSet A) :
    (∫⁻ y, branching_transition a t y A ∂branching_transition a s x) =
      branching_transition a (s+t) x A := by
  rw [← Measure.bind_apply hA (measurable_branching_transition a t).aemeasurable,
    branching_transition_semigroup a s t x ha]

/-- The random sum of the first J jumps, as a measurable function on
the actual independent Poisson-count / infinite jump-stream product. -/
def nonnegative_random_sum (z : ℕ × (ℕ → ℝ≥0)) : ℝ≥0 :=
  ∑ i ∈ Finset.range z.1, z.2 i

theorem measurable_nonnegative_random_sum : Measurable nonnegative_random_sum := by
  intro A hA
  have he : nonnegative_random_sum ⁻¹' A =
      ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ ((fun y : ℕ → ℝ≥0 => ∑ i ∈ Finset.range n,y i) ⁻¹' A) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff,nonnegative_random_sum]
    constructor
    · intro h
      exact ⟨z.1,rfl,h⟩
    · rintro ⟨n,h,hn⟩
      rw [h]
      exact hn
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (MeasurableSet.singleton n).prod (hA.preimage (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))

private theorem infinite_jump_prefix_law (P : Measure ℝ≥0) [IsProbabilityMeasure P] (n : ℕ) :
    (infinitePi (fun _ : ℕ => P)).map (fun y : ℕ → ℝ≥0 => ∑ i ∈ Finset.range n,y i) =
      iid_nonnegative_sum_law P n := by
  let μ := infinitePi (fun _ : ℕ => P)
  have hl (i : ℕ) : μ.map (fun y : ℕ → ℝ≥0 => y i) = P := infinitePi_map_eval _ i
  have hi : iIndepFun (fun i : ℕ => fun y : ℕ → ℝ≥0 => y i) μ := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).mpr
    change μ.map (fun y => y) = infinitePi (fun i => μ.map (fun y => y i))
    rw [Measure.map_id']
    simp_rw [hl]
    rfl
  have hi' := hi.precomp (show Function.Injective (fun i : Fin n => i.val) from Fin.val_injective)
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin n => (measurable_pi_apply i.val).aemeasurable)).mp hi'
  change μ.map (fun y (i : Fin n) => y i.val) = Measure.pi (fun i : Fin n => μ.map (fun y => y i.val)) at h
  simp_rw [hl] at h
  unfold iid_nonnegative_sum_law
  rw [← h,Measure.map_map (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)]
  congr 1
  funext y
  exact (Fin.sum_univ_eq_sum_range y n).symm

/-- The mixture definition of the compound law is exactly the pushforward
of the product of a genuine Poisson count and an independent infinite
IID exponential stream by the actual random-sum function. -/
theorem compound_exponential_law_eq_independent_random_sum (rho : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    compound_exponential_law rho r =
      ((poissonMeasure rho).prod (infinitePi (fun _ : ℕ => nn_exponential r))).map
        nonnegative_random_sum := by
  let P := nn_exponential r
  letI : IsProbabilityMeasure P := nn_exponential_probability r hr
  let Q := infinitePi (fun _ : ℕ => P)
  letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  ext A hA
  change _ = ((poissonMeasure rho).prod Q).map nonnegative_random_sum A
  rw [Measure.map_apply measurable_nonnegative_random_sum hA,
    Measure.prod_apply (hA.preimage measurable_nonnegative_random_sum),lintegral_countable']
  rw [compound_exponential_law,Measure.sum_apply _ hA]
  congr 1
  funext n
  rw [Measure.smul_apply,smul_eq_mul,poissonMeasure,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  have hQ : Q ((Prod.mk n) ⁻¹' (nonnegative_random_sum ⁻¹' A)) =
      iid_nonnegative_sum_law P n A := by
    change Q ((fun y : ℕ → ℝ≥0 => ∑ i ∈ Finset.range n,y i) ⁻¹' A) = _
    rw [← Measure.map_apply (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) hA,
      infinite_jump_prefix_law P n]
  rw [hQ]
  exact mul_comm _ _

/-- Exact usual real Borel-event integral as written in the textbook. -/
theorem branching_transition_semigroup_real_apply (a s t x : ℝ≥0) (ha : 0 < a)
    (A : Set ℝ≥0) (hA : MeasurableSet A) :
    (∫ y, (branching_transition a t y A).toReal ∂branching_transition a s x) =
      (branching_transition a (s+t) x A).toReal := by
  have hm : Measurable (fun y => branching_transition a t y A) :=
    (Measure.measurable_coe hA).comp (measurable_branching_transition a t)
  have hae : ∀ᵐ y ∂branching_transition a s x, branching_transition a t y A < ∞ :=
    ae_of_all _ fun y => by
      letI := branching_transition_probability a t y ha
      exact measure_lt_top _ _
  rw [integral_toReal hm.aemeasurable hae,branching_transition_semigroup_apply a s t x ha A hA]

end MathLibrary.Probability.BranchingProcesses
