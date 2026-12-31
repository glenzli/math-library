import MathLibrary.MeasureIntegration.TotalVariation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Ring

/-! # Hellinger affinity and relative entropy on the two-point space -/

open MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal

namespace MathLibrary.MeasureIntegration

/-- At a nonzero reference atom, the real Radon–Nikodym derivative is the atom-mass ratio. -/
theorem two_point_rnDeriv_real (P Q : Measure Bool) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (b : Bool) (hb : Q {b} ≠ 0) :
    (P.rnDeriv Q b).toReal = P.real {b} / Q.real {b} := by
  have hq_real : Q.real {b} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top Q {b})).2 hb
  apply (eq_div_iff hq_real).2
  have hmass := Measure.setIntegral_toReal_rnDeriv' hPQ (measurableSet_singleton b)
  rwa [integral_singleton, smul_eq_mul, mul_comm] at hmass

/-- Relative entropy of two probability laws on `Bool`, when the reference law charges both atoms. -/
theorem two_point_kl_formula (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hq : ∀ b : Bool, Q {b} ≠ 0) :
    InformationTheory.klDiv P Q ≠ ∞ ∧
      (InformationTheory.klDiv P Q).toReal =
        P.real {true} * Real.log (P.real {true} / Q.real {true}) +
          P.real {false} * Real.log (P.real {false} / Q.real {false}) := by
  have hPQ : P ≪ Q := by
    intro s hs
    have hempty : s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun b hb ↦
      hq b (measure_mono_null (Set.singleton_subset_iff.2 hb) hs)
    simp [hempty]
  have h_integrable : Integrable (llr P Q) P := Integrable.of_finite
  have htotal : P univ = Q univ := by simp only [measure_univ]
  have hllr (b : Bool) : llr P Q b = Real.log (P.real {b} / Q.real {b}) := by
    rw [llr, two_point_rnDeriv_real P Q hPQ b (hq b)]
  refine ⟨InformationTheory.klDiv_ne_top hPQ h_integrable, ?_⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq hPQ htotal, integral_fintype h_integrable,
    Fintype.sum_bool]
  simp only [smul_eq_mul, hllr]

end MathLibrary.MeasureIntegration

open Filter
open scoped Topology

noncomputable section

namespace MathLibrary.MeasureIntegration

/-- The Hellinger affinity on the two-point space, using the common control measure P + Q. -/
def bool_hellinger_affinity (P Q : Measure Bool) : ℝ :=
  ∫ b, Real.sqrt ((P.rnDeriv (P + Q) b).toReal * (Q.rnDeriv (P + Q) b).toReal) ∂(P + Q)

/-- The square of the Hellinger distance in the normalization of the source. -/
def bool_hellinger_sq (P Q : Measure Bool) : ℝ :=
  1 - bool_hellinger_affinity P Q

/-- The Hellinger distance for two probability laws on the two-point space. -/
def bool_hellinger_distance (P Q : Measure Bool) : ℝ :=
  Real.sqrt (bool_hellinger_sq P Q)

/-- Reduction of the common-control-measure integral to the two atom masses. -/
theorem bool_hellinger_affinity_eq_atom_sum (P Q : Measure Bool)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    bool_hellinger_affinity P Q =
      Real.sqrt (P.real {true} * Q.real {true}) +
        Real.sqrt (P.real {false} * Q.real {false}) := by
  let L := P + Q
  haveI : IsFiniteMeasure L := by dsimp [L]; infer_instance
  have hPL : P ≤ L := Measure.le_add_right le_rfl
  have hQL : Q ≤ L := Measure.le_add_left le_rfl
  let h := fun b : Bool => Real.sqrt ((P.rnDeriv L b).toReal * (Q.rnDeriv L b).toReal)
  have hWeighted (b : Bool) :
      L.real {b} • h b = Real.sqrt (P.real {b} * Q.real {b}) := by
    by_cases hZero : L {b} = 0
    · have hP : P {b} = 0 := (le_trans (hPL {b}) hZero.le).antisymm bot_le
      have hQ : Q {b} = 0 := (le_trans (hQL {b}) hZero.le).antisymm bot_le
      simp [Measure.real, hZero, hP, hQ]
    · have hc : L.real {b} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top L {b})).2 hZero
      have hc0 : 0 ≤ L.real {b} := measureReal_nonneg
      have hprod : 0 ≤ P.real {b} * Q.real {b} :=
        mul_nonneg measureReal_nonneg measureReal_nonneg
      change L.real {b} * Real.sqrt ((P.rnDeriv L b).toReal * (Q.rnDeriv L b).toReal) = _
      rw [two_point_rnDeriv_real P L hPL.absolutelyContinuous b hZero,
        two_point_rnDeriv_real Q L hQL.absolutelyContinuous b hZero,
        div_mul_div_comm, ← pow_two, Real.sqrt_div hprod, Real.sqrt_sq hc0,
        mul_comm (L.real {b}), div_mul_cancel₀ _ hc]
  change (∫ b, h b ∂L) = _
  rw [integral_fintype (Integrable.of_finite : Integrable h L), Fintype.sum_bool, hWeighted, hWeighted]

private theorem real_probability_bernoulli_atoms (p : ℝ≥0) (hp : p ≤ 1) :
    let P := (PMF.bernoulli p hp).toMeasure
    P.real {true} = (p : ℝ) ∧ P.real {false} = 1 - (p : ℝ) := by
  dsimp only
  constructor
  · rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      PMF.bernoulli_apply, Bool.cond_true, ENNReal.coe_toReal]
  · rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
      PMF.bernoulli_apply, Bool.cond_false, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

private theorem min_le_sqrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ Real.sqrt (x * y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, Real.le_sqrt hx (mul_nonneg hx hy), pow_two]
    exact mul_le_mul_of_nonneg_left h hx
  · rw [min_eq_right h, Real.le_sqrt hy (mul_nonneg hx hy), pow_two, mul_comm x y]
    exact mul_le_mul_of_nonneg_left h hy

private theorem sqrt_mul_le_half_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x - y)]⟩

/-- Math Workspace anchor: h-ef2fb6524be50358
For Bernoulli laws the squared Hellinger distance is nonnegative and bounded
by normalized total variation. -/
theorem bernoulli_hellinger_sq_bounds (u v : ℝ≥0) (hu : u ≤ 1) (hv : v ≤ 1) :
    let P := (PMF.bernoulli u hu).toMeasure
    let Q := (PMF.bernoulli v hv).toMeasure
    0 ≤ bool_hellinger_sq P Q ∧ bool_hellinger_sq P Q ≤ event_tv_distance P Q := by
  let P := (PMF.bernoulli u hu).toMeasure
  let Q := (PMF.bernoulli v hv).toMeasure
  obtain ⟨hPt, hPf⟩ := real_probability_bernoulli_atoms u hu
  obtain ⟨hQt, hQf⟩ := real_probability_bernoulli_atoms v hv
  have hu0 : (0 : ℝ) ≤ u := u.coe_nonneg
  have hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
  have hu1 : (0 : ℝ) ≤ 1 - (u : ℝ) := sub_nonneg.mpr (by exact_mod_cast hu)
  have hv1 : (0 : ℝ) ≤ 1 - (v : ℝ) := sub_nonneg.mpr (by exact_mod_cast hv)
  change 0 ≤ bool_hellinger_sq P Q ∧ bool_hellinger_sq P Q ≤ event_tv_distance P Q
  rw [bool_hellinger_sq, bool_hellinger_affinity_eq_atom_sum, hPt, hQt, hPf, hQf,
    (bernoulli_event_total_variation u v hu hv).1]
  constructor
  · linarith [sqrt_mul_le_half_sum hu0 hv0, sqrt_mul_le_half_sum hu1 hv1]
  · have ht := min_le_sqrt_mul hu0 hv0
    have hf := min_le_sqrt_mul hu1 hv1
    rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
    · rw [min_eq_left huv] at ht
      rw [min_eq_right (by linarith : 1 - (v : ℝ) ≤ 1 - (u : ℝ))] at hf
      rw [abs_of_nonpos (sub_nonpos.mpr huv)]
      linarith
    · rw [min_eq_right hvu] at ht
      rw [min_eq_left (by linarith : 1 - (u : ℝ) ≤ 1 - (v : ℝ))] at hf
      rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      linarith

private def reciprocal_bernoulli_weight (n : ℕ) : ℝ≥0 :=
  ⟨1 / (n : ℝ), by positivity⟩

private def exponential_bernoulli_weight (n : ℕ) : ℝ≥0 :=
  ⟨Real.exp (-(n : ℝ)), (Real.exp_pos _).le⟩

private theorem reciprocal_bernoulli_weight_le_one (n : ℕ) :
    reciprocal_bernoulli_weight n ≤ 1 := by
  change 1 / (n : ℝ) ≤ 1
  by_cases hn : n = 0
  · simp [hn]
  · have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < n), one_mul]
    exact h

private theorem exponential_bernoulli_weight_le_one (n : ℕ) :
    exponential_bernoulli_weight n ≤ 1 := by
  change Real.exp (-(n : ℝ)) ≤ 1
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))

/-- The Bernoulli law with success probability one divided by n. -/
def reciprocal_bernoulli_law (n : ℕ) : Measure Bool :=
  (PMF.bernoulli (reciprocal_bernoulli_weight n) (reciprocal_bernoulli_weight_le_one n)).toMeasure

/-- The Bernoulli law with success probability exp(-n). -/
def exponential_bernoulli_law (n : ℕ) : Measure Bool :=
  (PMF.bernoulli (exponential_bernoulli_weight n) (exponential_bernoulli_weight_le_one n)).toMeasure

/-- Math Workspace anchor: h-ef2fb6524be50358
The actual Bernoulli masses at the two outcomes and the normalized total
variation for the rare-event example. -/
theorem rare_bernoulli_atoms_and_total_variation (n : ℕ) :
    let P := reciprocal_bernoulli_law n
    let Q := exponential_bernoulli_law n
    P.real {true} = 1 / (n : ℝ) ∧ P.real {false} = 1 - 1 / (n : ℝ) ∧
      Q.real {true} = Real.exp (-(n : ℝ)) ∧ Q.real {false} = 1 - Real.exp (-(n : ℝ)) ∧
      event_tv_distance P Q = |1 / (n : ℝ) - Real.exp (-(n : ℝ))| := by
  exact ⟨(real_probability_bernoulli_atoms _ (reciprocal_bernoulli_weight_le_one n)).1,
    (real_probability_bernoulli_atoms _ (reciprocal_bernoulli_weight_le_one n)).2,
    (real_probability_bernoulli_atoms _ (exponential_bernoulli_weight_le_one n)).1,
    (real_probability_bernoulli_atoms _ (exponential_bernoulli_weight_le_one n)).2,
    (bernoulli_event_total_variation _ _ (reciprocal_bernoulli_weight_le_one n)
      (exponential_bernoulli_weight_le_one n)).1⟩

/-- Math Workspace anchor: h-ef2fb6524be50358
Both reference probabilities are positive for the admissible indices. The two
site contributions compute the finite Mathlib relative entropy of the actual laws. -/
theorem rare_bernoulli_relative_entropy_terms (n : ℕ) (hn : 2 ≤ n) :
    let P := reciprocal_bernoulli_law n
    let Q := exponential_bernoulli_law n
    let ordinary := (1 - 1 / (n : ℝ)) *
      Real.log ((1 - 1 / (n : ℝ)) / (1 - Real.exp (-(n : ℝ))))
    InformationTheory.klDiv P Q ≠ ∞ ∧
      Real.log (P.real {true} / Q.real {true}) = (n : ℝ) - Real.log n ∧
      P.real {true} * Real.log (P.real {true} / Q.real {true}) = 1 - Real.log n / n ∧
      P.real {false} * Real.log (P.real {false} / Q.real {false}) = ordinary ∧
      (InformationTheory.klDiv P Q).toReal = 1 - Real.log n / n + ordinary := by
  let P := reciprocal_bernoulli_law n
  let Q := exponential_bernoulli_law n
  haveI : IsProbabilityMeasure P := by dsimp [P, reciprocal_bernoulli_law]; infer_instance
  haveI : IsProbabilityMeasure Q := by dsimp [Q, exponential_bernoulli_law]; infer_instance
  obtain ⟨hPt, hPf, hQt, hQf, _⟩ := rare_bernoulli_atoms_and_total_variation n
  have hPos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hnz : (n : ℝ) ≠ 0 := hPos.ne'
  have hQAtoms (b : Bool) : Q {b} ≠ 0 := by
    intro h
    have hz : Q.real {b} = 0 := by simp [Measure.real, h]
    cases b
    · have hExp : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hPos)
      exact (sub_pos.mpr hExp).ne' (hQf.symm.trans hz)
    · exact (Real.exp_pos (-(n : ℝ))).ne' (hQt.symm.trans hz)
  have hLog : Real.log (P.real {true} / Q.real {true}) = (n : ℝ) - Real.log n := by
    rw [hPt, hQt, Real.log_div (one_div_ne_zero hnz) (Real.exp_ne_zero _),
      Real.log_div one_ne_zero hnz, Real.log_one, Real.log_exp]
    ring
  have hRare : P.real {true} * Real.log (P.real {true} / Q.real {true}) =
      1 - Real.log n / (n : ℝ) := by
    rw [hLog, hPt, mul_sub, one_div_mul_cancel hnz, one_div_mul_eq_div]
  have hOrdinary : P.real {false} * Real.log (P.real {false} / Q.real {false}) =
      (1 - 1 / (n : ℝ)) * Real.log ((1 - 1 / (n : ℝ)) / (1 - Real.exp (-(n : ℝ)))) := by
    rw [hPf, hQf]
  obtain ⟨hFinite, hKL⟩ := two_point_kl_formula P Q hQAtoms
  exact ⟨hFinite, hLog, hRare, hOrdinary, hKL.trans (congrArg₂ (· + ·) hRare hOrdinary)⟩

/-- Math Workspace anchor: h-ef2fb6524be50358
Total variation and Hellinger distance vanish in the rare-event example. The
rare site contributes one in the limit, the other site contributes zero, and
Mathlib's finite relative entropy therefore tends to one. -/
theorem rare_bernoulli_hellinger_and_kl_limits :
    Tendsto (fun n => event_tv_distance (reciprocal_bernoulli_law n)
      (exponential_bernoulli_law n)) atTop (𝓝 0) ∧
    Tendsto (fun n => bool_hellinger_distance (reciprocal_bernoulli_law n)
      (exponential_bernoulli_law n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 1 - Real.log n / (n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) *
      Real.log ((1 - 1 / (n : ℝ)) / (1 - Real.exp (-(n : ℝ))))) atTop (𝓝 0) ∧
    Tendsto (fun n => (InformationTheory.klDiv (reciprocal_bernoulli_law n)
      (exponential_bernoulli_law n)).toReal) atTop (𝓝 1) := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hq : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hCast)
  have hTV : Tendsto (fun n => event_tv_distance (reciprocal_bernoulli_law n)
      (exponential_bernoulli_law n)) atTop (𝓝 0) := by
    have h := (hp.sub hq).abs
    simp only [sub_self, abs_zero] at h
    exact h.congr' (Eventually.of_forall fun n =>
      (rare_bernoulli_atoms_and_total_variation n).2.2.2.2.symm)
  have hBounds (n : ℕ) := bernoulli_hellinger_sq_bounds _ _
    (reciprocal_bernoulli_weight_le_one n) (exponential_bernoulli_weight_le_one n)
  have hH2 : Tendsto (fun n => bool_hellinger_sq (reciprocal_bernoulli_law n)
      (exponential_bernoulli_law n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hBounds n).1) (fun n => (hBounds n).2) hTV
  have hH : Tendsto (fun n => bool_hellinger_distance (reciprocal_bernoulli_law n)
      (exponential_bernoulli_law n)) atTop (𝓝 0) := by
    simpa only [bool_hellinger_distance, Real.sqrt_zero] using hH2.sqrt
  have hLogDiv : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hCast
  have hRare : Tendsto (fun n : ℕ => 1 - Real.log n / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hLogDiv
  have hPcomp : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hQcomp : Tendsto (fun n : ℕ => 1 - Real.exp (-(n : ℝ))) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hq
  have hRatio := hPcomp.div hQcomp (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [div_self one_ne_zero] at hRatio
  have hLog := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hRatio
  have hOrdinary : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) *
      Real.log ((1 - 1 / (n : ℝ)) / (1 - Real.exp (-(n : ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.log_one, mul_zero] using hPcomp.mul hLog
  have hKL : Tendsto (fun n => (InformationTheory.klDiv (reciprocal_bernoulli_law n)
      (exponential_bernoulli_law n)).toReal) atTop (𝓝 1) := by
    have h := hRare.add hOrdinary
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact (rare_bernoulli_relative_entropy_terms n hn).2.2.2.2.symm
  exact ⟨hTV, hH, hRare, hOrdinary, hKL⟩

/-- Math Workspace anchor: h-dbfba0d322960443
With `false` as zero and `true` as one, compare the zero Dirac law with the
uniform law on two points. The affinity bound for relative entropy is attained.
The final conjunct uses the actual Radon–Nikodym densities in the Jensen step. -/
theorem dirac_half_dirac_hellinger_comparison :
    let P : Measure Bool := Measure.dirac false
    let Q : Measure Bool := ENNReal.ofReal (1 / 2) • (Measure.dirac false + Measure.dirac true)
    let μ := P + Q
    event_tv_distance P Q = 1 / 2 ∧
      bool_hellinger_affinity P Q = 1 / Real.sqrt 2 ∧
      bool_hellinger_sq P Q = 1 - 1 / Real.sqrt 2 ∧
      InformationTheory.klDiv P Q ≠ ∞ ∧
      (InformationTheory.klDiv P Q).toReal = Real.log 2 ∧
      -2 * Real.log (bool_hellinger_affinity P Q) = (InformationTheory.klDiv P Q).toReal ∧
      (∀ᵐ b ∂P, 0 < (P.rnDeriv μ b).toReal ∧
        Real.sqrt ((Q.rnDeriv μ b).toReal / (P.rnDeriv μ b).toReal) = 1 / Real.sqrt 2) := by
  classical
  intro P Q μ
  have hP_false : P {false} = 1 := by simp [P]
  have hP_true : P {true} = 0 := by simp [P]
  have hQ_atom (b : Bool) : Q {b} = ENNReal.ofReal (1 / 2) := by
    change (ENNReal.ofReal (1 / 2) • (Measure.dirac false + Measure.dirac true)) {b} = _
    rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    cases b <;> simp

  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by
    apply NNReal.coe_le_one.mp
    norm_num [NNReal.coe_div, NNReal.coe_ofNat]
  have hhalf_sub : 1 - (1 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq
    rw [NNReal.coe_sub hhalf]
    norm_num [NNReal.coe_div, NNReal.coe_ofNat]
  have hhalf_enn : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      (ENNReal.ofReal_coe_nnreal (p := (1 / 2 : ℝ≥0)))
  have hP_bernoulli : P = (PMF.bernoulli 0 (zero_le (1 : ℝ≥0))).toMeasure := by
    apply Measure.ext_of_singleton
    intro b
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply]
    cases b with
    | false => simp [hP_false]
    | true => simp [hP_true]
  have hQ_bernoulli : Q = (PMF.bernoulli (1 / 2) hhalf).toMeasure := by
    apply Measure.ext_of_singleton
    intro b
    rw [hQ_atom b, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.bernoulli_apply]
    cases b with
    | false => rw [Bool.cond_false, hhalf_sub, hhalf_enn]
    | true => exact hhalf_enn
  have h_tv : event_tv_distance P Q = 1 / 2 := by
    rw [hP_bernoulli, hQ_bernoulli, (bernoulli_event_total_variation 0 (1 / 2)
      (zero_le (1 : ℝ≥0)) hhalf).1]
    norm_num [NNReal.coe_div, NNReal.coe_ofNat]
  letI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (Measure.dirac false)
    infer_instance
  letI : IsProbabilityMeasure Q := by
    rw [hQ_bernoulli]
    infer_instance

  have hP_real_false : P.real {false} = 1 := by simp [measureReal_def, hP_false]
  have hP_real_true : P.real {true} = 0 := by simp [measureReal_def, hP_true]
  have hQ_real (b : Bool) : Q.real {b} = 1 / 2 := by
    rw [measureReal_def, hQ_atom b, ENNReal.toReal_ofReal (by norm_num)]
  have h_sqrt_half : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one]
  have h_affinity : bool_hellinger_affinity P Q = 1 / Real.sqrt 2 := by
    rw [bool_hellinger_affinity_eq_atom_sum, hP_real_true, hP_real_false, hQ_real true,
      hQ_real false]
    rw [zero_mul, Real.sqrt_zero, zero_add, one_mul, h_sqrt_half]
  have h_hellinger_sq : bool_hellinger_sq P Q = 1 - 1 / Real.sqrt 2 := by
    rw [bool_hellinger_sq, h_affinity]

  have hQ_nonzero (b : Bool) : Q {b} ≠ 0 := by
    rw [hQ_atom b]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨h_kl_finite, h_kl_formula⟩ := two_point_kl_formula P Q hQ_nonzero
  have h_kl : (InformationTheory.klDiv P Q).toReal = Real.log 2 := by
    rw [h_kl_formula, hP_real_true, hP_real_false, hQ_real true, hQ_real false,
      zero_mul, zero_add, one_mul]
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  have h_log_affinity : -2 * Real.log (bool_hellinger_affinity P Q) = Real.log 2 := by
    rw [h_affinity, ← h_sqrt_half, Real.log_sqrt (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
    ring

  have hP_le : P ≤ μ := Measure.le_add_right (le_refl P)
  have hP_ac : P ≪ μ := Measure.absolutelyContinuous_of_le hP_le
  have hQ_ac : Q ≪ μ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left (le_refl Q))
  have hμ_false_pos : 0 < μ {false} := calc
    0 < P {false} := by rw [hP_false]; exact zero_lt_one
    _ ≤ μ {false} := Measure.measure_mono_left hP_le _
  have hμ_real_false : μ.real {false} = (3 / 2 : ℝ) := by
    change ((P + Q) {false}).toReal = _
    rw [Measure.add_apply, hP_false, hQ_atom false,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hP_density_false : (P.rnDeriv μ false).toReal = (2 / 3 : ℝ) := by
    rw [two_point_rnDeriv_real P μ hP_ac false hμ_false_pos.ne', hP_real_false,
      hμ_real_false]
    norm_num
  have hQ_density_false : (Q.rnDeriv μ false).toReal = (1 / 3 : ℝ) := by
    rw [two_point_rnDeriv_real Q μ hQ_ac false hμ_false_pos.ne', hQ_real false,
      hμ_real_false]
    norm_num
  have h_jensen :
      ∀ᵐ b ∂P, 0 < (P.rnDeriv μ b).toReal ∧
        Real.sqrt ((Q.rnDeriv μ b).toReal / (P.rnDeriv μ b).toReal) = 1 / Real.sqrt 2 := by
    change ∀ᵐ b ∂(Measure.dirac false), 0 < (P.rnDeriv μ b).toReal ∧
      Real.sqrt ((Q.rnDeriv μ b).toReal / (P.rnDeriv μ b).toReal) = 1 / Real.sqrt 2
    rw [ae_dirac_eq, Filter.eventually_pure, hP_density_false, hQ_density_false,
      show (1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num, h_sqrt_half]
    exact ⟨by norm_num, rfl⟩
  exact ⟨h_tv, h_affinity, h_hellinger_sq, h_kl_finite, h_kl, h_log_affinity.trans h_kl.symm,
    h_jensen⟩

end MathLibrary.MeasureIntegration
