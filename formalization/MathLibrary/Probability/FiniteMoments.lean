import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Finite moments and equality in probability bounds
Source correspondence is recorded in `SOURCE_INDEX.jsonl`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal ProbabilityTheory Classical

namespace MathLibrary.Probability

private theorem comap_binary_indicator {Ω : Type*} (s : Set Ω) :
    MeasurableSpace.comap (s.indicator (1 : Ω → ℝ)) inferInstance =
      MeasurableSpace.generateFrom {s} := by
  apply le_antisymm
  · letI : MeasurableSpace Ω := .generateFrom {s}
    have hs : MeasurableSet s := MeasurableSpace.GenerateMeasurable.basic s (mem_singleton s)
    exact (measurable_const.indicator hs : Measurable (s.indicator (1 : Ω → ℝ))).comap_le
  · apply MeasurableSpace.generateFrom_singleton_le
    change ∃ t : Set ℝ, MeasurableSet t ∧ (s.indicator (1 : Ω → ℝ)) ⁻¹' t = s
    refine ⟨{1}, measurableSet_singleton 1, ?_⟩
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

private theorem eq_indicator_one_of_binary {Ω : Type*} {U : Ω → ℝ}
    (hU : ∀ x, U x = 0 ∨ U x = 1) :
    U = {x | U x = 1}.indicator 1 := by
  funext x
  rcases hU x with hx | hx <;> simp [hx]

/-- Two real binary variables are independent if and only if their covariance vanishes. -/
theorem binary_covariance_eq_zero_iff_indep {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U V : Ω → ℝ}
    (hUm : Measurable U) (hVm : Measurable V)
    (hU : ∀ x, U x = 0 ∨ U x = 1) (hV : ∀ x, V x = 0 ∨ V x = 1) :
    cov[U, V; μ] = 0 ↔ U ⟂ᵢ[μ] V := by
  let s : Set Ω := {x | U x = 1}
  let t : Set Ω := {x | V x = 1}
  have hs : MeasurableSet s := measurableSet_eq_fun hUm measurable_const
  have ht : MeasurableSet t := measurableSet_eq_fun hVm measurable_const
  have hU' : U = s.indicator 1 := eq_indicator_one_of_binary hU
  have hV' : V = t.indicator 1 := eq_indicator_one_of_binary hV
  have hsLp : MemLp (s.indicator (1 : Ω → ℝ)) 2 μ := (memLp_const 1).indicator hs
  have htLp : MemLp (t.indicator (1 : Ω → ℝ)) 2 μ := (memLp_const 1).indicator ht
  rw [hU', hV', covariance_eq_sub hsLp htLp,
    ← Set.inter_indicator_one,
    integral_indicator_one (hs.inter ht), integral_indicator_one hs, integral_indicator_one ht,
    IndepFun_iff_Indep, comap_binary_indicator, comap_binary_indicator, ← IndepSet_iff_Indep,
    indepSet_iff_measure_inter_eq_mul hs ht μ, sub_eq_zero,
    measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) <|
    ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)

/-- Equality in Markov's inequality is equivalent to support on zero and the threshold. -/
theorem markov_eq_iff_ae_zero_or_threshold {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hXi : Integrable X μ) (hXn : 0 ≤ᵐ[μ] X)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | t ≤ X x} = (∫ x, X x ∂μ) / t ↔
      ∀ᵐ x ∂μ, X x = 0 ∨ X x = t := by
  let E : Set Ω := {x | t ≤ X x}
  have hE : MeasurableSet E := measurableSet_le measurable_const hX
  let G : Ω → ℝ := E.indicator (fun _ ↦ t)
  have hGi : Integrable G μ := (integrable_const t).indicator hE
  have hG : (∫ x, G x ∂μ) = μ.real E * t := by simp [G, integral_indicator_const t hE, smul_eq_mul]
  have hR : 0 ≤ᵐ[μ] (fun x ↦ X x - G x) := by
    filter_upwards [hXn] with x hx
    by_cases he : x ∈ E
    · have htx : t ≤ X x := he
      simpa [G, indicator_of_mem he] using sub_nonneg.mpr htx
    · simpa [G, indicator_of_notMem he] using hx
  have hbalance : μ.real E = (∫ x, X x ∂μ) / t ↔ (∫ x, X x - G x ∂μ) = 0 := by
    rw [eq_div_iff ht.ne', integral_sub hXi hGi, hG]
    constructor <;> intro h <;> linarith
  change μ.real E = (∫ x, X x ∂μ) / t ↔ _
  rw [hbalance, integral_eq_zero_iff_of_nonneg_ae hR (hXi.sub hGi)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    change X x - G x = 0 at hx
    by_cases he : x ∈ E
    · exact Or.inr (by simpa [G, indicator_of_mem he, sub_eq_zero] using hx)
    · exact Or.inl (by simpa [G, indicator_of_notMem he] using hx)
  · intro h
    filter_upwards [h] with x hx
    change X x - G x = 0
    rcases hx with hx | hx
    · have he : x ∉ E := by change ¬t ≤ X x; simp [hx, not_le.mpr ht]
      simp [G, indicator_of_notMem he, hx]
    · have he : x ∈ E := by change t ≤ X x; simp [hx]
      simp [G, indicator_of_mem he, hx]

/-- Equality in Chebyshev forces concentration at the mean or either threshold endpoint. -/
theorem chebyshev_eq_iff_ae_mem_three_points {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hLp : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {x | t ≤ |X x - μ[X]|} = Var[X; μ] / t ^ 2 ↔
      ∀ᵐ x ∂μ, X x = μ[X] - t ∨ X x = μ[X] ∨ X x = μ[X] + t := by
  have hset : {x | t ≤ |X x - μ[X]|} = {x | t ^ 2 ≤ (X x - μ[X]) ^ 2} := by
    ext x
    change (t ≤ |X x - μ[X]|) ↔ t ^ 2 ≤ (X x - μ[X]) ^ 2
    rw [sq_le_sq, abs_of_pos ht]
  have hXm : Measurable (fun x ↦ X x - μ[X]) := hX.sub measurable_const
  have hXi : Integrable (fun x ↦ (X x - μ[X]) ^ 2) μ :=
    (hLp.sub (memLp_const (μ[X]))).integrable_sq
  rw [hset, variance_eq_integral hX.aemeasurable,
    markov_eq_iff_ae_zero_or_threshold μ (hXm.pow_const 2) hXi
      (ae_of_all _ (fun x ↦ sq_nonneg (X x - μ[X]))) (sq_pos_of_pos ht)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    rcases hx with hx | hx
    · exact Or.inr (Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)))
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with hpos | hneg
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inl (by linarith)
  · intro h
    filter_upwards [h] with x hx
    rcases hx with hx | hx | hx
    · right
      rw [show X x - μ[X] = -t by linarith, neg_sq]
    · left
      simp [hx]
    · right
      rw [show X x - μ[X] = t by linarith]

/-- The three event masses and the admissible variance in the equality case. -/
theorem chebyshev_equality_masses {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hLp : MemLp X 2 μ) {t : ℝ} (ht : 0 < t)
    (heq : μ.real {x | t ≤ |X x - μ[X]|} = Var[X; μ] / t ^ 2) :
    μ.real {x | X x = μ[X] - t} = Var[X; μ] / (2 * t ^ 2) ∧
      μ.real {x | X x = μ[X]} = 1 - Var[X; μ] / t ^ 2 ∧
      μ.real {x | X x = μ[X] + t} = Var[X; μ] / (2 * t ^ 2) ∧
      0 ≤ Var[X; μ] ∧ Var[X; μ] ≤ t ^ 2 := by
  let m := μ[X]
  let L : Set Ω := {x | X x = m - t}
  let C : Set Ω := {x | X x = m}
  let U : Set Ω := {x | X x = m + t}
  let T : Set Ω := {x | t ≤ |X x - m|}
  have hL : MeasurableSet L := measurableSet_eq_fun hX measurable_const
  have hC : MeasurableSet C := measurableSet_eq_fun hX measurable_const
  have hU : MeasurableSet U := measurableSet_eq_fun hX measurable_const
  have hdisj : Disjoint L U := by
    refine Set.disjoint_left.mpr ?_
    intro x hxL hxU
    change X x = m - t at hxL
    change X x = m + t at hxU
    linarith
  have hsupport := (chebyshev_eq_iff_ae_mem_three_points μ hX hLp ht).mp heq
  have htail : T =ᵐ[μ] (L ∪ U : Set Ω) := by
    filter_upwards [hsupport] with x hx
    change (t ≤ |X x - m|) = (X x = m - t ∨ X x = m + t)
    change X x = m - t ∨ X x = m ∨ X x = m + t at hx
    rcases hx with hx | hx | hx
    · simp [hx, show m - t - m = -t by ring, abs_of_pos ht]
    · have hleft : m ≠ m - t := by linarith
      have hright : m ≠ m + t := by linarith
      simp [hx, hleft, hright, not_le.mpr ht]
    · simp [hx, show m + t - m = t by ring, abs_of_pos ht]
  have hcenter : Cᶜ =ᵐ[μ] (L ∪ U : Set Ω) := by
    filter_upwards [hsupport] with x hx
    change (X x ≠ m) = (X x = m - t ∨ X x = m + t)
    change X x = m - t ∨ X x = m ∨ X x = m + t at hx
    rcases hx with hx | hx | hx
    · simp [hx, show m - t ≠ m by linarith]
    · simp [hx, show m ≠ m - t by linarith, show m ≠ m + t by linarith]
    · simp [hx, show m + t ≠ m by linarith]
  have htotal : μ.real L + μ.real U = Var[X; μ] / t ^ 2 := by
    calc
      μ.real L + μ.real U = μ.real (L ∪ U) := (measureReal_union hdisj hU).symm
      _ = μ.real T := congrArg ENNReal.toReal (measure_congr htail.symm)
      _ = Var[X; μ] / t ^ 2 := heq
  have hmiddle : μ.real C = 1 - Var[X; μ] / t ^ 2 := by
    have hc : μ.real Cᶜ = μ.real T :=
      congrArg ENNReal.toReal (measure_congr (hcenter.trans htail.symm))
    rw [measureReal_compl hC, probReal_univ, heq] at hc
    linarith
  have hdiff : (fun x ↦ X x - m) =ᵐ[μ]
      (fun x ↦ (-t) * L.indicator (1 : Ω → ℝ) x + t * U.indicator (1 : Ω → ℝ) x) := by
    filter_upwards [hsupport] with x hx
    change X x = m - t ∨ X x = m ∨ X x = m + t at hx
    have hfar : m + t ≠ m - t := by linarith
    rcases hx with hx | hx | hx
    · simp [L, U, hx, Ne.symm hfar]
    · simp [L, U, hx, show m ≠ m - t by linarith, show m ≠ m + t by linarith]
    · simp [L, U, hx, hfar]
  have hmean : (∫ x, X x - m ∂μ) = 0 := by
    rw [integral_sub (hLp.integrable (by norm_num)) (integrable_const m), integral_const]
    simp [m]
  have hLi : Integrable (fun x ↦ (-t) * L.indicator (1 : Ω → ℝ) x) μ :=
    (integrable_const (1 : ℝ) |>.indicator hL).const_mul (-t)
  have hUi : Integrable (fun x ↦ t * U.indicator (1 : Ω → ℝ) x) μ :=
    (integrable_const (1 : ℝ) |>.indicator hU).const_mul t
  have hmean' := integral_congr_ae hdiff
  rw [hmean, integral_add hLi hUi,
    integral_const_mul, integral_const_mul, integral_indicator_one hL, integral_indicator_one hU]
      at hmean'
  have hsymm : μ.real L = μ.real U := by
    have hprod : t * (μ.real U - μ.real L) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · exact (ht.ne' h).elim
    · linarith
  have hhalf : Var[X; μ] / (2 * t ^ 2) = (Var[X; μ] / t ^ 2) / 2 := by ring
  have hvariance_bound : Var[X; μ] ≤ t ^ 2 := by
    have h := measureReal_le_one (μ := μ) (s := T)
    rw [heq] at h
    simpa using (div_le_iff₀ (sq_pos_of_pos ht)).mp h
  refine ⟨?_, hmiddle, ?_, variance_nonneg X μ, hvariance_bound⟩
  · rw [hhalf]
    linarith
  · rw [hhalf]
    linarith

/-- A finite sample table realizing Chebyshev equality at every admissible variance. -/
theorem exists_chebyshev_equality_table (m : ℝ) {t v : ℝ}
    (ht : 0 < t) (hv : 0 ≤ v) (hvt : v ≤ t ^ 2) :
    ∃ (w X : Fin 3 → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * X i) = m ∧ (∑ i, w i * (X i - m) ^ 2) = v ∧
      (∑ i ∈ Finset.univ.filter (fun i ↦ t ≤ |X i - m|), w i) = v / t ^ 2 := by
  let q := v / (2 * t ^ 2)
  let w : Fin 3 → ℝ := ![q, 1 - v / t ^ 2, q]
  let X : Fin 3 → ℝ := ![m - t, m, m + t]
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hq : 0 ≤ q := div_nonneg hv (by positivity)
  have hmid : 0 ≤ 1 - v / t ^ 2 := sub_nonneg.mpr ((div_le_iff₀ ht2).mpr (by simpa using hvt))
  refine ⟨w, X, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [w] using hq
    · simpa [w] using hmid
    · simpa [w] using hq
  · simp [Fin.sum_univ_three, w, q]
    ring
  · simp [Fin.sum_univ_three, w, X, q]
    ring
  · simp [Fin.sum_univ_three, w, X, q]
    field_simp [ht.ne']
    ring
  · simp [Finset.sum_filter, Fin.sum_univ_three, w, X, q,
      show m - t - m = -t by ring, show m + t - m = t by ring, abs_of_pos ht,
      not_le.mpr ht]
    ring

end MathLibrary.Probability
