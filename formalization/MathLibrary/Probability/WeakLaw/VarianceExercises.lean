import MathLibrary.Probability.TailInequalityBoundaries
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.WeakLaw

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The estimator combining two readings with fixed weights summing to one. -/
def twoWeightedEstimate (X Y : Ω → ℝ) (a : ℝ) (w : Ω) : ℝ :=
  a * X w + (1 - a) * Y w

/-- The optimal weight for the reading of variance one is four fifths. The
calculation allows arbitrary real weights before imposing the optimality condition. -/
theorem twoWeightedEstimate_optimum (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hIndep : IndepFun X Y μ)
    {θ : ℝ} (hmX : (∫ w, X w ∂μ) = θ) (hmY : (∫ w, Y w ∂μ) = θ)
    (hvX : Var[X; μ] = 1) (hvY : Var[Y; μ] = 4) (a : ℝ) :
    let T := twoWeightedEstimate X Y a
    let risk := ∫ w, (T w - θ) ^ 2 ∂μ
    (∫ w, T w ∂μ) = θ ∧ risk = a ^ 2 + 4 * (1 - a) ^ 2 ∧
      4/5 ≤ risk ∧ (risk = 4/5 ↔ a = 4/5) := by
  let T := twoWeightedEstimate X Y a
  have hA := hX.const_mul a
  have hB := hY.const_mul (1-a)
  have hLp : MemLp T 2 μ := hA.add hB
  have hm : (∫ w, T w ∂μ) = θ := by
    change (∫ w, a * X w + (1-a) * Y w ∂μ) = _
    rw [integral_add (hA.integrable (by norm_num)) (hB.integrable (by norm_num)),
      integral_const_mul, integral_const_mul, hmX,hmY]
    ring
  have hc := hIndep.covariance_eq_zero hX hY
  have hv : Var[T; μ] = a ^ 2 + 4 * (1 - a) ^ 2 := by
    change Var[fun w ↦ a * X w + (1-a) * Y w; μ] = _
    rw [variance_fun_add hA hB, variance_const_mul,variance_const_mul,
      covariance_const_mul_left,covariance_const_mul_right,hc,hvX,hvY]
    ring
  have hr : (∫ w, (T w - θ) ^ 2 ∂μ) = a ^ 2 + 4 * (1-a) ^ 2 := by
    rwa [variance_eq_integral hLp.aemeasurable,hm] at hv
  have hSq : (∫ w, (T w - θ) ^ 2 ∂μ) = 5 * (a - 4/5) ^ 2 + 4/5 := by
    rw [hr]
    ring
  refine ⟨hm,hr,?_,?_⟩
  · rw [hSq]
    exact le_add_of_nonneg_left (by positivity)
  · change (∫ w, (T w - θ) ^ 2 ∂μ) = 4/5 ↔ _
    rw [hSq, add_eq_right, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    norm_num

noncomputable section

/-- A symmetric reading supported at the two indicated endpoints and at zero. -/
def symmetricThreePointReadout (t : ℝ) (i : Fin 3) : ℝ := ![-t,0,t] i

def symmetricThreePointWeight (q : ℝ) (i : Fin 3) : ℝ := ![q/2,1-q,q/2] i

private theorem symmetricThreePointWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (i : Fin 3) : 0 ≤ symmetricThreePointWeight q i := by
  fin_cases i <;> norm_num [symmetricThreePointWeight,Matrix.vecHead,Matrix.vecTail] <;> linarith

/-- An actual probability law with total mass q on the two extreme readings. -/
def symmetricThreePointPMF {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (symmetricThreePointWeight q i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ symmetricThreePointWeight_nonneg hq0 hq1 i),
      ← ENNReal.ofReal_one]
    congr 1
    rw [Fin.sum_univ_three]
    change q/2+(1-q)+q/2=1
    ring)

private theorem symmetricThreePoint_pmf_real {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : Fin 3) :
    (symmetricThreePointPMF hq0 hq1 i).toReal = symmetricThreePointWeight q i := by
  rw [symmetricThreePointPMF,PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (symmetricThreePointWeight_nonneg hq0 hq1 i)]

theorem symmetricThreePoint_atom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : Fin 3) :
    (symmetricThreePointPMF hq0 hq1).toMeasure.real {i} = symmetricThreePointWeight q i := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    symmetricThreePoint_pmf_real]

/-- At any positive threshold no greater than the endpoint magnitude, the inclusive tail has mass q. -/
theorem symmetricThreePoint_moments_tail {q a t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hat : a ≤ t) :
    let μ := (symmetricThreePointPMF hq0 hq1).toMeasure
    let Z := symmetricThreePointReadout t
    (∫ i, Z i ∂μ) = 0 ∧ Var[Z; μ] = q*t^2 ∧ μ.real {i | a ≤ |Z i|} = q := by
  let μ := (symmetricThreePointPMF hq0 hq1).toMeasure
  let Z := symmetricThreePointReadout t
  have hMean : (∫ i, Z i ∂μ) = 0 := by
    change (∫ i, Z i ∂(symmetricThreePointPMF hq0 hq1).toMeasure) = _
    rw [PMF.integral_eq_sum]
    simp only [symmetricThreePoint_pmf_real,Fin.sum_univ_three,smul_eq_mul]
    change q/2*(-t)+(1-q)*0+(q/2)*t = _
    ring
  have hSquare : (∫ i, Z i ^ 2 ∂μ) = q*t^2 := by
    change (∫ i, Z i ^ 2 ∂(symmetricThreePointPMF hq0 hq1).toMeasure) = _
    rw [PMF.integral_eq_sum]
    simp only [symmetricThreePoint_pmf_real,Fin.sum_univ_three,smul_eq_mul]
    change q/2*(-t)^2+(1-q)*0^2+(q/2)*t^2 = _
    ring
  have hVar : Var[Z; μ] = q*t^2 := by
    rw [variance_eq_sub MemLp.of_discrete,hMean]
    simp only [Pi.pow_apply,hSquare,zero_pow two_ne_zero,sub_zero]
  have ht : 0 < t := ha.trans_le hat
  have hEvent : {i : Fin 3 | a ≤ |Z i|} = (↑({0,2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext i
    fin_cases i
    · change (a ≤ |-t|) ↔ (0 : Fin 3) ∈ ({0,2} : Finset (Fin 3))
      rw [abs_neg,abs_of_pos ht]
      simp [hat]
    · change (a ≤ |(0 : ℝ)|) ↔ (1 : Fin 3) ∈ ({0,2} : Finset (Fin 3))
      rw [abs_zero]
      simp [not_le.mpr ha,show (1 : Fin 3) ≠ 2 by decide]
    · change (a ≤ |t|) ↔ (2 : Fin 3) ∈ ({0,2} : Finset (Fin 3))
      rw [abs_of_pos ht]
      simp [hat]
  refine ⟨hMean,hVar,?_⟩
  change μ.real {i | a ≤ |Z i|} = _
  rw [hEvent,measureReal_def,PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun i _ ↦ (symmetricThreePointPMF hq0 hq1).apply_ne_top i),
    Finset.sum_pair (show (0 : Fin 3) ≠ 2 by decide)]
  simp only [symmetricThreePoint_pmf_real]
  change q/2+q/2=q
  ring

/-- Every centered variable of variance v has tail bounded by the truncated Chebyshev expression. -/
theorem chebyshev_tail_maximum_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (hm : (∫ w, Z w ∂μ) = 0)
    {a v : ℝ} (ha : 0 < a) (hv : Var[Z; μ] = v) :
    μ.real {w | a ≤ |Z w|} ≤ min 1 (v / a^2) := by
  have h := chebyshev_real_tail_le hZ ha
  dsimp only at h
  rw [hm,hv] at h
  simp only [sub_zero] at h
  exact le_min (measureReal_le_one (μ := μ)) h

/-- The truncated bound is attained as a genuine law in both variance regimes.
Below the transition the endpoints are the threshold itself; above it only the
two square-root endpoints carry mass. -/
theorem chebyshev_tail_maximum_attained {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    let q := min 1 (v / a^2)
    let t := if v ≤ a^2 then a else Real.sqrt v
    ∃ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      let μ := (symmetricThreePointPMF hq0 hq1).toMeasure
      let Z := symmetricThreePointReadout t
      MemLp Z 2 μ ∧ (∫ i, Z i ∂μ) = 0 ∧ Var[Z; μ] = v ∧ μ.real {i | a ≤ |Z i|} = q := by
  let q := min 1 (v / a^2)
  let t := if v ≤ a^2 then a else Real.sqrt v
  have haSq : 0 < a^2 := by positivity
  have hq0 : 0 ≤ q := le_min zero_le_one (div_nonneg hv haSq.le)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hModel : a ≤ t ∧ q * t^2 = v := by
    by_cases h : v ≤ a^2
    · have hq : v / a^2 ≤ 1 := (div_le_iff₀ haSq).mpr (by simpa using h)
      change a ≤ (if v ≤ a^2 then a else Real.sqrt v) ∧
        min 1 (v/a^2) * (if v ≤ a^2 then a else Real.sqrt v)^2 = v
      rw [if_pos h,min_eq_right hq,div_mul_cancel₀ _ haSq.ne']
      exact ⟨le_rfl,rfl⟩
    · have hq : 1 ≤ v / a^2 := (le_div_iff₀ haSq).mpr (by simpa using le_of_not_ge h)
      have ht : a ≤ Real.sqrt v := (Real.le_sqrt ha.le hv).mpr (le_of_not_ge h)
      change a ≤ (if v ≤ a^2 then a else Real.sqrt v) ∧
        min 1 (v/a^2) * (if v ≤ a^2 then a else Real.sqrt v)^2 = v
      rw [if_neg h,min_eq_left hq,one_mul,Real.sq_sqrt hv]
      exact ⟨ht,rfl⟩
  have hm := symmetricThreePoint_moments_tail hq0 hq1 ha hModel.1
  exact ⟨hq0,hq1,MemLp.of_discrete,hm.1,hm.2.1.trans hModel.2,hm.2.2⟩

end

end MathLibrary.Probability.WeakLaw
