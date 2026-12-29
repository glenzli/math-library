import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Prod

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The measure of a fixed-radius closed ball is Borel measurable as a
function of its center.

Math Workspace anchor: h-5379f3a980912830
-/
theorem measurable_closedBall_mass (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x : X => μ (closedBall x r)) := by
  have h : MeasurableSet {p : X × X | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left h

/-- The set of centers with the given integer bound at every positive
rational radius below its reciprocal.

Math Workspace anchor: h-5379f3a980912830
-/
def rationalBallGrowthSet (μ : Measure X) (E : Set X) (s : ℝ) (m : ℕ) : Set X :=
  {x | x ∈ E ∧ ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1/(m : ℝ) →
    μ (closedBall x q) ≤ ENNReal.ofReal ((m : ℝ)*(q : ℝ)^s)}

/-- Math Workspace anchor: h-5379f3a980912830
-/
theorem measurableSet_rationalBallGrowthSet (μ : Measure X) [SFinite μ]
    {E : Set X} (hE : MeasurableSet E) (s : ℝ) (m : ℕ) :
    MeasurableSet (rationalBallGrowthSet μ E s m) := by
  let Q := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1/(m : ℝ)}
  have hEq : rationalBallGrowthSet μ E s m =
      E ∩ ⋂ q : Q, {x | μ (closedBall x (q.val : ℝ)) ≤
        ENNReal.ofReal ((m : ℝ)*(q.val : ℝ)^s)} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, mem_iInter.2 (fun q => hx.2 q.val q.2.1 q.2.2)⟩
    · intro hx
      exact ⟨hx.1, fun q h₀ hq => (mem_iInter.1 hx.2) (⟨q,h₀,hq⟩ : Q)⟩
  rw [hEq]
  apply hE.inter
  exact MeasurableSet.iInter fun q =>
    measurableSet_le (measurable_closedBall_mass μ (q.val : ℝ)) measurable_const

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The rational-radius bound implies the exact same real-radius bound
through monotonicity of closed balls and continuity of the power.

Math Workspace anchor: h-5379f3a980912830
-/
theorem rationalBallGrowthSet_closedBall_bound (μ : Measure X) {E : Set X} {s : ℝ}
    (hs : 0 ≤ s) {m : ℕ} {x : X} (hx : x ∈ rationalBallGrowthSet μ E s m)
    {r : ℝ} (hr : 0 < r) (hrm : r < 1/(m : ℝ)) :
    μ (closedBall x r) ≤ ENNReal.ofReal ((m : ℝ)*r^s) := by
  let candidates : Set ℝ := {t | ∃ q : ℚ, t = q ∧ r < t ∧ t < 1/(m : ℝ)}
  have hApproach : r ∈ closure candidates := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq, hNear⟩ := exists_rat_btwn
      (lt_min hrm (lt_add_of_pos_right r hε))
    refine ⟨q,⟨q,rfl,hq,hNear.trans_le (min_le_left _ _)⟩,?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq)]
    linarith only [hNear.trans_le (min_le_right (1/(m : ℝ)) (r+ε))]
  have hClosed : IsClosed {t : ℝ | μ (closedBall x r) ≤ ENNReal.ofReal ((m : ℝ)*t^s)} :=
    isClosed_le continuous_const (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_rpow_const hs)))
  refine (closure_minimal ?_ hClosed) hApproach
  rintro _ ⟨q,rfl,hq,hqM⟩
  exact (measure_mono (closedBall_subset_closedBall hq.le)).trans
    (hx.2 q (hr.trans hq) hqM)

/-- Positive mass lies in a single Borel set of centers with a uniform
constant and a uniform positive real radius cutoff.

Math Workspace anchor: h-5379f3a980912830
-/
theorem exists_positive_rationalBallGrowthSet (μ : Measure X) [SFinite μ]
    {E : Set X} (hE : MeasurableSet E) (hSupport : μ Eᶜ = 0) (hμ : μ ≠ 0) {s : ℝ}
    (hLocal : ∀ᵐ x ∂μ, x ∈ E → ∃ A > 0, ∃ r₀ > 0,
      ∀ r, 0 < r → r < r₀ → μ (closedBall x r) ≤ ENNReal.ofReal (A*r^s)) :
    ∃ m : ℕ, 0 < m ∧ 0 < μ (rationalBallGrowthSet μ E s m) := by
  let F (n : ℕ) := rationalBallGrowthSet μ E s (n+1)
  have hSupportAE : ∀ᵐ x ∂μ, x ∈ E := by
    rw [ae_iff]
    exact hSupport
  have hAE : ∀ᵐ x ∂μ, x ∈ ⋃ n, F n := by
    filter_upwards [hSupportAE,hLocal] with x hx hLoc
    obtain ⟨A, _, ρ, hρ, hBall⟩ := hLoc hx
    obtain ⟨n,hn⟩ := exists_nat_gt (max A (1/ρ))
    have hnPos : 0 < ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hN : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hAN : A ≤ ((n+1 : ℕ) : ℝ) := (le_max_left _ _).trans (hn.le.trans hN)
    have hρN : 1/ρ ≤ ((n+1 : ℕ) : ℝ) := (le_max_right _ _).trans (hn.le.trans hN)
    have hCutoff : 1/((n+1 : ℕ) : ℝ) ≤ ρ := (div_le_iff₀ hnPos).2
      (by simpa only [mul_comm] using (div_le_iff₀ hρ).1 hρN)
    refine mem_iUnion.2 ⟨n,hx,?_⟩
    intro q hq hSmall
    exact (hBall q hq (hSmall.trans_le hCutoff)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAN (Real.rpow_nonneg hq.le _)))
  have hComp : μ (⋃ n, F n)ᶜ = 0 := by
    rw [ae_iff] at hAE
    exact hAE
  have hPos : 0 < μ (⋃ n, F n) := by
    have hUnion : MeasurableSet (⋃ n, F n) :=
      MeasurableSet.iUnion fun n => measurableSet_rationalBallGrowthSet μ hE s (n+1)
    have hMass : μ (⋃ n, F n) = μ univ := by
      simpa only [hComp,add_zero] using (measure_add_measure_compl (μ := μ) hUnion)
    rw [hMass]
    exact bot_lt_iff_ne_bot.mpr (Measure.measure_univ_ne_zero.2 hμ)
  by_contra! h
  have hZero (n : ℕ) : μ (F n) = 0 :=
    le_antisymm (h (n+1) (Nat.succ_pos n)) bot_le
  exact hPos.ne' (measure_iUnion_null_iff.mpr hZero)

end MathLibrary.GeometricMeasureTheory
