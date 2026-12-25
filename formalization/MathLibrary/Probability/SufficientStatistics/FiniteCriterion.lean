import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace MathLibrary.Probability.SufficientStatistics

noncomputable section

variable {Ω A Θ : Type*}

/-- The mass of a record as a real number. The underlying `PMF` already enforces normalization. -/
def mass (p : PMF Ω) (x : Ω) : ℝ := (p x).toReal

@[simp] theorem mass_nonneg (p : PMF Ω) (x : Ω) : 0 ≤ mass p x := ENNReal.toReal_nonneg

theorem mass_pos_iff (p : PMF Ω) (x : Ω) : 0 < mass p x ↔ p x ≠ 0 :=
  ⟨fun h hzero ↦ h.ne' (by simp [mass, hzero]),
    fun h ↦ ENNReal.toReal_pos h (p.apply_ne_top x)⟩

variable [Fintype Ω] [DecidableEq A]

/-- The full record group represented by a statistic value. -/
def fiber (S : Ω → A) (s : A) : Finset Ω := Finset.univ.filter (fun x ↦ S x = s)

@[simp] theorem mem_fiber (S : Ω → A) (s : A) (x : Ω) : x ∈ fiber S s ↔ S x = s := by
  simp [fiber]

/-- Probability of a statistic value, including its possible zero mass. -/
def fiberMass (p : PMF Ω) (S : Ω → A) (s : A) : ℝ := ∑ x ∈ fiber S s, mass p x

theorem fiberMass_eq_map (p : PMF Ω) (S : Ω → A) (s : A) :
    fiberMass p S s = ((p.map S) s).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [fiberMass, fiber, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : S x = s
    · simp [h, mass]
    · simp [h, Ne.symm h]
  · intro x _
    split_ifs
    · exact p.apply_ne_top x
    · exact ENNReal.zero_ne_top

theorem fiberMass_nonneg (p : PMF Ω) (S : Ω → A) (s : A) : 0 ≤ fiberMass p S s :=
  Finset.sum_nonneg fun x _ ↦ mass_nonneg p x

theorem mass_le_fiberMass (p : PMF Ω) (S : Ω → A) {x : Ω} {s : A} (hx : S x = s) :
    mass p x ≤ fiberMass p S s :=
  Finset.single_le_sum (fun y _ ↦ mass_nonneg p y) ((mem_fiber S s x).mpr hx)

theorem mass_eq_zero_of_fiberMass_eq_zero (p : PMF Ω) (S : Ω → A)
    {x : Ω} {s : A} (hx : S x = s) (hs : fiberMass p S s = 0) : mass p x = 0 :=
  le_antisymm (hs ▸ mass_le_fiberMass p S hx) (mass_nonneg p x)

/-- One table of conditional masses, normalized on every nonempty record group. -/
structure FiberTable (S : Ω → A) where
  entry : A → Ω → ℝ
  nonneg : ∀ s x, 0 ≤ entry s x
  off_fiber : ∀ s x, S x ≠ s → entry s x = 0
  normalized : ∀ s, (fiber S s).Nonempty → ∑ x ∈ fiber S s, entry s x = 1

/-- Under each law, use the table only on groups of positive probability. -/
def FiberTable.agreesWith {S : Ω → A} (K : FiberTable S) (laws : Θ → PMF Ω) : Prop :=
  ∀ θ s x, S x = s → 0 < fiberMass (laws θ) S s →
    K.entry s x = mass (laws θ) x / fiberMass (laws θ) S s

/-- A statistic is sufficient when the conditional distribution of the record uses a common table. -/
def Sufficient (laws : Θ → PMF Ω) (S : Ω → A) : Prop :=
  ∃ K : FiberTable S, K.agreesWith laws

theorem FiberTable.mass_eq {S : Ω → A} {K : FiberTable S} {laws : Θ → PMF Ω}
    (hK : K.agreesWith laws) (θ : Θ) {s : A} {x : Ω} (hx : S x = s) :
    mass (laws θ) x = fiberMass (laws θ) S s * K.entry s x := by
  by_cases hp : 0 < fiberMass (laws θ) S s
  · rw [hK θ s x hx hp, mul_comm, div_mul_cancel₀ _ hp.ne']
  · have hzero := le_antisymm (not_lt.mp hp) (fiberMass_nonneg (laws θ) S s)
    rw [mass_eq_zero_of_fiberMass_eq_zero (laws θ) S hx hzero, hzero, zero_mul]

/-- Normalize a common nonnegative weight separately on each group. A nonempty zero-weight
 group uses the uniform table, which is irrelevant to any law assigning zero mass to that group. -/
def normalizeFibers (S : Ω → A) (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x) : FiberTable S where
  entry s x := if S x = s then
    if (∑ y ∈ fiber S s, h y) = 0 then 1 / ((fiber S s).card : ℝ)
    else h x / (∑ y ∈ fiber S s, h y)
    else 0
  nonneg := by
    intro s x
    split_ifs
    · positivity
    · exact div_nonneg (hh x) (Finset.sum_nonneg fun y _ ↦ hh y)
    · rfl
  off_fiber := by
    intro s x hx
    simp [hx]
  normalized := by
    intro s hs
    calc
      _ = ∑ x ∈ fiber S s, if (∑ y ∈ fiber S s, h y) = 0 then 1 / ((fiber S s).card : ℝ)
          else h x / (∑ y ∈ fiber S s, h y) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [if_pos ((mem_fiber S s x).mp hx)]
      _ = 1 := by
        split_ifs with hzero
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div,
            div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs))]
        · rw [← Finset.sum_div, div_self hzero]

/-- The finite factorization criterion, including groups absent at some or all parameters. -/
theorem sufficient_iff_factorizes (laws : Θ → PMF Ω) (S : Ω → A) :
    Sufficient laws S ↔ ∃ (h : Ω → ℝ) (a : Θ → A → ℝ),
      (∀ x, 0 ≤ h x) ∧ (∀ θ s, 0 ≤ a θ s) ∧
      ∀ θ x, mass (laws θ) x = a θ (S x) * h x := by
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨fun x ↦ K.entry (S x) x, fun θ s ↦ fiberMass (laws θ) S s,
      fun x ↦ K.nonneg (S x) x, fun θ s ↦ fiberMass_nonneg (laws θ) S s,
      fun θ x ↦ FiberTable.mass_eq hK θ rfl⟩
  · rintro ⟨h,a,hh,_,ha⟩
    refine ⟨normalizeFibers S h hh, ?_⟩
    intro θ s x hx hs
    have hw : fiberMass (laws θ) S s = a θ s * ∑ y ∈ fiber S s, h y := by
      rw [fiberMass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [ha, (mem_fiber S s y).mp hy]
    have hH : (∑ y ∈ fiber S s, h y) ≠ 0 := by
      intro hzero
      exact hs.ne' (by rw [hw, hzero, mul_zero])
    have ha₀ : a θ s ≠ 0 := by
      intro hzero
      exact hs.ne' (by rw [hw, hzero, zero_mul])
    simp only [normalizeFibers, if_pos hx, if_neg hH, ha, hw]
    rw [hx]
    field_simp

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The positive-mass definition is exactly the ordinary event-conditional point probability. -/
theorem conditional_fiber_singleton (p : PMF Ω) (S : Ω → A) {s : A} {x : Ω}
    (hx : S x = s) :
    (ProbabilityTheory.cond p.toMeasure {y | S y = s}).real {x} =
      mass p x / fiberMass p S s := by
  classical
  have hSet : MeasurableSet {y | S y = s} := MeasurableSet.of_discrete
  have he : ({x} : Set Ω) ∩ {y | S y = s} = {x} := by
    apply inter_eq_left.mpr
    simpa using hx
  have hMeasure : p.toMeasure.real {y | S y = s} = fiberMass p S s := by
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply p hSet,
      PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum]
    · rw [fiberMass, fiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : S y = s <;> simp [hy, mass]
    · intro y _
      by_cases hy : S y = s <;> simp [hy, p.apply_ne_top y]
  rw [ProbabilityTheory.cond, measureReal_def, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton x), he, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, hMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  simp [mass, div_eq_mul_inv, mul_comm]

end
end MathLibrary.Probability.SufficientStatistics
