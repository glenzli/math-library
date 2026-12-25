import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

namespace MathLibrary.Geometry

open scoped Pointwise BigOperators
open MeasureTheory

noncomputable section

/-- A simplex given by nonnegative coordinates and a bound on their sum. -/
def budgetSimplex (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ s}

private abbrev SplitEuclidean (n : ℕ) := ℝ × (Fin n → ℝ)

def splitBudgetSimplex (n : ℕ) (s : ℝ) : Set (SplitEuclidean n) :=
  {x | x.2 ∈ budgetSimplex n s ∧ 0 ≤ x.1 ∧ x.1 + (∑ i, x.2 i) ≤ s}

def firstAxisInterval (n : ℕ) (t : ℝ) : Set (SplitEuclidean n) :=
  Set.Icc 0 t ×ˢ ({0} : Set (Fin n → ℝ))

private theorem mem_split_simplex_coordinates {n : ℕ} {s : ℝ} {p : SplitEuclidean n} :
    p ∈ splitBudgetSimplex n s ↔ 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 + (∑ i, p.2 i) ≤ s := by
  constructor
  · rintro ⟨hx, hp, hsum⟩
    exact ⟨hp, hx.1, hsum⟩
  · rintro ⟨hp, hx, hsum⟩
    exact ⟨⟨hx, by linarith only [hp, hsum]⟩, hp, hsum⟩

private theorem split_budget_simplex_zero (n : ℕ) : splitBudgetSimplex n 0 = 0 := by
  ext p
  change p ∈ splitBudgetSimplex n 0 ↔ p = (0 : SplitEuclidean n)
  rw [mem_split_simplex_coordinates]
  constructor
  · rintro ⟨ha, hx, hs⟩
    have hnn : 0 ≤ ∑ i, p.2 i := Finset.sum_nonneg (fun i _ => hx i)
    have ha0 : p.1 = 0 := by linarith only [ha, hs, hnn]
    have hx0 : p.2 = 0 := by
      funext i
      change p.2 i = 0
      have hi : p.2 i ≤ ∑ j, p.2 j :=
        Finset.single_le_sum (f := fun j => p.2 j) (fun j _ => hx j) (Finset.mem_univ i)
      exact le_antisymm (by linarith only [hs, ha, hi]) (hx i)
    exact Prod.ext ha0 hx0
  · rintro rfl
    simp

private theorem split_simplex_scale_sum {n : ℕ} (r : ℝ) (p : SplitEuclidean n) :
    (r • p).1 + (∑ i, (r • p).2 i) = r * (p.1 + ∑ i, p.2 i) := by
  change r * p.1 + (∑ i, r * p.2 i) = _
  rw [← Finset.mul_sum, mul_add]

/-- Dilating the unit simplex by a nonnegative scalar changes its budget to that scalar. -/
theorem split_budget_simplex_scale (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    s • splitBudgetSimplex n 1 = splitBudgetSimplex n s := by
  obtain rfl | hs := hs.eq_or_lt
  · rw [split_budget_simplex_zero, Set.zero_smul_set]
    exact ⟨0, mem_split_simplex_coordinates.mpr (by simp)⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Set.mem_smul_set.mp hp
      obtain ⟨ha, hx, hsum⟩ := mem_split_simplex_coordinates.mp hq
      refine mem_split_simplex_coordinates.mpr ⟨mul_nonneg hs.le ha, fun i => mul_nonneg hs.le (hx i), ?_⟩
      rw [split_simplex_scale_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum hs.le
    · intro hp
      obtain ⟨ha, hx, hsum⟩ := mem_split_simplex_coordinates.mp hp
      refine Set.mem_smul_set.mpr ⟨s⁻¹ • p, mem_split_simplex_coordinates.mpr
        ⟨mul_nonneg (inv_nonneg.mpr hs.le) ha, fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hx i), ?_⟩,
        smul_inv_smul₀ hs.ne' _⟩
      rw [split_simplex_scale_sum]
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs.le)).trans_eq (inv_mul_cancel₀ hs.ne')

private theorem first_axis_interval_image (n : ℕ) (t : ℝ) :
    firstAxisInterval n t = (fun a : ℝ => (a, (0 : Fin n → ℝ))) '' Set.Icc 0 t := by
  ext p
  constructor
  · rintro ⟨ha, hx⟩
    exact ⟨p.1, ha, Prod.ext rfl hx.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩

theorem first_axis_unit_segment (n : ℕ) :
    firstAxisInterval n 1 = segment ℝ (0 : SplitEuclidean n) (1, 0) := by
  rw [first_axis_interval_image, segment_eq_image_lineMap]
  congr 1
  funext a
  rw [AffineMap.lineMap_apply_module]
  simp [smul_eq_mul]

theorem first_axis_interval_scale (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t • firstAxisInterval n 1 = firstAxisInterval n t := by
  obtain rfl | ht := ht.eq_or_lt
  · have hnonempty : (firstAxisInterval n 1).Nonempty := ⟨0, by simp [firstAxisInterval]⟩
    rw [Set.zero_smul_set hnonempty]
    ext p
    simp [firstAxisInterval, Prod.ext_iff]
  · have h : t • Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
      rw [LinearOrderedField.smul_Icc ht, mul_zero, mul_one]
    rw [first_axis_interval_image, first_axis_interval_image, ← h]
    ext p
    constructor
    · intro hp
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hp
      exact ⟨t • a, Set.mem_smul_set.mpr ⟨a, ha, rfl⟩, Prod.ext rfl (smul_zero _).symm⟩
    · rintro ⟨b, hb, hp⟩
      obtain ⟨a, ha, hab⟩ := Set.mem_smul_set.mp hb
      refine Set.mem_smul_set.mpr ⟨(a, 0), ⟨a, ha, rfl⟩, ?_⟩
      rw [← hp, ← hab]
      exact Prod.ext rfl (smul_zero _)

/-- Minkowski addition by the first-axis segment extends each nonempty
parallel fiber by `t` and leaves the projection to the other coordinates fixed. -/
theorem simplex_plus_first_axis_fibers (n : ℕ) (s t : ℝ) (ht : 0 ≤ t) :
    splitBudgetSimplex n s + firstAxisInterval n t =
      {p | p.2 ∈ budgetSimplex n s ∧ 0 ≤ p.1 ∧ p.1 + (∑ i, p.2 i) ≤ s + t} := by
  ext p
  constructor
  · rintro h
    obtain ⟨x, ⟨hx, hx0, hxs⟩, y, ⟨hy, hy0⟩, rfl⟩ := Set.mem_add.mp h
    have hyzero : y.2 = 0 := hy0
    change (x.2 + y.2) ∈ budgetSimplex n s ∧ 0 ≤ x.1 + y.1 ∧
      x.1 + y.1 + (∑ i, (x.2 + y.2) i) ≤ s + t
    rw [hyzero, add_zero]
    exact ⟨hx, add_nonneg hx0 hy.1, by linarith only [hxs, hy.2]⟩
  · rintro ⟨hp, hp0, hps⟩
    let a := min p.1 t
    have ha : a ∈ Set.Icc 0 t := ⟨le_min hp0 ht, min_le_right ..⟩
    have hx0 : 0 ≤ p.1 - a := sub_nonneg.mpr (min_le_left ..)
    have hxs : p.1 - a + (∑ i, p.2 i) ≤ s := by
      by_cases h : p.1 ≤ t
      · rw [show a = p.1 from min_eq_left h, sub_self, zero_add]
        exact hp.2
      · rw [show a = t from min_eq_right (le_of_not_ge h)]
        exact (by linarith only [hps] : p.1 - t + (∑ i, p.2 i) ≤ s)
    refine Set.mem_add.mpr ⟨(p.1 - a, p.2), ⟨hp, hx0, hxs⟩, (a, 0), ⟨ha, rfl⟩, ?_⟩
    exact Prod.ext (sub_add_cancel _ _) (add_zero _)

open scoped Classical in
/-- The fiber is exactly the displayed interval, and is empty outside the
same projected simplex as before adding the segment. -/
theorem simplex_first_axis_sweep_fiber (n : ℕ) (s t : ℝ) (ht : 0 ≤ t) (y : Fin n → ℝ) :
    (fun a : ℝ => (a, y)) ⁻¹' (splitBudgetSimplex n s + firstAxisInterval n t) =
      if y ∈ budgetSimplex n s then Set.Icc 0 (s + t - ∑ i, y i) else ∅ := by
  rw [simplex_plus_first_axis_fibers n s t ht]
  by_cases hy : y ∈ budgetSimplex n s
  · rw [if_pos hy]
    ext a
    change (y ∈ budgetSimplex n s ∧ 0 ≤ a ∧ a + (∑ i, y i) ≤ s + t) ↔
      (0 ≤ a ∧ a ≤ s + t - ∑ i, y i)
    constructor
    · rintro ⟨_, h0, h⟩
      exact ⟨h0, by linarith only [h]⟩
    · rintro ⟨h0, h⟩
      exact ⟨hy, h0, by linarith only [h]⟩
  · rw [if_neg hy]
    ext a
    change (y ∈ budgetSimplex n s ∧ 0 ≤ a ∧ a + (∑ i, y i) ≤ s + t) ↔ False
    simp [hy]

/-- The swept simplex is a prism up to height `t`, together with the old
simplex translated to start at height `t`. -/
theorem simplex_plus_first_axis_prism_union (n : ℕ) (s t : ℝ) (ht : 0 ≤ t) :
    splitBudgetSimplex n s + firstAxisInterval n t =
      Set.Icc 0 t ×ˢ budgetSimplex n s ∪
        (((t, 0) : SplitEuclidean n) +ᵥ splitBudgetSimplex n s) := by
  rw [simplex_plus_first_axis_fibers n s t ht]
  ext p
  constructor
  · rintro ⟨hp, hp0, hps⟩
    by_cases h : p.1 ≤ t
    · exact Or.inl ⟨⟨hp0, h⟩, hp⟩
    · right
      refine ⟨(p.1 - t, p.2), ⟨hp, sub_nonneg.mpr (le_of_not_ge h), ?_⟩, ?_⟩
      · linarith only [hps]
      · change ((t, (0 : Fin n → ℝ)) + (p.1 - t, p.2)) = p
        exact Prod.ext (by change t + (p.1 - t) = p.1; ring) (zero_add _)
  · rintro (⟨hp0, hp⟩ | ⟨x, ⟨hx, hx0, hxs⟩, rfl⟩)
    · exact ⟨hp, hp0.1, by linarith only [hp0.2, hp.2]⟩
    · change ((0 : Fin n → ℝ) + x.2) ∈ budgetSimplex n s ∧
        0 ≤ t + x.1 ∧ t + x.1 + (∑ i, ((0 : Fin n → ℝ) + x.2) i) ≤ s + t
      simp only [zero_add]
      exact ⟨hx, add_nonneg ht hx0, by linarith only [hxs]⟩

theorem budget_simplex_isClosed (n : ℕ) (s : ℝ) : IsClosed (budgetSimplex n s) := by
  change IsClosed (Set.Ici (0 : Fin n → ℝ) ∩ {x | (∑ i, x i) ≤ s})
  exact isClosed_Ici.inter (isClosed_le (by fun_prop) continuous_const)

theorem split_budget_simplex_isClosed (n : ℕ) (s : ℝ) : IsClosed (splitBudgetSimplex n s) := by
  have eq : splitBudgetSimplex n s =
      (Set.Ici 0 ×ˢ budgetSimplex n s) ∩ {p | p.1 + (∑ i, p.2 i) ≤ s} := by
    ext p
    simp [splitBudgetSimplex, and_left_comm, and_assoc]
  rw [eq]
  exact (isClosed_Ici.prod (budget_simplex_isClosed n s)).inter (isClosed_le (by fun_prop) continuous_const)

theorem split_simplex_fiber (n : ℕ) (s a : ℝ) :
    Prod.mk a ⁻¹' splitBudgetSimplex n s = if a ∈ Set.Icc 0 s then budgetSimplex n (s - a) else ∅ := by
  by_cases ha : a ∈ Set.Icc 0 s
  · rw [if_pos ha]
    ext x
    change (x ∈ budgetSimplex n s ∧ 0 ≤ a ∧ a + (∑ i, x i) ≤ s) ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ s - a
    constructor
    · rintro ⟨hx, _, hsum⟩
      exact ⟨hx.1, by linarith only [hsum]⟩
    · rintro ⟨hx, hsum⟩
      exact ⟨⟨hx, by linarith only [ha.1, hsum]⟩, ha.1, by linarith only [hsum]⟩
  · rw [if_neg ha]
    ext x
    constructor
    · rintro ⟨hx, ha0, hsum⟩
      have hnonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx.1 i)
      exact (ha ⟨ha0, by linarith only [hnonneg, hsum]⟩).elim
    · simp

/-- Splitting off the first coordinate preserves Lebesgue volume. -/
theorem budget_simplex_volume_split (n : ℕ) (s : ℝ) :
    volume (budgetSimplex (n + 1) s) = volume (splitBudgetSimplex n s) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have preimage : e ⁻¹' splitBudgetSimplex n s = budgetSimplex (n + 1) s := by
    ext x
    change ((fun j : Fin n => x ((0 : Fin (n + 1)).succAbove j)) ∈ budgetSimplex n s ∧
      0 ≤ x 0 ∧ x 0 + ∑ j : Fin n, x ((0 : Fin (n + 1)).succAbove j) ≤ s) ↔
        ((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s)
    simp only [Fin.zero_succAbove, Fin.sum_univ_succ]
    constructor
    · rintro ⟨hx, hx0, hsum⟩
      exact ⟨Fin.forall_fin_succ.mpr ⟨hx0, hx.1⟩, hsum⟩
    · rintro ⟨hx, hsum⟩
      refine ⟨⟨fun j => hx j.succ, ?_⟩, hx 0, hsum⟩
      linarith only [hx 0, hsum]
  rw [← preimage]
  exact he.measure_preimage (split_budget_simplex_isClosed n s).measurableSet.nullMeasurableSet

/-- Fubini reduces the volume in dimension `n+1` to the volumes of its
dimension-`n` slices. -/
theorem budget_simplex_volume_succ (n : ℕ) (s : ℝ) :
    volume (budgetSimplex (n + 1) s) = ∫⁻ a in Set.Icc 0 s, volume (budgetSimplex n (s - a)) := by
  rw [budget_simplex_volume_split]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (splitBudgetSimplex n s) = _
  rw [Measure.prod_apply (split_budget_simplex_isClosed n s).measurableSet,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro a
  rw [split_simplex_fiber]
  by_cases ha : a ∈ Set.Icc 0 s <;> simp [ha]

private theorem lintegral_budget_power (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ a in Set.Icc 0 s, ENNReal.ofReal ((s - a) ^ n / (n.factorial : ℝ))) =
      ENNReal.ofReal (s ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hcont : Continuous (fun a : ℝ => (s - a) ^ n / (n.factorial : ℝ)) := by fun_prop
  have hint : IntegrableOn (fun a : ℝ => (s - a) ^ n / (n.factorial : ℝ)) (Set.Icc 0 s) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Icc 0 s)] (fun a : ℝ => (s - a) ^ n / (n.factorial : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with a ha
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr ha.2) _) (Nat.cast_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpos, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ n / (n.factorial : ℝ)) s]
  simp [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ, div_div]

/-- The exact Lebesgue volume, including the zero-dimensional base case. -/
theorem budget_simplex_volume (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    volume (budgetSimplex n s) = ENNReal.ofReal (s ^ n / (n.factorial : ℝ)) := by
  induction n generalizing s with
  | zero =>
    have univ : budgetSimplex 0 s = Set.univ := by
      ext x
      simp [budgetSimplex, hs]
    rw [univ]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = _
    rw [Measure.pi_univ]
    simp
  | succ n ih =>
    rw [budget_simplex_volume_succ, ← lintegral_budget_power n s hs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with a ha
    exact ih (s - a) (sub_nonneg.mpr ha.2)

/-- The common horizontal face has zero volume. Translation preserves the
simplex's volume and the prism measures as length times base volume. -/
theorem simplex_first_axis_sweep_volume (n : ℕ) (s t : ℝ) (ht : 0 ≤ t) :
    volume (splitBudgetSimplex n s + firstAxisInterval n t) =
      volume (splitBudgetSimplex n s) + ENNReal.ofReal t * volume (budgetSimplex n s) := by
  rw [simplex_plus_first_axis_prism_union n s t ht]
  let prism : Set (SplitEuclidean n) := Set.Icc 0 t ×ˢ budgetSimplex n s
  let translated : Set (SplitEuclidean n) := ((t, 0) : SplitEuclidean n) +ᵥ splitBudgetSimplex n s
  have measPrism : MeasurableSet prism := measurableSet_Icc.prod (budget_simplex_isClosed n s).measurableSet
  have hzero : volume (prism ∩ translated) = 0 := by
    apply measure_mono_null (t := ({t} : Set ℝ) ×ˢ (Set.univ : Set (Fin n → ℝ)))
    · rintro p ⟨hp, ⟨x, hx, hpx⟩⟩
      refine ⟨Set.mem_singleton_iff.mpr ?_, Set.mem_univ _⟩
      have hprism : p.1 ≤ t := hp.1.2
      have hs : t + x.1 = p.1 := congrArg Prod.fst hpx
      exact le_antisymm hprism (by linarith only [hs, hx.2.1])
    · change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        (({t} : Set ℝ) ×ˢ (Set.univ : Set (Fin n → ℝ))) = 0
      rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hsum := measure_union_add_inter' (μ := volume) measPrism translated
  rw [hzero, add_zero] at hsum
  letI : Measure.IsAddLeftInvariant (volume : Measure (SplitEuclidean n)) := by
    change Measure.IsAddLeftInvariant ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
    infer_instance
  change volume (prism ∪ translated) = _
  rw [hsum, measure_vadd volume ((t, 0) : SplitEuclidean n) (splitBudgetSimplex n s)]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (Set.Icc 0 t ×ˢ budgetSimplex n s) + volume (splitBudgetSimplex n s) = _
  rw [Measure.prod_prod, Real.volume_Icc, sub_zero, add_comm]

/-- The exact volume of the segment sweep in dimension `n+1`. -/
theorem simplex_first_axis_sweep_volume_exact (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    volume (splitBudgetSimplex n s + firstAxisInterval n t) =
      ENNReal.ofReal (s ^ (n + 1) / ((n + 1).factorial : ℝ) + t * s ^ n / (n.factorial : ℝ)) := by
  rw [simplex_first_axis_sweep_volume n s t ht,
    ← budget_simplex_volume_split n s, budget_simplex_volume (n + 1) s hs, budget_simplex_volume n s hs]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_div_assoc, ENNReal.ofReal_mul ht]

theorem simplex_first_axis_sweep_zero_scale (n : ℕ) (hn : n ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    volume (splitBudgetSimplex n 0 + firstAxisInterval n t) = 0 := by
  rw [simplex_first_axis_sweep_volume_exact n 0 t (le_refl 0) ht]
  simp [zero_pow hn, zero_pow (Nat.succ_ne_zero n)]

/-- The two-parameter volume polynomial of the swept simplex. -/
def simplexSweepPolynomial (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial (Finsupp.single 0 (n + 1)) (1 / ((n + 1).factorial : ℝ)) +
    MvPolynomial.monomial (Finsupp.single 0 n + Finsupp.single 1 1) (1 / (n.factorial : ℝ))

theorem simplex_sweep_polynomial_evaluation (n : ℕ) (s t : ℝ) :
    (simplexSweepPolynomial n).eval ![s, t] =
      s ^ (n + 1) / ((n + 1).factorial : ℝ) + t * s ^ n / (n.factorial : ℝ) := by
  simp only [simplexSweepPolynomial, map_add, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finsupp.add_apply]
  norm_num [Finsupp.single_apply, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
  ring

theorem simplex_sweep_polynomial_actual_volume (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (volume (splitBudgetSimplex n s + firstAxisInterval n t)).toReal =
      (simplexSweepPolynomial n).eval ![s, t] := by
  rw [simplex_first_axis_sweep_volume_exact n s t hs ht, simplex_sweep_polynomial_evaluation,
    ENNReal.toReal_ofReal (by positivity)]

/-- The polynomial represents the actual volume of a dilated standard
simplex plus a dilated coordinate segment. -/
theorem standard_simplex_segment_volume_polynomial (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (volume (s • splitBudgetSimplex n 1 + t • segment ℝ (0 : SplitEuclidean n) (1, 0))).toReal =
      (simplexSweepPolynomial n).eval ![s, t] := by
  rw [← first_axis_unit_segment, split_budget_simplex_scale n s hs, first_axis_interval_scale n t ht]
  exact simplex_sweep_polynomial_actual_volume n s t hs ht

/-- Dividing the coefficient of the mixed monomial `s^n t` by `n+1`
gives the mixed-volume normalization for `n` simplex slots and a segment. -/
theorem simplex_sweep_grouped_mixed_coefficient (n : ℕ) :
    (simplexSweepPolynomial n).coeff (Finsupp.single 0 n + Finsupp.single 1 1) / (n + 1 : ℝ) =
      1 / ((n + 1).factorial : ℝ) := by
  have h : Finsupp.single (0 : Fin 2) (n + 1) ≠ Finsupp.single 0 n + Finsupp.single 1 1 := by
    intro he
    have := DFunLike.congr_fun he (1 : Fin 2)
    norm_num [Finsupp.single_apply, (by decide : (0 : Fin 2) ≠ 1)] at this
  rw [simplexSweepPolynomial, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial, if_neg h, if_pos rfl, zero_add, div_div,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]

private def simplexOtherExponents (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

/- Slots `some i` belong to the `n` copies of the simplex; `none` belongs to the segment. -/
def simplexAllExponents (n : ℕ) : Option (Fin n) →₀ ℕ :=
  (simplexOtherExponents n).mapDomain some + Finsupp.single none 1

theorem simplex_all_exponents_apply (n : ℕ) (slot : Option (Fin n)) : simplexAllExponents n slot = 1 := by
  cases slot with
  | none =>
    have h : (none : Option (Fin n)) ∉ Set.range some := by simp
    simp [simplexAllExponents, Finsupp.mapDomain_notin_range _ _ h]
  | some i =>
    simp [simplexAllExponents, Finsupp.mapDomain_apply (Option.some_injective (Fin n)), simplexOtherExponents]

private def simplexDilationSum (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, MvPolynomial.X i

/-- The volume polynomial with one variable per original simplex and segment slot. -/
def simplexSegmentSlotsPolynomial (n : ℕ) : MvPolynomial (Option (Fin n)) ℝ :=
  MvPolynomial.C (1 / ((n + 1).factorial : ℝ)) *
    MvPolynomial.rename some ((simplexDilationSum n) ^ (n + 1)) +
  MvPolynomial.C (1 / (n.factorial : ℝ)) *
    (MvPolynomial.rename some ((simplexDilationSum n) ^ n) * MvPolynomial.X none)

theorem simplex_sweep_slots_homogeneous (n : ℕ) : (simplexSegmentSlotsPolynomial n).IsHomogeneous (n + 1) := by
  have hsum : (simplexDilationSum n).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_X ℝ i)
  have hpure : (MvPolynomial.rename some ((simplexDilationSum n) ^ (n + 1))).IsHomogeneous (n + 1) := by
    simpa only [one_mul] using
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := some) (hsum.pow (n + 1)))
  have hmixed : (MvPolynomial.rename some ((simplexDilationSum n) ^ n) *
      MvPolynomial.X none).IsHomogeneous (n + 1) := by
    simpa only [one_mul] using
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := some) (hsum.pow n)).mul
        (MvPolynomial.isHomogeneous_X ℝ (none : Option (Fin n)))
  exact (hpure.C_mul _).add (hmixed.C_mul _)

theorem simplex_sweep_slots_coefficient (n : ℕ) :
    (simplexSegmentSlotsPolynomial n).coeff (simplexAllExponents n) = 1 := by
  classical
  have noNone : (none : Option (Fin n)) ∉ Set.range some := by simp
  have pureZero : (MvPolynomial.rename some ((simplexDilationSum n) ^ (n + 1))).coeff
      (simplexAllExponents n) = 0 := by
    apply MvPolynomial.coeff_rename_eq_zero
    intro u h
    have atNone := DFunLike.congr_fun h (none : Option (Fin n))
    simp [Finsupp.mapDomain_notin_range _ _ noNone, simplex_all_exponents_apply] at atNone
  have totalDegree : (simplexOtherExponents n).sum (fun _ e => e) = n := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [simplexOtherExponents]
  have factorials : (simplexOtherExponents n).prod (fun _ e => e.factorial) = 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => Nat.factorial_zero)]
    simp [simplexOtherExponents]
  have multinomial : (simplexOtherExponents n).multinomial = n.factorial := by
    rw [Finsupp.multinomial, show (simplexOtherExponents n).sum (fun _ => id) = n from totalDegree,
      factorials, Nat.div_one]
  have coefficient : (MvPolynomial.rename some ((simplexDilationSum n) ^ n) * MvPolynomial.X none).coeff
      (simplexAllExponents n) = (n.factorial : ℝ) := by
    rw [simplexAllExponents, MvPolynomial.coeff_mul_X,
      MvPolynomial.coeff_rename_mapDomain some (Option.some_injective (Fin n)), simplexDilationSum,
      MvPolynomial.coeff_sum_X_pow_of_fintype, totalDegree, if_pos rfl, multinomial]
  rw [simplexSegmentSlotsPolynomial, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul, pureZero, coefficient, mul_zero, zero_add]
  have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  field_simp

theorem simplex_sweep_slots_evaluation (n : ℕ) (t : Option (Fin n) → ℝ) :
    (simplexSegmentSlotsPolynomial n).eval t =
      (simplexSweepPolynomial n).eval ![∑ i, t (some i), t none] := by
  rw [simplex_sweep_polynomial_evaluation]
  simp [simplexSegmentSlotsPolynomial, simplexDilationSum]
  ring

private theorem split_unit_budget_simplex_convex (n : ℕ) : Convex ℝ (splitBudgetSimplex n 1) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hxt, hxsum⟩ := mem_split_simplex_coordinates.mp hx
  obtain ⟨hy0, hyt, hysum⟩ := mem_split_simplex_coordinates.mp hy
  apply mem_split_simplex_coordinates.mpr
  change 0 ≤ a * x.1 + b * y.1 ∧ (∀ i, 0 ≤ a * x.2 i + b * y.2 i) ∧
    a * x.1 + b * y.1 + (∑ i, (a * x.2 i + b * y.2 i)) ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),
    fun i => add_nonneg (mul_nonneg ha (hxt i)) (mul_nonneg hb (hyt i)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ = a * (x.1 + ∑ i, x.2 i) + b * (y.1 + ∑ i, y.2 i) := by ring
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hxsum ha) (mul_le_mul_of_nonneg_left hysum hb)
    _ = 1 := by simpa using hab

private theorem split_unit_simplex_repeated_dilations (n : ℕ) (s : Finset (Fin n))
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∑ i ∈ s, t i • splitBudgetSimplex n 1) = (∑ i ∈ s, t i) • splitBudgetSimplex n 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hne : (splitBudgetSimplex n 1).Nonempty := ⟨0, mem_split_simplex_coordinates.mpr (by simp)⟩
    simp only [Finset.sum_empty, Set.zero_smul_set hne]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    exact ((split_unit_budget_simplex_convex n).add_smul (ht i) (Finset.sum_nonneg (fun j _ => ht j))).symm

/-- The polynomial with separate slot variables represents the actual
Minkowski volume of all scaled inputs. -/
theorem simplex_sweep_slots_actual_volume (n : ℕ) (t : Option (Fin n) → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (volume ((∑ i, t (some i) • splitBudgetSimplex n 1) +
      t none • segment ℝ (0 : SplitEuclidean n) (1, 0))).toReal = (simplexSegmentSlotsPolynomial n).eval t := by
  rw [simplex_sweep_slots_evaluation, split_unit_simplex_repeated_dilations n Finset.univ
    (fun i => t (some i)) (fun i => ht (some i))]
  exact standard_simplex_segment_volume_polynomial n _ _ (Finset.sum_nonneg (fun i _ => ht (some i))) (ht none)

theorem simplex_sweep_slots_mixed_volume (n : ℕ) :
    (simplexSegmentSlotsPolynomial n).coeff (simplexAllExponents n) / ((n + 1).factorial : ℝ) =
      1 / ((n + 1).factorial : ℝ) := by
  rw [simplex_sweep_slots_coefficient]

end
end MathLibrary.Geometry
