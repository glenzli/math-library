import MathLibrary.GeometricMeasureTheory.BoxCovers.DiameterCoveringNumber
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.Floor.Semiring

namespace MathLibrary.GeometricMeasureTheory

open Set Metric Filter Bornology
open scoped ENNReal Topology

/-- The point with positive integer index one more than the Lean index.

Math Workspace anchor: h-0579f90c9501a693
-/
noncomputable def inversePowerPoint (α : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-α)

/-- The decreasing point sequence together with its limit zero.

Math Workspace anchor: h-0579f90c9501a693
-/
def inversePowerSequenceSet (α : ℝ) : Set ℝ :=
  insert 0 (range (inversePowerPoint α))

noncomputable def inversePowerBoxExponent (α : ℝ) : ℝ := 1 / (1 + α)

theorem inversePowerBoxExponent_pos {α : ℝ} (hα : 0 < α) : 0 < inversePowerBoxExponent α := by
  unfold inversePowerBoxExponent
  positivity

private theorem inversePowerPoint_pos (α : ℝ) (n : ℕ) : 0 < inversePowerPoint α n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem inversePowerSequenceSet_subset_unitInterval {α : ℝ} (hα : 0 < α) :
    inversePowerSequenceSet α ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  rcases (mem_insert_iff.1 hx) with rfl | ⟨n, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(inversePowerPoint_pos α n).le, ?_⟩
    unfold inversePowerPoint
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) ≤ (n : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg n)) (neg_nonpos.2 hα.le))

theorem inversePowerSequenceSet_totallyBounded {α : ℝ} (hα : 0 < α) :
    TotallyBounded (inversePowerSequenceSet α) :=
  (totallyBounded_Icc 0 1).subset (inversePowerSequenceSet_subset_unitInterval hα)

private theorem powerSequence_exponent_mul {α : ℝ} (hα : 0 < α) :
    (1 + α) * inversePowerBoxExponent α = 1 := by
  rw [inversePowerBoxExponent, mul_one_div, div_self (by positivity : (1 + α : ℝ) ≠ 0)]

private theorem exists_equal_interval_cell {w x : ℝ} (k : ℕ) (hk : 0 < k)
    (hx : x ∈ Icc 0 ((k : ℝ) * w)) :
    ∃ i : Fin k, x ∈ Icc ((i.val : ℝ) * w) (((i.val : ℝ) + 1) * w) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hZero : k = 0
    · subst k
      refine ⟨0, ?_⟩
      simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] using hx
    · have hx' := (Icc_subset_Icc_union_Icc (b := (k : ℝ) * w)) hx
      rcases hx' with hx' | hx'
      · obtain ⟨i, hi⟩ := ih (Nat.pos_of_ne_zero hZero) hx'
        exact ⟨i.castSucc, hi⟩
      · refine ⟨Fin.last k, ?_⟩
        simpa only [Fin.val_last, Nat.cast_succ] using hx'

private theorem equal_intervals_diameterCover {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    ∃ V : Fin ⌈L / r⌉₊ → Set ℝ, DiameterCover r (Icc 0 L) V := by
  let k := ⌈L / r⌉₊
  have hk : 0 < k := Nat.ceil_pos.2 (div_pos hL hr)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let w := L / k
  have hw : 0 < w := div_pos hL hkR
  have hL' : (k : ℝ) * w = L := by
    rw [mul_comm, show w = L / k by rfl, div_mul_cancel₀ _ hkR.ne']
  have hStep : w ≤ r := by
    apply (div_le_iff₀ hkR).2
    have hK := (div_le_iff₀ hr).1 (Nat.le_ceil (L / r))
    simpa only [mul_comm r] using hK
  let V (i : Fin k) := Icc ((i.val : ℝ) * w) (((i.val : ℝ) + 1) * w)
  refine ⟨V, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Icc 0 ((k : ℝ) * w) := hL'.symm ▸ hx
    obtain ⟨i, hi⟩ := exists_equal_interval_cell k hk hx'
    exact mem_iUnion.2 ⟨i, hi⟩
  · intro i
    have hWidth : ((i.val : ℝ) + 1) * w - (i.val : ℝ) * w = w := by ring
    refine ⟨⟨_, left_mem_Icc.2 (by linarith)⟩, ?_⟩
    change ediam (Icc ((i.val : ℝ) * w) (((i.val : ℝ) + 1) * w)) ≤ _
    rw [Real.ediam_Icc, hWidth]
    exact ENNReal.ofReal_le_ofReal hStep

/-- The first m points use singleton cover pieces. The true tail, including
zero, is covered by an equal subdivision of its enclosing interval.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerSequence_exists_prefix_tail_cover {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) :
    ∃ U : Fin (m + ⌈(m : ℝ) ^ (-α) / r⌉₊) → Set ℝ,
      DiameterCover r (inversePowerSequenceSet α) U := by
  let L := (m : ℝ) ^ (-α)
  let k := ⌈L / r⌉₊
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hL : 0 < L := Real.rpow_pos_of_pos hmR _
  obtain ⟨V, hV⟩ := equal_intervals_diameterCover hL hr
  let U : Fin (m + k) → Set ℝ := Fin.addCases (fun i : Fin m => {inversePowerPoint α i.val}) V
  have hTail {x : ℝ} (hx : x ∈ Icc 0 L) : x ∈ ⋃ i, U i := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hV.1 hx)
    exact mem_iUnion.2 ⟨Fin.natAdd m j, by simpa only [U, Fin.addCases_right] using hj⟩
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    rcases (mem_insert_iff.1 hx) with rfl | ⟨n, rfl⟩
    · exact hTail ⟨le_rfl, hL.le⟩
    · by_cases hn : n < m
      · let i : Fin m := ⟨n, hn⟩
        have hCell : U (Fin.castAdd k i) = {inversePowerPoint α n} := Fin.addCases_left i
        exact mem_iUnion.2 ⟨Fin.castAdd k i, by rw [hCell]; exact mem_singleton _⟩
      · have hnm : (m : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast (show m ≤ n + 1 by omega)
        exact hTail ⟨(inversePowerPoint_pos α n).le,
          Real.rpow_le_rpow_of_nonpos hmR hnm (neg_nonpos.2 hα.le)⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change (U (Fin.castAdd k j)).Nonempty ∧ ediam (U (Fin.castAdd k j)) ≤ ENNReal.ofReal r
      have hCell : U (Fin.castAdd k j) = {inversePowerPoint α j.val} := Fin.addCases_left j
      rw [hCell]
      simp
    · intro j
      simpa only [U, Fin.addCases_right] using hV.2 j

/-- The actual covering number is bounded by four times the required
inverse power at each scale between zero and one.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerSequence_coveringNumber_upper {α r : ℝ} (hα : 0 < α)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    (diameterCoveringNumber r (inversePowerSequenceSet α) : ℝ) ≤
      4 * r ^ (-inversePowerBoxExponent α) := by
  let p := inversePowerBoxExponent α
  let m := ⌈r ^ (-p)⌉₊
  have hp := inversePowerBoxExponent_pos hα
  have hR : 0 < r ^ (-p) := Real.rpow_pos_of_pos hr.1 _
  have hm : 0 < m := Nat.ceil_pos.2 hR
  have hL : 0 < (m : ℝ) ^ (-α) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  have hTail : (m : ℝ) ^ (-α) / r ≤ r ^ (-p) := by
    calc
      _ ≤ (r ^ (-p)) ^ (-α) / r := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR (Nat.le_ceil _) (neg_nonpos.2 hα.le)) hr.1.le
      _ = _ := by
        rw [← Real.rpow_mul hr.1.le, div_eq_mul_inv, ← Real.rpow_neg_one r, ← Real.rpow_add hr.1]
        congr 1
        nlinarith only [powerSequence_exponent_mul hα]
  obtain ⟨U, hU⟩ := inversePowerSequence_exists_prefix_tail_cover hα hr.1 hm
  have hN : (diameterCoveringNumber r (inversePowerSequenceSet α) : ℝ) ≤
      (m : ℝ) + (⌈(m : ℝ) ^ (-α) / r⌉₊ : ℝ) := by
    exact_mod_cast diameterCoveringNumber_le_of_cover hU
  have hmCeil : (m : ℝ) ≤ r ^ (-p) + 1 := (Nat.ceil_lt_add_one hR.le).le
  have hkCeil : (⌈(m : ℝ) ^ (-α) / r⌉₊ : ℝ) ≤ (m : ℝ) ^ (-α) / r + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hL.le hr.1.le)).le
  have hOne : (1 : ℝ) ≤ r ^ (-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (neg_nonpos.2 hp.le)
  change _ ≤ 4 * r ^ (-p)
  linarith only [hN, hmCeil, hkCeil, hTail, hOne]

/-- The lower estimate for adjacent gaps follows from the derivative on the
positive real segment between the consecutive indices.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerPoint_adjacent_gap {α : ℝ} (hα : 0 < α) (n : ℕ) :
    α * ((n : ℝ) + 2) ^ (-α - 1) ≤ inversePowerPoint α n - inversePowerPoint α (n + 1) := by
  let a := (n : ℝ) + 1
  let b := (n : ℝ) + 2
  let f (x : ℝ) := x ^ (-α)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by dsimp only [a, b]; linarith
  have hC : ContinuousOn f (Icc a b) := fun x hx =>
    (Real.continuousAt_rpow_const x (-α) (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt
  have hD : DifferentiableOn ℝ f (Ioo a b) := fun x hx =>
    (Real.hasDerivAt_rpow_const (p := -α) (Or.inl (ha.trans hx.1).ne')).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope f hab hC hD
  have hc0 := ha.trans hc.1
  have hDeriv : deriv f c = (-α) * c ^ (-α - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hc0.ne')).deriv
  have hUnit : b - a = 1 := by dsimp only [a, b]; ring
  rw [hDeriv, hUnit, div_one] at hSlope
  have hPow : b ^ (-α - 1) ≤ c ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos hc0 hc.2.le (by linarith)
  have hGap : α * b ^ (-α - 1) ≤ f a - f b := by
    linarith only [hSlope, mul_le_mul_of_nonneg_left hPow hα.le]
  simpa only [a, b, f, inversePowerPoint, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    using hGap

private theorem inversePowerPoint_antitone {α : ℝ} (hα : 0 < α) :
    Antitone (inversePowerPoint α) := by
  intro i j hij
  unfold inversePowerPoint
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add (Nat.cast_le.2 hij) le_rfl) (neg_nonpos.2 hα.le)

private theorem cardinal_le_diameterCoveringNumber_of_separated {X ι : Type*}
    [MetricSpace X] [Fintype ι] {A : Set X} (hA : TotallyBounded A) {r : ℝ} (hr : 0 < r)
    (f : ι → X) (hIn : ∀ i, f i ∈ A) (hSep : ∀ ⦃i j⦄, i ≠ j → r < dist (f i) (f j)) :
    Fintype.card ι ≤ diameterCoveringNumber r A := by
  classical
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hr hA
  choose j hj using fun i => mem_iUnion.1 (hU.1 (hIn i))
  have hInj : Function.Injective j := by
    intro a b hab
    by_contra hne
    have hB : f b ∈ U (j a) := by rw [hab]; exact hj b
    have hDist := (((diameterCover_iff hr.le).1 hU).2 (j a)).2 (f a) (hj a) (f b) hB
    exact (hSep hne).not_ge hDist
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j hInj

private theorem inversePowerSequence_prefix_separated {α r : ℝ} (hα : 0 < α)
    {m : ℕ} (hGap : 2 * r ≤ α * (m : ℝ) ^ (-α - 1)) {i j : Fin m} (hij : i ≠ j) :
    2 * r ≤ dist (inversePowerPoint α i.val) (inversePowerPoint α j.val) := by
  have hOrdered {i j : Fin m} (hh : i.val < j.val) :
      2 * r ≤ dist (inversePowerPoint α i.val) (inversePowerPoint α j.val) := by
    have hIdx : (i.val : ℝ) + 2 ≤ (m : ℝ) := by
      exact_mod_cast (show i.val + 2 ≤ m by have := j.isLt; omega)
    have hPow : (m : ℝ) ^ (-α - 1) ≤ ((i.val : ℝ) + 2) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hIdx (by linarith)
    have hDec := inversePowerPoint_antitone hα
    have hStep : i.val + 1 ≤ j.val := hh
    calc
      _ ≤ α * (m : ℝ) ^ (-α - 1) := hGap
      _ ≤ α * ((i.val : ℝ) + 2) ^ (-α - 1) := mul_le_mul_of_nonneg_left hPow hα.le
      _ ≤ inversePowerPoint α i.val - inversePowerPoint α (i.val + 1) :=
        inversePowerPoint_adjacent_gap hα i.val
      _ ≤ inversePowerPoint α i.val - inversePowerPoint α j.val := sub_le_sub_left (hDec hStep) _
      _ = _ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hDec hh.le))]
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact hOrdered h
  · rw [dist_comm]
    exact hOrdered h

/-- The rounded-down positive index gives the requisite number of points
whose pairwise separations are at least twice the cover scale.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerSequence_coveringNumber_floor_lower {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hSize : 2 ≤ (α / (2 * r)) ^ inversePowerBoxExponent α) :
    ⌊(α / (2 * r)) ^ inversePowerBoxExponent α⌋₊ ≤ diameterCoveringNumber r (inversePowerSequenceSet α) := by
  let p := inversePowerBoxExponent α
  let X := (α / (2 * r)) ^ p
  let m := ⌊X⌋₊
  have hBase : 0 < α / (2 * r) := by positivity
  have hX : 0 < X := Real.rpow_pos_of_pos hBase _
  have hm_le : (m : ℝ) ≤ X := Nat.floor_le hX.le
  have hmPos : 0 < m := Nat.floor_pos.2 (by linarith : 1 ≤ X)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hmPos
  have hPow : X ^ (-α - 1) = (α / (2 * r))⁻¹ := by
    dsimp only [X]
    rw [← Real.rpow_mul hBase.le, show p * (-α - 1) = -1 by
      nlinarith only [powerSequence_exponent_mul hα], Real.rpow_neg_one]
  have hGap : 2 * r ≤ α * (m : ℝ) ^ (-α - 1) := by
    calc
      _ = α * X ^ (-α - 1) := by
        rw [hPow, inv_div]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hmR hm_le (by linarith)) hα.le
  have hStrong : ∀ ⦃i j : Fin m⦄, i ≠ j →
      r < dist (inversePowerPoint α i.val) (inversePowerPoint α j.val) := by
    intro i j h
    exact (show r < 2 * r by linarith).trans_le (inversePowerSequence_prefix_separated hα hGap h)
  simpa only [Fintype.card_fin] using cardinal_le_diameterCoveringNumber_of_separated
    (inversePowerSequenceSet_totallyBounded hα) hr (fun i : Fin m => inversePowerPoint α i.val)
    (fun i => mem_insert_of_mem 0 (mem_range_self i.val)) hStrong

/-- An explicit constant and cutoff yield the required matching inverse-power
lower bound.

Math Workspace anchor: h-0579f90c9501a693
-/
theorem inversePowerSequence_coveringNumber_lower {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hSmall : r ≤ α / (2 * (2 : ℝ) ^ (1 + α))) :
    (1 / 2 : ℝ) * (α / 2) ^ inversePowerBoxExponent α * r ^ (-inversePowerBoxExponent α) ≤
      (diameterCoveringNumber r (inversePowerSequenceSet α) : ℝ) := by
  let p := inversePowerBoxExponent α
  let X := (α / (2 * r)) ^ p
  have hDen : 0 < 2 * (2 : ℝ) ^ (1 + α) := by positivity
  have hScale : (2 : ℝ) ^ (1 + α) ≤ α / (2 * r) := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * r)).2
    have h := (le_div_iff₀ hDen).1 hSmall
    nlinarith only [h]
  have hX : 2 ≤ X := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (1 + α)) hScale
      (inversePowerBoxExponent_pos hα).le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), powerSequence_exponent_mul hα, Real.rpow_one] at h
    exact h
  have hFloor : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one X
    linarith only [h, hX]
  have hCount : (⌊X⌋₊ : ℝ) ≤ (diameterCoveringNumber r (inversePowerSequenceSet α) : ℝ) := by
    exact_mod_cast inversePowerSequence_coveringNumber_floor_lower hα hr hX
  change (1 / 2 : ℝ) * (α / 2)^p * r^(-p) ≤ _
  have hEq : X / 2 = (1 / 2 : ℝ) * (α / 2)^p * r^(-p) := by
    dsimp only [X]
    rw [show α / (2 * r) = (α / 2) * r⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hr.le, Real.rpow_neg hr.le]
    ring
  rw [← hEq]
  exact hFloor.trans hCount

end MathLibrary.GeometricMeasureTheory
