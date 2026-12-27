import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The analytic reduction for a closed annulus

On null double coefficient families, the relation TU - a acts by the forward
diagonal shift minus scalar multiplication. The backward shift turns this
operator into one minus a strict contraction. Inverting that operator gives
the division map and the projection to the two coordinate axes.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

abbrev Index := ℕ × ℕ
abbrev Coefficients (K : Type u) [TopologicalSpace K] [Zero K] :=
  ZeroAtInftyContinuousMap Index K

variable {K : Type u} [NontriviallyNormedField K]

theorem norm_le_iff (f : Coefficients K) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ i, ‖f i‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_le hC

theorem coeff_norm_le (f : Coefficients K) (i : Index) : ‖f i‖ ≤ ‖f‖ :=
  (norm_le_iff f (norm_nonneg f)).mp le_rfl i

theorem finite_bad_coefficients (f : Coefficients K) {ε : ℝ} (hε : 0 < ε) :
    {i : Index | ¬ ‖f i‖ < ε}.Finite := by
  have h : Tendsto (fun i => f i) cofinite (𝓝 0) := by
    rw [← Filter.cocompact_eq_cofinite Index]
    exact f.zero_at_infty'
  apply Filter.eventually_cofinite.mp
  simpa only [dist_zero_right] using Metric.tendsto_nhds.mp h ε hε

def ofCoefficients (f : Index → K)
    (h : ∀ ε > 0, {i : Index | ¬ ‖f i‖ < ε}.Finite) : Coefficients K :=
  ⟨⟨f, continuous_of_discreteTopology⟩, by
    change Tendsto f (cocompact Index) (𝓝 0)
    rw [Filter.cocompact_eq_cofinite Index]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simpa only [dist_zero_right] using Filter.eventually_cofinite.mpr (h ε hε)⟩

private def nextIndex (i : Index) : Index := (i.1 + 1, i.2 + 1)
private def previousIndex (i : Index) : Index := (i.1 - 1, i.2 - 1)

private def forward (f : Coefficients K) : Coefficients K :=
  ofCoefficients (fun i =>
    if 0 < i.1 ∧ 0 < i.2 then f (previousIndex i) else 0) (by
    intro ε hε
    refine ((finite_bad_coefficients f hε).image nextIndex).subset ?_
    intro i hi
    change ¬ ‖(if 0 < i.1 ∧ 0 < i.2 then f (previousIndex i) else 0)‖ < ε at hi
    by_cases h : 0 < i.1 ∧ 0 < i.2
    · rw [if_pos h] at hi
      refine ⟨previousIndex i, hi, ?_⟩
      apply Prod.ext <;> simp only [nextIndex, previousIndex] <;> omega
    · rw [if_neg h, norm_zero] at hi
      exact (hi hε).elim)

private def backward (f : Coefficients K) : Coefficients K :=
  ofCoefficients (fun i => f (nextIndex i)) (by
    intro ε hε
    refine ((finite_bad_coefficients f hε).image previousIndex).subset ?_
    intro i hi
    refine ⟨nextIndex i, hi, ?_⟩
    apply Prod.ext <;> simp [nextIndex, previousIndex])

abbrev Operator (K : Type u) [NormedField K] :=
  Coefficients K →L[K] Coefficients K

/-- Multiplication by TU, represented as the forward diagonal shift. -/
noncomputable def forwardShift : Operator K :=
  LinearMap.mkContinuous
    { toFun := forward
      map_add' := by
        intro f g
        ext i
        change (if 0 < i.1 ∧ 0 < i.2 then (f + g) (previousIndex i) else 0) =
          (if 0 < i.1 ∧ 0 < i.2 then f (previousIndex i) else 0) +
          (if 0 < i.1 ∧ 0 < i.2 then g (previousIndex i) else 0)
        split_ifs <;> simp
      map_smul' := by
        intro c f
        ext i
        change (if 0 < i.1 ∧ 0 < i.2 then (c • f) (previousIndex i) else 0) =
          c • (if 0 < i.1 ∧ 0 < i.2 then f (previousIndex i) else 0)
        split_ifs <;> simp }
    1 (by
      intro f
      rw [one_mul]
      apply (norm_le_iff _ (norm_nonneg f)).mpr
      intro i
      change ‖(if 0 < i.1 ∧ 0 < i.2 then f (previousIndex i) else 0)‖ ≤ ‖f‖
      split_ifs
      · exact coeff_norm_le f _
      · simpa only [norm_zero] using norm_nonneg f)

/-- Remove an initial factor TU from all mixed terms, ignoring the axes. -/
noncomputable def backwardShift : Operator K :=
  LinearMap.mkContinuous
    { toFun := backward
      map_add' := by intro f g; ext i; rfl
      map_smul' := by intro c f; ext i; rfl }
    1 (by
      intro f
      rw [one_mul]
      apply (norm_le_iff _ (norm_nonneg f)).mpr
      intro i
      exact coeff_norm_le f (nextIndex i))

@[simp] theorem forwardShift_apply (f : Coefficients K) (i : Index) :
    forwardShift f i =
      if 0 < i.1 ∧ 0 < i.2 then f (previousIndex i) else 0 := rfl

@[simp] theorem backwardShift_apply (f : Coefficients K) (i : Index) :
    backwardShift f i = f (nextIndex i) := rfl

theorem backward_forward (f : Coefficients K) : backwardShift (forwardShift f) = f := by
  ext i
  simp [nextIndex, previousIndex]

theorem norm_forward_le (f : Coefficients K) : ‖forwardShift f‖ ≤ ‖f‖ := by
  apply (norm_le_iff _ (norm_nonneg f)).2
  intro i
  rw [forwardShift_apply]
  split_ifs
  · exact coeff_norm_le f _
  · simpa only [norm_zero] using norm_nonneg f

theorem norm_backward_le (f : Coefficients K) : ‖backwardShift f‖ ≤ ‖f‖ := by
  apply (norm_le_iff _ (norm_nonneg f)).2
  intro i
  simpa only [backwardShift_apply] using coeff_norm_le f (nextIndex i)

theorem backward_eq_zero_iff (f : Coefficients K) :
    backwardShift f = 0 ↔ ∀ i : Index, 0 < i.1 → 0 < i.2 → f i = 0 := by
  constructor
  · intro h i hi hj
    have hx := congrArg (fun g : Coefficients K => g (previousIndex i)) h
    have heq : nextIndex (previousIndex i) = i := by
      apply Prod.ext <;> simp only [nextIndex, previousIndex] <;> omega
    simpa only [backwardShift_apply, heq, ZeroAtInftyContinuousMap.coe_zero, Pi.zero_apply] using hx
  · intro h
    ext i
    simpa only [backwardShift_apply, ZeroAtInftyContinuousMap.coe_zero, Pi.zero_apply]
      using h (nextIndex i) (Nat.succ_pos _) (Nat.succ_pos _)

/-- The coefficient operator for multiplication by TU - a. -/
noncomputable def relation (a : K) : Operator K :=
  forwardShift - a • ContinuousLinearMap.id K (Coefficients K)

@[simp] theorem relation_apply (a : K) (f : Coefficients K) :
    relation a f = forwardShift f - a • f := rfl

private theorem backward_relation (a : K) :
    (backwardShift : Operator K) * relation a = 1 - a • backwardShift := by
  ext f i
  change backwardShift (relation a f) i = (f - a • backwardShift f) i
  rw [relation_apply, map_sub, map_smul, backward_forward]

/-- Realize the two-variable coefficients as a formal series in U whose
coefficients are formal series in T. -/
def toFormalSeries (f : Coefficients K) : PowerSeries (PowerSeries K) :=
  PowerSeries.mk (fun j => PowerSeries.mk (fun i => f (i,j)))

@[simp] theorem coeff_coeff_toFormalSeries (f : Coefficients K) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (toFormalSeries f)) = f (i,j) := by
  simp [toFormalSeries]

theorem toFormalSeries_injective : Function.Injective (toFormalSeries : Coefficients K → _) := by
  intro f g e
  apply ZeroAtInftyContinuousMap.ext
  intro i
  simpa using congrArg (fun s => PowerSeries.coeff i.1 (PowerSeries.coeff i.2 s)) e

theorem toFormalSeries_sub (f g : Coefficients K) :
    toFormalSeries (f-g) = toFormalSeries f - toFormalSeries g := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  simp

theorem toFormalSeries_smul (a : K) (f : Coefficients K) :
    toFormalSeries (a • f) = PowerSeries.C (PowerSeries.C a) * toFormalSeries f := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  simp [PowerSeries.coeff_C_mul, smul_eq_mul]

private theorem coeff_mul_X_one {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X) =
      if 0 < n then PowerSeries.coeff (n-1) f else 0 := by
  simpa only [pow_one, Nat.succ_le_iff] using PowerSeries.coeff_mul_X_pow' f 1 n

theorem toFormalSeries_forwardShift (f : Coefficients K) :
    toFormalSeries (forwardShift f) =
      (PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X) * toFormalSeries f := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  rw [coeff_coeff_toFormalSeries, forwardShift_apply, mul_assoc,
      mul_comm PowerSeries.X (toFormalSeries f), PowerSeries.coeff_C_mul, coeff_mul_X_one]
  by_cases hj : 0 < j
  · rw [if_pos hj, mul_comm PowerSeries.X, coeff_mul_X_one]
    by_cases hi : 0 < i
    · rw [if_pos hi, if_pos ⟨hi,hj⟩, coeff_coeff_toFormalSeries]
      rfl
    · simp [hi]
  · simp [hj]

/-- The analytic relation operator is multiplication by the actual formal element TU - a. -/
theorem toFormalSeries_relation (a : K) (f : Coefficients K) :
    toFormalSeries (relation a f) =
      (PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X -
        PowerSeries.C (PowerSeries.C a)) * toFormalSeries f := by
  rw [relation_apply, toFormalSeries_sub, toFormalSeries_forwardShift, toFormalSeries_smul, sub_mul]


variable [CompleteSpace K]

private theorem one_sub_scaled_backward_isUnit {a : K} (ha : ‖a‖ < 1) :
    IsUnit (1 - a • (backwardShift : Operator K)) := by
  have hle : ‖a • (backwardShift : Operator K)‖ ≤ ‖a‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (by
      intro f
      rw [ContinuousLinearMap.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_backward_le f) (norm_nonneg _))
  letI : NormedRing (Operator K) := ContinuousLinearMap.toNormedRing
  exact isUnit_one_sub_of_norm_lt_one (hle.trans_lt ha)

/-- Analytic division by TU - a for the mixed part of a series. -/
noncomputable def division (a : K) (ha : ‖a‖ < 1) : Operator K :=
  (↑(one_sub_scaled_backward_isUnit ha).unit⁻¹ : Operator K) * backwardShift

private theorem one_sub_scaled_mul_division (a : K) (ha : ‖a‖ < 1) :
    (1 - a • (backwardShift : Operator K)) * division a ha = backwardShift := by
  let u := (one_sub_scaled_backward_isUnit ha).unit
  change (1 - a • (backwardShift : Operator K)) * ((↑u⁻¹ : Operator K) * _) = _
  rw [← (one_sub_scaled_backward_isUnit ha).unit_spec, ← mul_assoc, Units.mul_inv, one_mul]

theorem division_mul_relation (a : K) (ha : ‖a‖ < 1) :
    division a ha * relation a = 1 := by
  let u := (one_sub_scaled_backward_isUnit ha).unit
  change ((↑u⁻¹ : Operator K) * _) * relation a = _
  rw [mul_assoc, backward_relation, ← (one_sub_scaled_backward_isUnit ha).unit_spec, Units.inv_mul]

/-- The representative with only axis terms. -/
noncomputable def projection (a : K) (ha : ‖a‖ < 1) : Operator K :=
  1 - relation a * division a ha

@[simp] theorem projection_apply (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    projection a ha f = f - relation a (division a ha f) := rfl

theorem projection_mul_relation (a : K) (ha : ‖a‖ < 1) :
    projection a ha * relation a = 0 := by
  rw [projection, sub_mul, one_mul, mul_assoc, division_mul_relation, mul_one, sub_self]

theorem backward_mul_projection (a : K) (ha : ‖a‖ < 1) :
    backwardShift * projection a ha = 0 := by
  rw [projection, mul_sub, mul_one, ← mul_assoc, backward_relation,
    one_sub_scaled_mul_division, sub_self]

theorem relation_range_eq (a : K) (ha : ‖a‖ < 1) :
    Set.range (relation a) = {f | projection a ha f = 0} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact DFunLike.congr_fun (projection_mul_relation a ha) g
  · intro hf
    change projection a ha f = 0 at hf
    exact ⟨division a ha f, (sub_eq_zero.mp (by simpa using hf)).symm⟩

theorem isClosed_relation_range (a : K) (ha : ‖a‖ < 1) :
    IsClosed (Set.range (relation a)) := by
  rw [relation_range_eq a ha]
  exact isClosed_eq (projection a ha).continuous continuous_const

theorem projection_on_axes (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    ∀ i : Index, 0 < i.1 → 0 < i.2 → projection a ha f i = 0 := by
  apply (backward_eq_zero_iff _).mp
  exact DFunLike.congr_fun (backward_mul_projection a ha) f

theorem projection_fixed_on_axes (a : K) (ha : ‖a‖ < 1) (f : Coefficients K)
    (h : backwardShift f = 0) : projection a ha f = f := by
  have hz : division a ha f = 0 := by
    rw [division, ContinuousLinearMap.mul_apply, h, map_zero]
  simp [projection_apply, hz]

theorem projection_represents_class (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    ∃ g, projection a ha f = f + relation a g := by
  exact ⟨-division a ha f, by rw [map_neg, projection_apply, sub_eq_add_neg]⟩

theorem projection_unique (a : K) (ha : ‖a‖ < 1) (f e : Coefficients K)
    (haxes : ∀ i : Index, 0 < i.1 → 0 < i.2 → e i = 0)
    (hclass : ∃ g, e = f + relation a g) : e = projection a ha f := by
  have fixed := projection_fixed_on_axes a ha e ((backward_eq_zero_iff _).mpr haxes)
  obtain ⟨g, hg⟩ := hclass
  have zero : projection a ha (relation a g) = 0 :=
    DFunLike.congr_fun (projection_mul_relation a ha) g
  calc
    e = projection a ha e := fixed.symm
    _ = projection a ha f := by rw [hg, map_add, zero, add_zero]

/-- Axis-supported coefficient families form the complete space of normal representatives. -/
noncomputable def axes (K : Type u) [NontriviallyNormedField K] :
    Submodule K (Coefficients K) :=
  LinearMap.ker (backwardShift : Operator K).toLinearMap

theorem axes_complete : CompleteSpace (axes K : Set (Coefficients K)) := by
  letI : IsClosed (axes K : Set (Coefficients K)) :=
    ContinuousLinearMap.isClosed_ker (backwardShift : Operator K)
  exact IsClosed.completeSpace_coe

variable [IsUltrametricDist K]

omit [CompleteSpace K] in
theorem norm_add_bound (f g : Coefficients K) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ := by
  apply (norm_le_iff _ ((norm_nonneg f).trans (le_max_left _ _))).mpr
  intro i
  change ‖f i + g i‖ ≤ max ‖f‖ ‖g‖
  exact (IsUltrametricDist.isNonarchimedean_norm (f i) (g i)).trans
    (max_le_max (coeff_norm_le f i) (coeff_norm_le g i))

omit [CompleteSpace K] in
private theorem norm_sub_bound (f g : Coefficients K) :
    ‖f - g‖ ≤ max ‖f‖ ‖g‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_bound f (-g)

omit [CompleteSpace K] in
theorem norm_relation_le (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    ‖relation a f‖ ≤ ‖f‖ := by
  rw [relation_apply]
  refine (norm_sub_bound _ _).trans (max_le (norm_forward_le f) ?_)
  simpa only [norm_smul, one_mul] using
    (mul_le_mul_of_nonneg_right ha.le (norm_nonneg f))

theorem norm_division_le (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    ‖division a ha f‖ ≤ ‖f‖ := by
  let g := division a ha f
  have equation := DFunLike.congr_fun (one_sub_scaled_mul_division a ha) f
  have hgEq : g - a • backwardShift g = backwardShift f := by
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, g] using equation
  have formula : g = backwardShift f + a • backwardShift g :=
    sub_eq_iff_eq_add.mp hgEq
  change ‖g‖ ≤ ‖f‖
  by_contra h
  have hf : ‖f‖ < ‖g‖ := lt_of_not_ge h
  have hg : 0 < ‖g‖ := (norm_nonneg f).trans_lt hf
  have small1 : ‖backwardShift f‖ < ‖g‖ := (norm_backward_le f).trans_lt hf
  have small2 : ‖a • backwardShift g‖ < ‖g‖ := calc
    _ = ‖a‖ * ‖backwardShift g‖ := norm_smul _ _
    _ ≤ ‖a‖ * ‖g‖ := mul_le_mul_of_nonneg_left (norm_backward_le g) (norm_nonneg _)
    _ < 1 * ‖g‖ := mul_lt_mul_of_pos_right ha hg
    _ = ‖g‖ := one_mul _
  have impossible : ‖g‖ < ‖g‖ := calc
    ‖g‖ = ‖backwardShift f + a • backwardShift g‖ := congrArg (fun x => ‖x‖) formula
    _ ≤ max ‖backwardShift f‖ ‖a • backwardShift g‖ := norm_add_bound _ _
    _ < ‖g‖ := max_lt small1 small2
  exact (lt_irrefl _) impossible

theorem norm_projection_le (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    ‖projection a ha f‖ ≤ ‖f‖ := by
  rw [projection_apply]
  exact (norm_sub_bound _ _).trans
    (max_le le_rfl ((norm_relation_le a ha _).trans (norm_division_le a ha f)))

theorem projection_minimizes_norm (a : K) (ha : ‖a‖ < 1) (f g : Coefficients K) :
    ‖projection a ha f‖ ≤ ‖f + relation a g‖ := by
  have hz : projection a ha (relation a g) = 0 :=
    DFunLike.congr_fun (projection_mul_relation a ha) g
  simpa only [map_add, hz, add_zero] using norm_projection_le a ha (f + relation a g)

theorem quotient_norm_eq_projection_norm (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    sInf (Set.range (fun g => ‖f + relation a g‖)) = ‖projection a ha f‖ := by
  obtain ⟨u, hu⟩ := projection_represents_class a ha f
  apply le_antisymm
  · refine csInf_le ?_ ⟨u, congrArg (fun x => ‖x‖) hu.symm⟩
    exact ⟨0, by rintro _ ⟨g, rfl⟩; exact norm_nonneg _⟩
  · refine le_csInf ?_ ?_
    · exact ⟨‖f + relation a 0‖, ⟨0, rfl⟩⟩
    · rintro _ ⟨g, rfl⟩
      exact projection_minimizes_norm a ha f g


omit [IsUltrametricDist K] in
theorem norm_eq_axes_sup (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) :
    ‖projection a ha f‖ =
      max (⨆ n : ℕ, ‖projection a ha f (n,0)‖)
        (⨆ n : ℕ, ‖projection a ha f (0,n+1)‖) := by
  let g := projection a ha f
  let H : ℕ → ℝ := fun n => ‖g (n,0)‖
  let V : ℕ → ℝ := fun n => ‖g (0,n+1)‖
  change ‖g‖ = max (⨆ n, H n) (⨆ n, V n)
  have hTop : BddAbove (Set.range H) := ⟨‖g‖, by rintro _ ⟨n, rfl⟩; exact coeff_norm_le g _⟩
  have vTop : BddAbove (Set.range V) := ⟨‖g‖, by rintro _ ⟨n, rfl⟩; exact coeff_norm_le g _⟩
  apply le_antisymm
  · have hreal : 0 ≤ max (⨆ n, H n) (⨆ n, V n) :=
      (norm_nonneg (g (0,0))).trans ((le_ciSup hTop 0).trans (le_max_left _ _))
    apply (norm_le_iff g hreal).mpr
    intro i
    by_cases hj : i.2 = 0
    · have e : i = (i.1,0) := Prod.ext rfl hj
      rw [e]
      exact (le_ciSup hTop i.1).trans (le_max_left _ _)
    · by_cases hi : i.1 = 0
      · have e : i = (0,(i.2 - 1)+1) := Prod.ext hi (by omega)
        rw [e]
        exact (le_ciSup vTop (i.2-1)).trans (le_max_right _ _)
      · have z := projection_on_axes a ha f i (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj)
        simpa only [g, z, norm_zero] using hreal
  · exact max_le (ciSup_le (fun n => coeff_norm_le g _)) (ciSup_le (fun n => coeff_norm_le g _))

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- An injective sequence of coefficient indices gives a sequence tending to zero. -/
theorem tendsto_zero_along (f : Coefficients K) {u : ℕ → Index} (hu : Function.Injective u) :
    Tendsto (fun n => f (u n)) atTop (𝓝 0) := by
  have hf : Tendsto (fun i => f i) cofinite (𝓝 0) := by
    rw [← Filter.cocompact_eq_cofinite Index]
    exact f.zero_at_infty'
  simpa only [Nat.cofinite_eq_atTop, Function.comp_def] using hf.comp hu.tendsto_cofinite

/-- The coefficient of T^(-n-1) after replacing U by a/T. -/
noncomputable def negativeLaurentCoeff (a : K) (ha : ‖a‖ < 1) (f : Coefficients K) (n : ℕ) : K :=
  a ^ (n+1) * projection a ha f (0,n+1)

omit [IsUltrametricDist K] in
theorem negativeLaurentCoeff_weighted (a : K) (ha : ‖a‖ < 1) (h0 : a ≠ 0)
    (f : Coefficients K) (n : ℕ) :
    ‖negativeLaurentCoeff a ha f n‖ * (‖a‖ ^ (n+1))⁻¹ =
      ‖projection a ha f (0,n+1)‖ := by
  unfold negativeLaurentCoeff
  have hnorm : ‖a‖ ^ (n+1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h0)
  rw [norm_mul, norm_pow, mul_comm (‖a‖ ^ (n+1)), mul_assoc, mul_inv_cancel₀ hnorm, mul_one]

omit [IsUltrametricDist K] in
theorem negativeLaurentCoeff_weighted_tendsto_zero (a : K) (ha : ‖a‖ < 1) (h0 : a ≠ 0)
    (f : Coefficients K) :
    Tendsto (fun n => ‖negativeLaurentCoeff a ha f n‖ * (‖a‖ ^ (n+1))⁻¹) atTop (𝓝 0) := by
  have hinj : Function.Injective (fun n : ℕ => (0,n+1) : ℕ → Index) := by
    intro n m h
    exact Nat.succ.inj (congrArg Prod.snd h)
  simpa only [negativeLaurentCoeff_weighted a ha h0, norm_zero] using
    (tendsto_zero_along (projection a ha f) hinj).norm

theorem quotient_norm_eq_weighted_sup (a : K) (ha : ‖a‖ < 1) (h0 : a ≠ 0)
    (f : Coefficients K) :
    sInf (Set.range (fun g => ‖f + relation a g‖)) =
      max (⨆ n : ℕ, ‖projection a ha f (n,0)‖)
        (⨆ n : ℕ, ‖negativeLaurentCoeff a ha f n‖ * (‖a‖ ^ (n+1))⁻¹) := by
  simpa only [negativeLaurentCoeff_weighted a ha h0, quotient_norm_eq_projection_norm a ha]
    using norm_eq_axes_sup a ha f


end MathLibrary.NonarchimedeanGeometry.Annulus

