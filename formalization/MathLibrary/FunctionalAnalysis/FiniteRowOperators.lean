import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Data.Real.Sign

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators BoundedContinuousFunction Topology
namespace MathLibrary.FunctionalAnalysis
local notation "Seq" => ℕ →ᵇ ℝ

/-- Real bounded sequences, with the exact supremum norm, form a Banach space.
Math Workspace anchor: h-90fb41b74a3c4a6d 逐行变换的算子范数 -/
theorem boundedRealSequences_complete_and_norm :
    CompleteSpace Seq ∧ ∀ x : Seq, ‖x‖ = ⨆ k : ℕ, |x k| := by
  refine ⟨inferInstance, fun x => ?_⟩
  simp only [BoundedContinuousFunction.norm_eq_iSup_norm, Real.norm_eq_abs]

def finiteRowValue (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (x : Seq) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m j), a j k * x k

def finiteRowBounded (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ x : Seq, ∃ C : ℝ, ∀ j, ‖finiteRowValue m a x j‖ ≤ C

def finiteRowLinear (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (h : finiteRowBounded m a) :
    Seq →ₗ[ℝ] Seq where
  toFun x := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (finiteRowValue m a x)
    (Classical.choose (h x)) (Classical.choose_spec (h x))
  map_add' x y := by
    apply BoundedContinuousFunction.ext
    intro j
    change finiteRowValue m a (x+y) j = finiteRowValue m a x j + finiteRowValue m a y j
    simp only [finiteRowValue, BoundedContinuousFunction.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    apply BoundedContinuousFunction.ext
    intro j
    change finiteRowValue m a (c • x) j = c * finiteRowValue m a x j
    simp only [finiteRowValue, BoundedContinuousFunction.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem finiteRowLinear_apply (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (h : finiteRowBounded m a) (x : Seq) (j : ℕ) :
    finiteRowLinear m a h x j = finiteRowValue m a x j := rfl

theorem finiteRowValue_continuous (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j : ℕ) :
    Continuous (fun x : Seq => finiteRowValue m a x j) := by
  unfold finiteRowValue
  exact continuous_finset_sum _ fun k _ =>
    continuous_const.mul (BoundedContinuousFunction.evalCLM ℝ k).continuous

/-- The graph is the intersection of the closed coordinate equality sets.
Math Workspace anchor: h-90fb41b74a3c4a6d 逐行变换的算子范数 -/
theorem finiteRowLinear_isClosed_graph (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (h : finiteRowBounded m a) :
    IsClosed ((finiteRowLinear m a h).graph : Set (Seq × Seq)) := by
  have he : ((finiteRowLinear m a h).graph : Set (Seq × Seq)) =
      ⋂ j : ℕ, {p : Seq × Seq | p.2 j = finiteRowValue m a p.1 j} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter]
    constructor
    · intro hp j
      exact congrArg (fun x : Seq => x j) hp
    · intro hp
      exact BoundedContinuousFunction.ext fun j => hp j
  rw [he]
  exact isClosed_iInter fun j => isClosed_eq
    ((BoundedContinuousFunction.evalCLM ℝ j).continuous.comp continuous_snd)
    ((finiteRowValue_continuous m a j).comp continuous_fst)

/-- No a priori uniform coefficient bound is needed.
Math Workspace anchor: h-90fb41b74a3c4a6d 逐行变换的算子范数 -/
def finiteRowOperator (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (h : finiteRowBounded m a) :
    Seq →L[ℝ] Seq :=
  ContinuousLinearMap.ofIsClosedGraph (finiteRowLinear_isClosed_graph m a h)

theorem finiteRowOperator_apply (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (h : finiteRowBounded m a) (x : Seq) (j : ℕ) :
    finiteRowOperator m a h x j = finiteRowValue m a x j := rfl

def finiteRowSignWitness (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j : ℕ) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k => if k < m j then Real.sign (a j k) else 0) 1 (fun k => by
      change ‖(if k < m j then Real.sign (a j k) else 0)‖ ≤ 1
      split
      · rcases Real.sign_apply_eq (a j k) with h | h | h <;> rw [h] <;> simp
      · simp)

theorem finiteRowSignWitness_apply (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j k : ℕ) :
    finiteRowSignWitness m a j k = if k < m j then Real.sign (a j k) else 0 := rfl

theorem finiteRowSignWitness_norm_le (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j : ℕ) :
    ‖finiteRowSignWitness m a j‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro k
  rw [finiteRowSignWitness_apply]
  split
  · rcases Real.sign_apply_eq (a j k) with h | h | h <;> rw [h] <;> simp
  · simp

def finiteRowAbsSum (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m j), |a j k|

theorem finiteRowAbsSum_nonneg (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j : ℕ) :
    0 ≤ finiteRowAbsSum m a j := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem finiteRowSignWitness_value (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j : ℕ) :
    finiteRowValue m a (finiteRowSignWitness m a j) j = finiteRowAbsSum m a j := by
  unfold finiteRowValue finiteRowAbsSum
  apply Finset.sum_congr rfl
  intro k hk
  rw [finiteRowSignWitness_apply, if_pos (Finset.mem_range.mp hk)]
  rcases lt_trichotomy (a j k) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, mul_neg, mul_one]
  · rw [h, zero_mul, abs_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]

/-- The actual operator norm bounds all absolute row sums.
Math Workspace anchor: h-90fb41b74a3c4a6d 逐行变换的算子范数 -/
theorem finiteRowAbsSum_le_opNorm (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (h : finiteRowBounded m a) (j : ℕ) :
    finiteRowAbsSum m a j ≤ ‖finiteRowOperator m a h‖ := by
  have hj := (finiteRowOperator m a h (finiteRowSignWitness m a j)).norm_coe_le_norm j
  rw [finiteRowOperator_apply, finiteRowSignWitness_value, Real.norm_eq_abs,
    abs_of_nonneg (finiteRowAbsSum_nonneg m a j)] at hj
  exact hj.trans ((finiteRowOperator m a h).unit_le_opNorm (finiteRowSignWitness m a j) (finiteRowSignWitness_norm_le m a j))

theorem finiteRowValue_le (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (x : Seq) (j : ℕ) :
    ‖finiteRowValue m a x j‖ ≤ finiteRowAbsSum m a j * ‖x‖ := by
  unfold finiteRowValue finiteRowAbsSum
  calc
    _ ≤ ∑ k ∈ Finset.range (m j), ‖a j k * x k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (m j), |a j k| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Real.norm_eq_abs (a j k)]
      exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm k) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Exact operator norm and finite supremum.
Math Workspace anchor: h-90fb41b74a3c4a6d 逐行变换的算子范数 -/
theorem finiteRowOperator_norm (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (h : finiteRowBounded m a) :
    BddAbove (Set.range (finiteRowAbsSum m a)) ∧
      ‖finiteRowOperator m a h‖ = ⨆ j : ℕ, finiteRowAbsSum m a j := by
  have hb : BddAbove (Set.range (finiteRowAbsSum m a)) :=
    ⟨‖finiteRowOperator m a h‖, by
      rintro y ⟨j, rfl⟩
      exact finiteRowAbsSum_le_opNorm m a h j⟩
  have hnonneg : 0 ≤ ⨆ j : ℕ, finiteRowAbsSum m a j :=
    (finiteRowAbsSum_nonneg m a 0).trans (le_ciSup hb 0)
  refine ⟨hb, le_antisymm ?_ (ciSup_le (finiteRowAbsSum_le_opNorm m a h))⟩
  apply (finiteRowOperator m a h).opNorm_le_bound hnonneg
  intro x
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hnonneg (norm_nonneg x))).mpr
  intro j
  rw [finiteRowOperator_apply]
  exact (finiteRowValue_le m a x j).trans
    (mul_le_mul_of_nonneg_right (le_ciSup hb j) (norm_nonneg x))

end MathLibrary.FunctionalAnalysis
