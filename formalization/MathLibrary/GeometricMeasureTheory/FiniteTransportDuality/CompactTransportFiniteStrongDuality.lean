import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite partial transport strong duality -/

open Set
open scoped BigOperators Pointwise

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A nonnegative partial plan with the given row and column capacities. -/
def FinitePartialTransportFeasible (a : I → ℝ) (b : J → ℝ) (z : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ z i j) ∧ (∀ i, ∑ j, z i j ≤ a i) ∧ (∀ j, ∑ i, z i j ≤ b j)

/-- The saving obtained by a partial plan. -/
def finitePartialTransportReward (w z : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * z i j

/-- Nonnegative prices that cover the saving of every possible pair. -/
def FinitePartialTransportPriceFeasible (w : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ ∀ i j, w i j ≤ u i + v j

def finitePartialTransportPriceCost (a : I → ℝ) (b : J → ℝ) (u : I → ℝ) (v : J → ℝ) : ℝ :=
  (∑ i, a i * u i) + ∑ j, b j * v j

private def rowTotal (z : I → J → ℝ) (i : I) : ℝ := ∑ j, z i j

private def columnTotal (z : I → J → ℝ) (j : J) : ℝ := ∑ i, z i j

private theorem reward_of_prices (z : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) :
    finitePartialTransportReward (fun i j => u i + v j) z =
      (∑ i, rowTotal z i * u i) + ∑ j, columnTotal z j * v j := by
  unfold finitePartialTransportReward
  simp only [add_mul, Finset.sum_add_distrib]
  have hCol : (∑ i, ∑ j, v j * z i j) = ∑ j, columnTotal z j * v j := by
    rw [Finset.sum_comm]
    simp only [columnTotal, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hCol]
  congr 1
  simp only [rowTotal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Every feasible pair of prices bounds the saving of every feasible matrix. -/
theorem finite_partial_transport_weak_duality {a : I → ℝ} {b : J → ℝ}
    {w z : I → J → ℝ} {u : I → ℝ} {v : J → ℝ}
    (hz : FinitePartialTransportFeasible a b z) (huv : FinitePartialTransportPriceFeasible w u v) :
    finitePartialTransportReward w z ≤ finitePartialTransportPriceCost a b u v := by
  calc
    _ ≤ finitePartialTransportReward (fun i j => u i + v j) z := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (huv.2.2 i j) (hz.1 i j)
    _ = _ := reward_of_prices z u v
    _ ≤ _ := add_le_add
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz.2.1 i) (huv.1 i))
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hz.2.2 j) (huv.2.1 j))

private def capacityBox (a : I → ℝ) : Set (I → J → ℝ) :=
  univ.pi fun i => univ.pi fun _ => Icc 0 (a i)

omit [Fintype I] [Fintype J] in
private theorem mem_capacityBox_iff {a : I → ℝ} {z : I → J → ℝ} :
    z ∈ capacityBox a ↔ ∀ i j, z i j ∈ Icc 0 (a i) := by
  simp only [capacityBox, Set.mem_pi, Set.mem_univ, true_implies]

omit [Fintype I] [Fintype J] in
private theorem capacityBox_compact (a : I → ℝ) : IsCompact (capacityBox (J := J) a) := by
  have hInner (i : I) : IsCompact ((univ : Set J).pi fun _ => Icc 0 (a i)) := by
    simpa [Set.pi] using (isCompact_pi_infinite (fun _ : J => isCompact_Icc) :
      IsCompact {z : J → ℝ | ∀ j, z j ∈ Icc 0 (a i)})
  simpa [capacityBox, Set.pi] using isCompact_pi_infinite hInner

omit [Fintype I] [Fintype J] in
private theorem capacityBox_convex (a : I → ℝ) : Convex ℝ (capacityBox (J := J) a) :=
  convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _

private theorem zero_plan_feasible {a : I → ℝ} {b : J → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    FinitePartialTransportFeasible a b (0 : I → J → ℝ) := by
  exact ⟨fun _ _ => le_rfl, by simpa using ha, by simpa using hb⟩

private theorem feasible_mem_capacityBox {a : I → ℝ} {b : J → ℝ} {z : I → J → ℝ}
    (hz : FinitePartialTransportFeasible a b z) : z ∈ capacityBox a := by
  refine mem_capacityBox_iff.mpr fun i j => ⟨hz.1 i j, ?_⟩
  exact (Finset.single_le_sum (fun j _ => hz.1 i j) (Finset.mem_univ j)).trans (hz.2.1 i)

private theorem finite_partial_transport_feasible_closed (a : I → ℝ) (b : J → ℝ) :
    IsClosed {z | FinitePartialTransportFeasible a b z} := by
  have hEval (i : I) (j : J) : Continuous (fun z : I → J → ℝ => z i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hNonneg : IsClosed {z : I → J → ℝ | ∀ i j, 0 ≤ z i j} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (hEval i j)
  have hRows : IsClosed {z : I → J → ℝ | ∀ i, rowTotal z i ≤ a i} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_finset_sum _ fun j _ => hEval i j) continuous_const
  have hColumns : IsClosed {z : I → J → ℝ | ∀ j, columnTotal z j ≤ b j} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun j => isClosed_le
      (continuous_finset_sum _ fun i _ => hEval i j) continuous_const
  exact hNonneg.inter (hRows.inter hColumns)

/-- The feasible matrices attain their largest saving, including empty index types. -/
theorem exists_finite_partial_transport_primal_max (a : I → ℝ) (b : J → ℝ) (w : I → J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ∃ z : I → J → ℝ, FinitePartialTransportFeasible a b z ∧
      ∀ z', FinitePartialTransportFeasible a b z' →
        finitePartialTransportReward w z' ≤ finitePartialTransportReward w z := by
  have hCompact := (capacityBox_compact a).of_isClosed_subset
    (finite_partial_transport_feasible_closed a b) (fun _ hz => feasible_mem_capacityBox hz)
  have hContinuous : Continuous (finitePartialTransportReward w) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  obtain ⟨z, hz, hMax⟩ := hCompact.exists_isMaxOn ⟨0, zero_plan_feasible ha hb⟩ hContinuous.continuousOn
  exact ⟨z, hz, isMaxOn_iff.mp hMax⟩

private abbrev CapacityObjective (I J : Type*) := (I → ℝ) × (J → ℝ) × ℝ

private def transportLinearMap (w : I → J → ℝ) : (I → J → ℝ) →ₗ[ℝ] CapacityObjective I J where
  toFun z := (rowTotal z, columnTotal z, finitePartialTransportReward w z)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      exact Finset.sum_add_distrib
    · funext j
      exact Finset.sum_add_distrib
    · change finitePartialTransportReward w (x + y) =
        finitePartialTransportReward w x + finitePartialTransportReward w y
      simp only [finitePartialTransportReward, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      change (∑ j, r * x i j) = r * ∑ j, x i j
      exact (Finset.mul_sum ..).symm
    · funext j
      change (∑ i, r * x i j) = r * ∑ i, x i j
      exact (Finset.mul_sum ..).symm
    · change (∑ i, ∑ j, w i j * (r * x i j)) = r * ∑ i, ∑ j, w i j * x i j
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private def capacitySlack : Set (CapacityObjective I J) :=
  (univ.pi fun _ => Ici (0 : ℝ)) ×ˢ ((univ.pi fun _ => Ici (0 : ℝ)) ×ˢ Iic (0 : ℝ))

omit [Fintype I] [Fintype J] in
private theorem mem_capacitySlack_iff (p : CapacityObjective I J) :
    p ∈ capacitySlack ↔ (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2.1 j) ∧ p.2.2 ≤ 0 := by
  simp only [capacitySlack, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ici, Set.mem_Iic]

omit [Fintype I] [Fintype J] in
private theorem capacitySlack_closed : IsClosed (capacitySlack (I := I) (J := J)) :=
  (isClosed_set_pi fun _ _ => isClosed_Ici).prod
    ((isClosed_set_pi fun _ _ => isClosed_Ici).prod isClosed_Iic)

omit [Fintype I] [Fintype J] in
private theorem capacitySlack_convex : Convex ℝ (capacitySlack (I := I) (J := J)) :=
  (convex_pi fun _ _ => convex_Ici _).prod ((convex_pi fun _ _ => convex_Ici _).prod (convex_Iic _))

private def rowBasis (i : I) : CapacityObjective I J := by
  classical
  exact (Pi.single i 1, 0, 0)

private def columnBasis (j : J) : CapacityObjective I J := by
  classical
  exact (0, Pi.single j 1, 0)

private def lastBasis : CapacityObjective I J := (0, 0, 1)

private theorem capacity_objective_expand (p : CapacityObjective I J) :
    p = (∑ i, p.1 i • rowBasis (J := J) i) + (∑ j, p.2.1 j • columnBasis (I := I) j) +
      p.2.2 • lastBasis := by
  classical
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [Prod.fst_sum, rowBasis, columnBasis, lastBasis, Pi.single_apply, Finset.sum_apply, mul_ite]
  · funext j
    simp [Prod.fst_sum, Prod.snd_sum, rowBasis, columnBasis, lastBasis, Pi.single_apply, Finset.sum_apply,
      mul_ite]
  · simp [Prod.snd_sum, rowBasis, columnBasis, lastBasis]

omit [Fintype I] [Fintype J] in
private theorem rowBasis_mem_capacitySlack (i : I) : rowBasis (J := J) i ∈ capacitySlack := by
  classical
  refine (mem_capacitySlack_iff _).mpr ⟨?_, by simp [rowBasis], by simp [rowBasis]⟩
  intro k
  by_cases h : k = i <;> simp [rowBasis, h]

omit [Fintype I] [Fintype J] in
private theorem columnBasis_mem_capacitySlack (j : J) :
    columnBasis (I := I) j ∈ capacitySlack := by
  classical
  refine (mem_capacitySlack_iff _).mpr ⟨by simp [columnBasis], ?_, by simp [columnBasis]⟩
  intro k
  by_cases h : k = j <;> simp [columnBasis, h]

private theorem reward_after_prices (z w : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) :
    finitePartialTransportReward (fun i j => w i j - u i - v j) z =
      finitePartialTransportReward w z -
        ((∑ i, rowTotal z i * u i) + ∑ j, columnTotal z j * v j) := by
  rw [← reward_of_prices]
  simp only [finitePartialTransportReward, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

private theorem exists_box_prices (a : I → ℝ) (b : J → ℝ) (w : I → J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {W ε : ℝ}
    (hUpper : ∀ z, FinitePartialTransportFeasible a b z → finitePartialTransportReward w z ≤ W)
    (hε : 0 < ε) :
    ∃ (u : I → ℝ) (v : J → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
      ∀ z ∈ capacityBox a,
        finitePartialTransportPriceCost a b u v +
          finitePartialTransportReward (fun i j => w i j - u i - v j) z < W + ε := by
  let A := transportLinearMap w
  let P : Set (CapacityObjective I J) := (A '' capacityBox a) + capacitySlack
  have hConvex : Convex ℝ P := ((capacityBox_convex a).linear_image A).add capacitySlack_convex
  have hClosed : IsClosed P := capacitySlack_closed.add_left_of_isCompact
    ((capacityBox_compact a).image A.continuous_of_finiteDimensional)
  have hZero : FinitePartialTransportFeasible a b (0 : I → J → ℝ) := zero_plan_feasible ha hb
  have hZeroImage : 0 ∈ A '' capacityBox a := ⟨0, feasible_mem_capacityBox hZero, A.map_zero⟩
  have hAbove : (a, b, W + ε) ∉ P := by
    rintro ⟨_, ⟨z, hz, rfl⟩, q, hq, hEq⟩
    have hSlack := (mem_capacitySlack_iff q).mp hq
    have hRow (i : I) : rowTotal z i ≤ a i := by
      have h : rowTotal z i + q.1 i = a i :=
        congrArg (fun r : CapacityObjective I J => r.1 i) hEq
      exact (le_add_of_nonneg_right (hSlack.1 i)).trans_eq h
    have hColumn (j : J) : columnTotal z j ≤ b j := by
      have h : columnTotal z j + q.2.1 j = b j :=
        congrArg (fun r : CapacityObjective I J => r.2.1 j) hEq
      exact (le_add_of_nonneg_right (hSlack.2.1 j)).trans_eq h
    have hReward : finitePartialTransportReward w z + q.2.2 = W + ε :=
      congrArg (fun r : CapacityObjective I J => r.2.2) hEq
    have hFeas : FinitePartialTransportFeasible a b z :=
      ⟨fun i j => ((mem_capacityBox_iff.mp hz) i j).1, hRow, hColumn⟩
    linarith [hUpper z hFeas, hSlack.2.2]
  obtain ⟨f, t, hSep, hOut⟩ := geometric_hahn_banach_closed_point hConvex hClosed hAbove
  have hSlackNonpos (q : CapacityObjective I J) (hq : q ∈ capacitySlack) : f q ≤ 0 := by
    by_contra! hqpos
    let c := (|t| + 1) / f q
    have hc : 0 ≤ c := div_nonneg (by positivity) hqpos.le
    have hq' := (mem_capacitySlack_iff q).mp hq
    have hScale : c • q ∈ capacitySlack := (mem_capacitySlack_iff _).mpr
      ⟨fun i => mul_nonneg hc (hq'.1 i), fun j => mul_nonneg hc (hq'.2.1 j),
        mul_nonpos_of_nonneg_of_nonpos hc hq'.2.2⟩
    have hMem : c • q ∈ P := ⟨0, hZeroImage, c • q, hScale, zero_add _⟩
    have h := hSep _ hMem
    have hcEval : c * f q = |t| + 1 := div_mul_cancel₀ _ hqpos.ne'
    rw [map_smul, smul_eq_mul, hcEval] at h
    linarith [le_abs_self t]
  have hLastPos : 0 < f (lastBasis : CapacityObjective I J) := by
    have hSlack : (a, b, 0) ∈ capacitySlack := (mem_capacitySlack_iff _).mpr ⟨ha, hb, le_rfl⟩
    have hMem : (a, b, 0) ∈ P := ⟨0, hZeroImage, (a, b, 0), hSlack, zero_add _⟩
    have hW : 0 ≤ W := by simpa [finitePartialTransportReward] using hUpper _ hZero
    have h := (hSep _ hMem).trans hOut
    have hPoint : (a, b, W + ε) = (a, b, 0) + (W + ε) •
        (lastBasis : CapacityObjective I J) := by
      simp [lastBasis]
    rw [hPoint, map_add, map_smul, smul_eq_mul] at h
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (add_nonneg hW hε.le) hn]
  let g : StrongDual ℝ (CapacityObjective I J) := (f lastBasis)⁻¹ • f
  have hNorm : g lastBasis = 1 := inv_mul_cancel₀ hLastPos.ne'
  let u (i : I) : ℝ := -g (rowBasis i)
  let v (j : J) : ℝ := -g (columnBasis j)
  have hu (i : I) : 0 ≤ u i :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hLastPos.le)
      (hSlackNonpos _ (rowBasis_mem_capacitySlack i)))
  have hv (j : J) : 0 ≤ v j :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hLastPos.le)
      (hSlackNonpos _ (columnBasis_mem_capacitySlack j)))
  have hEval (p : CapacityObjective I J) :
      g p = p.2.2 - (∑ i, p.1 i * u i) - ∑ j, p.2.1 j * v j := by
    have h := congrArg (fun x => g x) (capacity_objective_expand p)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hNorm, mul_one] at h
    rw [h]
    simp only [u, v, mul_neg, Finset.sum_neg_distrib]
    ring
  refine ⟨u, v, hu, hv, fun z hz => ?_⟩
  have hMem : A z ∈ P := ⟨A z, ⟨z, hz, rfl⟩, 0, (mem_capacitySlack_iff _).mpr
    ⟨fun _ => le_rfl, fun _ => le_rfl, le_rfl⟩, add_zero _⟩
  have h : g (A z) < g (a, b, W + ε) :=
    mul_lt_mul_of_pos_left ((hSep _ hMem).trans hOut) (inv_pos.mpr hLastPos)
  rw [hEval (A z), hEval (a, b, W + ε)] at h
  change finitePartialTransportReward w z - (∑ i, rowTotal z i * u i) -
    (∑ j, columnTotal z j * v j) < W + ε - (∑ i, a i * u i) - ∑ j, b j * v j at h
  rw [finitePartialTransportPriceCost, reward_after_prices]
  linarith

/-- Above any upper bound on the primal saving, an arbitrarily small price slack suffices.
The row correction makes every individual price constraint hold. -/
theorem exists_finite_partial_transport_prices_below_add (a : I → ℝ) (b : J → ℝ)
    (w : I → J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {W ε : ℝ}
    (hUpper : ∀ z, FinitePartialTransportFeasible a b z → finitePartialTransportReward w z ≤ W)
    (hε : 0 < ε) :
    ∃ (u : I → ℝ) (v : J → ℝ), FinitePartialTransportPriceFeasible w u v ∧
      finitePartialTransportPriceCost a b u v < W + ε := by
  obtain ⟨u, v, hu, hv, hBox⟩ := exists_box_prices a b w ha hb hUpper hε
  let e (i : I) (j : J) := max 0 (w i j - u i - v j)
  let u' (i : I) := u i + ∑ j, e i j
  let z (i : I) (j : J) := if 0 < w i j - u i - v j then a i else 0
  have he (i : I) (j : J) : 0 ≤ e i j := le_max_left _ _
  have hz : z ∈ capacityBox a := by
    refine mem_capacityBox_iff.mpr fun i j => ?_
    by_cases h : 0 < w i j - u i - v j
    · rw [show z i j = a i from if_pos h]
      exact ⟨ha i, le_rfl⟩
    · rw [show z i j = 0 from if_neg h]
      exact ⟨le_rfl, ha i⟩
  have hu' (i : I) : 0 ≤ u' i := add_nonneg (hu i) (Finset.sum_nonneg fun j _ => he i j)
  have hCover (i : I) (j : J) : w i j ≤ u' i + v j := by
    have hSingle : e i j ≤ ∑ k, e i k :=
      Finset.single_le_sum (fun k _ => he i k) (Finset.mem_univ j)
    have hDeficit : w i j - u i - v j ≤ e i j := le_max_right _ _
    dsimp only [u']
    linarith
  have hSelected :
      finitePartialTransportReward (fun i j => w i j - u i - v j) z = ∑ i, a i * ∑ j, e i j := by
    simp only [finitePartialTransportReward, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 < w i j - u i - v j
    · rw [show z i j = a i from if_pos h, show e i j = w i j - u i - v j from max_eq_right h.le,
        mul_comm]
    · rw [show z i j = 0 from if_neg h, show e i j = 0 from max_eq_left (le_of_not_gt h)]
      simp only [mul_zero]
  have hCost : finitePartialTransportPriceCost a b u' v =
      finitePartialTransportPriceCost a b u v +
        finitePartialTransportReward (fun i j => w i j - u i - v j) z := by
    rw [hSelected]
    simp only [finitePartialTransportPriceCost, u', mul_add, Finset.sum_add_distrib]
    ring
  refine ⟨u', v, ⟨hu', hv, hCover⟩, ?_⟩
  rw [hCost]
  exact hBox z hz

omit [Fintype I] [Fintype J] in
/-- When each saving is at most two, clipping both prices at two preserves feasibility. -/
theorem finite_partial_transport_clip_prices {w : I → J → ℝ} {u : I → ℝ} {v : J → ℝ}
    (hw : ∀ i j, w i j ≤ 2) (h : FinitePartialTransportPriceFeasible w u v) :
    FinitePartialTransportPriceFeasible w (fun i => min 2 (u i)) (fun j => min 2 (v j)) := by
  refine ⟨fun i => le_min (by norm_num) (h.1 i), fun j => le_min (by norm_num) (h.2.1 j), ?_⟩
  intro i j
  change w i j ≤ min 2 (u i) + min 2 (v j)
  by_cases hu : u i ≤ 2
  · by_cases hv : v j ≤ 2
    · simpa only [min_eq_right hu, min_eq_right hv] using h.2.2 i j
    · rw [min_eq_right hu, min_eq_left (le_of_not_ge hv)]
      linarith [hw i j, h.1 i]
  · rw [min_eq_left (le_of_not_ge hu)]
    have hNonneg : 0 ≤ min 2 (v j) := le_min (by norm_num) (h.2.1 j)
    linarith [hw i j]

private theorem clipped_price_cost_le {a : I → ℝ} {b : J → ℝ} (u : I → ℝ) (v : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    finitePartialTransportPriceCost a b (fun i => min 2 (u i)) (fun j => min 2 (v j)) ≤
      finitePartialTransportPriceCost a b u v :=
  add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (ha i))
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hb j))

private theorem compact_price_cube (K : Type*) :
    IsCompact ((univ : Set K).pi fun _ => Icc (0 : ℝ) 2) := by
  simpa [Set.pi] using (isCompact_pi_infinite (fun _ : K => isCompact_Icc) :
    IsCompact {p : K → ℝ | ∀ i, p i ∈ Icc (0 : ℝ) 2})

/-- The clipped feasible set is compact, and clipping cannot increase the price cost.
It therefore contains a global minimizer over all nonnegative feasible prices. -/
theorem exists_bounded_min_finite_partial_transport_prices (a : I → ℝ) (b : J → ℝ) (w : I → J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hw : ∀ i j, w i j ≤ 2) :
    ∃ (u : I → ℝ) (v : J → ℝ), FinitePartialTransportPriceFeasible w u v ∧
      (∀ i, u i ≤ 2) ∧ (∀ j, v j ≤ 2) ∧
      ∀ u' v', FinitePartialTransportPriceFeasible w u' v' →
        finitePartialTransportPriceCost a b u v ≤ finitePartialTransportPriceCost a b u' v' := by
  let C := ((univ : Set I).pi fun _ => Icc (0 : ℝ) 2) ×ˢ
    ((univ : Set J).pi fun _ => Icc (0 : ℝ) 2)
  let D : Set ((I → ℝ) × (J → ℝ)) := {p | ∀ i j, w i j ≤ p.1 i + p.2 j}
  let S := C ∩ D
  have hD : IsClosed D := by
    simp only [D, setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_apply i).comp continuous_fst).add ((continuous_apply j).comp continuous_snd))
  have hC : IsCompact C := (compact_price_cube I).prod (compact_price_cube J)
  have hS : IsCompact S := hC.inter_right hD
  have hMem (p : (I → ℝ) × (J → ℝ)) :
      p ∈ S ↔ FinitePartialTransportPriceFeasible w p.1 p.2 ∧
        (∀ i, p.1 i ≤ 2) ∧ ∀ j, p.2 j ≤ 2 := by
    simp only [S, C, D, mem_inter_iff, mem_prod, mem_pi, mem_univ, true_implies, mem_Icc,
      mem_setOf_eq, FinitePartialTransportPriceFeasible]
    constructor
    · rintro ⟨⟨hU, hV⟩, hW⟩
      exact ⟨⟨fun i => (hU i).1, fun j => (hV j).1, hW⟩, fun i => (hU i).2, fun j => (hV j).2⟩
    · rintro ⟨⟨hU, hV, hW⟩, hU', hV'⟩
      exact ⟨⟨fun i => ⟨hU i, hU' i⟩, fun j => ⟨hV j, hV' j⟩⟩, hW⟩
  have hNonempty : S.Nonempty := by
    refine ⟨(fun _ => 2, fun _ => 2), (hMem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro _
      norm_num
    · intro _
      norm_num
    · intro i j
      exact (hw i j).trans (by norm_num)
    · intro _
      exact le_rfl
    · intro _
      exact le_rfl
  have hContinuous : Continuous (fun p : (I → ℝ) × (J → ℝ) =>
      finitePartialTransportPriceCost a b p.1 p.2) :=
    (continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
      (continuous_finset_sum _ fun j _ => continuous_const.mul ((continuous_apply j).comp continuous_snd))
  obtain ⟨p, hp, hMin⟩ := hS.exists_isMinOn hNonempty hContinuous.continuousOn
  obtain ⟨hFeasible, hU, hV⟩ := (hMem p).mp hp
  refine ⟨p.1, p.2, hFeasible, hU, hV, fun u v h => ?_⟩
  have hClip : ((fun i => min 2 (u i)), (fun j => min 2 (v j))) ∈ S :=
    (hMem _).mpr ⟨finite_partial_transport_clip_prices hw h, fun _ => min_le_left _ _,
      fun _ => min_le_left _ _⟩
  have hLe := isMinOn_iff.mp hMin _ hClip
  exact hLe.trans (clipped_price_cost_le u v ha hb)

/-- The finite primal maximum and dual minimum are attained and equal.
The weights need only be bounded above by two, as with the gains `2 - λ d`.

Math Workspace anchor: h-3489bccd1bbf2f8a
-/
theorem exists_finite_partial_transport_strong_duality
    (a : I → ℝ) (b : J → ℝ) (w : I → J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hw : ∀ i j, w i j ≤ 2) :
    ∃ (z : I → J → ℝ) (u : I → ℝ) (v : J → ℝ),
      FinitePartialTransportFeasible a b z ∧ FinitePartialTransportPriceFeasible w u v ∧
      (∀ i, u i ≤ 2) ∧ (∀ j, v j ≤ 2) ∧
      (∀ z', FinitePartialTransportFeasible a b z' →
        finitePartialTransportReward w z' ≤ finitePartialTransportReward w z) ∧
      (∀ u' v', FinitePartialTransportPriceFeasible w u' v' →
        finitePartialTransportPriceCost a b u v ≤ finitePartialTransportPriceCost a b u' v') ∧
      finitePartialTransportReward w z = finitePartialTransportPriceCost a b u v := by
  obtain ⟨z, hz, hMax⟩ := exists_finite_partial_transport_primal_max a b w ha hb
  obtain ⟨u, v, huv, hu, hv, hMin⟩ := exists_bounded_min_finite_partial_transport_prices a b w ha hb hw
  refine ⟨z, u, v, hz, huv, hu, hv, hMax, hMin, ?_⟩
  refine le_antisymm (finite_partial_transport_weak_duality hz huv)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨u', v', h', hCost⟩ := exists_finite_partial_transport_prices_below_add a b w ha hb hMax hε
  exact (hMin u' v' h').trans hCost.le

end MathLibrary.GeometricMeasureTheory
