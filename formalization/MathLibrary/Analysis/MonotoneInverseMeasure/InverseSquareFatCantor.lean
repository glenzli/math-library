import MathLibrary.Analysis.MonotoneInverseMeasure.InverseSquareCantorStages

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem inverseSquareStageWidth_mul_two_pow (n : ℕ) :
    (2 : ℝ) ^ n * inverseSquareStageWidth n = inverseSquareRemainingLength n := by
  induction n with
  | zero => simp [inverseSquareStageWidth, inverseSquareRemainingLength]
  | succ n ih =>
    calc
      (2 : ℝ) ^ (n + 1) * inverseSquareStageWidth (n + 1) =
          ((2 : ℝ) ^ n * inverseSquareStageWidth n) * (1 - inverseSquareMiddleRemovalRatio (n + 1)) := by
        rw [pow_succ, inverseSquareStageWidth]
        ring
      _ = inverseSquareRemainingLength (n + 1) := by
        rw [ih]
        exact (Finset.prod_range_succ _ _).symm

theorem volume_inverseSquareRetainedStage (n : ℕ) :
    volume (inverseSquareRetainedStage n) = ENNReal.ofReal (inverseSquareRemainingLength n) := by
  classical
  have hCell (p : Fin n → Bool) :
      volume (inverseSquareStageCell n p) = ENNReal.ofReal (inverseSquareStageWidth n) := by
    rw [inverseSquareStageCell, Real.volume_Icc, add_sub_cancel_left]
  calc
    volume (inverseSquareRetainedStage n) = ∑' p, volume (inverseSquareStageCell n p) :=
      measure_iUnion (pairwise_disjoint_inverseSquareStageCells n) (fun _ => measurableSet_Icc)
    _ = (2 ^ n : ℕ) • ENNReal.ofReal (inverseSquareStageWidth n) := by
      simp only [hCell, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
    _ = ENNReal.ofReal (inverseSquareRemainingLength n) := by
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        Nat.cast_pow, Nat.cast_ofNat, inverseSquareStageWidth_mul_two_pow]

/-- Math Workspace anchor: h-2b0b467f724f1a29
-/
theorem volume_inverseSquareRetainedStage_formula (n : ℕ) :
    volume (inverseSquareRetainedStage n) = ENNReal.ofReal (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) := by
  rw [volume_inverseSquareRetainedStage, inverseSquareRemainingLength_formula]

theorem tendsto_inverseSquareStageWidth : Tendsto inverseSquareStageWidth atTop (𝓝 0) := by
  have hGeo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hWidth (n : ℕ) : inverseSquareStageWidth n = inverseSquareRemainingLength n * (1 / 2 : ℝ) ^ n := by
    rw [← inverseSquareStageWidth_mul_two_pow n, div_pow, one_pow]
    field_simp
  simpa only [mul_zero] using (tendsto_inverseSquareRemainingLength.mul hGeo).congr (fun n => (hWidth n).symm)

/-- The closed set obtained by iterating the specified open middle deletions. -/
noncomputable def inverseSquareFatCantor : Set ℝ := ⋂ n, inverseSquareRetainedStage n

theorem isClosed_inverseSquareFatCantor : IsClosed inverseSquareFatCantor :=
  isClosed_iInter isClosed_inverseSquareRetainedStage

theorem inverseSquareFatCantor_subset_unitInterval : inverseSquareFatCantor ⊆ Icc (0 : ℝ) 1 := by
  rw [← inverseSquareRetainedStage_zero]
  exact iInter_subset _ 0

theorem volume_inverseSquareFatCantor : volume inverseSquareFatCantor = ENNReal.ofReal (1 / 2 : ℝ) :=
  volume_iInter_eq_half_of_inverseSquareRemainingLength isClosed_inverseSquareRetainedStage
    antitone_inverseSquareRetainedStage volume_inverseSquareRetainedStage

theorem interior_inverseSquareFatCantor : interior inverseSquareFatCantor = ∅ := by
  refine Subset.antisymm ?_ (empty_subset _)
  intro x hx
  exfalso
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hSmall := (tendsto_order.1 tendsto_inverseSquareStageWidth).2 ε hε
  obtain ⟨n, hn⟩ := hSmall.exists
  have hxAll : x ∈ ⋂ n, inverseSquareRetainedStage n := interior_subset hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (mem_iInter.mp hxAll n)
  let y := inverseSquareStageLeft n p + inverseSquareStageWidth n / 2
  have hWidth := inverseSquareStageWidth_pos n
  have hyCell : y ∈ inverseSquareStageCell n p := by
    constructor <;> dsimp [y] <;> linarith
  have hyDist : dist y x < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hp.2, hyCell.1], by linarith [hp.1, hyCell.2]⟩
  have hyAll : y ∈ ⋂ n, inverseSquareRetainedStage n := hBall hyDist
  obtain ⟨u, hu⟩ := mem_iUnion.mp (mem_iInter.mp hyAll (n + 1))
  have hPrefix : Fin.init u = p := by
    by_contra h
    have hDisj := pairwise_disjoint_inverseSquareStageCells n h
    exact Set.disjoint_left.mp hDisj (inverseSquareStageCell_parent_subset n u hu) hyCell
  have huChild : y ∈ inverseSquareStageCell (n + 1) (Fin.snoc p (u (Fin.last n))) := by
    rwa [← hPrefix, Fin.snoc_init_self]
  have hyChildren : y ∈ inverseSquareStageCell (n + 1) (Fin.snoc p false) ∪
      inverseSquareStageCell (n + 1) (Fin.snoc p true) := by
    rw [mem_union]
    rcases Bool.eq_false_or_eq_true (u (Fin.last n)) with hTrue | hFalse
    · right
      rwa [← hTrue]
    · left
      rwa [← hFalse]
  rw [inverseSquareStageCell_middleRemoval] at hyChildren
  have hHalf := inverseSquareStageWidth_succ_lt_half n
  exact hyChildren.2 ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩

end MathLibrary.Analysis
