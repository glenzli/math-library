import MathLibrary.FunctionalAnalysis.ControlledExtensions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Nearest points and orthogonal projections

In a Hilbert space the residual from a nearest point is orthogonal to the
subspace. The chapter compares this with nearest points in the maximum norm and
with examples where a finite-support restriction prevents attainment.
-/

open Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MathLibrary.FunctionalAnalysis

/-- A nearest point belongs to the set and attains its distance from `x`.

Math Workspace anchor: h-1e58fb47a2eb1b49
-/
def NormNearestPoint {E : Type*} [NormedAddCommGroup E] (x : E) (S : Set E) (m : E) : Prop :=
  m ∈ S ∧ ‖x - m‖ = Metric.infDist x S

section NestedProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {M N : Submodule ℝ H} [M.HasOrthogonalProjection]

private theorem infDist_eq_norm_sub_starProjection (x : H) :
    Metric.infDist x (M : Set H) = ‖x - M.starProjection x‖ := by
  rw [Metric.infDist_eq_iInf]
  simpa only [dist_eq_norm] using (Submodule.starProjection_minimal (U := M) x).symm

variable [N.HasOrthogonalProjection]

/-- In either order, the two nested projections compose to the smaller one.

Math Workspace anchor: h-0cb063f3cb2d5cb7
-/
theorem nestedStarProjection_comp (hMN : M ≤ N) :
    M.starProjection.comp N.starProjection = M.starProjection ∧
      N.starProjection.comp M.starProjection = M.starProjection := by
  refine ⟨Submodule.starProjection_comp_starProjection_of_le hMN, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  exact (N.starProjection_eq_self_iff).mpr (hMN (M.starProjection_apply_mem x))

/-- The two residuals from successive nested projections are orthogonal.

Math Workspace anchor: h-c87c9f4d9eb20cb8
-/
theorem nestedStarProjection_distance_sq (hMN : M ≤ N) (x : H) :
    Metric.infDist x (M : Set H) ^ 2 =
      Metric.infDist x (N : Set H) ^ 2 + Metric.infDist (N.starProjection x) (M : Set H) ^ 2 := by
  have hcomp : M.starProjection (N.starProjection x) = M.starProjection x :=
    DFunLike.congr_fun (nestedStarProjection_comp hMN).1 x
  have hresidual : N.starProjection x - M.starProjection x ∈ N :=
    N.sub_mem (N.starProjection_apply_mem x) (hMN (M.starProjection_apply_mem x))
  have hinner := N.starProjection_inner_eq_zero x _ hresidual
  rw [infDist_eq_norm_sub_starProjection (M := M), infDist_eq_norm_sub_starProjection (M := N),
    infDist_eq_norm_sub_starProjection (M := M), hcomp]
  have hsum : x - N.starProjection x + (N.starProjection x - M.starProjection x) =
      x - M.starProjection x := by abel
  rw [← hsum]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner

end NestedProjections

section EuclideanThree

/-- The normal vector of the coordinate-sum-zero plane in Euclidean three-space. -/
noncomputable def coordinateSumNormal : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1

/-- The plane of coordinate sum zero, represented as the orthogonal complement of the normal line. -/
noncomputable def coordinateSumZeroPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ℝ ∙ coordinateSumNormal)ᗮ

theorem coordinateSumNormal_inner (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪coordinateSumNormal, x⟫ = x 0 + x 1 + x 2 := by
  change (∑ i, x i * (star coordinateSumNormal.ofLp) i) = _
  simp [coordinateSumNormal, Fin.sum_univ_three]

theorem coordinateSumNormal_norm : ‖coordinateSumNormal‖ = √3 := by
  rw [EuclideanSpace.norm_eq]
  simp [coordinateSumNormal]

theorem mem_coordinateSumZeroPlane_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ coordinateSumZeroPlane ↔ x 0 + x 1 + x 2 = 0 := by
  rw [coordinateSumZeroPlane, Submodule.mem_orthogonal_singleton_iff_inner_right,
    coordinateSumNormal_inner]

theorem isClosed_coordinateSumZeroPlane : IsClosed (coordinateSumZeroPlane : Set (EuclideanSpace ℝ (Fin 3))) :=
  (ℝ ∙ coordinateSumNormal).isClosed_orthogonal

noncomputable instance coordinateSumZeroPlane_hasOrthogonalProjection :
    coordinateSumZeroPlane.HasOrthogonalProjection := by
  unfold coordinateSumZeroPlane
  infer_instance

/-- The projection removes the coordinate average in the normal direction.

Math Workspace anchor: h-03c8f3884db0701c
-/
theorem coordinateSumZeroPlane_starProjection (x : EuclideanSpace ℝ (Fin 3)) :
    coordinateSumZeroPlane.starProjection x = x - ((x 0 + x 1 + x 2) / 3) • coordinateSumNormal := by
  have hnorm : ‖coordinateSumNormal‖ ^ 2 = 3 := by
    rw [coordinateSumNormal_norm, Real.sq_sqrt (by norm_num)]
  change (ℝ ∙ coordinateSumNormal)ᗮ.starProjection x = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    coordinateSumNormal_inner, hnorm]
  rfl

/-- The distance of the point `(3,0,0)` to the coordinate-sum-zero plane.

Math Workspace anchor: h-91de2f77660da387
-/
theorem coordinateSumZeroPlane_distance_example :
    Metric.infDist (WithLp.toLp 2 (![3, 0, 0] : Fin 3 → ℝ))
      (coordinateSumZeroPlane : Set (EuclideanSpace ℝ (Fin 3))) = √3 := by
  rw [infDist_eq_norm_sub_starProjection, coordinateSumZeroPlane_starProjection]
  have hmean :
      ((WithLp.toLp 2 (![3, 0, 0] : Fin 3 → ℝ)) 0 + (WithLp.toLp 2 (![3, 0, 0] : Fin 3 → ℝ)) 1 +
        (WithLp.toLp 2 (![3, 0, 0] : Fin 3 → ℝ)) 2) / 3 = 1 := by
    change (3 + 0 + 0 : ℝ) / 3 = 1
    norm_num
  rw [hmean, one_smul, sub_sub_cancel, coordinateSumNormal_norm]

end EuclideanThree

section MaxNormPlane

/-- The maximum norm on the real plane cannot be induced by an inner product.

Math Workspace anchor: h-129c23c80ae76c29
-/
theorem maxNormPlane_no_innerProductSpace : ¬ Nonempty (InnerProductSpace ℝ (ℝ × ℝ)) := by
  rintro ⟨h⟩
  letI := h
  have hpar := parallelogram_law_with_norm ℝ ((1, 0) : ℝ × ℝ) (0, 1)
  norm_num [Prod.norm_def, max_def] at hpar

theorem isClosed_horizontalAxis : IsClosed (horizontalAxis : Set (ℝ × ℝ)) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).isClosed_ker

theorem maxNorm_horizontalAxis_distance_to_point (t : ℝ) :
    ‖((0, 1) : ℝ × ℝ) - (t, 0)‖ = max |t| 1 := by
  change max ‖(0 : ℝ) - t‖ ‖(1 : ℝ) - 0‖ = _
  simp [Real.norm_eq_abs]

theorem maxNorm_horizontalAxis_distance : Metric.infDist ((0, 1) : ℝ × ℝ) (horizontalAxis : Set _) = 1 := by
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := ((0, 1) : ℝ × ℝ)) horizontalAxis.zero_mem
    change Metric.infDist ((0, 1) : ℝ × ℝ) (horizontalAxis : Set _) ≤ dist ((0, 1) : ℝ × ℝ) (0, 0) at h
    simpa [dist_eq_norm, maxNorm_horizontalAxis_distance_to_point] using h
  · apply (Metric.le_infDist ⟨0, horizontalAxis.zero_mem⟩).mpr
    rintro ⟨t, u⟩ hu
    change u = 0 at hu
    subst u
    rw [dist_eq_norm, maxNorm_horizontalAxis_distance_to_point]
    exact le_max_right _ _

/-- Every point of the stated horizontal interval is a nearest point in the maximum norm.

Math Workspace anchor: h-18076dba8edb73a1
-/
theorem maxNorm_horizontalAxis_nearestPoints (y : ℝ × ℝ) :
    NormNearestPoint ((0, 1) : ℝ × ℝ) (horizontalAxis : Set _) y ↔
      ∃ t ∈ Icc (-1 : ℝ) 1, y = (t, 0) := by
  constructor
  · rintro ⟨hy, hd⟩
    rcases y with ⟨t, u⟩
    change u = 0 at hy
    subst u
    rw [maxNorm_horizontalAxis_distance_to_point, maxNorm_horizontalAxis_distance] at hd
    have ht := (le_max_left |t| 1).trans_eq hd
    exact ⟨t, abs_le.mp ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [maxNorm_horizontalAxis_distance_to_point, maxNorm_horizontalAxis_distance, max_eq_right (abs_le.mpr ht)]

end MaxNormPlane

section SquareSummableSequences

/-- Real square-summable sequences. Index `0` represents the first position in the text. -/
abbrev RealL2Sequences := lp (fun _ : ℕ => ℝ) 2

theorem memRealL2_iff_summable_sq (x : ℕ → ℝ) :
    Memℓp (E := fun _ : ℕ => ℝ) x 2 ↔ Summable fun j => (x j) ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [Real.norm_eq_abs]

theorem realL2_summable_sq (x : RealL2Sequences) : Summable fun j => (x j) ^ 2 :=
  (memRealL2_iff_summable_sq x).mp (lp.memℓp x)

theorem realL2_norm_sq (x : RealL2Sequences) : ‖x‖ ^ 2 = ∑' j, (x j) ^ 2 := by
  simpa [Real.rpow_two, Real.norm_eq_abs] using lp.norm_rpow_eq_tsum (by norm_num) x

/-- The vector that is `1` at coordinate `j` and `0` elsewhere. -/
noncomputable def realL2BasisVector (j : ℕ) : RealL2Sequences := lp.single 2 j 1

theorem realL2BasisVector_inner (j : ℕ) (x : RealL2Sequences) : ⟪realL2BasisVector j, x⟫ = x j := by
  calc
    ⟪realL2BasisVector j, x⟫ = ⟪(1 : ℝ), x j⟫ := lp.inner_single_left (𝕜 := ℝ) j 1 x
    _ = x j := mul_one _

theorem realL2BasisVector_norm (j : ℕ) : ‖realL2BasisVector j‖ = 1 := by
  rw [realL2BasisVector, lp.norm_single (by norm_num), norm_one]

/-- The line of sequences supported at the first coordinate. -/
noncomputable def realL2HeadLine : Submodule ℝ RealL2Sequences := ℝ ∙ realL2BasisVector 0

theorem mem_realL2HeadLine_iff (x : RealL2Sequences) :
    x ∈ realL2HeadLine ↔ ∃ t : ℝ, x = lp.single 2 0 t := by
  rw [realL2HeadLine, Submodule.mem_span_singleton]
  apply exists_congr
  intro t
  have ht : t • realL2BasisVector 0 = lp.single 2 0 t := by
    simp [realL2BasisVector, ← lp.single_smul, smul_eq_mul]
  rw [ht, eq_comm]

theorem isClosed_realL2HeadLine : IsClosed (realL2HeadLine : Set RealL2Sequences) := by
  change IsClosed ((ℝ ∙ realL2BasisVector 0) : Set RealL2Sequences)
  exact Submodule.closed_of_finiteDimensional _

noncomputable instance realL2HeadLine_hasOrthogonalProjection : realL2HeadLine.HasOrthogonalProjection := by
  unfold realL2HeadLine
  infer_instance

/-- Orthogonal projection onto the first-coordinate line retains exactly that coordinate.

Math Workspace anchor: h-0308b200c340ddd1
-/
theorem realL2HeadLine_starProjection (x : RealL2Sequences) :
    realL2HeadLine.starProjection x = lp.single 2 0 (x 0) := by
  change (ℝ ∙ realL2BasisVector 0).starProjection x = _
  rw [Submodule.starProjection_singleton, realL2BasisVector_inner, realL2BasisVector_norm]
  simp [realL2BasisVector, ← lp.single_smul, smul_eq_mul]

theorem realL2_norm_sub_single_head_sq (x : RealL2Sequences) (t : ℝ) :
    ‖x - lp.single 2 0 t‖ ^ 2 = (x 0 - t) ^ 2 + ∑' j : ℕ, (x (j + 1)) ^ 2 := by
  let y : RealL2Sequences := x - lp.single 2 0 t
  have hfirst : y 0 = x 0 - t := by
    change x 0 - lp.single (E := fun _ : ℕ => ℝ) 2 0 t 0 = _
    rw [lp.single_apply_self]
  have hrest (j : ℕ) : y (j + 1) = x (j + 1) := by
    change x (j + 1) - lp.single (E := fun _ : ℕ => ℝ) 2 0 t (j + 1) = _
    rw [lp.single_apply_ne _ _ _ (Nat.succ_ne_zero j), sub_zero]
  calc
    ‖y‖ ^ 2 = ∑' j, (y j) ^ 2 := realL2_norm_sq y
    _ = (y 0) ^ 2 + ∑' j : ℕ, (y (j + 1)) ^ 2 := (realL2_summable_sq y).tsum_eq_zero_add
    _ = _ := by simp only [hfirst, hrest]

theorem realL2HeadLine_distance (x : RealL2Sequences) :
    Metric.infDist x (realL2HeadLine : Set RealL2Sequences) = √(∑' j : ℕ, (x (j + 1)) ^ 2) := by
  rw [infDist_eq_norm_sub_starProjection, realL2HeadLine_starProjection]
  calc
    ‖x - lp.single 2 0 (x 0)‖ = √(‖x - lp.single 2 0 (x 0)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [realL2_norm_sub_single_head_sq, sub_self, zero_pow (by decide), zero_add]

theorem realL2HeadLine_starProjection_norm : ‖realL2HeadLine.starProjection‖ = 1 := by
  apply Submodule.norm_starProjection
  intro h
  have hm : realL2BasisVector 0 ∈ (⊥ : Submodule ℝ RealL2Sequences) := by
    rw [← h, realL2HeadLine]
    exact Submodule.mem_span_singleton_self _
  have hz : realL2BasisVector 0 = 0 := by simpa using hm
  have hnorm := realL2BasisVector_norm 0
  rw [hz, norm_zero] at hnorm
  norm_num at hnorm

end SquareSummableSequences

section FiniteSupport

/-- The finite-support subspace with the inherited square-sum norm. -/
noncomputable def realL2FiniteSupport : Submodule ℝ RealL2Sequences where
  carrier := {x | (Function.support fun j => x j).Finite}
  zero_mem' := by
    change (Function.support (fun _ : ℕ => (0 : ℝ))).Finite
    simp
  add_mem' := fun hx hy => (hx.union hy).subset (Function.support_add _ _)
  smul_mem' := by
    intro c x hx
    refine hx.subset fun j hj => ?_
    change c • x j ≠ 0 at hj
    change x j ≠ 0
    intro h
    exact hj (by rw [h, smul_zero])

theorem realL2FiniteSupport_single (j : ℕ) (t : ℝ) : lp.single 2 j t ∈ realL2FiniteSupport := by
  refine (Set.finite_singleton j).subset fun k hk => ?_
  by_contra hkj
  exact hk (lp.single_apply_ne _ _ _ (by simpa only [mem_singleton_iff] using hkj))

/-- The first `n` coordinates, with zeros in all subsequent positions. -/
noncomputable def realL2Truncation (x : RealL2Sequences) (n : ℕ) : RealL2Sequences :=
  ∑ j ∈ Finset.range n, lp.single 2 j (x j)

theorem realL2Truncation_apply (x : RealL2Sequences) (n j : ℕ) :
    realL2Truncation x n j = if j < n then x j else 0 := by
  let e : RealL2Sequences →ₗ[ℝ] ℝ :=
    { toFun := fun z => z j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change e (∑ i ∈ Finset.range n, lp.single 2 i (x i)) = _
  rw [map_sum]
  simp [e, Pi.single_apply, Finset.mem_range]

theorem realL2Truncation_mem (x : RealL2Sequences) (n : ℕ) : realL2Truncation x n ∈ realL2FiniteSupport := by
  exact Submodule.sum_mem _ fun j _ => realL2FiniteSupport_single j (x j)

theorem realL2Truncation_tendsto (x : RealL2Sequences) : Tendsto (realL2Truncation x) atTop (𝓝 x) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat

private noncomputable def geometricL2Coordinate (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

private theorem geometricL2Coordinate_sq (j : ℕ) :
    geometricL2Coordinate j ^ 2 = (1 / 4 : ℝ) ^ (j + 1) := by
  rw [geometricL2Coordinate, ← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul]
  norm_num

/-- The geometric sequence `(1/2,1/4,1/8,…)` in the square-summable space. -/
noncomputable def geometricL2Sequence : RealL2Sequences := by
  refine ⟨geometricL2Coordinate, (memRealL2_iff_summable_sq _).mpr ?_⟩
  simp only [geometricL2Coordinate_sq]
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem geometricL2Sequence_apply (j : ℕ) : geometricL2Sequence j = (1 / 2 : ℝ) ^ (j + 1) := rfl

theorem geometricL2Sequence_pos (j : ℕ) : 0 < geometricL2Sequence j := by
  rw [geometricL2Sequence_apply]
  positivity

theorem geometricL2Sequence_not_mem : geometricL2Sequence ∉ realL2FiniteSupport := by
  intro h
  change (Function.support fun j => geometricL2Sequence j).Finite at h
  have hs : (Function.support fun j => geometricL2Sequence j) = Set.univ :=
    Set.eq_univ_of_forall fun j => (geometricL2Sequence_pos j).ne'
  rw [hs] at h
  exact Set.infinite_univ.not_finite h

/-- The exact squared error of the geometric truncation is the geometric tail.

Math Workspace anchor: h-7e1483ea67c135c1
-/
theorem geometricL2Truncation_error_sq (n : ℕ) :
    ‖geometricL2Sequence - realL2Truncation geometricL2Sequence n‖ ^ 2 = (1 / 4 : ℝ) ^ n / 3 := by
  let b := geometricL2Sequence
  have hcompl := lp.norm_compl_sum_single (p := 2) (by norm_num) b (Finset.range n)
  have htail := (realL2_summable_sq b).sum_add_tsum_nat_add n
  calc
    ‖b - realL2Truncation b n‖ ^ 2 = (∑' j, (b j) ^ 2) - ∑ j ∈ Finset.range n, (b j) ^ 2 := by
      simpa [realL2Truncation, realL2_norm_sq, Real.norm_eq_abs, Real.rpow_two] using hcompl
    _ = ∑' j, (b (j + n)) ^ 2 := by linarith
    _ = ∑' j : ℕ, (1 / 4 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ j := by
      apply tsum_congr
      intro j
      change geometricL2Coordinate (j + n) ^ 2 = _
      rw [geometricL2Coordinate_sq, show j + n + 1 = (n + 1) + j by omega, pow_add]
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
      ring

theorem geometricL2Sequence_mem_closure : geometricL2Sequence ∈ closure (realL2FiniteSupport : Set _) :=
  mem_closure_of_tendsto (realL2Truncation_tendsto geometricL2Sequence)
    (Eventually.of_forall (realL2Truncation_mem geometricL2Sequence))

theorem realL2FiniteSupport_not_closed : ¬ IsClosed (realL2FiniteSupport : Set RealL2Sequences) := by
  intro h
  exact geometricL2Sequence_not_mem (by simpa only [h.closure_eq] using geometricL2Sequence_mem_closure)

theorem geometricL2Sequence_zero_distance :
    Metric.infDist geometricL2Sequence (realL2FiniteSupport : Set RealL2Sequences) = 0 :=
  Metric.infDist_zero_of_mem_closure geometricL2Sequence_mem_closure

theorem geometricL2Sequence_no_nearest :
    ¬ ∃ m, NormNearestPoint geometricL2Sequence (realL2FiniteSupport : Set RealL2Sequences) m := by
  rintro ⟨m, hm, hdist⟩
  rw [geometricL2Sequence_zero_distance, norm_eq_zero, sub_eq_zero] at hdist
  exact geometricL2Sequence_not_mem (hdist.symm ▸ hm)

end FiniteSupport

section IncompleteSubspace

/-- The geometric truncation as a vector of the finite-support subspace. -/
noncomputable def geometricL2FiniteTruncation (n : ℕ) : realL2FiniteSupport :=
  ⟨realL2Truncation geometricL2Sequence n, realL2Truncation_mem _ _⟩

theorem geometricL2FiniteTruncation_cauchy : CauchySeq geometricL2FiniteTruncation := by
  have h := (realL2Truncation_tendsto geometricL2Sequence).cauchySeq
  have h' := Metric.cauchySeq_iff.mp h
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := h' ε hε
  refine ⟨N, fun i hi j hj => ?_⟩
  change dist (realL2Truncation geometricL2Sequence i) (realL2Truncation geometricL2Sequence j) < ε
  exact hN i hi j hj

theorem geometricL2FiniteTruncation_no_limit :
    ¬ ∃ v : realL2FiniteSupport, Tendsto geometricL2FiniteTruncation atTop (𝓝 v) := by
  rintro ⟨v, hv⟩
  have hambient : Tendsto (realL2Truncation geometricL2Sequence) atTop (𝓝 (v : RealL2Sequences)) :=
    (continuous_subtype_val.tendsto v).comp hv
  have heq := tendsto_nhds_unique hambient (realL2Truncation_tendsto geometricL2Sequence)
  exact geometricL2Sequence_not_mem (heq ▸ v.property)

theorem realL2FiniteSupport_not_complete : ¬ CompleteSpace realL2FiniteSupport := by
  intro h
  letI := h
  exact geometricL2FiniteTruncation_no_limit (cauchySeq_tendsto_of_complete geometricL2FiniteTruncation_cauchy)

/-- A closed subspace of the incomplete finite-support space, cut out by the geometric sequence. -/
noncomputable def finiteSupportGeometricOrthogonal : Submodule ℝ realL2FiniteSupport :=
  ((innerSL ℝ geometricL2Sequence).comp realL2FiniteSupport.subtypeL).ker

theorem mem_finiteSupportGeometricOrthogonal_iff (v : realL2FiniteSupport) :
    v ∈ finiteSupportGeometricOrthogonal ↔ ⟪(v : RealL2Sequences), geometricL2Sequence⟫ = 0 := by
  change ⟪geometricL2Sequence, (v : RealL2Sequences)⟫ = 0 ↔ _
  exact inner_eq_zero_symm

theorem isClosed_finiteSupportGeometricOrthogonal :
    IsClosed (finiteSupportGeometricOrthogonal : Set realL2FiniteSupport) :=
  ((innerSL ℝ geometricL2Sequence).comp realL2FiniteSupport.subtypeL).isClosed_ker

/-- A coordinate unit vector, regarded as finitely supported. -/
noncomputable def realL2FiniteBasisVector (j : ℕ) : realL2FiniteSupport :=
  ⟨realL2BasisVector j, realL2FiniteSupport_single j 1⟩

private theorem realL2BasisVector_inner_right (y : RealL2Sequences) (j : ℕ) :
    ⟪y, realL2BasisVector j⟫ = y j := by
  rw [real_inner_comm, realL2BasisVector_inner]

private noncomputable def opposingCoordinates (j k : ℕ) : realL2FiniteSupport :=
  geometricL2Sequence k • realL2FiniteBasisVector j - geometricL2Sequence j • realL2FiniteBasisVector k

private theorem opposingCoordinates_mem (j k : ℕ) : opposingCoordinates j k ∈ finiteSupportGeometricOrthogonal := by
  rw [mem_finiteSupportGeometricOrthogonal_iff]
  change ⟪geometricL2Sequence k • realL2BasisVector j - geometricL2Sequence j • realL2BasisVector k,
    geometricL2Sequence⟫ = 0
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    realL2BasisVector_inner, realL2BasisVector_inner]
  ring

/-- Finitely supported vectors orthogonal to the closed kernel must vanish.

Math Workspace anchor: h-83a56c9506be563c
-/
theorem finiteSupportGeometricOrthogonal_perp_eq_bot :
    finiteSupportGeometricOrthogonalᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro y hy
  have hy' := (finiteSupportGeometricOrthogonal.mem_orthogonal' y).mp hy
  obtain ⟨k, hk⟩ := y.property.exists_notMem
  have hk0 : (y : RealL2Sequences) k = 0 := by
    by_contra h
    exact hk h
  have hy0 (j : ℕ) : (y : RealL2Sequences) j = 0 := by
    have h := hy' (opposingCoordinates j k) (opposingCoordinates_mem j k)
    change ⟪(y : RealL2Sequences), geometricL2Sequence k • realL2BasisVector j -
      geometricL2Sequence j • realL2BasisVector k⟫ = 0 at h
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      realL2BasisVector_inner_right, realL2BasisVector_inner_right, hk0, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (geometricL2Sequence_pos k).ne'
  have hzero : y = 0 := by
    apply Subtype.ext
    apply lp.ext
    funext j
    simpa using hy0 j
  rw [hzero]
  exact Submodule.zero_mem _

/-- The first coordinate vector has no nearest point in this closed subspace.

Math Workspace anchor: h-69fb1e9c1510a6c9
-/
theorem realL2FirstBasis_no_nearest_in_finiteSupportGeometricOrthogonal :
    ¬ ∃ m, NormNearestPoint (realL2FiniteBasisVector 0)
      (finiteSupportGeometricOrthogonal : Set realL2FiniteSupport) m := by
  rintro ⟨m, hm, hmin⟩
  rw [Metric.infDist_eq_iInf] at hmin
  simp only [dist_eq_norm] at hmin
  have horth : realL2FiniteBasisVector 0 - m ∈ finiteSupportGeometricOrthogonalᗮ :=
    (finiteSupportGeometricOrthogonal.mem_orthogonal' _).mpr
      ((finiteSupportGeometricOrthogonal.norm_eq_iInf_iff_real_inner_eq_zero hm).mp hmin)
  rw [finiteSupportGeometricOrthogonal_perp_eq_bot] at horth
  have hzero : realL2FiniteBasisVector 0 - m = 0 := by simpa using horth
  have hb := (mem_finiteSupportGeometricOrthogonal_iff m).mp hm
  rw [← sub_eq_zero.mp hzero] at hb
  change ⟪realL2BasisVector 0, geometricL2Sequence⟫ = 0 at hb
  rw [realL2BasisVector_inner, geometricL2Sequence_apply] at hb
  norm_num at hb

end IncompleteSubspace

end MathLibrary.FunctionalAnalysis
