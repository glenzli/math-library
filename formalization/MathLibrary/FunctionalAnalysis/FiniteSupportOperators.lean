import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A Cauchy sequence of operators with an incomplete codomain

Counterexample 2.12 uses the harmonic truncations in the finitely supported
sequence space, with the supremum norm inherited from bounded functions.
-/

open Filter Set
open scoped BoundedContinuousFunction Topology

namespace MathLibrary.FunctionalAnalysis

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The subspace of finitely supported scalar sequences, with the supremum norm.

Math Workspace anchor: h-d54e132f9e71cfd7
-/
noncomputable def finiteSupportSequences : Submodule 𝕜 (ℕ →ᵇ 𝕜) where
  carrier := {f | (Function.support f).Finite}
  zero_mem' := by
    change (Function.support (fun _ : ℕ => (0 : 𝕜))).Finite
    simp
  add_mem' := by
    intro f g hf hg
    exact (hf.union hg).subset (Function.support_add (f : ℕ → 𝕜) (g : ℕ → 𝕜))
  smul_mem' := by
    intro c f hf
    refine hf.subset fun j hj => ?_
    change c • f j ≠ 0 at hj
    change f j ≠ 0
    intro hz
    exact hj (by simp only [hz, smul_zero])

private noncomputable def harmonicCoordinate (j : ℕ) : 𝕜 :=
  ((1 / ((j : ℝ) + 1) : ℝ) : 𝕜)

private theorem norm_harmonicCoordinate (j : ℕ) :
    ‖harmonicCoordinate 𝕜 j‖ = 1 / ((j : ℝ) + 1) := by
  rw [harmonicCoordinate, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]

/-- The sequence with entries `1, 1/2, …, 1/n` followed by zeros.

Math Workspace anchor: h-d54e132f9e71cfd7
-/
noncomputable def harmonicTruncation (n : ℕ) : finiteSupportSequences 𝕜 := by
  let y (j : ℕ) := if j < n then harmonicCoordinate 𝕜 j else 0
  let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete y 1 fun j => by
    change ‖(if j < n then harmonicCoordinate 𝕜 j else 0)‖ ≤ 1
    by_cases hj : j < n
    · rw [if_pos hj, norm_harmonicCoordinate]
      exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) j])
    · simp [hj]
  refine ⟨f, (Set.finite_lt_nat n).subset fun j hj => ?_⟩
  by_contra hjn
  exact hj (if_neg hjn)

theorem harmonicTruncation_apply (n j : ℕ) :
    (harmonicTruncation 𝕜 n : ℕ →ᵇ 𝕜) j =
      if j < n then ((1 / ((j : ℝ) + 1) : ℝ) : 𝕜) else 0 :=
  rfl

/-- The norm of the gap is attained at the first coordinate beyond the shorter truncation.

Math Workspace anchor: h-d54e132f9e71cfd7
-/
theorem harmonicTruncation_norm_sub (m n : ℕ) (hnm : n < m) :
    ‖harmonicTruncation 𝕜 m - harmonicTruncation 𝕜 n‖ = 1 / ((n : ℝ) + 1) := by
  let f := (harmonicTruncation 𝕜 m : ℕ →ᵇ 𝕜) - (harmonicTruncation 𝕜 n : ℕ →ᵇ 𝕜)
  change ‖f‖ = _
  apply le_antisymm
  · refine (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))).2 fun j => ?_
    change ‖(if j < m then harmonicCoordinate 𝕜 j else 0) -
      (if j < n then harmonicCoordinate 𝕜 j else 0)‖ ≤ _
    by_cases hjn : j < n
    · rw [if_pos (hjn.trans hnm), if_pos hjn, sub_self, norm_zero]
      positivity
    · rw [if_neg hjn, sub_zero]
      by_cases hjm : j < m
      · rw [if_pos hjm, norm_harmonicCoordinate]
        have hnj : (n : ℝ) ≤ j := by exact_mod_cast le_of_not_gt hjn
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · rw [if_neg hjm, norm_zero]
        positivity
  · have h := f.norm_coe_le_norm n
    change ‖(if n < m then harmonicCoordinate 𝕜 n else 0) -
      (if n < n then harmonicCoordinate 𝕜 n else 0)‖ ≤ ‖f‖ at h
    rwa [if_pos hnm, if_neg (lt_irrefl n), sub_zero, norm_harmonicCoordinate] at h

theorem harmonicTruncation_dist (m n : ℕ) (hnm : n < m) :
    dist (harmonicTruncation 𝕜 m) (harmonicTruncation 𝕜 n) = 1 / ((n : ℝ) + 1) := by
  change dist (harmonicTruncation 𝕜 m : ℕ →ᵇ 𝕜) (harmonicTruncation 𝕜 n : ℕ →ᵇ 𝕜) = _
  rw [dist_eq_norm]
  exact harmonicTruncation_norm_sub 𝕜 m n hnm

theorem harmonicTruncation_cauchy : CauchySeq (fun n : ℕ => harmonicTruncation 𝕜 (n + 1)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hlim : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hwidth (n : ℕ) (hn : N ≤ n) : 1 / (((n + 1 : ℕ) : ℝ) + 1) < ε := by
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1))] using hN n hn
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [dist_comm, harmonicTruncation_dist 𝕜 _ _ (Nat.add_lt_add_right hmn 1)]
    exact hwidth m hm
  · rwa [dist_self]
  · rw [harmonicTruncation_dist 𝕜 _ _ (Nat.add_lt_add_right hnm 1)]
    exact hwidth n hn

/-- Each coordinate has a nonzero limit, so the sequence cannot converge to a
finitely supported element.

Math Workspace anchor: h-d54e132f9e71cfd7
-/
theorem harmonicTruncation_no_limit :
    ¬ ∃ y : finiteSupportSequences 𝕜, Tendsto (fun n => harmonicTruncation 𝕜 (n + 1)) atTop (𝓝 y) := by
  rintro ⟨y, hy⟩
  have hyj (j : ℕ) : (y : ℕ →ᵇ 𝕜) j = harmonicCoordinate 𝕜 j := by
    have hcont : Continuous (fun z : finiteSupportSequences 𝕜 => (z : ℕ →ᵇ 𝕜) j) :=
      (continuous_eval_const j).comp continuous_subtype_val
    have hlim := (hcont.tendsto y).comp hy
    have heq : (fun n : ℕ => (harmonicTruncation 𝕜 (n + 1) : ℕ →ᵇ 𝕜) j) =ᶠ[atTop]
        fun _ => harmonicCoordinate 𝕜 j := by
      filter_upwards [eventually_ge_atTop j] with n hn
      exact if_pos (show j < n + 1 by omega)
    exact tendsto_nhds_unique hlim ((tendsto_congr' heq).2 tendsto_const_nhds)
  have hsupp : Function.support (y : ℕ →ᵇ 𝕜) = Set.univ := Set.eq_univ_of_forall fun j => by
    change (y : ℕ →ᵇ 𝕜) j ≠ 0
    rw [hyj, harmonicCoordinate]
    exact RCLike.ofReal_ne_zero.2 (by positivity)
  have hfinite : (Function.support (y : ℕ →ᵇ 𝕜)).Finite := y.property
  rw [hsupp] at hfinite
  exact Set.infinite_univ.not_finite hfinite

/-- The scalar-input operator determined by the harmonic truncation.

Math Workspace anchor: h-d54e132f9e71cfd7
-/
noncomputable def harmonicTruncationOperator (n : ℕ) : 𝕜 →L[𝕜] finiteSupportSequences 𝕜 :=
  ContinuousLinearMap.toSpanSingleton 𝕜 (harmonicTruncation 𝕜 n)

theorem harmonicTruncationOperator_apply (n : ℕ) (t : 𝕜) :
    harmonicTruncationOperator 𝕜 n t = t • harmonicTruncation 𝕜 n :=
  rfl

/-- Use the usual operator norm for maps into the finite-support subspace. -/
noncomputable instance instNormedAddCommGroupFiniteSupportOperators :
    NormedAddCommGroup (𝕜 →L[𝕜] finiteSupportSequences 𝕜) :=
  @ContinuousLinearMap.toNormedAddCommGroup 𝕜 𝕜 𝕜 (finiteSupportSequences 𝕜)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id 𝕜) inferInstance

theorem harmonicTruncationOperator_norm_sub_eq (m n : ℕ) :
    ‖harmonicTruncationOperator 𝕜 m - harmonicTruncationOperator 𝕜 n‖ =
      ‖harmonicTruncation 𝕜 m - harmonicTruncation 𝕜 n‖ := by
  have heq : harmonicTruncationOperator 𝕜 m - harmonicTruncationOperator 𝕜 n =
      ContinuousLinearMap.toSpanSingleton 𝕜 (harmonicTruncation 𝕜 m - harmonicTruncation 𝕜 n) := by
    ext t
    simp only [ContinuousLinearMap.sub_apply, harmonicTruncationOperator_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
  rw [heq]
  exact ContinuousLinearMap.norm_toSpanSingleton (𝕜 := 𝕜) (harmonicTruncation 𝕜 m - harmonicTruncation 𝕜 n)

theorem harmonicTruncationOperator_norm_sub (m n : ℕ) (hnm : n < m) :
    ‖harmonicTruncationOperator 𝕜 m - harmonicTruncationOperator 𝕜 n‖ = 1 / ((n : ℝ) + 1) := by
  rw [harmonicTruncationOperator_norm_sub_eq, harmonicTruncation_norm_sub 𝕜 m n hnm]

theorem harmonicTruncationOperator_dist_eq (m n : ℕ) :
    dist (harmonicTruncationOperator 𝕜 m) (harmonicTruncationOperator 𝕜 n) =
      dist (harmonicTruncation 𝕜 m) (harmonicTruncation 𝕜 n) := by
  calc
    _ = ‖harmonicTruncationOperator 𝕜 m - harmonicTruncationOperator 𝕜 n‖ := dist_eq_norm _ _
    _ = ‖harmonicTruncation 𝕜 m - harmonicTruncation 𝕜 n‖ :=
      harmonicTruncationOperator_norm_sub_eq 𝕜 m n
    _ = _ := by
      change ‖(harmonicTruncation 𝕜 m : ℕ →ᵇ 𝕜) - (harmonicTruncation 𝕜 n : ℕ →ᵇ 𝕜)‖ =
        dist (harmonicTruncation 𝕜 m : ℕ →ᵇ 𝕜) (harmonicTruncation 𝕜 n : ℕ →ᵇ 𝕜)
      exact (dist_eq_norm _ _).symm

theorem harmonicTruncationOperator_cauchy :
    CauchySeq (fun n : ℕ => harmonicTruncationOperator 𝕜 (n + 1)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (harmonicTruncation_cauchy 𝕜) ε hε
  exact ⟨N, fun m hm n hn => by
    simpa only [harmonicTruncationOperator_dist_eq] using hN m hm n hn⟩

theorem harmonicTruncationOperator_no_limit :
    ¬ ∃ T : 𝕜 →L[𝕜] finiteSupportSequences 𝕜,
      Tendsto (fun n => harmonicTruncationOperator 𝕜 (n + 1)) atTop (𝓝 T) := by
  rintro ⟨T, hT⟩
  have hEval := (ContinuousLinearMap.apply 𝕜 (finiteSupportSequences 𝕜) (1 : 𝕜)).continuous
  have hlim := (hEval.tendsto T).comp hT
  change Tendsto (fun n => harmonicTruncationOperator 𝕜 (n + 1) (1 : 𝕜)) atTop (𝓝 (T 1)) at hlim
  exact harmonicTruncation_no_limit 𝕜 ⟨T 1, by
    simpa only [harmonicTruncationOperator_apply, one_smul] using hlim⟩

/-- The scalar domain is complete, while the finite-support codomain and the
associated operator space are incomplete.

Math Workspace anchor: h-d54e132f9e71cfd7
-/
theorem finiteSupportSequences_and_operators_not_complete :
    CompleteSpace 𝕜 ∧ ¬ CompleteSpace (finiteSupportSequences 𝕜) ∧
      ¬ CompleteSpace (𝕜 →L[𝕜] finiteSupportSequences 𝕜) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro h
    letI := h
    exact harmonicTruncation_no_limit 𝕜 (cauchySeq_tendsto_of_complete (harmonicTruncation_cauchy 𝕜))
  · intro h
    letI := h
    exact harmonicTruncationOperator_no_limit 𝕜
      (cauchySeq_tendsto_of_complete (harmonicTruncationOperator_cauchy 𝕜))

end MathLibrary.FunctionalAnalysis
