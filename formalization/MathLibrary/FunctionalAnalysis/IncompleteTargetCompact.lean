import MathLibrary.FunctionalAnalysis.CompactL2Diagonal
import MathLibrary.FunctionalAnalysis.L2CoordinateLimits
import MathLibrary.FunctionalAnalysis.C0BidualLimit

set_option autoImplicit false
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ZeroAtInfty BigOperators ENNReal
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "C0" => C₀(ℕ,𝕜)
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2

/-- Multiplication by an actual square summable sequence sends c0 into l2. -/
def c0WeightedL2Value (r : ℓ₂) (x : C0) : ℓ₂ := by
  refine ⟨fun j => r j*x j,memℓp_gen ?_⟩
  have hs : Summable (fun j : ℕ => ‖r j*x j‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
      ((l2SquaredCoordinates_summable r).mul_right (‖x‖^2))
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (x.toBCF.norm_coe_le_norm j) 2) (sq_nonneg _)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs

theorem c0WeightedL2Value_apply (r : ℓ₂) (x : C0) (j : ℕ) :
    c0WeightedL2Value r x j = r j*x j := rfl

theorem c0WeightedL2Value_norm_le (r : ℓ₂) (x : C0) :
    ‖c0WeightedL2Value r x‖ ≤ ‖r‖*‖x‖ := by
  have hs : ‖c0WeightedL2Value r x‖^2 ≤ (‖r‖*‖x‖)^2 := by
    rw [l2Norm_sq_eq_tsum,mul_pow,l2Norm_sq_eq_tsum r,← tsum_mul_right]
    apply (l2SquaredCoordinates_summable (c0WeightedL2Value r x)).tsum_le_tsum _
      ((l2SquaredCoordinates_summable r).mul_right (‖x‖^2))
    intro j
    rw [c0WeightedL2Value_apply,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (x.toBCF.norm_coe_le_norm j) 2) (sq_nonneg _)
  simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg (norm_nonneg r) (norm_nonneg x))]
    using sq_le_sq.mp hs

def c0WeightedL2Operator (r : ℓ₂) : C0 →L[𝕜] ℓ₂ :=
  ({ toFun := c0WeightedL2Value r
     map_add' := by
       intro x y
       apply lp.ext
       funext j
       change r j*(x j+y j) = r j*x j+r j*y j
       exact mul_add _ _ _
     map_smul' := by
       intro c x
       apply lp.ext
       funext j
       change r j*(c*x j) = c*(r j*x j)
       ring } : C0 →ₗ[𝕜] ℓ₂).mkContinuous ‖r‖ (c0WeightedL2Value_norm_le r)

theorem c0WeightedL2Operator_apply (r : ℓ₂) (x : C0) (j : ℕ) :
    c0WeightedL2Operator r x j = r j*x j := rfl

/-- The actual target is exactly the image of c0 under division by j+1,
with its inherited l2 norm, not its completion. -/
def c0ReciprocalRange : Submodule 𝕜 ℓ₂ :=
  LinearMap.range (c0WeightedL2Operator (l2ReciprocalTest (𝕜 := 𝕜))).toLinearMap

local notation "Y" => c0ReciprocalRange (𝕜 := 𝕜)
local instance incompleteTargetNormedAddCommGroup : NormedAddCommGroup Y := inferInstance
local instance incompleteTargetNormedSpace : NormedSpace 𝕜 Y := inferInstance
local instance incompleteTargetOperatorNormedGroup : SeminormedAddCommGroup (C0 →L[𝕜] Y) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

def c0ReciprocalOperator : C0 →L[𝕜] Y :=
  (c0WeightedL2Operator l2ReciprocalTest).codRestrict Y (fun x => ⟨x,rfl⟩)

theorem c0ReciprocalOperator_coe (x : C0) :
    (c0ReciprocalOperator x : ℓ₂) = c0WeightedL2Operator l2ReciprocalTest x := rfl

theorem c0ReciprocalOperator_apply (x : C0) (j : ℕ) :
    (c0ReciprocalOperator x : ℓ₂) j = l2ReciprocalTest j*x j := rfl

/-- Actual bounded finite-rank approximants, all mapping to the same target. -/
def c0ReciprocalHead (N : ℕ) : C0 →L[𝕜] Y :=
  ∑ j ∈ Finset.range N, (c0CoordinateFunctional (𝕜 := 𝕜) j).smulRight
    (c0ReciprocalOperator (c0CoordinateVector j))

theorem c0ReciprocalHead_finiteRank (N : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (c0ReciprocalHead (𝕜 := 𝕜) N).toLinearMap) := by
  classical
  let S : Finset Y := (Finset.range N).image (fun j => c0ReciprocalOperator (c0CoordinateVector j))
  let V := Submodule.span 𝕜 (S : Set Y)
  letI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 S.finite_toSet
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  rintro _ ⟨x,rfl⟩
  change c0ReciprocalHead N x ∈ V
  rw [c0ReciprocalHead,ContinuousLinearMap.sum_apply]
  exact V.sum_mem (fun j hj => V.smul_mem _ (Submodule.subset_span
    (Finset.mem_image.mpr ⟨j,hj,rfl⟩)))

theorem c0ReciprocalHead_apply (N : ℕ) (x : C0) (j : ℕ) :
    (c0ReciprocalHead N x : ℓ₂) j = if j < N then l2ReciprocalTest j*x j else 0 := by
  classical
  let f : Y →ₗ[𝕜] 𝕜 := (l2DiagonalCoord (𝕜 := 𝕜) j).toLinearMap.comp (c0ReciprocalRange (𝕜 := 𝕜)).subtype
  change f (c0ReciprocalHead N x) = _
  rw [c0ReciprocalHead,ContinuousLinearMap.sum_apply,map_sum]
  have h (k : ℕ) : f (((c0CoordinateFunctional (𝕜 := 𝕜) k).smulRight
      (c0ReciprocalOperator (c0CoordinateVector k))) x) =
      x k*(l2ReciprocalTest j * c0CoordinateVector (𝕜 := 𝕜) k j) := by
    rw [ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul]
    rfl
  simp only [h,c0CoordinateVector_apply]
  by_cases hj : j < N
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k hk hne
      simp [Ne.symm hne]
    · intro h
      exact (h (Finset.mem_range.mpr hj)).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : j ≠ k := fun he => hj (he.symm ▸ Finset.mem_range.mp hk)
    simp [hne]

theorem incompleteTarget_l2Prefix_apply (r : ℓ₂) (N j : ℕ) :
    l2Prefix r N j = if j < N then r j else 0 := by
  unfold l2Prefix
  simp only [lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single,Finset.mem_range]

/-- Uniform approximation error is bounded by the l2 norm of the actual
reciprocal vector's tail, exactly the square-root tail series in the source. -/
theorem c0ReciprocalHead_error (N : ℕ) :
    ‖c0ReciprocalOperator (𝕜 := 𝕜) - c0ReciprocalHead N‖ ≤
      ‖l2ReciprocalTest (𝕜 := 𝕜)-l2Prefix l2ReciprocalTest N‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have he : ((c0ReciprocalOperator x - c0ReciprocalHead N x : Y) : ℓ₂) =
      c0WeightedL2Value (l2ReciprocalTest-l2Prefix l2ReciprocalTest N) x := by
    apply lp.ext
    funext j
    change (c0ReciprocalOperator x : ℓ₂) j - (c0ReciprocalHead N x : ℓ₂) j =
      (l2ReciprocalTest j - l2Prefix l2ReciprocalTest N j)*x j
    rw [c0ReciprocalOperator_apply,c0ReciprocalHead_apply,incompleteTarget_l2Prefix_apply]
    split <;> simp_all
  change ‖((c0ReciprocalOperator x - c0ReciprocalHead N x : Y) : ℓ₂)‖ ≤ _
  rw [he]
  exact c0WeightedL2Value_norm_le _ _

theorem c0ReciprocalHead_error_tail_sq (N : ℕ) :
    ‖l2ReciprocalTest (𝕜 := 𝕜)-l2Prefix l2ReciprocalTest N‖^2 =
      ∑' j : ℕ, (1 / (((j+N:ℕ):ℝ)+1))^2 := by
  let r := l2ReciprocalTest (𝕜 := 𝕜)
  let z := r-l2Prefix r N
  have hs := (l2SquaredCoordinates_summable z).sum_add_tsum_nat_add N
  have hz (j : ℕ) : z j = if j < N then 0 else r j := by
    change r j - l2Prefix r N j = _
    rw [incompleteTarget_l2Prefix_apply]
    split <;> simp_all
  change ‖z‖^2 = _
  rw [l2Norm_sq_eq_tsum,← hs]
  have hhead : (∑ j ∈ Finset.range N,‖z j‖^2) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz,if_pos (Finset.mem_range.mp hj)]
    simp
  rw [hhead,zero_add]
  apply tsum_congr
  intro j
  rw [hz,if_neg (Nat.not_lt.mpr (Nat.le_add_left N j))]
  change ‖l2ReciprocalTest (𝕜 := 𝕜) (j+N)‖^2 = _
  rw [l2ReciprocalTest_apply,RCLike.norm_ofReal,abs_of_nonneg (by positivity)]

theorem c0ReciprocalHead_norm_tendsto :
    Tendsto (fun N : ℕ => ‖c0ReciprocalOperator (𝕜 := 𝕜)-c0ReciprocalHead N‖) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := l2ReciprocalTest (𝕜 := 𝕜))).sub
    (l2Prefix_tendsto (l2ReciprocalTest (𝕜 := 𝕜)))
  rw [sub_self] at h
  have hn := h.norm
  rw [norm_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
    (fun _ => norm_nonneg _) c0ReciprocalHead_error

theorem incompleteTarget_c0PrefixOnes_apply (N j : ℕ) :
    c0PrefixOnes (𝕜 := 𝕜) N j = if j < N then 1 else 0 := by
  change c0EvalLinear j (c0PrefixOnes N) = _
  rw [c0PrefixOnes,map_sum]
  change (∑ k ∈ Finset.range N,c0CoordinateVector (𝕜 := 𝕜) k j) = _
  by_cases hj : j < N
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp [c0CoordinateVector_apply]
    · intro k hk hne
      simp [c0CoordinateVector_apply,Ne.symm hne]
    · intro h
      exact (h (Finset.mem_range.mpr hj)).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : j ≠ k := fun he => hj (he.symm ▸ Finset.mem_range.mp hk)
    simp [c0CoordinateVector_apply,hne]

theorem incompleteTarget_c0PrefixOnes_norm_le (N : ℕ) :
    ‖c0PrefixOnes (𝕜 := 𝕜) N‖ ≤ 1 := by
  change ‖(c0PrefixOnes (𝕜 := 𝕜) N).toBCF‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro j
  change ‖c0PrefixOnes (𝕜 := 𝕜) N j‖ ≤ 1
  rw [incompleteTarget_c0PrefixOnes_apply]
  split <;> simp

theorem c0Reciprocal_limit_not_mem : l2ReciprocalTest (𝕜 := 𝕜) ∉ Y := by
  rintro ⟨x,hx⟩
  have he (j : ℕ) : x j = 1 := by
    have h := congrArg (fun y : ℓ₂ => y j) hx
    change l2ReciprocalTest j*x j = l2ReciprocalTest j at h
    have hn : l2ReciprocalTest (𝕜 := 𝕜) j ≠ 0 := by
      rw [l2ReciprocalTest_apply]
      exact RCLike.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    apply mul_left_cancel₀ hn
    rwa [mul_one]
  have ht := (c0Sequences_complete_norm (𝕜 := 𝕜)).2.2 x
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (ht.congr he))

def c0ReciprocalCauchy (N : ℕ) : Y :=
  c0ReciprocalOperator (c0PrefixOnes N)

theorem c0ReciprocalCauchy_coe (N : ℕ) :
    (c0ReciprocalCauchy (𝕜 := 𝕜) N : ℓ₂) = l2Prefix l2ReciprocalTest N := by
  apply lp.ext
  funext j
  rw [c0ReciprocalCauchy,c0ReciprocalOperator_apply,incompleteTarget_l2Prefix_apply,incompleteTarget_c0PrefixOnes_apply]
  split <;> simp_all

theorem c0ReciprocalCauchy_tendsto_ambient :
    Tendsto (fun N => (c0ReciprocalCauchy (𝕜 := 𝕜) N : ℓ₂)) atTop (𝓝 l2ReciprocalTest) := by
  simpa only [c0ReciprocalCauchy_coe] using l2Prefix_tendsto (l2ReciprocalTest (𝕜 := 𝕜))

/-- The original Cauchy sequence has no convergent subsequence in its
actual incomplete range target, proving the asserted failure of compactness.
Math Workspace anchor: h-f87f4b4ffa2f27ef 值域没完成时，有限秩极限未必紧
Math Workspace anchor: h-2a1d35ddd5789bab 值域没完成时，有限秩极限未必紧的解 -/
theorem c0ReciprocalCauchy_no_subseq :
    CauchySeq (c0ReciprocalCauchy (𝕜 := 𝕜)) ∧
    ¬ ∃ (φ : ℕ → ℕ) (y : Y), StrictMono φ ∧
      Tendsto (fun n => c0ReciprocalCauchy (𝕜 := 𝕜) (φ n)) atTop (𝓝 y) := by
  refine ⟨?_,?_⟩
  · apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (c0ReciprocalCauchy_tendsto_ambient (𝕜 := 𝕜)).cauchySeq ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn⟩
  · rintro ⟨φ,y,hφ,hy⟩
    have hA : Tendsto (fun n => (c0ReciprocalCauchy (𝕜 := 𝕜) (φ n) : ℓ₂)) atTop (𝓝 (y : ℓ₂)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hy
    have he := tendsto_nhds_unique (c0ReciprocalCauchy_tendsto_ambient.comp hφ.tendsto_atTop) hA
    exact c0Reciprocal_limit_not_mem (he.symm ▸ y.property)

theorem reciprocalRange_not_complete : ¬ CompleteSpace Y := by
  intro h
  letI : CompleteSpace Y := h
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (c0ReciprocalCauchy_no_subseq (𝕜 := 𝕜)).1
  exact c0ReciprocalCauchy_no_subseq.2 ⟨id,y,strictMono_id,hy⟩

/-- The actual same-target finite-rank norm approximants have noncompact limit.
Math Workspace anchor: h-f87f4b4ffa2f27ef 值域没完成时，有限秩极限未必紧
Math Workspace anchor: h-2a1d35ddd5789bab 值域没完成时，有限秩极限未必紧的解 -/
theorem incompleteTargetCompact_counterexample :
    (∀ N, FiniteDimensional 𝕜 (LinearMap.range (c0ReciprocalHead (𝕜 := 𝕜) N).toLinearMap)) ∧
    Tendsto (fun N : ℕ => ‖c0ReciprocalOperator (𝕜 := 𝕜)-c0ReciprocalHead N‖) atTop (𝓝 0) ∧
    ¬ IsCompactOperator (c0ReciprocalOperator (𝕜 := 𝕜)) := by
  refine ⟨c0ReciprocalHead_finiteRank,c0ReciprocalHead_norm_tendsto,?_⟩
  intro h
  have hb : Bornology.IsBounded (range (c0PrefixOnes (𝕜 := 𝕜))) :=
    (compactOperator_sequence_bounded_iff _).mpr ⟨1,incompleteTarget_c0PrefixOnes_norm_le⟩
  obtain ⟨y,φ,hφ,hlim⟩ := (compactOperator_iff_boundedSequence _).mp h _ hb
  exact c0ReciprocalCauchy_no_subseq.2 ⟨φ,y,hφ,hlim⟩

end MathLibrary.FunctionalAnalysis
