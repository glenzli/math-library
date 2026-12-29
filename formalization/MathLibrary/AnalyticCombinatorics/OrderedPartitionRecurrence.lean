import MathLibrary.AnalyticCombinatorics.OrderedPartitionPole
import Mathlib.Analysis.Real.Pi.Bounds

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Filter Asymptotics
open scoped Topology

/-- Fixed block-count recurrence from the genuine first-block split. This
uses the previously verified finite-cardinality proof, not its EGF. 
Math Workspace anchor: h-046b2f22a893efb8
-/
theorem orderedNonemptyBlockCount_succ (k n : ℕ) :
    orderedBlockCount oneNonemptyBlockClass (k+1) n =
      ∑ j ∈ range (n+1), n.choose j * oneNonemptyBlockClass.count j *
        orderedBlockCount oneNonemptyBlockClass k (n-j) := by
  have hz : oneNonemptyBlockClass.count 0 = 0 := by rw [oneNonemptyBlock_count]; decide
  have hc (k n : ℕ) : orderedBlockCount oneNonemptyBlockClass k n =
      blockConvolution oneNonemptyBlockClass.count k n := by
    simpa only [orderedBlockCount,card_univ,Fintype.card_fin] using
      orderedDecorated_card_eq oneNonemptyBlockClass hz (univ : Finset (Fin n)) k
  rw [hc,blockConvolution]
  simp_rw [← hc]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
noncomputable def orderedFirstBlockConvolution (n : ℕ) : ℕ :=
  ∑ j ∈ range (n+1), n.choose j * oneNonemptyBlockClass.count j *
    orderedPartitionsCount (n-j)

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitionCount_layer_extend (m N : ℕ) (h : m ≤ N) :
    (∑ k ∈ range (N+1), orderedBlockCount oneNonemptyBlockClass k m) =
      orderedPartitionsCount m := by
  rw [orderedPartitionsCount_layers]
  symm
  apply Finset.sum_subset (fun k hk => mem_range.mpr (by
    have := mem_range.mp hk
    omega))
  intro k _ hk
  have hk' : m < k := by
    have hh : ¬ k < m+1 := fun hh => hk (mem_range.mpr hh)
    omega
  exact (block_counts_above_size oneNonemptyBlockClass hk').1

/-- First proof: count all nonempty first-block choices and then order all
remaining blocks. Finite counting excludes every impossible large layer. 
Math Workspace anchor: h-046b2f22a893efb8
-/
theorem orderedPartitions_combinatorial_convolution (n : ℕ) (hn : 1 ≤ n) :
    orderedPartitionsCount n = orderedFirstBlockConvolution n := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  rw [orderedPartitionsCount_layers,Finset.sum_range_succ']
  rw [(block_counts_zero_blocks oneNonemptyBlockClass (m+1)).1, if_neg (by omega),add_zero]
  simp_rw [orderedNonemptyBlockCount_succ]
  rw [Finset.sum_comm]
  unfold orderedFirstBlockConvolution
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  by_cases hj0 : j=0
  · subst j
    simp [oneNonemptyBlock_count]
  · rw [orderedPartitionCount_layer_extend (m+1-j) m (by omega)]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedFirstBlockConvolution_Icc (n : ℕ) :
    orderedFirstBlockConvolution n =
      ∑ j ∈ Icc 1 n, n.choose j * orderedPartitionsCount (n-j) := by
  unfold orderedFirstBlockConvolution
  calc
    _ = ∑ j ∈ Icc 1 n, n.choose j * oneNonemptyBlockClass.count j *
      orderedPartitionsCount (n-j) := by
      symm
      apply Finset.sum_subset
      · intro j hj
        exact mem_range.mpr (by have := mem_Icc.mp hj; omega)
      · intro j hj he
        have h0 : j=0 := by
          have hm := mem_range.mp hj
          by_contra hn
          exact he (mem_Icc.mpr (by omega))
        subst j
        simp [oneNonemptyBlock_count]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj0 : j ≠ 0 := by have := mem_Icc.mp hj; omega
      simp [oneNonemptyBlock_count,hj0]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_combinatorial_recurrence (n : ℕ) (hn : 1 ≤ n) :
    orderedPartitionsCount n =
      ∑ j ∈ Icc 1 n, n.choose j * orderedPartitionsCount (n-j) := by
  rw [orderedPartitions_combinatorial_convolution n hn,orderedFirstBlockConvolution_Icc]

/-- The true ordered-partition EGF also satisfies D=1+(exp-1)D. 
Math Workspace anchor: h-046b2f22a893efb8
-/
theorem orderedPartitions_egf_recurrence_identity :
    countEGF orderedPartitionsCount =
      1 + oneNonemptyBlockClass.egf * countEGF orderedPartitionsCount := by
  calc
    _ = (2-PowerSeries.exp ℚ) * countEGF orderedPartitionsCount +
      (PowerSeries.exp ℚ-1) * countEGF orderedPartitionsCount := by ring
    _ = _ := by rw [orderedPartitions_egf_identity,oneNonemptyBlock_egf]

/-- Second proof by extracting coefficients from the independently verified
EGF identity D=1+(exp-1)D. No use of the combinatorial recurrence. 
Math Workspace anchor: h-046b2f22a893efb8
-/
theorem orderedPartitions_egf_convolution (n : ℕ) (hn : 1 ≤ n) :
    orderedPartitionsCount n = orderedFirstBlockConvolution n := by
  have hident := orderedPartitions_egf_recurrence_identity
  rw [LabelledClass.egf, ← countEGF_binomial_product] at hident
  have h := congrArg (PowerSeries.coeff n) hident
  rw [countEGF_coeff,map_add,PowerSeries.coeff_one,if_neg (by omega),zero_add,countEGF_coeff] at h
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf] at h
  exact_mod_cast h

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_egf_recurrence (n : ℕ) (hn : 1 ≤ n) :
    orderedPartitionsCount n =
      ∑ j ∈ Icc 1 n, n.choose j * orderedPartitionsCount (n-j) := by
  rw [orderedPartitions_egf_convolution n hn,orderedFirstBlockConvolution_Icc]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_initial : orderedPartitionsCount 0 = 1 := by
  rw [orderedPartitionsCount_layers,Finset.sum_range_one,
      (block_counts_zero_blocks oneNonemptyBlockClass 0).1,if_pos rfl]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_values :
    orderedPartitionsCount 1=1 ∧ orderedPartitionsCount 2=3 ∧
    orderedPartitionsCount 3=13 ∧ orderedPartitionsCount 4=75 := by
  have h0 := orderedPartitions_initial
  have h1 := orderedPartitions_combinatorial_recurrence 1 (by decide)
  have h2 := orderedPartitions_combinatorial_recurrence 2 (by decide)
  have h3 := orderedPartitions_combinatorial_recurrence 3 (by decide)
  have h4 := orderedPartitions_combinatorial_recurrence 4 (by decide)
  have hI1 : Icc (1:ℕ) 1 = {1} := by decide
  have hI2 : Icc (1:ℕ) 2 = {1,2} := by decide
  have hI3 : Icc (1:ℕ) 3 = {1,2,3} := by decide
  have hI4 : Icc (1:ℕ) 4 = {1,2,3,4} := by decide
  rw [hI1] at h1
  rw [hI2] at h2
  rw [hI3] at h3
  rw [hI4] at h4
  norm_num [Finset.sum_insert,Nat.choose_succ_succ,h0] at h1 h2 h3 h4
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPole_two_range : orderedPoleRho < 2 ∧ 2 < orderedPoleRadius := by
  constructor
  · unfold orderedPoleRho
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]
  · rw [orderedPoleRadius,Real.lt_sqrt (by norm_num : (0:ℝ)≤2)]
    nlinarith [Real.pi_gt_three,sq_nonneg orderedPoleRho]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
noncomputable def orderedPartitionMain (n : ℕ) : ℝ :=
  1/(2*orderedPoleRho^(n+1))

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitionMain_pos (n : ℕ) : 0 < orderedPartitionMain n := by
  unfold orderedPartitionMain
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos orderedPoleRho_pos _))

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_error_two :
    (fun n : ℕ => (orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) -
        orderedPartitionMain n) =O[atTop] (fun n => (2:ℝ)⁻¹^n) :=
  orderedPole_asymptotic orderedPole_two_range.1 orderedPole_two_range.2

/-- Explicit relative bound. Multiplying the absolute error C/2^n by
the reciprocal of the actual positive principal coefficient gives
(2 rho C)(rho/2)^n, uniformly in n. 
Math Workspace anchor: h-046b2f22a893efb8
-/
theorem orderedPartitions_relative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |((orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) -
        orderedPartitionMain n)/orderedPartitionMain n| ≤ C * (orderedPoleRho/2)^n := by
  obtain ⟨C,hC,h⟩ := orderedPole_error_bound orderedPole_two_range.1 orderedPole_two_range.2
  refine ⟨2*orderedPoleRho*C,mul_nonneg (mul_nonneg (by norm_num) orderedPoleRho_pos.le) hC,fun n => ?_⟩
  rw [abs_div, abs_of_pos (orderedPartitionMain_pos n)]
  calc
    _ ≤ (C/(2:ℝ)^n)/orderedPartitionMain n := by
      apply div_le_div_of_nonneg_right (h n) (le_of_lt (orderedPartitionMain_pos n))
    _ = _ := by
      unfold orderedPartitionMain
      rw [div_div_eq_mul_div,div_one,pow_succ',div_pow]
      ring

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_relative_asymptotic :
    (fun n : ℕ => ((orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) -
        orderedPartitionMain n)/orderedPartitionMain n) =O[atTop]
      (fun n => (orderedPoleRho/2)^n) := by
  obtain ⟨C,hC,h⟩ := orderedPartitions_relative_bound
  apply IsBigO.of_bound C
  filter_upwards with n
  have hp : 0 ≤ (orderedPoleRho/2)^n := pow_nonneg (div_nonneg orderedPoleRho_pos.le (by norm_num)) _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp]
  exact h n

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_relative_multiply_factorial (n : ℕ) :
    ((orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) - orderedPartitionMain n) /
      orderedPartitionMain n =
    ((orderedPartitionsCount n:ℝ) - (n.factorial:ℝ)*orderedPartitionMain n) /
      ((n.factorial:ℝ)*orderedPartitionMain n) := by
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hm : orderedPartitionMain n ≠ 0 := ne_of_gt (orderedPartitionMain_pos n)
  field_simp [hf,hm]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_raw_relative_asymptotic :
    (fun n : ℕ => ((orderedPartitionsCount n:ℝ) -
        (n.factorial:ℝ)*orderedPartitionMain n)/
      ((n.factorial:ℝ)*orderedPartitionMain n)) =O[atTop]
      (fun n => (orderedPoleRho/2)^n) := by
  simp_rw [← orderedPartitions_relative_multiply_factorial]
  exact orderedPartitions_relative_asymptotic

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_relative_rate : 0 < orderedPoleRho/2 ∧ orderedPoleRho/2 < 1 := by
  constructor
  · exact div_pos orderedPoleRho_pos (by norm_num)
  · linarith [orderedPole_two_range.1]

/-- Math Workspace anchor: h-046b2f22a893efb8 -/
theorem orderedPartitions_relative_tendsto :
    Tendsto (fun n : ℕ => ((orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) -
        orderedPartitionMain n)/orderedPartitionMain n) atTop (𝓝 0) :=
  orderedPartitions_relative_asymptotic.trans_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      orderedPartitions_relative_rate.1.le orderedPartitions_relative_rate.2)

end MathLibrary.AnalyticCombinatorics
