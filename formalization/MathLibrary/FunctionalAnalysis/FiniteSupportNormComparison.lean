import MathLibrary.FunctionalAnalysis.FiniteSupportOperators
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Two norms on finitely supported sequences

Coordinate `j` in Lean denotes coordinate `j + 1` in the book. The two norms are
inherited from real `ℓ¹` and from the existing bounded-function model of `c₀₀`.
-/

open Filter Set
open scoped BigOperators BoundedContinuousFunction Topology

namespace MathLibrary.FunctionalAnalysis

local notation "RealL1Sequences" => lp (fun _ : ℕ => ℝ) 1
local notation "RealSupSequences" => (ℕ →ᵇ ℝ)
local notation "RealFiniteSupportSup" => finiteSupportSequences ℝ

/-- Regard an absolutely summable sequence as the same bounded sequence, coordinatewise. -/
noncomputable def realL1ToBounded : RealL1Sequences →L[ℝ] RealSupSequences :=
  let toBounded (x : RealL1Sequences) : RealSupSequences :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x ‖x‖ (lp.norm_apply_le_norm one_ne_zero x)
  ({ toFun := toBounded
     map_add' x y := BoundedContinuousFunction.ext fun _ => rfl
     map_smul' c x := BoundedContinuousFunction.ext fun _ => rfl } :
      RealL1Sequences →ₗ[ℝ] RealSupSequences).mkContinuous 1 fun x => by
    simpa only [one_mul] using (BoundedContinuousFunction.norm_le (norm_nonneg x)).2
      (lp.norm_apply_le_norm one_ne_zero x)

@[simp]
theorem realL1ToBounded_apply (x : RealL1Sequences) (j : ℕ) : realL1ToBounded x j = x j := rfl

/-- The finitely supported subspace of real `ℓ¹`, with its inherited sum norm. -/
noncomputable def finiteSupportL1Sequences : Submodule ℝ RealL1Sequences :=
  (finiteSupportSequences ℝ).comap realL1ToBounded.toLinearMap

local notation "RealFiniteSupportL1" => finiteSupportL1Sequences

theorem mem_finiteSupportL1Sequences_iff (x : RealL1Sequences) :
    x ∈ finiteSupportL1Sequences ↔ (Function.support x).Finite := Iff.rfl

theorem finiteSupportL1_norm (x : RealFiniteSupportL1) : ‖x‖ = ∑' j, ‖x.val j‖ := by
  change ‖x.val‖ = _
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    (lp.norm_eq_tsum_rpow (p := 1) (by simp) x.val)

/-- The identity from the sum norm to the supremum norm on the same finite sequences. -/
noncomputable def finiteSupportNormIdentity : RealFiniteSupportL1 →L[ℝ] RealFiniteSupportSup :=
  (realL1ToBounded.comp finiteSupportL1Sequences.subtypeL).codRestrict _ fun x => x.property

@[simp]
theorem finiteSupportNormIdentity_apply (x : RealFiniteSupportL1) (j : ℕ) :
    (finiteSupportNormIdentity x).val j = x.val j := rfl

theorem finiteSupportSup_norm (x : RealFiniteSupportSup) : ‖x‖ = ⨆ j, ‖x.val j‖ :=
  BoundedContinuousFunction.norm_eq_iSup_norm x.val

theorem finiteSupportNormIdentity_norm_apply_le (x : RealFiniteSupportL1) :
    ‖finiteSupportNormIdentity x‖ ≤ ‖x‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg x)).2 (lp.norm_apply_le_norm one_ne_zero x.val)

theorem finiteSupportNormIdentity_bijective : Function.Bijective finiteSupportNormIdentity := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact lp.ext (funext fun j => congrArg (fun z : RealFiniteSupportSup => z.val j) h)
  · intro y
    let x : RealL1Sequences :=
      ⟨fun j => y.val j, (memℓp_zero (f := fun j => y.val j) y.property).of_exponent_ge zero_le_one⟩
    exact ⟨⟨x, (mem_finiteSupportL1Sequences_iff x).2 y.property⟩,
      Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)⟩

/-- The inverse identity as a linear map between the two different normed spaces. -/
noncomputable def finiteSupportNormInverse : RealFiniteSupportSup →ₗ[ℝ] RealFiniteSupportL1 :=
  (LinearEquiv.ofBijective finiteSupportNormIdentity.toLinearMap
    finiteSupportNormIdentity_bijective).symm.toLinearMap

@[simp]
theorem finiteSupportNormInverse_identity (x : RealFiniteSupportL1) :
    finiteSupportNormInverse (finiteSupportNormIdentity x) = x :=
  (LinearEquiv.ofBijective finiteSupportNormIdentity.toLinearMap
    finiteSupportNormIdentity_bijective).symm_apply_apply x

@[simp]
theorem finiteSupportNormIdentity_inverse (y : RealFiniteSupportSup) :
    finiteSupportNormIdentity (finiteSupportNormInverse y) = y :=
  (LinearEquiv.ofBijective finiteSupportNormIdentity.toLinearMap
    finiteSupportNormIdentity_bijective).apply_symm_apply y

private theorem l1PrefixSum_apply (f : ℕ → ℝ) (n j : ℕ) :
    (∑ k ∈ Finset.range n, lp.single 1 k (f k) : RealL1Sequences) j =
      if j < n then f j else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range]

/-- Keep the first `n` coordinates in the sum-norm model. -/
noncomputable def l1FinitePrefix (f : ℕ → ℝ) (n : ℕ) : RealFiniteSupportL1 := by
  refine ⟨∑ j ∈ Finset.range n, lp.single 1 j (f j), (mem_finiteSupportL1Sequences_iff _).2 ?_⟩
  refine (Set.finite_lt_nat n).subset fun j hj => ?_
  have hj' : (∑ k ∈ Finset.range n, lp.single 1 k (f k) : RealL1Sequences) j ≠ 0 := hj
  change j < n
  by_contra hjn
  exact hj' (by rw [l1PrefixSum_apply, if_neg hjn])

@[simp]
theorem l1FinitePrefix_apply (f : ℕ → ℝ) (n j : ℕ) :
    (l1FinitePrefix f n).val j = if j < n then f j else 0 := l1PrefixSum_apply f n j

theorem l1FinitePrefix_norm (f : ℕ → ℝ) (n : ℕ) :
    ‖l1FinitePrefix f n‖ = ∑ j ∈ Finset.range n, ‖f j‖ := by
  change ‖(∑ j ∈ Finset.range n, lp.single 1 j (f j) : RealL1Sequences)‖ = _
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.norm_sum_single (p := 1) (by simp) f (Finset.range n))

/-- The sequence `1/2, 1/4, 1/8, …` in the ambient sum-norm space. -/
noncomputable def realGeometricL1 : RealL1Sequences :=
  ⟨fun j => (1 / 2 : ℝ) ^ (j + 1), memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_right
        (1 / 2 : ℝ))⟩

theorem realGeometricL1_apply (j : ℕ) : realGeometricL1 j = (1 / 2 : ℝ) ^ (j + 1) := rfl

theorem realGeometricL1_infinite_support : (Function.support realGeometricL1).Infinite := by
  have hs : Function.support realGeometricL1 = univ := by
    exact eq_univ_of_forall fun j => pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  simpa only [hs] using (infinite_univ : (univ : Set ℕ).Infinite)

theorem geometricL1Prefixes_norm_sub {m n : ℕ} (hmn : m ≤ n) :
    ‖l1FinitePrefix realGeometricL1 n - l1FinitePrefix realGeometricL1 m‖ =
      (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n := by
  change ‖((∑ j ∈ Finset.range n, lp.single 1 j (realGeometricL1 j)) -
    ∑ j ∈ Finset.range m, lp.single 1 j (realGeometricL1 j) : RealL1Sequences)‖ = _
  rw [← Finset.sum_Ico_eq_sub _ hmn]
  have hnorm := lp.norm_sum_single (p := 1) (by simp) (fun j => realGeometricL1 j) (Finset.Ico m n)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hnorm
  rw [hnorm]
  simp_rw [realGeometricL1_apply, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), pow_succ]
  rw [← Finset.sum_mul, geom_sum_Ico' (by norm_num : (1 / 2 : ℝ) ≠ 1) hmn]
  norm_num

theorem geometricPrefixes_tail {m n : ℕ} (hmn : m ≤ n) :
    ‖finiteSupportNormIdentity (l1FinitePrefix realGeometricL1 n) -
      finiteSupportNormIdentity (l1FinitePrefix realGeometricL1 m)‖ ≤
        ‖l1FinitePrefix realGeometricL1 n - l1FinitePrefix realGeometricL1 m‖ ∧
    ‖l1FinitePrefix realGeometricL1 n - l1FinitePrefix realGeometricL1 m‖ ≤ (1 / 2 : ℝ) ^ m := by
  constructor
  · rw [← map_sub]
    exact finiteSupportNormIdentity_norm_apply_le _
  · rw [geometricL1Prefixes_norm_sub hmn]
    exact sub_le_self _ (by positivity)

theorem geometricL1Prefixes_tendsto :
    Tendsto (fun n => (l1FinitePrefix realGeometricL1 n).val) atTop (𝓝 realGeometricL1) :=
  (lp.hasSum_single (p := 1) (by simp) realGeometricL1).tendsto_sum_nat

theorem geometricSupPrefixes_tendsto :
    Tendsto (fun n => (finiteSupportNormIdentity (l1FinitePrefix realGeometricL1 n)).val) atTop
      (𝓝 (realL1ToBounded realGeometricL1)) :=
  (realL1ToBounded.continuous.tendsto realGeometricL1).comp geometricL1Prefixes_tendsto

theorem finiteSupportNormSpaces_not_complete :
    ¬ CompleteSpace RealFiniteSupportL1 ∧ ¬ CompleteSpace RealFiniteSupportSup := by
  constructor
  · intro h
    have hc : IsClosed (finiteSupportL1Sequences : Set RealL1Sequences) :=
      (completeSpace_coe_iff_isComplete.mp h).isClosed
    have hg := hc.mem_of_tendsto geometricL1Prefixes_tendsto
      (Eventually.of_forall fun n => (l1FinitePrefix realGeometricL1 n).property)
    exact realGeometricL1_infinite_support ((mem_finiteSupportL1Sequences_iff _).1 hg)
  · intro h
    have hc : IsClosed (finiteSupportSequences ℝ : Set RealSupSequences) :=
      (completeSpace_coe_iff_isComplete.mp h).isClosed
    have hg := hc.mem_of_tendsto geometricSupPrefixes_tendsto
      (Eventually.of_forall fun n => (finiteSupportNormIdentity (l1FinitePrefix realGeometricL1 n)).property)
    exact realGeometricL1_infinite_support hg

/-- The first `n` terms are `1/n`, with all subsequent terms zero. -/
noncomputable def normalizedL1Prefix (n : ℕ) : RealFiniteSupportL1 :=
  l1FinitePrefix (fun _ => (n : ℝ)⁻¹) n

theorem normalizedL1Prefix_norm {n : ℕ} (hn : 0 < n) : ‖normalizedL1Prefix n‖ = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [normalizedL1Prefix, l1FinitePrefix_norm]
  simp [hn'.ne']

theorem normalizedL1Prefix_sup_norm {n : ℕ} (hn : 0 < n) :
    ‖finiteSupportNormIdentity (normalizedL1Prefix n)‖ = (n : ℝ)⁻¹ := by
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
  change ‖(finiteSupportNormIdentity (normalizedL1Prefix n)).val‖ = _
  apply le_antisymm
  · refine (BoundedContinuousFunction.norm_le hnonneg).2 fun j => ?_
    rw [finiteSupportNormIdentity_apply, normalizedL1Prefix, l1FinitePrefix_apply]
    split <;> simp [hnonneg]
  · have h := (finiteSupportNormIdentity (normalizedL1Prefix n)).val.norm_coe_le_norm 0
    simpa only [finiteSupportNormIdentity_apply, normalizedL1Prefix, l1FinitePrefix_apply, if_pos hn,
      Real.norm_eq_abs, abs_of_nonneg hnonneg] using h

private theorem small_normalizedL1Prefix {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ)⁻¹ < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r⁻¹)
  have hn' : 0 < (n : ℝ) := (inv_pos.mpr hr).trans hn
  refine ⟨n, by exact_mod_cast hn', ?_⟩
  simpa only [inv_inv] using (inv_lt_inv₀ hn' (inv_pos.mpr hr)).2 hn

theorem finiteSupportNormInverse_not_bounded :
    ¬ ∃ C : ℝ, ∀ y : RealFiniteSupportSup, ‖finiteSupportNormInverse y‖ ≤ C * ‖y‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hn' : 0 < (n : ℝ) := (le_max_right C 0).trans_lt hn
  have hnNat : 0 < n := by exact_mod_cast hn'
  specialize hC (finiteSupportNormIdentity (normalizedL1Prefix n))
  rw [finiteSupportNormInverse_identity, normalizedL1Prefix_norm hnNat,
    normalizedL1Prefix_sup_norm hnNat] at hC
  exact (not_lt_of_ge hC) ((mul_inv_lt_iff₀ hn').2 (by simpa using (le_max_left C 0).trans_lt hn))

theorem finiteSupportNormIdentity_no_target_ball {r : ℝ} (hr : 0 < r) :
    ¬ Metric.ball (0 : RealFiniteSupportSup) r ⊆
      finiteSupportNormIdentity '' Metric.ball (0 : RealFiniteSupportL1) 1 := by
  obtain ⟨n, hn, hsmall⟩ := small_normalizedL1Prefix hr
  intro h
  have hy : finiteSupportNormIdentity (normalizedL1Prefix n) ∈ Metric.ball (0 : RealFiniteSupportSup) r := by
    change dist (finiteSupportNormIdentity (normalizedL1Prefix n)).val (0 : RealSupSequences) < r
    rw [dist_zero_right]
    change ‖finiteSupportNormIdentity (normalizedL1Prefix n)‖ < r
    rwa [normalizedL1Prefix_sup_norm hn]
  obtain ⟨x, hx, heq⟩ := h hy
  obtain rfl := finiteSupportNormIdentity_bijective.1 heq
  change dist (normalizedL1Prefix n).val (0 : RealL1Sequences) < 1 at hx
  rw [dist_zero_right] at hx
  change ‖normalizedL1Prefix n‖ < 1 at hx
  rw [normalizedL1Prefix_norm hn] at hx
  exact (lt_irrefl 1) hx

theorem finiteSupportNormIdentity_not_open : ¬ IsOpenMap finiteSupportNormIdentity := by
  intro h
  have hopen := h _ (Metric.isOpen_ball (x := (0 : RealFiniteSupportL1)) (ε := 1))
  have hmem : (0 : RealFiniteSupportSup) ∈ finiteSupportNormIdentity '' Metric.ball (0 : RealFiniteSupportL1) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero _⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  exact finiteSupportNormIdentity_no_target_ball hr hball

/-- Counterexample 8.7: the identity between two incomplete norms is bounded
and bijective, with an unbounded inverse and no open mapping property.

Math Workspace anchor: h-783579a86dcf3950
-/
theorem finiteSupportNormIdentity_counterexample :
    (¬ CompleteSpace RealFiniteSupportL1 ∧ ¬ CompleteSpace RealFiniteSupportSup) ∧
    Function.Bijective finiteSupportNormIdentity ∧
    (∀ x, ‖finiteSupportNormIdentity x‖ ≤ ‖x‖) ∧
    (¬ ∃ C : ℝ, ∀ y, ‖finiteSupportNormInverse y‖ ≤ C * ‖y‖) ∧
    ¬ IsOpenMap finiteSupportNormIdentity :=
  ⟨finiteSupportNormSpaces_not_complete, finiteSupportNormIdentity_bijective,
    finiteSupportNormIdentity_norm_apply_le, finiteSupportNormInverse_not_bounded,
    finiteSupportNormIdentity_not_open⟩

end MathLibrary.FunctionalAnalysis
