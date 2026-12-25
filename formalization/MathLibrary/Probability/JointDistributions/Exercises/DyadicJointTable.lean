import MathLibrary.Probability.DiscreteDistributions.GeometricWaiting
import MathLibrary.Probability.ConditionalExpectation.ObservedMean
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The countable triangular table of exercise 4.3
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions.Exercises

open MathLibrary.Probability.DiscreteDistributions

private theorem half_pos : (0 : ℝ) < 1 / 2 := by norm_num
private theorem half_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num

/-- The failure count of a coin with success probability one half. -/
noncomputable def dyadicFailure : Measure ℕ := geometricMeasure half_pos half_le_one

instance dyadicFailure_isProbabilityMeasure : IsProbabilityMeasure dyadicFailure :=
  isProbabilityMeasure_geometricMeasure half_pos half_le_one

/-- Two independent dyadic geometric failure counts. -/
noncomputable def dyadicJointLaw : Measure (ℕ × ℕ) := dyadicFailure.prod dyadicFailure

instance dyadicJointLaw_isProbabilityMeasure : IsProbabilityMeasure dyadicJointLaw :=
  inferInstanceAs (IsProbabilityMeasure (dyadicFailure.prod dyadicFailure))

/-- The lower positive integer, obtained by shifting the first failure count. -/
def dyadicX (w : ℕ × ℕ) : ℕ := w.1 + 1

/-- The upper positive integer, obtained by adding the second failure count. -/
def dyadicY (w : ℕ × ℕ) : ℕ := w.1 + w.2 + 1

private theorem dyadicFailure_point (n : ℕ) :
    dyadicFailure.real {n} = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [dyadicFailure, geometricMeasure, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (ENNReal.ofReal (geometricPMFReal (1 / 2) n)).toReal = _
  rw [ENNReal.toReal_ofReal (geometricPMFReal_nonneg half_pos half_le_one), geometricPMFReal]
  norm_num [pow_succ]

private theorem dyadicRecord_point (n d : ℕ) :
    dyadicJointLaw.real {(n,d)} = (1 / 2 : ℝ) ^ (n + d + 2) := by
  rw [dyadicJointLaw, measureReal_def, ← singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, dyadicFailure_point,
    dyadicFailure_point, ← pow_add]
  congr 1
  omega

/-- The normalized model gives precisely the proposed triangular cell weights. -/
theorem dyadicJoint_atom (i j : ℕ) (hi : 0 < i) :
    dyadicJointLaw.real {w | dyadicX w = i ∧ dyadicY w = j} =
      if i ≤ j then (1 / 2 : ℝ) ^ (j + 1) else 0 := by
  split_ifs with h
  · have hset : {w | dyadicX w = i ∧ dyadicY w = j} = {(i - 1,j - i)} := by
      ext w
      rcases w with ⟨n,d⟩
      simp only [dyadicX, dyadicY, mem_setOf_eq, mem_singleton_iff, Prod.mk.injEq]
      omega
    rw [hset, dyadicRecord_point]
    congr 1
    omega
  · have hset : {w | dyadicX w = i ∧ dyadicY w = j} = ∅ := by
      ext w
      rcases w with ⟨n,d⟩
      change (n + 1 = i ∧ n + d + 1 = j) ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨hi', hj'⟩
      exact h (by omega)
    simp [hset]

private theorem dyadicX_map : dyadicJointLaw.map dyadicX = dyadicFailure.map Nat.succ := by
  change dyadicJointLaw.map (Nat.succ ∘ Prod.fst) = _
  rw [← Measure.map_map Measurable.of_discrete measurable_fst, dyadicJointLaw,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- The two margins in the original positive-integer indexing. -/
theorem dyadicJoint_marginals :
    (∀ i : ℕ, 0 < i → dyadicJointLaw.real {w | dyadicX w = i} = (1 / 2 : ℝ) ^ i) ∧
    (∀ j : ℕ, 0 < j → dyadicJointLaw.real {w | dyadicY w = j} =
      (j : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) := by
  constructor
  · intro i hi
    have hK : dyadicX ⁻¹' ({i} : Set ℕ) = {w | dyadicX w = i} := rfl
    rw [← hK, measureReal_def, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      dyadicX_map, ← measureReal_def]
    have hm := (geometric_waiting_mass half_pos half_le_one).2 (i - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hm
    rw [dyadicFailure, hm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_succ,
      Nat.sub_add_cancel (show 1 ≤ i by omega)]
  · intro j hj
    let cell : Fin j → Set (ℕ × ℕ) := fun n ↦ {((n : ℕ),j - 1 - (n : ℕ))}
    have hset : {w | dyadicY w = j} = ⋃ n : Fin j, cell n := by
      ext w
      rcases w with ⟨n,d⟩
      simp only [dyadicY, mem_setOf_eq, mem_iUnion, cell, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro he
        refine ⟨⟨n,by omega⟩, rfl, by dsimp; omega⟩
      · rintro ⟨m,hm,hd⟩
        have hlt := m.isLt
        omega
    have hDisj : Pairwise (fun n m ↦ Disjoint (cell n) (cell m)) := by
      intro n m h
      exact disjoint_singleton.mpr (fun he ↦ h (Fin.ext (congrArg Prod.fst he)))
    rw [hset, measureReal_iUnion_fintype hDisj (fun _ ↦ measurableSet_singleton _)]
    calc
      (∑ n : Fin j, dyadicJointLaw.real (cell n)) = ∑ _n : Fin j, (1 / 2 : ℝ) ^ (j + 1) := by
        refine Finset.sum_congr rfl (fun n _ ↦ ?_)
        change dyadicJointLaw.real {((n : ℕ),j - 1 - n)} = _
        rw [dyadicRecord_point]
        congr 1
        have hn := n.isLt
        omega
      _ = _ := by simp [nsmul_eq_mul]

/-- The row normalization is uniform on the integers from one through the observed value. -/
theorem dyadicJoint_conditional_atom (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (dyadicJointLaw[|{w | dyadicY w = j}]).real {w | dyadicX w = i} =
      if i ≤ j then 1 / (j : ℝ) else 0 := by
  let B : Set (ℕ × ℕ) := {w | dyadicY w = j}
  let A : Set (ℕ × ℕ) := {w | dyadicX w = i}
  have hRatio : (dyadicJointLaw[|B]).real A =
      dyadicJointLaw.real (A ∩ B) / dyadicJointLaw.real B := by
    simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv, mul_comm, inter_comm]
  change (dyadicJointLaw[|B]).real A = _
  rw [hRatio]
  have hB : dyadicJointLaw.real B = (j : ℝ) * (1 / 2 : ℝ) ^ (j + 1) :=
    dyadicJoint_marginals.2 j hj
  change dyadicJointLaw.real {w | dyadicX w = i ∧ dyadicY w = j} / dyadicJointLaw.real B = _
  rw [dyadicJoint_atom i j hi, hB]
  split_ifs
  · have hPow : (1 / 2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp
  · exact zero_div _

/-- The gap is the second coordinate, and it is independent of the lower value. -/
theorem dyadicJoint_gap_independent :
    IndepFun dyadicX (fun w ↦ dyadicY w - dyadicX w) dyadicJointLaw := by
  have h : (fun w ↦ dyadicY w - dyadicX w) = Prod.snd := by
    funext w
    simp [dyadicY, dyadicX]
  rw [h]
  exact indepFun_prod (Measurable.of_discrete (f := Nat.succ)) measurable_id

/-- The difference has the geometric failure-count marginal on the nonnegative integers. -/
theorem dyadicJoint_gap_mass (d : ℕ) :
    dyadicJointLaw.real {w | dyadicY w - dyadicX w = d} = (1 / 2 : ℝ) ^ (d + 1) := by
  have hGap (w : ℕ × ℕ) : dyadicY w - dyadicX w = w.2 := by simp [dyadicY, dyadicX]
  simp only [hGap]
  change dyadicJointLaw.real (Prod.snd ⁻¹' {d}) = _
  rw [measureReal_def, ← Measure.map_apply measurable_snd (measurableSet_singleton _),
    dyadicJointLaw, Measure.map_snd_prod, measure_univ, one_smul, ← measureReal_def,
    dyadicFailure_point]

/-- The conditional law is the uniform law on the first j positive integers. -/
theorem dyadicJoint_conditional_law (j : ℕ) (hj : 0 < j) :
    letI : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
    (dyadicJointLaw[|{w | dyadicY w = j}]).map dyadicX =
      (PMF.uniformOfFintype (Fin j)).toMeasure.map (fun n : Fin j ↦ n.val + 1) := by
  letI : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  let B : Set (ℕ × ℕ) := {w | dyadicY w = j}
  let U := (PMF.uniformOfFintype (Fin j)).toMeasure
  have hMass : 0 < dyadicJointLaw.real B := by
    change 0 < dyadicJointLaw.real {w | dyadicY w = j}
    rw [dyadicJoint_marginals.2 j hj]
    positivity
  haveI : IsProbabilityMeasure (dyadicJointLaw[|B]) :=
    cond_isProbabilityMeasure ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp hMass.ne')
  change (dyadicJointLaw[|B]).map dyadicX = U.map (fun n : Fin j ↦ n.val + 1)
  refine Measure.ext_of_singleton (fun i ↦ ?_)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton i),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton i)]
  change (dyadicJointLaw[|B]).real {w | dyadicX w = i} =
    U.real ((fun n : Fin j ↦ (n : ℕ) + 1) ⁻¹' {i})
  by_cases hi : 0 < i
  · change (dyadicJointLaw[|{w | dyadicY w = j}]).real {w | dyadicX w = i} = _
    rw [dyadicJoint_conditional_atom i j hi hj]
    split_ifs with hij
    · let k : Fin j := ⟨i - 1,by omega⟩
      have hPre : (fun n : Fin j ↦ (n : ℕ) + 1) ⁻¹' {i} = {k} := by
        ext n
        simp only [mem_preimage, mem_singleton_iff, ← Fin.val_inj, k]
        omega
      change _ = (PMF.uniformOfFintype (Fin j)).toMeasure.real _
      rw [hPre, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
    · have hPre : (fun n : Fin j ↦ (n : ℕ) + 1) ⁻¹' {i} = ∅ := by
        ext n
        change (n : ℕ) + 1 = i ↔ False
        have hn := n.isLt
        refine ⟨?_, False.elim⟩
        intro hi'
        exact hij (by omega)
      simp [hPre]
  · have hi₀ : i = 0 := by omega
    subst i
    have h0 : {w | dyadicX w = 0} = ∅ := by ext w; simp [dyadicX]
    have hU0 : (fun n : Fin j ↦ (n : ℕ) + 1) ⁻¹' {0} = ∅ := by ext n; simp
    simp [h0,hU0]

/-- Every positive upper value gives the arithmetic mean of the uniform row. -/
theorem dyadicJoint_conditional_mean (j : ℕ) (hj : 0 < j) :
    (∫ w, (dyadicX w : ℝ) ∂(dyadicJointLaw[|{w | dyadicY w = j}])) = ((j : ℝ) + 1) / 2 := by
  letI : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  let cast : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hCast : Measurable cast := Measurable.of_discrete
  let μ := dyadicJointLaw[|{w | dyadicY w = j}]
  change (∫ w, cast (dyadicX w) ∂μ) = _
  rw [← integral_map (Measurable.of_discrete (f := dyadicX)).aemeasurable
    hCast.aestronglyMeasurable, dyadicJoint_conditional_law j hj,
    integral_map Measurable.of_discrete.aemeasurable hCast.aestronglyMeasurable, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
    smul_eq_mul, cast, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
  have hSum (n : ℕ) : (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = (n : ℝ) * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  rw [Finset.sum_fin_eq_sum_range]
  have hIndex :
      (∑ k ∈ Finset.range j, (if k < j then (k : ℝ) + 1 else 0)) =
        ∑ k ∈ Finset.range j, ((k : ℝ) + 1) := by
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    rw [if_pos (Finset.mem_range.mp hk)]
  change (j : ℝ)⁻¹ * (∑ k ∈ Finset.range j, if k < j then (k : ℝ) + 1 else 0) = _
  rw [hIndex, hSum]
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp

/-- The lower value is integrable, and its conditional expectation is the row mean. -/
theorem dyadicJoint_condExp :
    (Integrable (fun w ↦ (dyadicX w : ℝ)) dyadicJointLaw ∧
      (∫ w, |(dyadicX w : ℝ)| ∂dyadicJointLaw) = 2) ∧
    (dyadicJointLaw[(fun w ↦ (dyadicX w : ℝ)) | MeasurableSpace.comap dyadicY inferInstance]
      =ᵐ[dyadicJointLaw] fun w ↦ ((dyadicY w : ℝ) + 1) / 2) := by
  let cast : ℕ → ℝ := fun n ↦ (n : ℝ)
  let X : ℕ × ℕ → ℝ := fun w ↦ cast (dyadicX w)
  have hCast : Measurable cast := Measurable.of_discrete
  have hX : Measurable dyadicX := Measurable.of_discrete
  have hY : Measurable dyadicY := Measurable.of_discrete
  have hIntegrable : Integrable X dyadicJointLaw := by
    apply (integrable_map_measure hCast.aestronglyMeasurable hX.aemeasurable).mp
    rw [dyadicX_map, dyadicFailure]
    exact (geometric_waiting_mean half_pos half_le_one).1
  have hInt : (∫ w, X w ∂dyadicJointLaw) = 2 := by
    change (∫ w, cast (dyadicX w) ∂dyadicJointLaw) = _
    rw [← integral_map hX.aemeasurable hCast.aestronglyMeasurable, dyadicX_map, dyadicFailure]
    simpa [cast] using (geometric_waiting_mean half_pos half_le_one).2
  have hAbs : (∫ w, |X w| ∂dyadicJointLaw) = 2 := by
    rw [← hInt]
    apply integral_congr_ae
    exact ae_of_all _ (fun w ↦ abs_of_nonneg (Nat.cast_nonneg (dyadicX w)))
  refine ⟨⟨hIntegrable,hAbs⟩, ?_⟩
  have hVersion := observedMean_ae_eq_condExp hIntegrable hY
  refine hVersion.symm.trans (ae_of_all _ fun w ↦ ?_)
  have hy : 0 < dyadicY w := by simp [dyadicY]
  let j := dyadicY w
  have hMass : (dyadicJointLaw.map dyadicY).real {j} = (j : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by
    rw [measureReal_def, Measure.map_apply hY (measurableSet_singleton _), ← measureReal_def]
    exact dyadicJoint_marginals.2 j hy
  have hnR : 0 < (dyadicJointLaw.map dyadicY).real {j} := by
    rw [hMass]
    have hj : 0 < (j : ℝ) := by exact_mod_cast hy
    positivity
  have hn : (dyadicJointLaw.map dyadicY) {j} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hnR.ne'
  have hAtom := observedMean_at_atom hIntegrable hY hn observedMean_measurable hVersion
  change observedMean dyadicJointLaw X dyadicY j = _
  rw [hAtom, measureReal_def, Measure.map_apply hY (measurableSet_singleton _)]
  calc
    _ = ∫ w', X w' ∂(dyadicJointLaw[|dyadicY ⁻¹' {j}]) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
    _ = _ := dyadicJoint_conditional_mean j hy

end MathLibrary.Probability.JointDistributions.Exercises
