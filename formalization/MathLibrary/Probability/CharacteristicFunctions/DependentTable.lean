import MathLibrary.Probability.CharacteristicFunctions.CharacteristicLaws
import MathLibrary.Probability.JointDistributions.JointTables

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.CharacteristicFunctions

open MathLibrary.Probability.JointDistributions

/-- The numerator table on the nine ordered records. -/
def dependentTableWeight (a : Fin 3 × Fin 3) : ℕ :=
  ![![2,3,1], ![1,2,3], ![3,1,2]] a.1 a.2

/-- The normalized table is an actual joint law. -/
noncomputable def dependentTablePMF : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal ((dependentTableWeight a : ℝ) / 18)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← ENNReal.ofReal_one]
    congr 1
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_three,dependentTableWeight,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail])

theorem dependentTable_cell (a : Fin 3 × Fin 3) :
    (dependentTablePMF a).toReal = (dependentTableWeight a : ℝ) / 18 := by
  rw [dependentTablePMF,PMF.ofFintype_apply,ENNReal.toReal_ofReal (by positivity)]

theorem dependentTable_marginals (i : Fin 3) :
    (dependentTablePMF.map Prod.fst i).toReal = 1/3 ∧
    (dependentTablePMF.map Prod.snd i).toReal = 1/3 := by
  rw [joint_fst_mass, joint_snd_mass,tsum_fintype,tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ dependentTablePMF.apply_ne_top _),
    ENNReal.toReal_sum (fun _ _ ↦ dependentTablePMF.apply_ne_top _)]
  fin_cases i <;>
    norm_num [Fin.sum_univ_three,dependentTable_cell,dependentTableWeight,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]

def dependentTableSum (a : Fin 3 × Fin 3) : Fin 5 :=
  ⟨a.1.val + a.2.val, by have := a.1.isLt; have := a.2.isLt; omega⟩

theorem dependentTable_sum_mass (k : Fin 5) :
    (dependentTablePMF.map dependentTableSum k).toReal = ![(1/9:ℝ),2/9,3/9,2/9,1/9] k := by
  classical
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · calc
      _ = ∑ a : Fin 3 × Fin 3,
          if k.val = a.1.val + a.2.val then (dependentTableWeight a : ℝ) / 18 else 0 := by
        refine Finset.sum_congr rfl (fun a _ ↦ ?_)
        have hEq : (k = dependentTableSum a) ↔ k.val = a.1.val + a.2.val := Fin.ext_iff
        by_cases h : k.val = a.1.val + a.2.val
        · rw [if_pos (hEq.mpr h),if_pos h,dependentTable_cell]
        · rw [if_neg (fun he ↦ h (hEq.mp he)),if_neg h,ENNReal.toReal_zero]
      _ = _ := by
        fin_cases k <;> norm_num [Fintype.sum_prod_type,Fin.sum_univ_three,dependentTableWeight,
          Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail] <;>
          first | decide | (split_ifs with h <;> first | omega | norm_num)
  · intro a ha
    split_ifs
    · exact dependentTablePMF.apply_ne_top _
    · exact ENNReal.zero_ne_top

def dependentTableX (a : Fin 3 × Fin 3) : ℝ := (a.1.val : ℝ)

def dependentTableY (a : Fin 3 × Fin 3) : ℝ := (a.2.val : ℝ)

/-- The cell at X=0, Y=1 witnesses dependence on the actual real-valued readouts. -/
theorem dependentTable_not_independent :
    ¬ IndepFun dependentTableX dependentTableY dependentTablePMF.toMeasure := by
  let μ := dependentTablePMF.toMeasure
  let A : Set (Fin 3 × Fin 3) := Prod.fst ⁻¹' {0}
  let B : Set (Fin 3 × Fin 3) := Prod.snd ⁻¹' {1}
  have hx : dependentTableX ⁻¹' ({0} : Set ℝ) = A := by
    ext a
    simp [dependentTableX,A,← Fin.val_eq_zero_iff]
  have hy : dependentTableY ⁻¹' ({1} : Set ℝ) = B := by
    ext a
    change ((a.2.val : ℝ) = 1) ↔ a.2 = 1
    rw [Fin.ext_iff]
    change ((a.2.val : ℝ) = 1) ↔ a.2.val = 1
    exact_mod_cast (Iff.rfl : (a.2.val = 1) ↔ a.2.val = 1)
  have hAB : A ∩ B = {((0,1) : Fin 3 × Fin 3)} := by
    ext a
    simp [A,B,Prod.ext_iff]
  have hA : μ.real A = 1/3 := by
    change dependentTablePMF.toMeasure.real (Prod.fst ⁻¹' ({0} : Set (Fin 3))) = _
    rw [← map_measureReal_apply measurable_fst (measurableSet_singleton _),
      PMF.toMeasure_map Prod.fst _ measurable_fst,measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (dependentTable_marginals 0).1
  have hB : μ.real B = 1/3 := by
    change dependentTablePMF.toMeasure.real (Prod.snd ⁻¹' ({1} : Set (Fin 3))) = _
    rw [← map_measureReal_apply measurable_snd (measurableSet_singleton _),
      PMF.toMeasure_map Prod.snd _ measurable_snd,measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (dependentTable_marginals 1).2
  have hJoint : μ.real (A ∩ B) = 1/6 := by
    change dependentTablePMF.toMeasure.real (A ∩ B) = _
    rw [hAB,measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      dependentTable_cell]
    norm_num [dependentTableWeight,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]
  intro h
  have hProb := h.measure_inter_preimage_eq_mul ({0}:Set ℝ) ({1}:Set ℝ)
    (measurableSet_singleton _) (measurableSet_singleton _)
  rw [hx,hy] at hProb
  have hReal := congrArg ENNReal.toReal hProb
  rw [ENNReal.toReal_mul] at hReal
  change μ.real (A ∩ B) = μ.real A * μ.real B at hReal
  rw [hJoint,hA,hB] at hReal
  norm_num at hReal

private theorem pmf_readout_composition {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype A] [Fintype B] (p : PMF A)
    (f : A → B) (g : B → ℝ) :
    p.toMeasure.map (g ∘ f) = (p.map f).toMeasure.map g := by
  have hf : Measurable f := Measurable.of_discrete
  have hg : Measurable g := Measurable.of_discrete
  rw [← Measure.map_map hg hf, PMF.toMeasure_map _ _ hf]

/-- For an integer reading the phase is a natural power of the unit phase. -/
private theorem nat_readout_phase (t : ℝ) (k : ℕ) :
    Complex.exp ((↑(t * (k : ℝ)) : ℂ) * I) = (Complex.exp (t * I)) ^ k := by
  push_cast
  rw [show (t : ℂ) * (k : ℂ) * I = (k : ℂ) * (t * I) by ring,Complex.exp_nat_mul]

/-- The joint table has the same sum law as the independent uniform product, and hence
the one-frequency characteristic product equality despite its dependent coordinates. -/
theorem dependentTable_characteristic_product (t : ℝ) :
    let μ := dependentTablePMF.toMeasure
    charFun (μ.map (fun a ↦ dependentTableX a + dependentTableY a)) t =
      charFun (μ.map dependentTableX) t * charFun (μ.map dependentTableY) t := by
  let z := Complex.exp (t * I)
  let F (i : Fin 3) : ℝ := i.val
  let G (k : Fin 5) : ℝ := k.val
  have hX : dependentTableX = F ∘ Prod.fst := rfl
  have hY : dependentTableY = F ∘ Prod.snd := rfl
  have hSum : (fun a ↦ dependentTableX a + dependentTableY a) = G ∘ dependentTableSum := by
    ext a
    simp [dependentTableX,dependentTableY,dependentTableSum,G]
  change charFun (dependentTablePMF.toMeasure.map _) t = _
  rw [hSum,hX,hY,pmf_readout_composition,pmf_readout_composition,pmf_readout_composition,
    charFun_finite_readout,charFun_finite_readout,charFun_finite_readout]
  simp only [F,G,nat_readout_phase, (dependentTable_marginals _).1, (dependentTable_marginals _).2,
    dependentTable_sum_mass]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  norm_num [Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]
  ring

end MathLibrary.Probability.CharacteristicFunctions
