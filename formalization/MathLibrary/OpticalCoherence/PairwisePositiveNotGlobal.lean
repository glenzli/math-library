import MathLibrary.OpticalCoherence.FiniteModes

open MeasureTheory Matrix Set
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
def pairwisePositiveBadThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j=>if i=j then 1 else -3/4

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
def pairwisePositiveBadTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,-3/4;-3/4,1]

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_three_hermitian : pairwisePositiveBadThree.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i=j
  · subst j
    simp [pairwisePositiveBadThree]
  · simp [pairwisePositiveBadThree,h,Ne.symm h]

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_two_hermitian : pairwisePositiveBadTwo.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pairwisePositiveBadTwo,map_div₀]

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_three_pair_submatrix (e : Fin 2 ↪ Fin 3) :
    pairwisePositiveBadThree.submatrix e e = pairwisePositiveBadTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairwisePositiveBadThree,pairwisePositiveBadTwo,e.injective.eq_iff]

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_pair_shift_det (z : ℂ) :
    ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z)-pairwisePositiveBadTwo).det =
      (z-1/4)*(z-7/4) := by
  rw [Matrix.algebraMap_eq_diagonal,Matrix.det_fin_two]
  simp [pairwisePositiveBadTwo,Matrix.sub_apply]
  ring

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_pair_complex_spectrum (z : ℂ) :
    z ∈ spectrum ℂ pairwisePositiveBadTwo ↔ z=1/4 ∨ z=7/4 := by
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_ne_iff,bad_pair_shift_det,
    mul_eq_zero,sub_eq_zero,sub_eq_zero]

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_pair_eigenvalues_exact : Set.range bad_two_hermitian.eigenvalues =
    ({1/4,7/4}:Set ℝ) := by
  ext z
  rw [←bad_two_hermitian.spectrum_real_eq_range_eigenvalues,←spectrum.algebraMap_mem_iff ℂ]
  change (z:ℂ) ∈ spectrum ℂ pairwisePositiveBadTwo ↔ z ∈ ({1/4,7/4}:Set ℝ)
  rw [bad_pair_complex_spectrum]
  have h4 : ((1/4:ℝ):ℂ)=(1/4:ℂ) := by norm_num
  have h7 : ((7/4:ℝ):ℂ)=(7/4:ℂ) := by norm_num
  rw [←h4,←h7,Complex.ofReal_inj,Complex.ofReal_inj]
  simp

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_pair_posdef : pairwisePositiveBadTwo.PosDef := by
  apply bad_two_hermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have h : bad_two_hermitian.eigenvalues i ∈ ({1/4,7/4}:Set ℝ) :=
    bad_pair_eigenvalues_exact ▸ ⟨i,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h <;> rw [h] <;> norm_num

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_three_all_pairs_positive (e : Fin 2 ↪ Fin 3) :
    ∃ h : (pairwisePositiveBadThree.submatrix e e).IsHermitian,
      (pairwisePositiveBadThree.submatrix e e).PosDef ∧
        Set.range h.eigenvalues = ({1/4,7/4}:Set ℝ) := by
  rw [bad_three_pair_submatrix]
  exact ⟨bad_two_hermitian,bad_pair_posdef,bad_pair_eigenvalues_exact⟩

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_three_pairs_actually_realized [MeasurableSpace (Option (Fin 2))]
    [DiscreteMeasurableSpace (Option (Fin 2))] (e : Fin 2 ↪ Fin 3) :
    let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Option (Fin 2)))
    IsProbabilityMeasure ν ∧
      ∃ A : Fin 2 → Option (Fin 2) → ℂ,
        (∀ j,MemLp (A j) 2 ν) ∧
        coherence ν A = pairwisePositiveBadThree.submatrix e e := by
  rw [bad_three_pair_submatrix]
  exact finite_probability_realization pairwisePositiveBadTwo bad_pair_posdef.posSemidef

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_three_negative_quadratic :
    dotProduct (star (fun _ : Fin 3 => (1:ℂ)))
      (pairwisePositiveBadThree.mulVec (fun _=>1))= -3/2 := by
  norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_succ,pairwisePositiveBadThree,Pi.star_apply,Matrix.of_apply,show (0:Fin 3)≠2 by decide,
    show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide]

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_three_not_psd : ¬ pairwisePositiveBadThree.PosSemidef := by
  intro hp
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp).2 (fun _ => (1:ℂ))
  rw [bad_three_negative_quadratic,Complex.nonneg_iff] at h
  norm_num at h

/-- Math Workspace anchor: h-332371dec9967074。真实两两正定而非全局正半定的矩阵与概率实现。 -/
theorem bad_three_no_actual_realization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Fin 3 → Ω → ℂ) (hA : ∀ i,MemLp (A i) 2 μ) :
    coherence μ A ≠ pairwisePositiveBadThree := by
  intro h
  have hh := (coherence_quadratic hA (fun _=>1)).2.1
  rw [h] at hh
  exact bad_three_not_psd hh

end MathLibrary.OpticalCoherence
