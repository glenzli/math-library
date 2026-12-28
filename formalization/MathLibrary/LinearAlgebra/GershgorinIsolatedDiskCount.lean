import MathLibrary.LinearAlgebra.PolynomialRootCountContinuity
import Mathlib.LinearAlgebra.Matrix.Gershgorin

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Polynomial Set
open scoped BigOperators

/-- If the two complementary unions of closed Gershgorin disks are disjoint, each contains
as many roots with multiplicity as there are row indices in its group.
Math Workspace anchor: h-15107632ecc7eba0 -/
theorem gershgorin_isolated_disk_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (I : Finset (Fin n)) :
    let r (i : Fin n) : ℝ := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let D (i : Fin n) := Metric.closedBall (A i i) (r i)
    let U (J : Finset (Fin n)) := ⋃ i ∈ J, D i
    Disjoint (U I) (U Iᶜ) →
      (A.charpoly.roots.filter fun z => z ∈ U I).card = I.card ∧
      (A.charpoly.roots.filter fun z => z ∈ U Iᶜ).card = n - I.card := by
  classical
  intro r D U hDis
  let diagA := diagonal A.diag
  let γ (t : ℝ) : Matrix (Fin n) (Fin n) ℂ := diagA + (t : ℂ) • (A - diagA)
  let interval := Set.Icc (0 : ℝ) 1
  let p (t : interval) := (γ t).charpoly
  have hNonneg (i : Fin n) : 0 ≤ r i := Finset.sum_nonneg fun k _ => norm_nonneg (A i k)
  have hOwn (i : Fin n) : A i i ∈ D i := Metric.mem_closedBall_self (hNonneg i)
  have hCompact (J : Finset (Fin n)) : IsCompact (U J) :=
    J.isCompact_biUnion (fun i _ => isCompact_closedBall _ _)
  have hDiag (t : ℝ) (i : Fin n) : γ t i i = A i i := by
    simp only [γ, diagA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, Matrix.diag_apply, sub_self, smul_zero, add_zero]
  have hRadius {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
      (∑ k ∈ Finset.univ.erase i, ‖γ t i k‖) = t * r i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki := (Finset.mem_erase.mp hk).1
    have hEntry : γ t i k = (t : ℂ) * A i k := by
      have hOff : diagA i k = 0 := by simp [diagA, Matrix.diagonal_apply_ne _ hki.symm]
      simp only [γ, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hOff,
        sub_zero, zero_add, smul_eq_mul]
    rw [hEntry, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have hAllRoots (t : interval) (z : ℂ) (hz : z ∈ (p t).roots) : ∃ i, z ∈ D i := by
    have hRoot := (Polynomial.mem_roots (Matrix.charpoly_monic (γ t)).ne_zero).mp hz
    have hEigen : Module.End.HasEigenvalue (γ t).toLin' z := by
      apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      rw [Matrix.spectrum_toLin']
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hRoot
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball hEigen
    rw [hDiag, hRadius t.property.1] at hi
    have hUpper : (t : ℝ) * r i ≤ r i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right t.property.2 (hNonneg i)
    exact ⟨i, Metric.closedBall_subset_closedBall hUpper hi⟩
  have hEval : Continuous fun t : interval => fun z => (p t).eval z := by
    refine continuous_pi fun z => ?_
    simp only [p, Matrix.eval_charpoly]
    have hPath : Continuous γ := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    exact (continuous_const.sub (hPath.comp continuous_subtype_val)).matrix_det
  let leftEnd : interval := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let rightEnd : interval := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hZero : γ leftEnd = diagA := by simp [γ, leftEnd]
  have hOne : γ rightEnd = A := by simp [γ, rightEnd]
  have hDiagRoots : diagA.charpoly.roots = Finset.univ.val.map A.diag := by
    rw [show diagA = diagonal A.diag by rfl, Matrix.charpoly_diagonal]
    have hProduct : ((Finset.univ.val.map A.diag).map fun z => X - C z).prod =
        ∏ i, (X - C (A.diag i)) := by
      simp only [Multiset.map_map, Finset.prod_map_val, Function.comp_def]
    rw [← hProduct, roots_multiset_prod_X_sub_C]
  have hCount (J : Finset (Fin n)) (hJ : Disjoint (U J) (U Jᶜ)) :
      (A.charpoly.roots.filter fun z => z ∈ U J).card = J.card := by
    have hCover (t : interval) (z : ℂ) (hz : z ∈ (p t).roots) : z ∈ U J ∪ U Jᶜ := by
      obtain ⟨i, hi⟩ := hAllRoots t z hz
      by_cases h : i ∈ J
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, h, hi⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_compl.mpr h, hi⟩)
    have hInvariant := continuous_root_count_of_disjoint_compacts (n := n)
      (hCompact J) (hCompact Jᶜ) hJ p (fun _ => Matrix.charpoly_monic _)
      (fun t => by simp [p, Matrix.charpoly_natDegree_eq_dim]) hEval hCover
    have hConnected : PreconnectedSpace interval :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hEnds := hConnected.constant hInvariant (x := rightEnd) (y := leftEnd)
    change ((γ rightEnd).charpoly.roots.filter fun z => z ∈ U J).card =
      ((γ leftEnd).charpoly.roots.filter fun z => z ∈ U J).card at hEnds
    have hCenter (i : Fin n) : A.diag i ∈ U J ↔ i ∈ J := by
      constructor
      · intro hi
        by_contra hj
        have hOther : A.diag i ∈ U Jᶜ :=
          Set.mem_iUnion₂.mpr ⟨i, Finset.mem_compl.mpr hj, hOwn i⟩
        exact Set.disjoint_left.mp hJ hi hOther
      · intro hi
        exact Set.mem_iUnion₂.mpr ⟨i, hi, hOwn i⟩
    rw [hOne, hZero, hDiagRoots, Multiset.filter_map, Multiset.card_map] at hEnds
    have hIndex : (Finset.univ.filter fun i => A.diag i ∈ U J) = J := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hCenter]
    change (A.charpoly.roots.filter fun z => z ∈ U J).card =
      (Finset.univ.filter fun i => A.diag i ∈ U J).card at hEnds
    rw [hIndex] at hEnds
    exact hEnds
  have hReverse : Disjoint (U Iᶜ) (U Iᶜᶜ) := by simpa only [compl_compl] using hDis.symm
  refine ⟨hCount I hDis, ?_⟩
  simpa only [Finset.card_compl, Fintype.card_fin] using hCount Iᶜ hReverse

end MathLibrary.LinearAlgebra
