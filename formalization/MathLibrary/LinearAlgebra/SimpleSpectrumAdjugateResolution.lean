import MathLibrary.LinearAlgebra.SimpleRootSpectralProjection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Polynomial

/-- The actual normalized adjugates give all spectral projections of a complex matrix
with a full, distinct eigenvalue list. The list is exhaustive, all its roots are simple,
and evaluation of any polynomial is the sum of its values against these projections.
Math Workspace anchor: h-144b5bc519e90e25 -/
theorem exercise_200_5_adjugate_spectral_resolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin n → ℂ) (hDistinct : Function.Injective μ)
    (hEigen : ∀ i, Module.End.HasEigenvalue A.toLin' (μ i)) :
    let T : Module.End ℂ (Fin n → ℂ) := A.toLin'
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
      (A.charpoly.derivative.eval (μ i))⁻¹ • (μ i • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate
    (∀ a, T.HasEigenvalue a ↔ a ∈ Set.range μ) ∧
      (∀ i, A.charpoly.derivative.eval (μ i) ≠ 0) ∧
      (∀ i, Module.finrank ℂ (T.eigenspace (μ i)) = 1) ∧
      (∀ i j v, v ∈ T.eigenspace (μ j) → P i *ᵥ v = if i = j then v else 0) ∧
      (∑ i, P i) = 1 ∧ A = ∑ i, μ i • P i ∧
      ∀ f : ℂ[X], aeval A f = ∑ i, f.eval (μ i) • P i := by
  classical
  intro T P
  have hNonzero := A.charpoly_monic.ne_zero
  have hEquiv (a : ℂ) : T.HasEigenvalue a ↔ A.charpoly.IsRoot a := by
    simpa only [T, Matrix.charpoly_toLin'] using (Module.End.hasEigenvalue_iff_isRoot_charpoly T a)
  have hRoot (i : Fin n) : A.charpoly.IsRoot (μ i) := (hEquiv _).mp (hEigen i)
  let Λ : Finset ℂ := Finset.univ.map ⟨μ, hDistinct⟩
  have hCard : Λ.card = n := by simp [Λ]
  have hSubset : Λ ⊆ A.charpoly.roots.toFinset := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ha
    change μ i = a at hi
    subst a
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hNonzero).mpr (hRoot i))
  have hLower : n ≤ A.charpoly.roots.toFinset.card := calc
    n = Λ.card := hCard.symm
    _ ≤ A.charpoly.roots.toFinset.card := Finset.card_le_card hSubset
  have hUpper : A.charpoly.roots.card ≤ n := by
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using Polynomial.card_roots' A.charpoly
  have hToFin : A.charpoly.roots.toFinset.card ≤ A.charpoly.roots.card := Multiset.toFinset_card_le _
  have hNodup : A.charpoly.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm hToFin (hUpper.trans hLower))
  have hList : A.charpoly.roots.toFinset = Λ :=
    (Finset.eq_of_subset_of_card_le hSubset (hCard.symm ▸ hToFin.trans hUpper)).symm
  have hExhaust (a : ℂ) : T.HasEigenvalue a ↔ a ∈ Set.range μ := by
    constructor
    · intro ha
      have hm := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hNonzero).mpr ((hEquiv a).mp ha))
      rw [hList] at hm
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact hEigen i
  have hSimple (i : Fin n) : A.charpoly.derivative.eval (μ i) ≠ 0 := by
    intro hz
    have hRepeated := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hNonzero).mpr ⟨hRoot i, hz⟩
    have hCount := (Multiset.nodup_iff_count_le_one.mp hNodup) (μ i)
    rw [Polynomial.count_roots] at hCount
    exact not_lt_of_ge hCount hRepeated
  have hSpec (i : Fin n) := simple_root_spectral_projection_spec A (μ i) (hRoot i) (hSimple i)
  have hExplicit (i : Fin n) : simple_root_spectral_projection A (μ i) = P i := (hSpec i).1
  have hRange (i : Fin n) : LinearMap.range (P i).toLin' = T.eigenspace (μ i) := by
    rw [← hExplicit i]
    exact (hSpec i).2.1
  have hKer (i : Fin n) : LinearMap.ker (P i).toLin' =
      ⨆ a : {a : ℂ // a ≠ μ i}, T.maxGenEigenspace a.1 := by
    rw [← hExplicit i]
    exact (hSpec i).2.2.1
  have hIdempotent (i : Fin n) : P i * P i = P i := by
    rw [← hExplicit i]
    exact (hSpec i).2.2.2.1
  have hAP (i : Fin n) : A * P i = μ i • P i := by
    rw [← hExplicit i]
    exact (hSpec i).2.2.2.2.1
  have hDim (i : Fin n) : Module.finrank ℂ (T.eigenspace (μ i)) = 1 := by
    rw [← hRange i, ← hExplicit i]
    exact (hSpec i).2.2.2.2.2.2.1
  have hAction (i j : Fin n) (v : Fin n → ℂ) (hv : v ∈ T.eigenspace (μ j)) :
      P i *ᵥ v = if i = j then v else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have hv' : v ∈ LinearMap.range (P i).toLin' := by rwa [hRange]
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv'
      change P i *ᵥ (P i *ᵥ w) = P i *ᵥ w
      rw [Matrix.mulVec_mulVec, hIdempotent]
    · rw [if_neg hij]
      have hμ : μ j ≠ μ i := fun h => hij (hDistinct h.symm)
      have hv' : v ∈ T.maxGenEigenspace (μ j) := Module.End.eigenspace_le_maxGenEigenspace hv
      have hZero : v ∈ LinearMap.ker (P i).toLin' := by
        rw [hKer]
        exact (le_iSup (fun a : {a : ℂ // a ≠ μ i} => T.maxGenEigenspace a.1) ⟨μ j, hμ⟩) hv'
      exact LinearMap.mem_ker.mp hZero
  have hSum : (∑ i, P i) = 1 := by
    choose v hv using fun i => (hEigen i).exists_hasEigenvector
    have hIndependent := T.eigenvectors_linearIndependent' μ hDistinct v hv
    have hSpan : Submodule.span ℂ (Set.range v) = ⊤ :=
      hIndependent.span_eq_top_of_card_eq_finrank' (by simp)
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on_range hSpan
    intro i
    change (∑ j, P j) *ᵥ v i = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v i
    rw [Matrix.one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single i]
    · simpa only [if_pos rfl] using hAction i i (v i) (hv i).1
    · intro j _ hji
      simpa only [if_neg hji] using hAction j i (v i) (hv i).1
    · simp
  have hPower (i : Fin n) (k : ℕ) : A ^ k * P i = μ i ^ k • P i := by
    induction k with
    | zero => simp
    | succ k hk => rw [pow_succ' A, mul_assoc, hk, Matrix.mul_smul, hAP, smul_smul, pow_succ]
  have hEval (i : Fin n) (f : ℂ[X]) : (aeval A f) * P i = f.eval (μ i) • P i := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, add_mul, hf, hg, Polynomial.eval_add, add_smul]
    | monomial k b =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
        Matrix.smul_mul, hPower, smul_smul, Polynomial.eval_monomial]
  have hPolynomial (f : ℂ[X]) : aeval A f = ∑ i, f.eval (μ i) • P i := by
    calc
      aeval A f = aeval A f * (∑ i, P i) := by rw [hSum, mul_one]
      _ = ∑ i, f.eval (μ i) • P i := by simp only [Finset.mul_sum, hEval]
  exact ⟨hExhaust, hSimple, hDim, hAction, hSum,
    by simpa only [Polynomial.aeval_X, Polynomial.eval_X] using hPolynomial Polynomial.X, hPolynomial⟩

end MathLibrary.LinearAlgebra
