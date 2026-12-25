import MathLibrary.LinearAlgebra.Eigenvalues
import MathLibrary.LinearAlgebra.NilpotentJordanChains
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

namespace MathLibrary.LinearAlgebra

open Module Polynomial
open scoped BigOperators

section PrimaryDecomposition

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- 广义特征空间直和. A split characteristic polynomial gives the specified primary
  kernels and the polynomial coordinate projections of their internal direct sum. -/
theorem generalized_eigenspaces_polynomial_projections {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : End K V) (values : ι → K) (multiplicity : ι → ℕ) (h_distinct : Function.Injective values)
    (h_charpoly : T.charpoly = ∏ i, (X - C (values i)) ^ multiplicity i) :
    let G := fun i : ι => T.maxGenEigenspace (values i)
    (∀ i : ι, G i = LinearMap.ker (aeval T ((X - C (values i)) ^ multiplicity i))) ∧
      DirectSum.IsInternal G ∧
      ∃ p : ι → K[X], (∑ i, aeval T (p i)) = 1 ∧
        (∀ (i : ι) (v : V), aeval T (p i) v ∈ G i) ∧
        (∀ (i : ι) (v : V), v ∈ G i → aeval T (p i) v = v) ∧
        ∀ (i j : ι), i ≠ j → ∀ v : V, v ∈ G j → aeval T (p i) v = 0 := by
  classical
  intro G
  let factor : ι → K[X] := fun i => (X - C (values i)) ^ multiplicity i
  let other : ι → K[X] := fun i => ∏ j ∈ Finset.univ.erase i, factor j
  have h_coprime (i j : ι) (h : i ≠ j) : IsCoprime (factor i) (factor j) :=
    (Polynomial.pairwise_coprime_X_sub_C h_distinct h).pow
  have h_other_coprime (i : ι) : IsCoprime (other i) (factor i) :=
    IsCoprime.prod_left fun j hj => h_coprime j i (Finset.mem_erase.mp hj).1
  choose b c h_bezout using h_other_coprime
  let p : ι → K[X] := fun i => b i * other i
  have h_whole (i : ι) : factor i * other i = T.charpoly := by
    rw [h_charpoly]
    exact Finset.mul_prod_erase Finset.univ factor (Finset.mem_univ i)
  have h_dvd (i j : ι) (h : j ≠ i) : factor j ∣ p i :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem factor (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)) _
  have h_sum_dvd : T.charpoly ∣ 1 - ∑ i, p i := by
    rw [h_charpoly]
    apply Finset.prod_dvd_of_coprime (fun i _ j _ h => h_coprime i j h)
    intro j _
    have h_j : factor j ∣ 1 - p j := by
      use c j
      change 1 - b j * other j = factor j * c j
      rw [← h_bezout j]
      ring
    have h_rest : factor j ∣ ∑ i ∈ Finset.univ.erase j, p i :=
      Finset.dvd_sum fun i hi => h_dvd i j (Finset.mem_erase.mp hi).1.symm
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ j), sub_add_eq_sub_sub]
    exact dvd_sub h_j h_rest
  have h_sum : (∑ i, aeval T (p i)) = 1 := by
    obtain ⟨q, hq⟩ := h_sum_dvd
    have he : aeval T (1 - ∑ i, p i) = 0 := by
      rw [hq, map_mul, LinearMap.aeval_self_charpoly, zero_mul]
    rw [map_sub, map_one, map_sum, sub_eq_zero] at he
    exact he.symm
  have h_image (i : ι) (v : V) : aeval T (p i) v ∈ LinearMap.ker (aeval T (factor i)) := by
    rw [LinearMap.mem_ker, ← End.mul_apply, ← map_mul]
    have h_product : factor i * p i = T.charpoly * b i := by rw [← h_whole]; simp [p]; ring
    rw [h_product, map_mul, LinearMap.aeval_self_charpoly, zero_mul, LinearMap.zero_apply]
  have h_fix_kernel (i : ι) (v : V) (hv : v ∈ LinearMap.ker (aeval T (factor i))) :
      aeval T (p i) v = v := by
    have he := congrArg (fun q : K[X] => aeval T q v) (h_bezout i)
    simpa only [p, map_add, map_mul (aeval T) (c i), map_one, LinearMap.add_apply, End.mul_apply,
      LinearMap.mem_ker.mp hv, map_zero, add_zero, End.one_apply] using he
  have h_zero_other (i j : ι) (h : i ≠ j) (v : V)
      (hv : v ∈ LinearMap.ker (aeval T (factor j))) : aeval T (p i) v = 0 := by
    obtain ⟨q, hq⟩ := h_dvd i j h.symm
    rw [hq, mul_comm, map_mul, End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
  have h_small (i : ι) : LinearMap.ker (aeval T (factor i)) ≤ G i := by
    have he : aeval T (factor i) = (T - values i • (1 : End K V)) ^ multiplicity i := by
      simp [factor, Algebra.algebraMap_eq_smul_one]
    rw [he, ← End.genEigenspace_nat]
    exact (T.genEigenspace (values i)).monotone le_top
  have h_independent : iSupIndep G := T.independent_maxGenEigenspace.comp h_distinct
  have h_eq (i : ι) : G i = LinearMap.ker (aeval T (factor i)) := by
    refine le_antisymm (fun v hv => ?_) (h_small i)
    have h_ignore : ∀ j : ι, j ≠ i → aeval T (p j) v = 0 := by
      intro j hji
      have h_commutes : Commute (aeval T (p j)) T := by
        simpa only [aeval_X] using (Commute.all (p j) (X : K[X])).map (aeval T)
      have h_in_i : aeval T (p j) v ∈ G i := T.mapsTo_maxGenEigenspace_of_comm h_commutes.symm _ hv
      have h_in_j : aeval T (p j) v ∈ G j := h_small j (h_image j v)
      exact Submodule.disjoint_def.mp (h_independent.pairwiseDisjoint hji.symm) _ h_in_i h_in_j
    have h_value : (∑ j, aeval T (p j) v) = aeval T (p i) v :=
      Finset.sum_eq_single i (fun j _ hji => h_ignore j hji) (by simp)
    rw [← LinearMap.sum_apply, h_sum, End.one_apply] at h_value
    rw [h_value]
    exact h_image i v
  have h_span : iSup G = ⊤ := by
    apply top_unique
    intro v _
    have h_value : (∑ i, aeval T (p i) v) = v := by
      rw [← LinearMap.sum_apply, h_sum, End.one_apply]
    rw [← h_value]
    exact Submodule.sum_mem _ fun i _ => (le_iSup G i) (h_small i (h_image i v))
  refine ⟨h_eq, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h_independent h_span,
    p, h_sum, fun i v => h_small i (h_image i v), ?_, ?_⟩
  · intro i v hv
    exact h_fix_kernel i v (h_eq i ▸ hv)
  · intro i j h v hv
    exact h_zero_other i j h v (h_eq j ▸ hv)

open scoped Classical in
private theorem split_characteristic_factors (T : End K V) (h_split : T.charpoly.Splits) :
    T.charpoly = ∏ i : T.charpoly.roots.toFinset, (X - C (i : K)) ^ T.charpoly.rootMultiplicity (i : K) := by
  calc
    T.charpoly = (T.charpoly.roots.map fun x => X - C x).prod :=
      h_split.eq_prod_roots_of_monic T.charpoly_monic
    _ = _ := by
      rw [Polynomial.prod_multiset_root_eq_finset_root]
      exact (Finset.prod_coe_sort _ (fun i : K => (X - C i) ^ T.charpoly.rootMultiplicity i)).symm

/-- 可对角化部分与幂零部分. Splitting over the given field produces commuting
  polynomial summands, with the first summand acting by its scalar on each primary space. -/
theorem split_endomorphism_commuting_polynomial_decomposition (T : End K V)
    (h_split : T.charpoly.Splits) :
    ∃ (S N : End K V), T = S + N ∧ IsNilpotent N ∧ Commute S N ∧
      (∃ b : Basis (Fin (finrank K V)) K V, ∀ j, ∃ μ : K, S.HasEigenvector μ (b j)) ∧
      (∃ s n : K[X], S = aeval T s ∧ N = aeval T n) ∧
      ∀ (μ : K) (v : V), v ∈ T.maxGenEigenspace μ → S v = μ • v := by
  classical
  let roots := T.charpoly.roots.toFinset
  let eigenvalue : roots → K := Subtype.val
  let multiplicity : roots → ℕ := fun μ => T.charpoly.rootMultiplicity μ.val
  have h_factorization : T.charpoly = ∏ i, (X - C (eigenvalue i)) ^ multiplicity i :=
    split_characteristic_factors T h_split
  obtain ⟨_, h_internal, p, _, h_image, h_fix, h_zero⟩ :=
    generalized_eigenspaces_polynomial_projections T eigenvalue multiplicity Subtype.val_injective
      h_factorization
  let s := ∑ i : roots, C (eigenvalue i) * p i
  let S := aeval T s
  let N := T - S
  have h_act (i : roots) (v : V) (hv : v ∈ T.maxGenEigenspace (eigenvalue i)) : S v = eigenvalue i • v := by
    simp only [S, s, map_sum, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.sum_apply, End.mul_apply, LinearMap.smul_apply, End.one_apply]
    rw [Finset.sum_eq_single i]
    · rw [h_fix i v hv]
    · intro j _ hji
      rw [h_zero j i hji v hv, smul_zero]
    · simp
  have h_act_all (μ : K) (v : V) (hv : v ∈ T.maxGenEigenspace μ) : S v = μ • v := by
    by_cases h_root : μ ∈ roots
    · exact h_act ⟨μ, h_root⟩ v hv
    · have h_bot : T.maxGenEigenspace μ = ⊥ := by
        by_contra hne
        have h_unif : T.HasUnifEigenvalue μ ⊤ := hne
        have h_eigen : T.HasEigenvalue μ := h_unif.lt zero_lt_one
        have hroot := (End.hasEigenvalue_iff_isRoot_charpoly T μ).mp h_eigen
        exact h_root (Multiset.mem_toFinset.mpr ((mem_roots T.charpoly_monic.ne_zero).mpr hroot))
      have hz : v = 0 := by simpa only [Submodule.mem_bot] using (h_bot ▸ hv : v ∈ (⊥ : Submodule K V))
      simp [hz]
  have h_span_S : (⨆ μ : K, S.eigenspace μ) = ⊤ := by
    apply top_unique
    rw [← h_internal.submodule_iSup_eq_top]
    exact iSup_le fun i v hv => Submodule.mem_iSup_of_mem (eigenvalue i) (End.mem_eigenspace_iff.mpr (h_act i v hv))
  have h_N : aeval T (X - s) = N := by simp [N, S]
  have h_comm : Commute S N := by
    rw [← h_N]
    exact (Commute.all s (X - s)).map (aeval T)
  have h_nil : IsNilpotent N := by
    refine ⟨finrank K V, LinearMap.ker_eq_top.mp ?_⟩
    apply top_unique
    rw [← h_internal.submodule_iSup_eq_top]
    apply iSup_le
    intro i v hv
    let μ := eigenvalue i
    let B := T - μ • (1 : End K V)
    have h_B : B = aeval T (X - C μ) := by simp [B, Algebra.algebraMap_eq_smul_one]
    have h_B_comm : Commute T B := by
      rw [h_B]
      simpa only [aeval_X] using (Commute.all (X : K[X]) (X - C μ)).map (aeval T)
    have h_step (w : V) (hw : w ∈ T.maxGenEigenspace μ) : N w = B w := by
      simp [N, B, h_act_all μ w hw, LinearMap.sub_apply]
    have h_stay (k : ℕ) : (B ^ k) v ∈ T.maxGenEigenspace μ := by
      rw [End.coe_pow]
      exact ((T.mapsTo_maxGenEigenspace_of_comm h_B_comm μ).iterate k) hv
    have h_pow (k : ℕ) : (N ^ k) v = (B ^ k) v := by
      induction k with
      | zero => rw [pow_zero, pow_zero]
      | succ k ih =>
        simp only [pow_succ', End.mul_apply, ih, h_step _ (h_stay k)]
    rw [LinearMap.mem_ker, h_pow]
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.genEigenspace_nat,
      LinearMap.mem_ker] at hv
    exact hv
  exact ⟨S, N, by change T = S + (T - S); rw [add_comm, sub_add_cancel], h_nil, h_comm,
    (eigenbasis_iff_eigenspaces_span S).mpr h_span_S, ⟨s, X - s, rfl, h_N.symm⟩, h_act_all⟩

omit [FiniteDimensional K V] in
/-- `ch12-ex04`. Any commuting decomposition with a diagonalizable and a nilpotent
  term agrees with the canonical one acting by scalars on the generalized eigenspaces. -/
theorem commuting_nilpotent_decomposition_unique (T D M S N : End K V)
    (h_T : T = D + M) (h_TS : T = S + N) (h_comm : Commute D M) (h_nil : IsNilpotent M)
    (h_spans : (⨆ μ : K, D.eigenspace μ) = ⊤)
    (h_act : ∀ (μ : K) (v : V), v ∈ T.maxGenEigenspace μ → S v = μ • v) : D = S ∧ M = N := by
  have h_inclusion (μ : K) : D.eigenspace μ ≤ T.maxGenEigenspace μ := by
    intro v hv
    obtain ⟨k, hk⟩ := h_nil
    rw [End.mem_maxGenEigenspace]
    refine ⟨k, ?_⟩
    have h_members (m : ℕ) : (M ^ m) v ∈ D.eigenspace μ := by
      induction m with
      | zero => simpa [End.one_apply] using hv
      | succ m ih =>
        rw [pow_succ', End.mul_apply]
        exact D.mapsTo_genEigenspace_of_comm h_comm μ 1 ih
    have h_pow (m : ℕ) : ((T - μ • (1 : End K V)) ^ m) v = (M ^ m) v := by
      induction m with
      | zero => rw [pow_zero, pow_zero]
      | succ m ih =>
        simp only [pow_succ', End.mul_apply, ih]
        have hd := End.mem_eigenspace_iff.mp (h_members m)
        rw [h_T]
        simp [LinearMap.sub_apply, hd]
    rw [h_pow, hk, LinearMap.zero_apply]
  have h_kernel : LinearMap.ker (D - S) = ⊤ := by
    apply top_unique
    rw [← h_spans]
    apply iSup_le
    intro μ v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, End.mem_eigenspace_iff.mp hv,
      h_act μ v (h_inclusion μ hv), sub_self]
  have h_DS : D = S := sub_eq_zero.mp (LinearMap.ker_eq_top.mp h_kernel)
  refine ⟨h_DS, ?_⟩
  rw [h_DS] at h_T
  exact add_left_cancel (h_T.symm.trans h_TS)

end PrimaryDecomposition

section ProjectionExercise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- `ch12-ex03`. The two degree-two polynomial projections extract the generalized
  eigenspace components and give the stated formula for every power, including zero. -/
theorem two_primary_projections_and_powers (T : End ℝ V)
    (h_char : T.charpoly = (X - 1) ^ 2 * (X + 1)) :
    let B := T - 1
    let Pminus : End ℝ V := (1 / 4 : ℝ) • B ^ 2
    let Pplus := 1 - Pminus
    LinearMap.range Pplus = T.maxGenEigenspace 1 ∧ LinearMap.range Pminus = T.maxGenEigenspace (-1) ∧
      Pplus + Pminus = 1 ∧
      (∀ v ∈ T.maxGenEigenspace 1, Pplus v = v ∧ Pminus v = 0) ∧
      (∀ v ∈ T.maxGenEigenspace (-1), Pplus v = 0 ∧ Pminus v = v) ∧
      ∀ m : ℕ, T ^ m = Pplus + (m : ℝ) • (B * Pplus) + ((-1 : ℝ) ^ m) • Pminus := by
  classical
  intro B Pminus Pplus
  let values : Fin 2 → ℝ := ![1, -1]
  let multiplicity : Fin 2 → ℕ := ![2, 1]
  have h_inj : Function.Injective values := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [values] at h
  have h_factor : T.charpoly = ∏ i, (X - C (values i)) ^ multiplicity i := by
    simpa [values, multiplicity, Fin.prod_univ_two] using h_char
  obtain ⟨h_kernel, h_internal, p, _, h_image, h_fix, h_zero⟩ :=
    generalized_eigenspaces_polynomial_projections T values multiplicity h_inj h_factor
  have h_Gpos : T.maxGenEigenspace 1 = LinearMap.ker (B ^ 2) := by
    simpa [values, multiplicity, B, Algebra.algebraMap_eq_smul_one] using h_kernel (0 : Fin 2)
  have h_Gneg : T.maxGenEigenspace (-1) = LinearMap.ker (T + 1) := by
    simpa [values, multiplicity, Algebra.algebraMap_eq_smul_one] using h_kernel (1 : Fin 2)
  have h_sum_basis : (⨆ i : Fin 2, T.maxGenEigenspace (values i)) = ⊤ :=
    h_internal.submodule_iSup_eq_top
  have h_determine {f g : End ℝ V}
      (h : ∀ (i : Fin 2) (v : V), v ∈ T.maxGenEigenspace (values i) → f v = g v) : f = g := by
    apply sub_eq_zero.mp
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← h_sum_basis]
    exact iSup_le fun i v hv => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, h i v hv, sub_self]
  have h_plus_zero (v : V) (hv : v ∈ T.maxGenEigenspace 1) : (B ^ 2) v = 0 :=
    LinearMap.mem_ker.mp (h_Gpos ▸ hv)
  have h_negative_act (v : V) (hv : v ∈ T.maxGenEigenspace (-1)) : T v = -v := by
    have he := LinearMap.mem_ker.mp (h_Gneg ▸ hv)
    simpa [add_eq_zero_iff_eq_neg] using he
  have h_Pminus_on_pos (v : V) (hv : v ∈ T.maxGenEigenspace 1) : Pminus v = 0 := by
    simp [Pminus, h_plus_zero v hv]
  have h_Pminus_on_neg (v : V) (hv : v ∈ T.maxGenEigenspace (-1)) : Pminus v = v := by
    have h_B : B v = (-2 : ℝ) • v := by
      simp [B, LinearMap.sub_apply, h_negative_act v hv]
      module
    have h_square : (B ^ 2) v = (4 : ℝ) • v := by
      rw [pow_two, End.mul_apply, h_B, map_smul, h_B, smul_smul]
      norm_num
    simp [Pminus, h_square, smul_smul]
  have h_Pplus_on_pos (v : V) (hv : v ∈ T.maxGenEigenspace 1) : Pplus v = v := by
    simp [Pplus, LinearMap.sub_apply, h_Pminus_on_pos v hv]
  have h_Pplus_on_neg (v : V) (hv : v ∈ T.maxGenEigenspace (-1)) : Pplus v = 0 := by
    simp [Pplus, LinearMap.sub_apply, h_Pminus_on_neg v hv]
  have h_Pminus : Pminus = aeval T (p 1) := by
    apply h_determine
    intro i v hv
    fin_cases i
    · exact (h_Pminus_on_pos v hv).trans (h_zero 1 0 (by decide) v hv).symm
    · exact (h_Pminus_on_neg v hv).trans (h_fix 1 v hv).symm
  have h_Pplus : Pplus = aeval T (p 0) := by
    apply h_determine
    intro i v hv
    fin_cases i
    · exact (h_Pplus_on_pos v hv).trans (h_fix 0 v hv).symm
    · exact (h_Pplus_on_neg v hv).trans (h_zero 0 1 (by decide) v hv).symm
  have h_range (i : Fin 2) : LinearMap.range (aeval T (p i)) = T.maxGenEigenspace (values i) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact h_image i v
    · intro v hv
      exact ⟨v, h_fix i v hv⟩
  refine ⟨h_Pplus.symm ▸ h_range 0, h_Pminus.symm ▸ h_range 1, by simp [Pplus],
    fun v hv => ⟨h_Pplus_on_pos v hv, h_Pminus_on_pos v hv⟩,
    fun v hv => ⟨h_Pplus_on_neg v hv, h_Pminus_on_neg v hv⟩, fun m => ?_⟩
  apply h_determine
  intro i v hv
  fin_cases i
  · have h_T (w : V) : T w = w + B w := by
      simp [B, LinearMap.sub_apply]
    have h_TB : T (B v) = B v := by
      rw [h_T (B v), ← End.mul_apply, ← pow_two, h_plus_zero v hv, add_zero]
    have h_power (k : ℕ) : (T ^ k) v = v + (k : ℝ) • B v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', End.mul_apply, ih, map_add, map_smul, h_T v, h_TB, Nat.cast_succ, add_smul, one_smul]
        abel
    simp [LinearMap.add_apply, LinearMap.smul_apply, End.mul_apply, h_Pplus_on_pos v hv,
      h_Pminus_on_pos v hv, h_power]
  · have h_power (k : ℕ) : (T ^ k) v = ((-1 : ℝ) ^ k) • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', End.mul_apply, ih, map_smul, h_negative_act v hv]
        simp [pow_succ, neg_smul]
    simp [LinearMap.add_apply, LinearMap.smul_apply, End.mul_apply, h_Pplus_on_neg v hv,
      h_Pminus_on_neg v hv, h_power]

end ProjectionExercise

section JordanBasis

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Jordan 块与 Jordan 形. A basis indexed by blocks and positions, with its specified
  scalar action on each chain and the preceding vector as the only coupling. -/
structure JordanEigenbasis (T : End K V) (values : ι → K) (last : ι → ℕ) where
  basis : Basis (Σ i, Fin (last i + 1)) K V
  head : ∀ i, T (basis ⟨i, 0⟩) = values i • basis ⟨i, 0⟩
  step : ∀ (i : ι) (j : Fin (last i)),
    T (basis ⟨i, j.succ⟩) = values i • basis ⟨i, j.succ⟩ + basis ⟨i, j.castSucc⟩

namespace JordanEigenbasis

variable {T : End K V} {values : ι → K} {last : ι → ℕ}

private theorem previous_index_iff (a : ι) (k : Fin (last a))
    (i : Σ a, Fin (last a + 1)) :
    (⟨a, k.castSucc⟩ : Σ a, Fin (last a + 1)) = i ↔ i.1 = a ∧ i.2.val + 1 = k.succ.val := by
  rcases i with ⟨b, t⟩
  by_cases h : b = a
  · subst b
    simp [Fin.ext_iff, eq_comm]
  · simp [h, Ne.symm h]

/-- Jordan 块与 Jordan 形. The diagonal coefficients are the listed eigenvalues,
  and the only nonzero off-diagonal coefficient connects consecutive members of one block. -/
theorem toMatrix_apply [Fintype ι] [DecidableEq ι] (J : JordanEigenbasis T values last)
    (i j : Σ a, Fin (last a + 1)) :
    LinearMap.toMatrix J.basis J.basis T i j =
      (if i = j then values j.1 else 0) +
        (if i.1 = j.1 ∧ i.2.val + 1 = j.2.val then 1 else 0) := by
  classical
  rcases j with ⟨a, j⟩
  rw [LinearMap.toMatrix_apply]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [J.head, map_smul, Finsupp.smul_apply, Basis.repr_self_apply]
    by_cases h : i = ⟨a, 0⟩ <;> simp [h, eq_comm]
  · rw [J.step, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Basis.repr_self_apply, Basis.repr_self_apply]
    rw [if_congr (previous_index_iff a k i) rfl rfl]
    by_cases h : i = ⟨a, k.succ⟩ <;> simp [h, eq_comm]

/-- A basis with the specified block matrix satisfies the Jordan chain equations. -/
noncomputable def ofToMatrix [Fintype ι] [DecidableEq ι]
    (b : Basis (Σ a, Fin (last a + 1)) K V)
    (h : ∀ (i j : Σ a, Fin (last a + 1)), LinearMap.toMatrix b b T i j =
      (if i = j then values j.1 else 0) +
      (if i.1 = j.1 ∧ i.2.val + 1 = j.2.val then 1 else 0)) : JordanEigenbasis T values last where
  basis := b
  head a := by
    apply b.repr.injective
    ext i
    rw [← LinearMap.toMatrix_apply, h, map_smul, Finsupp.smul_apply, Basis.repr_self_apply]
    by_cases hi : i = ⟨a, 0⟩ <;> simp [hi, eq_comm]
  step a k := by
    apply b.repr.injective
    ext i
    rw [← LinearMap.toMatrix_apply, h, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Basis.repr_self_apply, Basis.repr_self_apply]
    rw [← if_congr (previous_index_iff a k i) rfl rfl]
    by_cases hi : i = ⟨a, k.succ⟩ <;> simp [hi, eq_comm]

end JordanEigenbasis

end JordanBasis

section OpeningExample

open Matrix

local notation "R3" => Fin 3 → ℝ

/-- 缺少的第三个方向. The opening three-dimensional endomorphism has a generalized
  vector outside the plane spanned by its ordinary eigenvectors. -/
theorem missing_direction_in_ordinary_eigenspaces :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 0; 0, 0, -1]
    let T : End ℝ R3 := Matrix.toLin' A
    let B := T - (2 : ℝ) • (1 : End ℝ R3)
    (∀ v : R3, T v = ![2 * v 0 + v 1, 2 * v 1, -v 2]) ∧
      T.charpoly = (X - 2) ^ 2 * (X + 1) ∧ (∀ μ : ℝ, T.HasEigenvalue μ ↔ μ = 2 ∨ μ = -1) ∧
      (∀ v : R3, v ∈ T.eigenspace 2 ↔ v 1 = 0 ∧ v 2 = 0) ∧
      (∀ v : R3, v ∈ T.eigenspace (-1) ↔ v 0 = 0 ∧ v 1 = 0) ∧
      (∀ v : R3, v ∈ (⨆ μ : ℝ, T.eigenspace μ) ↔ v 1 = 0) ∧
      B ![0, 1, 0] = ![1, 0, 0] ∧ (B ^ 2) ![0, 1, 0] = 0 ∧
      (∀ v : R3, v ∈ T.maxGenEigenspace 2 ↔ v 2 = 0) ∧
      (∀ v : R3, v ∈ T.maxGenEigenspace (-1) ↔ v 0 = 0 ∧ v 1 = 0) := by
  intro A T B
  have h_apply (v : R3) : T v = ![2 * v 0 + v 1, 2 * v 1, -v 2] := by
    ext i
    fin_cases i <;>
      simp [A, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have h_upper : A.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have h_poly : T.charpoly = (X - 2) ^ 2 * (X + 1) := by
    rw [← LinearMap.charpoly_toMatrix T (Pi.basisFun ℝ (Fin 3)), LinearMap.toMatrix_eq_toMatrix',
      show T = Matrix.toLin' A by rfl, LinearMap.toMatrix'_toLin', Matrix.charpoly_of_upperTriangular A h_upper]
    simp [A, Fin.prod_univ_three, Matrix.cons_val_two, pow_two, Polynomial.C_ofNat]
  have h_values (μ : ℝ) : T.HasEigenvalue μ ↔ μ = 2 ∨ μ = -1 := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, h_poly]
    simp [Polynomial.IsRoot, pow_two, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have h_E₂ (v : R3) : v ∈ T.eigenspace 2 ↔ v 1 = 0 ∧ v 2 = 0 := by
    rw [End.mem_eigenspace_iff, h_apply]
    constructor
    · intro h
      have h₀ := congrFun h (0 : Fin 3)
      have h₂ := congrFun h (2 : Fin 3)
      simp [Pi.smul_apply, Matrix.cons_val_two] at h₀ h₂
      exact ⟨h₀, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply, h₁, h₂]
  have h_Eneg (v : R3) : v ∈ T.eigenspace (-1) ↔ v 0 = 0 ∧ v 1 = 0 := by
    rw [End.mem_eigenspace_iff, h_apply]
    constructor
    · intro h
      have h₀ := congrFun h (0 : Fin 3)
      have h₁ := congrFun h (1 : Fin 3)
      simp [Pi.smul_apply] at h₀ h₁
      constructor <;> linarith
    · rintro ⟨h₀, h₁⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply, h₀, h₁]
  have h_sum (v : R3) : v ∈ (⨆ μ : ℝ, T.eigenspace μ) ↔ v 1 = 0 := by
    constructor
    · intro h
      have h_le : (⨆ μ : ℝ, T.eigenspace μ) ≤ LinearMap.ker (LinearMap.proj 1 : R3 →ₗ[ℝ] ℝ) := by
        apply iSup_le
        intro μ x hx
        change x 1 = 0
        by_cases h_has : T.HasEigenvalue μ
        · rcases (h_values μ).mp h_has with hμ | hμ
          · exact (h_E₂ x |>.mp (hμ ▸ hx)).1
          · exact (h_Eneg x |>.mp (hμ ▸ hx)).2
        · have h_bot : T.eigenspace μ = ⊥ := not_ne_iff.mp (fun he => h_has (End.hasEigenvalue_iff.mpr he))
          rw [h_bot] at hx
          have he : x = 0 := by simpa using hx
          simp [he]
      exact h_le h
    · intro h
      have hu : (![v 0, 0, 0] : R3) ∈ T.eigenspace 2 := (h_E₂ _).mpr ⟨rfl, rfl⟩
      have hw : (![0, 0, v 2] : R3) ∈ T.eigenspace (-1) := (h_Eneg _).mpr ⟨rfl, rfl⟩
      have h_eq : v = ![v 0, 0, 0] + ![0, 0, v 2] := by
        ext i
        fin_cases i <;> simp [Pi.add_apply, h]
      rw [h_eq]
      exact (iSup T.eigenspace).add_mem (Submodule.mem_iSup_of_mem 2 hu) (Submodule.mem_iSup_of_mem (-1) hw)
  have h_B (v : R3) : B v = ![v 1, 0, -3 * v 2] := by
    simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, h_apply]
    ext i
    fin_cases i <;> simp [Pi.sub_apply, Pi.smul_apply]
    ring
  have h_B_sq (v : R3) : (B ^ 2) v = ![0, 0, 9 * v 2] := by
    rw [pow_two, End.mul_apply, h_B, h_B]
    ext i
    fin_cases i <;> simp [Matrix.cons_val_two]
    ring
  let values : Fin 2 → ℝ := ![2, -1]
  let multiplicity : Fin 2 → ℕ := ![2, 1]
  have h_inj : Function.Injective values := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [values] at h
  have h_factor : T.charpoly = ∏ i, (X - C (values i)) ^ multiplicity i := by
    simpa [values, multiplicity, Fin.prod_univ_two, Polynomial.C_ofNat] using h_poly
  obtain ⟨h_K, _⟩ := generalized_eigenspaces_polynomial_projections T values multiplicity h_inj h_factor
  have h_G₂ : T.maxGenEigenspace 2 = LinearMap.ker (B ^ 2) := by
    simpa [values, multiplicity, B, Algebra.algebraMap_eq_smul_one] using h_K (0 : Fin 2)
  have h_Gneg : T.maxGenEigenspace (-1) = LinearMap.ker (T + 1) := by
    simpa [values, multiplicity] using h_K (1 : Fin 2)
  refine ⟨h_apply, h_poly, h_values, h_E₂, h_Eneg, h_sum, ?_, ?_, ?_, ?_⟩
  · rw [h_B]
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two]
  · rw [h_B_sq]
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two]
  · intro v
    rw [h_G₂, LinearMap.mem_ker, h_B_sq]
    constructor
    · intro h
      have h₂ := congrFun h (2 : Fin 3)
      norm_num [Matrix.cons_val_two] at h₂
      exact h₂
    · intro h
      rw [h, mul_zero]
      ext i
      fin_cases i <;> rfl
  · intro v
    rw [h_Gneg, LinearMap.mem_ker, LinearMap.add_apply, End.one_apply, add_eq_zero_iff_eq_neg,
      ← h_Eneg v, End.mem_eigenspace_iff]
    simp

end OpeningExample

section RotationExample

universe u

open Matrix
open scoped TensorProduct

local notation "R2" => Fin 2 → ℝ
local notation "C2" => Fin 2 → ℂ

/-- 转过四分之一圈. The real rotation has trivial generalized eigenspaces and
  no real Jordan basis. Its complexification has the two stated singleton blocks. -/
theorem quarter_turn_generalized_eigenspaces :
    let R : End ℝ R2 := Matrix.toLin' !![0, -1; 1, 0]
    let Rc : End ℂ C2 := Matrix.toLin' !![0, -1; 1, 0]
    R.charpoly = X ^ 2 + 1 ∧ ¬ R.charpoly.Splits ∧
      (∀ μ : ℝ, Matrix.det ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) - μ • 1) = μ ^ 2 + 1 ∧
        ∀ k : ℕ, IsUnit ((R - μ • (1 : End ℝ R2)) ^ k)) ∧
      (∀ μ : ℝ, R.maxGenEigenspace μ = ⊥) ∧
      (∀ (ι : Type u) (values : ι → ℝ) (last : ι → ℕ), ¬ Nonempty (JordanEigenbasis R values last)) ∧
      (∃ e : (ℂ ⊗[ℝ] R2) ≃ₗ[ℂ] C2, e.conj (R.baseChange ℂ) = Rc) ∧
      (∀ μ : ℂ, (μ = Complex.I ∨ μ = -Complex.I) →
        Rc.maxGenEigenspace μ = Submodule.span ℂ {(![1, -μ] : C2)}) ∧
      (∃ b : Basis (Fin 2) ℂ C2, b 0 = ![1, -Complex.I] ∧ b 1 = ![1, Complex.I] ∧
        LinearMap.toMatrix b b Rc = Matrix.diagonal ![Complex.I, -Complex.I]) := by
  intro R Rc
  obtain ⟨_, h_Rpoly, h_no_eigen, _, _, h_Cpoly, h_conj, h_Cvalues, h_Cspaces⟩ :=
    quarter_turn_real_and_complex_eigenvalues
  have h_no (μ : ℝ) : ¬ R.HasEigenvalue μ := h_no_eigen μ
  have h_real_poly : R.charpoly = X ^ 2 + 1 := h_Rpoly
  have h_complex_poly : Rc.charpoly = X ^ 2 + 1 := h_Cpoly
  have h_deg : R.charpoly.degree ≠ 0 := Polynomial.degree_ne_of_natDegree_ne (by
    rw [LinearMap.charpoly_natDegree]
    simp)
  have h_not_split : ¬ R.charpoly.Splits := by
    intro h
    obtain ⟨μ, hμ⟩ := h.exists_eval_eq_zero h_deg
    exact h_no μ ((End.hasEigenvalue_iff_isRoot_charpoly R μ).mpr hμ)
  have h_real (μ : ℝ) : R.maxGenEigenspace μ = ⊥ := by
    by_contra hne
    have h_all : R.HasUnifEigenvalue μ ⊤ := hne
    exact h_no μ (h_all.lt zero_lt_one)
  have h_no_jordan (ι : Type u) (values : ι → ℝ) (last : ι → ℕ) :
      ¬ Nonempty (JordanEigenbasis R values last) := by
    rintro ⟨J⟩
    let a := ((J.basis.indexEquiv (Pi.basisFun ℝ (Fin 2))).symm 0).1
    apply h_no (values a)
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (J.head a), J.basis.ne_zero _⟩
  let values : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  let multiplicity : Fin 2 → ℕ := ![1, 1]
  have h_inj : Function.Injective values := by
    intro i j h
    have h_im := congrArg Complex.im h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [values] at h_im
  have h_factor : Rc.charpoly = ∏ i, (X - C (values i)) ^ multiplicity i := by
    rw [h_complex_poly, Fin.prod_univ_two]
    simp only [values, multiplicity, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_neg]
    calc
      X ^ 2 + 1 = X ^ 2 - (C Complex.I) ^ 2 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one, sub_neg_eq_add]
      _ = _ := by ring
  obtain ⟨h_K, _⟩ := generalized_eigenspaces_polynomial_projections Rc values multiplicity h_inj h_factor
  have h_complex_space (μ : ℂ) (hμ : μ = Complex.I ∨ μ = -Complex.I) :
      Rc.maxGenEigenspace μ = Submodule.span ℂ {(![1, -μ] : C2)} := by
    have hG (i : Fin 2) : Rc.maxGenEigenspace (values i) = Rc.eigenspace (values i) := by
      have hki := h_K i
      change Rc.maxGenEigenspace (values i) = _ at hki
      rw [End.eigenspace_def, hki]
      have hi : multiplicity i = 1 := by fin_cases i <;> rfl
      simp [hi, Algebra.algebraMap_eq_smul_one]
    rcases hμ with rfl | rfl
    · exact (hG 0).trans (h_Cspaces Complex.I (Or.inl rfl))
    · exact (hG 1).trans (h_Cspaces (-Complex.I) (Or.inr rfl))
  let v : Fin 2 → C2 := fun i => ![1, -values i]
  have h_vector (i : Fin 2) : Rc.HasEigenvector (values i) (v i) := by
    have hμ : values i = Complex.I ∨ values i = -Complex.I := by fin_cases i <;> simp [values]
    refine ⟨?_, ?_⟩
    · change v i ∈ Rc.eigenspace (values i)
      rw [show Rc.eigenspace (values i) = _ from h_Cspaces _ hμ]
      exact Submodule.mem_span_singleton_self _
    · intro h
      have he := congrFun h (0 : Fin 2)
      norm_num [v] at he
  have h_li := Rc.eigenvectors_linearIndependent' values h_inj v h_vector
  let b := Basis.mk h_li (h_li.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have h_b (i : Fin 2) : b i = v i := Basis.mk_apply _ _ i
  refine ⟨h_real_poly, h_not_split, ?_, h_real, h_no_jordan, h_conj, h_complex_space, b, ?_, ?_, ?_⟩
  · intro μ
    refine ⟨?_, fun k => ?_⟩
    · simp [Matrix.det_fin_two, pow_two]
    · have h_ker : (R - μ • (1 : End ℝ R2)).ker = ⊥ := by
        apply le_antisymm ?_ bot_le
        intro v hv
        have h_mem := (End.mem_maxGenEigenspace R μ v).mpr ⟨1, by simpa only [pow_one] using hv⟩
        simpa only [h_real μ] using h_mem
      exact ((LinearMap.isUnit_iff_ker_eq_bot _).mpr h_ker).pow k
  · rw [h_b]; rfl
  · rw [h_b]
    ext i
    fin_cases i <;> simp [v, values]
  · change LinearMap.toMatrix b b Rc = Matrix.diagonal values
    ext i j
    have h_act : Rc (b j) = values j • b j := by rw [h_b]; exact (h_vector j).apply_eq_smul
    rw [LinearMap.toMatrix_apply, h_act, map_smul, Finsupp.smul_apply, Basis.repr_self_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, eq_comm]

end RotationExample

section SplitJordanBasis

open NilpotentJordanChains

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The nilpotent part on one generalized eigenspace, with its domain made explicit. -/
noncomputable def generalized_eigenspace_shift (T : End K V) (μ : K) : End K (T.maxGenEigenspace μ) :=
  (T - algebraMap K (End K V) μ).restrict
    (T.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T μ) μ)

omit [FiniteDimensional K V] in
private theorem generalized_eigenspace_shift_coe_apply (T : End K V) (μ : K)
    (v : T.maxGenEigenspace μ) :
    (generalized_eigenspace_shift T μ v : V) = T v - μ • (v : V) := by
  simp [generalized_eigenspace_shift, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply]

open scoped Classical in
/-- Jordan 形的存在与块的大小. For a split characteristic polynomial, collect a
  nilpotent chain basis of each generalized eigenspace and retain its block counts. -/
theorem jordan_basis_of_split_charpoly (T : End K V) (h_split : T.charpoly.Splits) :
    let roots := T.charpoly.roots.toFinset
    ∃ (r : roots → ℕ) (m : ∀ μ : roots, Fin (r μ) → ℕ),
      let blocks := fun μ : roots => Σ j : Fin (r μ), Fin (m μ j)
      Nonempty (JordanEigenbasis (ι := Σ μ : roots, blocks μ) T
        (fun i => i.1.val) (fun i => i.2.1.val)) ∧
      (∀ μ : roots, (∑ a : blocks μ, (a.1.val + 1)) = T.charpoly.rootMultiplicity μ.val) ∧
      ∀ (μ : roots) (j : ℕ),
        Fintype.card {a : blocks μ // j < a.1.val + 1} =
          finrank K ((generalized_eigenspace_shift T μ.val ^ (j + 1)).ker) -
          finrank K ((generalized_eigenspace_shift T μ.val ^ j).ker) := by
  classical
  intro roots
  let value : roots → K := Subtype.val
  let G : roots → Submodule K V := fun μ => T.maxGenEigenspace (value μ)
  let N : (μ : roots) → End K (G μ) := fun μ => generalized_eigenspace_shift T (value μ)
  have h_nil (μ : roots) : IsNilpotent (N μ) :=
    T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (value μ)
  choose r hr using h_nil
  choose m h_basis using fun μ => exists_chain_basis_of_power_zero (N μ) (r μ) (hr μ)
  let blocks := fun μ : roots => Σ j : Fin (r μ), Fin (m μ j)
  let families (μ : roots) : ChainBasis (ι := blocks μ) (N μ) (fun a => a.1.val) :=
    Classical.choice (h_basis μ)
  have h_internal : DirectSum.IsInternal G :=
    (generalized_eigenspaces_polynomial_projections T value (fun μ => T.charpoly.rootMultiplicity (value μ))
      Subtype.val_injective (split_characteristic_factors T h_split)).2.1
  let collected := h_internal.collectedBasis (fun μ => (families μ).basis)
  let B := collected.reindex (Equiv.sigmaAssoc (fun (μ : roots) (a : blocks μ) => Fin (a.1.val + 1))).symm
  have h_B (μ : roots) (a : blocks μ) (j : Fin (a.1.val + 1)) :
      B ⟨⟨μ, a⟩, j⟩ = ((families μ).chains a).vec j := by
    simp [B, collected, Basis.reindex_apply, Equiv.sigmaAssoc, DirectSum.IsInternal.collectedBasis_coe]
  refine ⟨r, m, ⟨⟨B, ?_, ?_⟩⟩, ?_, ?_⟩
  · rintro ⟨μ, a⟩
    have hh := congrArg Subtype.val ((families μ).chains a).bottom_maps_to_zero
    change (generalized_eigenspace_shift T (value μ) (((families μ).chains a).vec 0) : V) = 0 at hh
    rw [generalized_eigenspace_shift_coe_apply, sub_eq_zero] at hh
    simpa only [h_B] using hh
  · rintro ⟨μ, a⟩ j
    have hh := congrArg Subtype.val (((families μ).chains a).step j)
    change (generalized_eigenspace_shift T (value μ) (((families μ).chains a).vec j.succ) : V) =
      ((families μ).chains a).vec j.castSucc at hh
    rw [generalized_eigenspace_shift_coe_apply, sub_eq_iff_eq_add, add_comm] at hh
    simpa only [h_B] using hh
  · intro μ
    calc
      (∑ a : blocks μ, (a.1.val + 1)) = Fintype.card (Σ a : blocks μ, Fin (a.1.val + 1)) := by
        simp [Fintype.card_sigma]
      _ = finrank K (G μ) := (Module.finrank_eq_card_basis (families μ).basis).symm
      _ = T.charpoly.rootMultiplicity μ.val := T.finrank_maxGenEigenspace_eq (value μ)
  · exact fun μ j => (families μ).count_longer_chains j

namespace JordanEigenbasis

variable {ι : Type*} {T : End K V} {values : ι → K} {last : ι → ℕ}

private noncomputable def shifted_chain (J : JordanEigenbasis T values last) (a : ι) :
    JordanChain (T - values a • (1 : End K V)) (last a) where
  vec j := J.basis ⟨a, j⟩
  bottom_ne_zero := J.basis.ne_zero ⟨a, 0⟩
  bottom_maps_to_zero := by
    simp [LinearMap.sub_apply, J.head a]
  step j := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, J.step a j]
    rw [add_comm, add_sub_cancel_right]

omit [FiniteDimensional K V] in
private theorem basis_mem_primary (J : JordanEigenbasis T values last) (a : ι)
    (j : Fin (last a + 1)) : J.basis ⟨a, j⟩ ∈ T.maxGenEigenspace (values a) := by
  rw [End.mem_maxGenEigenspace]
  exact ⟨last a + 1, (J.shifted_chain a).pow_length_annihilates j⟩

private noncomputable def primary_chain (J : JordanEigenbasis T values last) (μ : K) (a : {i // values i = μ}) :
    JordanChain (generalized_eigenspace_shift T μ) (last a.val) where
  vec j := ⟨J.basis ⟨a.val, j⟩, by
    exact Eq.mp (congrArg (fun ν => J.basis ⟨a.val, j⟩ ∈ T.maxGenEigenspace ν) a.property)
      (J.basis_mem_primary a.val j)⟩
  bottom_ne_zero := fun h => J.basis.ne_zero _ (congrArg Subtype.val h)
  bottom_maps_to_zero := by
    apply Subtype.ext
    rw [generalized_eigenspace_shift_coe_apply]
    change T (J.basis ⟨a.val, 0⟩) - μ • J.basis ⟨a.val, 0⟩ = 0
    rw [J.head a.val, a.property, sub_self]
  step j := by
    apply Subtype.ext
    rw [generalized_eigenspace_shift_coe_apply]
    change T (J.basis ⟨a.val, j.succ⟩) - μ • J.basis ⟨a.val, j.succ⟩ = J.basis ⟨a.val, j.castSucc⟩
    rw [J.step a.val j, a.property, add_comm, add_sub_cancel_right]

/-- In any Jordan basis the blocks of one eigenvalue form a nilpotent chain basis
  of its full generalized eigenspace. -/
noncomputable def primaryChainBasis [Fintype ι] (J : JordanEigenbasis T values last) (μ : K) :
    ChainBasis (ι := {i : ι // values i = μ}) (generalized_eigenspace_shift T μ)
      (fun a => last a.val) := by
  classical
  let G := T.maxGenEigenspace
  let η : (Σ i : {i : ι // values i = μ}, Fin (last i.val + 1)) → Σ i : ι, Fin (last i + 1) :=
    fun i => ⟨i.1.val, i.2⟩
  let w := fun i : Σ a : {i : ι // values i = μ}, Fin (last a.val + 1) => (J.primary_chain μ i.1).vec i.2
  refine ⟨J.primary_chain μ, ?_, ?_⟩
  · have h_inj : Function.Injective η := by
      rintro ⟨⟨a, ha⟩, j⟩ ⟨⟨b, hb⟩, k⟩ h
      change (⟨a, j⟩ : Σ i : ι, Fin (last i + 1)) = ⟨b, k⟩ at h
      obtain ⟨hab, hjk⟩ := Sigma.mk.inj_iff.mp h
      subst b
      congr 1
      exact eq_of_heq hjk
    apply LinearIndependent.of_comp (G μ).subtype
    exact J.basis.linearIndependent.comp η h_inj
  · have h_span : (⨆ ν : K, G ν) = ⊤ := by
      apply top_unique
      rw [← J.basis.span_eq]
      exact Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i =>
        Submodule.mem_iSup_of_mem (values i.1) (J.basis_mem_primary i.1 i.2)
    have h_internal : DirectSum.IsInternal G :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.independent_maxGenEigenspace h_span
    let decomp := LinearEquiv.ofBijective (DirectSum.coeLinearMap G) h_internal
    let proj := (DirectSum.component K K (fun ν => G ν) μ).comp decomp.symm.toLinearMap
    have h_fix (v : G μ) : proj v = v := h_internal.ofBijective_coeLinearMap_same v
    apply top_unique
    intro v _
    have h_span_image (i : Σ a : ι, Fin (last a + 1)) :
        proj (J.basis i) ∈ Submodule.span K (Set.range w) := by
      by_cases hi : values i.1 = μ
      · have h_eq : proj (J.basis i) = w ⟨⟨i.1, hi⟩, i.2⟩ :=
          h_fix (w ⟨⟨i.1, hi⟩, i.2⟩)
        rw [h_eq]
        exact Submodule.subset_span (Set.mem_range_self _)
      · have hz : proj (J.basis i) = 0 :=
          h_internal.ofBijective_coeLinearMap_of_mem_ne hi (J.basis_mem_primary i.1 i.2)
        rw [hz]
        exact Submodule.zero_mem _
    have h_expand : (∑ i, J.basis.equivFun v i • proj (J.basis i)) = v := by
      have h := congrArg proj (J.basis.sum_equivFun (v : V))
      simpa only [map_sum, map_smul, h_fix] using h
    rw [← h_expand]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_span_image i)

open scoped Classical in
/-- Jordan 形的存在与块的大小. The dimension jumps count long blocks in every Jordan
  basis, and the differences of consecutive jumps count blocks of each exact size. -/
theorem block_counts [Fintype ι] (J : JordanEigenbasis T values last) (μ : K) (j : ℕ) :
    let N := generalized_eigenspace_shift T μ
    let d := fun k : ℕ => finrank K (N ^ k).ker
    (∑ i : {i : ι // values i = μ}, (last i.val + 1)) = T.charpoly.rootMultiplicity μ ∧
    Fintype.card {a : {i : ι // values i = μ} // j < last a.val + 1} = d (j + 1) - d j ∧
    Fintype.card {a : {i : ι // values i = μ} // last a.val = j} =
      (d (j + 1) - d j) - (d (j + 2) - d (j + 1)) := by
  classical
  let C := J.primaryChainBasis μ
  refine ⟨?_, C.count_longer_chains j, C.count_exact_chains j⟩
  calc
    _ = Fintype.card (Σ a : {i : ι // values i = μ}, Fin (last a.val + 1)) := by
      simp [Fintype.card_sigma]
    _ = finrank K (T.maxGenEigenspace μ) := (Module.finrank_eq_card_basis C.basis).symm
    _ = T.charpoly.rootMultiplicity μ := T.finrank_maxGenEigenspace_eq μ

end JordanEigenbasis

end SplitJordanBasis

section JordanBlockExercise

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem finrank_restricted_shift_kernel (T : End K V) (μ : K) (k : ℕ) :
    finrank K (generalized_eigenspace_shift T μ ^ k).ker =
      finrank K ((T - algebraMap K (End K V) μ) ^ k).ker := by
  unfold generalized_eigenspace_shift
  rw [End.pow_restrict, LinearMap.ker_restrict]
  apply LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe _)
  intro v hv
  apply (End.mem_maxGenEigenspace T μ _).mpr
  exact ⟨k, by simpa only [Algebra.algebraMap_eq_smul_one] using hv⟩

private theorem nilpotent_pow_eq_zero_iff_of_kernel_codim_one (N : End K V) (k : ℕ)
    (h_nil : IsNilpotent N) (h_codim : finrank K (N ^ k).ker + 1 = finrank K V) (r : ℕ) :
    N ^ r = 0 ↔ k < r := by
  have h_nontop : (N ^ k).ker ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at h_codim
    omega
  have h_le {i j : ℕ} (hij : i ≤ j) : (N ^ i).ker ≤ (N ^ j).ker := by
    rw [← Nat.sub_add_cancel hij, pow_add]
    exact LinearMap.ker_le_ker_comp _ _
  have h_lt : (N ^ k).ker < (N ^ (k + 1)).ker := by
    refine lt_of_le_of_ne (h_le (Nat.le_succ k)) ?_
    intro h
    obtain ⟨n, hn⟩ := h_nil
    apply h_nontop
    rw [End.ker_pow_constant h n, pow_add, hn, mul_zero, LinearMap.ker_zero]
  have h_top : (N ^ (k + 1)).ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hgt := Submodule.finrank_lt_finrank_of_lt h_lt
    have hle := Submodule.finrank_le (N ^ (k + 1)).ker
    omega
  constructor
  · intro hz
    by_contra! hn
    apply h_nontop
    exact top_unique ((LinearMap.ker_eq_top.mpr hz).symm ▸ h_le hn)
  · intro hr
    apply LinearMap.ker_eq_top.mp
    exact top_unique (h_top.symm ▸ h_le (Nat.succ_le_of_lt hr))

omit [FiniteDimensional K V] in
private theorem two_shift_powers_zero_iff (T : End K V) (α μ : K) (h_ne : α ≠ μ)
    (h_span : T.maxGenEigenspace α ⊔ T.maxGenEigenspace μ = ⊤) (r s : ℕ) :
    let B := T - algebraMap K (End K V) α
    let C := T - algebraMap K (End K V) μ
    B ^ r * C ^ s = 0 ↔ generalized_eigenspace_shift T α ^ r = 0 ∧ generalized_eigenspace_shift T μ ^ s = 0 := by
  intro B C
  have h_comm_B : Commute T B := Algebra.mul_sub_algebraMap_commutes T α
  have h_comm_C : Commute T C := Algebra.mul_sub_algebraMap_commutes T μ
  have h_comm : Commute (B ^ r) (C ^ s) :=
    ((h_comm_C.sub_left (Algebra.commute_algebraMap_left α C)).pow_left r).pow_right s
  have h_B (v : T.maxGenEigenspace α) : (↑((generalized_eigenspace_shift T α ^ r) v) : V) = (B ^ r) v := by
    unfold generalized_eigenspace_shift
    rw [End.pow_restrict, LinearMap.restrict_apply]
  have h_C (v : T.maxGenEigenspace μ) : (↑((generalized_eigenspace_shift T μ ^ s) v) : V) = (C ^ s) v := by
    unfold generalized_eigenspace_shift
    rw [End.pow_restrict, LinearMap.restrict_apply]
  have h_disjoint := T.independent_maxGenEigenspace.pairwiseDisjoint h_ne
  constructor
  · intro h_zero
    constructor
    · ext v
      have h₁ := T.mapsTo_maxGenEigenspace_of_comm (h_comm_B.pow_right r) α v.property
      have h₂ : (B ^ r) v ∈ T.maxGenEigenspace μ := by
        apply (End.mem_maxGenEigenspace T μ _).mpr
        refine ⟨s, ?_⟩
        rw [← Algebra.algebraMap_eq_smul_one]
        change (C ^ s) ((B ^ r) v) = 0
        rw [← End.mul_apply, ← h_comm.eq, h_zero, LinearMap.zero_apply]
      rw [h_B, LinearMap.zero_apply]
      exact Submodule.disjoint_def.mp h_disjoint _ h₁ h₂
    · ext v
      have h₂ := T.mapsTo_maxGenEigenspace_of_comm (h_comm_C.pow_right s) μ v.property
      have h₁ : (C ^ s) v ∈ T.maxGenEigenspace α := by
        apply (End.mem_maxGenEigenspace T α _).mpr
        refine ⟨r, ?_⟩
        rw [← Algebra.algebraMap_eq_smul_one]
        change (B ^ r) ((C ^ s) v) = 0
        rw [← End.mul_apply, h_zero, LinearMap.zero_apply]
      rw [h_C, LinearMap.zero_apply]
      exact Submodule.disjoint_def.mp h_disjoint _ h₁ h₂
  · rintro ⟨h₁, h₂⟩
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← h_span]
    apply sup_le
    · intro v hv
      have h := h_B ⟨v, hv⟩
      rw [h₁, LinearMap.zero_apply] at h
      rw [LinearMap.mem_ker, h_comm.eq, End.mul_apply, ← h, ZeroMemClass.coe_zero, map_zero]
    · intro v hv
      have h := h_C ⟨v, hv⟩
      rw [h₂, LinearMap.zero_apply] at h
      rw [LinearMap.mem_ker, End.mul_apply, ← h, ZeroMemClass.coe_zero, map_zero]

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

open scoped Classical in
/-- `ch12-ex02`. The Jordan blocks at 1 have sizes 1, 2, and 3; those at −2 have
  sizes 1 and 2. The product of shifted powers vanishes precisely at the stated thresholds. -/
theorem jordan_blocks_and_annihilating_powers (T : End ℝ W)
    (h_char : T.charpoly = (X - 1) ^ 6 * (X + 2) ^ 3)
    (h_d₁ : finrank ℝ (T - 1).ker = 3) (h_d₂ : finrank ℝ ((T - 1) ^ 2).ker = 5)
    (h_dneg : finrank ℝ (T + (2 : ℝ) • (1 : End ℝ W)).ker = 2) :
    T.charpoly.Splits ∧
    (∀ (ι : Type*) [Fintype ι] (values : ι → ℝ) (last : ι → ℕ),
      JordanEigenbasis T values last →
      (∀ i, values i = 1 ∨ values i = -2) ∧
      (∀ j : ℕ, Fintype.card {a : {i : ι // values i = 1} // last a.val = j} =
        (if j < 3 then 1 else 0)) ∧
      (∀ j : ℕ, Fintype.card {a : {i : ι // values i = -2} // last a.val = j} =
        (if j < 2 then 1 else 0))) ∧
    ∀ r s : ℕ, (T - 1) ^ r * (T + (2 : ℝ) • (1 : End ℝ W)) ^ s = 0 ↔ 3 ≤ r ∧ 2 ≤ s := by
  classical
  let N₁ := generalized_eigenspace_shift T (1 : ℝ)
  let Nneg := generalized_eigenspace_shift T (-2 : ℝ)
  let d₁ := fun k : ℕ => finrank ℝ (N₁ ^ k).ker
  let dneg := fun k : ℕ => finrank ℝ (Nneg ^ k).ker
  have h_factor : T.charpoly = (X - C (1 : ℝ)) ^ 6 * (X - C (-2 : ℝ)) ^ 3 := by simpa using h_char
  have h_split : T.charpoly.Splits := by
    rw [h_factor]
    exact ((Splits.X_sub_C _).pow _).mul ((Splits.X_sub_C _).pow _)
  have h_dim₁ : finrank ℝ (T.maxGenEigenspace 1) = 6 := by
    rw [T.finrank_maxGenEigenspace_eq, h_factor, mul_comm,
      rootMultiplicity_mul_X_sub_C_pow (pow_ne_zero _ (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot] : ¬ ((X - C (-2 : ℝ)) ^ 3).IsRoot 1)]
  have h_dimneg : finrank ℝ (T.maxGenEigenspace (-2)) = 3 := by
    rw [T.finrank_maxGenEigenspace_eq, h_factor,
      rootMultiplicity_mul_X_sub_C_pow (pow_ne_zero _ (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot] : ¬ ((X - C (1 : ℝ)) ^ 6).IsRoot (-2))]
  have h_shiftneg : T - algebraMap ℝ (End ℝ W) (-2) = T + (2 : ℝ) • (1 : End ℝ W) := by
    rw [map_neg, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one]
  have h₁₀ : d₁ 0 = 0 := by
    change finrank ℝ (LinearMap.ker LinearMap.id : Submodule ℝ (T.maxGenEigenspace 1)) = 0
    rw [LinearMap.ker_id, finrank_bot]
  have h₁₁ : d₁ 1 = 3 := by
    change finrank ℝ (generalized_eigenspace_shift T 1 ^ 1).ker = 3
    rw [finrank_restricted_shift_kernel, map_one, pow_one, h_d₁]
  have h₁₂ : d₁ 2 = 5 := by
    change finrank ℝ (generalized_eigenspace_shift T 1 ^ 2).ker = 5
    rw [finrank_restricted_shift_kernel, map_one, h_d₂]
  have h_neg₀ : dneg 0 = 0 := by
    change finrank ℝ (LinearMap.ker LinearMap.id : Submodule ℝ (T.maxGenEigenspace (-2))) = 0
    rw [LinearMap.ker_id, finrank_bot]
  have h_neg₁ : dneg 1 = 2 := by
    change finrank ℝ (generalized_eigenspace_shift T (-2) ^ 1).ker = 2
    rw [finrank_restricted_shift_kernel, h_shiftneg, pow_one, h_dneg]
  have h_zero₁ (k : ℕ) : N₁ ^ k = 0 ↔ 2 < k :=
    nilpotent_pow_eq_zero_iff_of_kernel_codim_one N₁ 2
      (T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap 1) (by
        change d₁ 2 + 1 = _
        rw [h₁₂, h_dim₁]) k
  have h_zeroneg (k : ℕ) : Nneg ^ k = 0 ↔ 1 < k :=
    nilpotent_pow_eq_zero_iff_of_kernel_codim_one Nneg 1
      (T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (-2)) (by
        change dneg 1 + 1 = _
        rw [h_neg₁, h_dimneg]) k
  have h_large₁ (k : ℕ) (hk : 3 ≤ k) : d₁ k = 6 := by
    change finrank ℝ (N₁ ^ k).ker = 6
    rw [(h_zero₁ k).mpr hk, LinearMap.ker_zero, finrank_top, h_dim₁]
  have h_largeneg (k : ℕ) (hk : 2 ≤ k) : dneg k = 3 := by
    change finrank ℝ (Nneg ^ k).ker = 3
    rw [(h_zeroneg k).mpr hk, LinearMap.ker_zero, finrank_top, h_dimneg]
  refine ⟨h_split, ?_, ?_⟩
  · intro ι _ values last J
    refine ⟨fun i => ?_, fun j => ?_, fun j => ?_⟩
    · have hv : T.HasEigenvector (values i) (J.basis ⟨i, 0⟩) :=
        ⟨End.mem_eigenspace_iff.mpr (J.head i), J.basis.ne_zero _⟩
      have h_root := (End.hasEigenvalue_iff_isRoot_charpoly T (values i)).mp (End.hasEigenvalue_of_hasEigenvector hv)
      simpa [h_factor, Polynomial.IsRoot, sub_eq_zero, add_eq_zero_iff_eq_neg] using h_root
    · have hc := (J.block_counts 1 j).2.2
      change _ = (d₁ (j + 1) - d₁ j) - (d₁ (j + 2) - d₁ (j + 1)) at hc
      by_cases hj : j < 3
      · interval_cases j <;> simpa [h₁₀, h₁₁, h₁₂, h_large₁] using hc
      · have hk : 3 ≤ j := Nat.le_of_not_gt hj
        simpa [hj, h_large₁ j hk, h_large₁ (j + 1) (by omega), h_large₁ (j + 2) (by omega)] using hc
    · have hc := (J.block_counts (-2) j).2.2
      change _ = (dneg (j + 1) - dneg j) - (dneg (j + 2) - dneg (j + 1)) at hc
      by_cases hj : j < 2
      · interval_cases j <;> simpa [h_neg₀, h_neg₁, h_largeneg] using hc
      · have hk : 2 ≤ j := Nat.le_of_not_gt hj
        simpa [hj, h_largeneg j hk, h_largeneg (j + 1) (by omega), h_largeneg (j + 2) (by omega)] using hc
  · intro r s
    let values : Fin 2 → ℝ := ![1, -2]
    let multiplicity : Fin 2 → ℕ := ![6, 3]
    have h_inj : Function.Injective values := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [values] at h
    have h_poly : T.charpoly = ∏ i, (X - C (values i)) ^ multiplicity i := by
      simpa [values, multiplicity, Fin.prod_univ_two] using h_factor
    have h_internal := (generalized_eigenspaces_polynomial_projections T values multiplicity h_inj h_poly).2.1
    have h_span : T.maxGenEigenspace 1 ⊔ T.maxGenEigenspace (-2) = ⊤ := by
      apply top_unique
      rw [← h_internal.submodule_iSup_eq_top]
      apply iSup_le
      intro i
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    have h_iff := two_shift_powers_zero_iff T 1 (-2) (by norm_num) h_span r s
    simp only [map_one, h_shiftneg] at h_iff
    change _ ↔ N₁ ^ r = 0 ∧ Nneg ^ s = 0 at h_iff
    rw [h_iff, h_zero₁, h_zeroneg]
    rfl

end JordanBlockExercise

end MathLibrary.LinearAlgebra
