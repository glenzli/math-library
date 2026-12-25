import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-!
# Cyclic vectors and companion matrices

This module connects cyclic orbits and companion matrices from Chapter 13 of the
linear algebra book to Mathlib's polynomial modules and quotient power bases.
-/

namespace MathLibrary.LinearAlgebra.CyclicCompanion

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private noncomputable def orbitMap (T : End K V) (v : V) :
    K[X] →ₗ[K[X]] AEval' T :=
  LinearMap.toSpanSingleton K[X] _ (AEval'.of T v)

/-- The subspace of all polynomial evaluations on one vector. -/
noncomputable def orbit (T : End K V) (v : V) : Submodule K V :=
  ((orbitMap T v).range.restrictScalars K).map (AEval'.of T).symm.toLinearMap

theorem mem_orbit (T : End K V) (v w : V) :
    w ∈ orbit T v ↔ ∃ g : K[X], (aeval T g) v = w := by
  constructor
  · rintro ⟨x, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨orbitMap T v g, ⟨g, rfl⟩, rfl⟩

private theorem mem_ker_orbitMap (T : End K V) (v : V) (g : K[X]) :
    g ∈ (orbitMap T v).ker ↔ (aeval T g) v = 0 :=
  ((AEval'.of T).symm.map_eq_zero_iff).symm

/-- The annihilator of one vector has exactly one monic generator. -/
theorem exists_unique_vector_minpoly [FiniteDimensional K V] (T : End K V) (v : V) :
    ∃! m : K[X], m.Monic ∧ ∀ g : K[X], (aeval T g) v = 0 ↔ m ∣ g := by
  classical
  let I : Ideal K[X] := (orbitMap T v).ker
  let p := Submodule.IsPrincipal.generator I
  have hp_ne : p ≠ 0 := by
    intro hp
    have hm : minpoly K T ∈ I :=
      (mem_ker_orbitMap T v _).mpr (by rw [minpoly.aeval]; rfl)
    have h := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hm
    exact (minpoly.ne_zero (LinearMap.isIntegral T)) (by simpa [p, hp] using h)
  have hm : ∀ g : K[X], (aeval T g) v = 0 ↔ normalize p ∣ g := fun g ↦
    (mem_ker_orbitMap T v g).symm.trans <|
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).trans normalize_dvd_iff.symm
  refine ⟨normalize p, ⟨monic_normalize hp_ne, hm⟩, ?_⟩
  intro q hq
  have hpq : normalize p ∣ q := (hm q).mp ((hq.2 q).mpr dvd_rfl)
  have hqp : q ∣ normalize p := (hq.2 _).mp ((hm _).mpr dvd_rfl)
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_normalize hp_ne) hq.1 hpq
    (natDegree_le_of_dvd hqp (monic_normalize hp_ne).ne_zero)

/-- The minimal monic relation of a vector under an endomorphism. -/
noncomputable def vectorMinpoly [FiniteDimensional K V] (T : End K V) (v : V) : K[X] :=
  Classical.choose (exists_unique_vector_minpoly T v).exists

theorem vectorMinpoly_monic [FiniteDimensional K V] (T : End K V) (v : V) :
    (vectorMinpoly T v).Monic :=
  (Classical.choose_spec (exists_unique_vector_minpoly T v).exists).1

theorem aeval_vector_eq_zero_iff [FiniteDimensional K V] (T : End K V) (v : V) (g : K[X]) :
    (aeval T g) v = 0 ↔ vectorMinpoly T v ∣ g :=
  (Classical.choose_spec (exists_unique_vector_minpoly T v).exists).2 g

theorem vectorMinpoly_zero [FiniteDimensional K V] (T : End K V) :
    vectorMinpoly T (0 : V) = 1 := by
  have h := (aeval_vector_eq_zero_iff T 0 (1 : K[X])).mp (map_zero _)
  exact (eq_of_monic_of_dvd_of_natDegree_le (vectorMinpoly_monic T 0) monic_one h
    (by simp)).symm

theorem vectorMinpoly_dvd [FiniteDimensional K V] (T : End K V) (v : V) :
    vectorMinpoly T v ∣ minpoly K T :=
  (aeval_vector_eq_zero_iff T v _).mp (by rw [minpoly.aeval]; rfl)

private theorem orbitMap_ker [FiniteDimensional K V] (T : End K V) (v : V) :
    (Ideal.span {vectorMinpoly T v} : Ideal K[X]) = (orbitMap T v).ker := by
  ext g
  exact Ideal.mem_span_singleton.trans
    ((mem_ker_orbitMap T v g).trans (aeval_vector_eq_zero_iff T v g)).symm

set_option backward.isDefEq.respectTransparency false in
private noncomputable def orbitEquiv [FiniteDimensional K V] (T : End K V) (v : V) :
    AdjoinRoot (vectorMinpoly T v) ≃ₗ[K] orbit T v :=
  (((Submodule.quotEquivOfEq _ _ (orbitMap_ker T v)).trans
    (orbitMap T v).quotKerEquivRange).restrictScalars K).trans
      (Submodule.equivMapOfInjective (AEval'.of T).symm.toLinearMap
        (AEval'.of T).symm.injective ((orbitMap T v).range.restrictScalars K))

set_option backward.isDefEq.respectTransparency false in
private theorem orbitEquiv_mk [FiniteDimensional K V] (T : End K V) (v : V) (g : K[X]) :
    (orbitEquiv T v (AdjoinRoot.mk _ g) : V) = (aeval T g) v := by
  change (AEval'.of T).symm
    (↑((orbitMap T v).quotKerEquivRange
      (Submodule.quotEquivOfEq _ _ (orbitMap_ker T v) (Submodule.Quotient.mk g)))) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
  rfl

/-- The consecutive orbit powers through the first relation form a basis of the orbit. -/
noncomputable def orbitBasis [FiniteDimensional K V] (T : End K V) (v : V) :
    Basis (Fin (vectorMinpoly T v).natDegree) K (orbit T v) :=
  (AdjoinRoot.powerBasis' (vectorMinpoly_monic T v)).basis.map (orbitEquiv T v)

theorem orbitBasis_apply [FiniteDimensional K V] (T : End K V) (v : V)
    (i : Fin (vectorMinpoly T v).natDegree) :
    (orbitBasis T v i : V) = (T ^ i.val) v := by
  change (orbitEquiv T v ((AdjoinRoot.powerBasis' (vectorMinpoly_monic T v)).basis i) : V) = _
  rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow,
    orbitEquiv_mk, aeval_X_pow]

theorem orbit_finrank [FiniteDimensional K V] (T : End K V) (v : V) :
    finrank K (orbit T v) = (vectorMinpoly T v).natDegree :=
  (Module.finrank_eq_card_basis (orbitBasis T v)).trans (Fintype.card_fin _)

set_option backward.isDefEq.respectTransparency false in
/-- An endomorphism has a vector with the same monic minimal annihilator. -/
theorem exists_vectorMinpoly_eq [FiniteDimensional K V] (T : End K V) :
    ∃ v : V, vectorMinpoly T v = minpoly K T := by
  obtain ⟨w, hw⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator
    K[X] (AEval' T)
  let v := (AEval'.of T).symm w
  have hv : AEval'.of T v = w := (AEval'.of T).apply_symm_apply w
  have h : (orbitMap T v).ker = RingHom.ker (aeval T) := by
    simpa only [orbitMap, hv, Module.AEval.annihilator_eq_ker_aeval] using hw
  have hvd : minpoly K T ∣ vectorMinpoly T v := by
    apply minpoly.dvd K T
    apply RingHom.mem_ker.mp
    rw [← h]
    exact (mem_ker_orbitMap T v _).mpr ((aeval_vector_eq_zero_iff T v _).mpr dvd_rfl)
  exact ⟨v, eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral T))
    (vectorMinpoly_monic T v) hvd (natDegree_le_of_dvd (vectorMinpoly_dvd T v)
      (minpoly.ne_zero (LinearMap.isIntegral T)))⟩

theorem has_cyclic_vector_iff [FiniteDimensional K V] (T : End K V) :
    (∃ v, orbit T v = ⊤) ↔ (minpoly K T).natDegree = finrank K V := by
  constructor
  · rintro ⟨v, hv⟩
    have hdim := orbit_finrank T v
    rw [hv, finrank_top] at hdim
    apply le_antisymm
    · rw [← T.charpoly_natDegree]
      exact natDegree_le_of_dvd T.minpoly_dvd_charpoly T.charpoly_monic.ne_zero
    · rw [hdim]
      exact natDegree_le_of_dvd (vectorMinpoly_dvd T v) (minpoly.ne_zero (LinearMap.isIntegral T))
  · intro hdim
    obtain ⟨v, hv⟩ := exists_vectorMinpoly_eq T
    exact ⟨v, Submodule.eq_top_of_finrank_eq ((orbit_finrank T v).trans
      (congrArg natDegree hv |>.trans hdim))⟩

theorem has_cyclic_vector_iff_minpoly_eq_charpoly [FiniteDimensional K V] (T : End K V) :
    (∃ v, orbit T v = ⊤) ↔ minpoly K T = T.charpoly := by
  rw [has_cyclic_vector_iff, ← T.charpoly_natDegree]
  constructor
  · intro h
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral T))
      T.charpoly_monic T.minpoly_dvd_charpoly h.ge).symm
  · exact congrArg natDegree

theorem vectorMinpoly_eq_of_cyclic [FiniteDimensional K V] (T : End K V) (v : V)
    (h : orbit T v = ⊤) : vectorMinpoly T v = minpoly K T := by
  have hv := orbit_finrank T v
  rw [h, finrank_top] at hv
  exact (eq_of_monic_of_dvd_of_natDegree_le (vectorMinpoly_monic T v)
    (minpoly.monic (LinearMap.isIntegral T)) (vectorMinpoly_dvd T v)
    (((has_cyclic_vector_iff T).mp ⟨v, h⟩).trans hv).le).symm

/-- The companion matrix, with increasing powers indexing columns and rows. -/
noncomputable def companionMatrix (f : K[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  fun i j ↦ if j.val + 1 < f.natDegree then
    if i.val = j.val + 1 then 1 else 0
  else -f.coeff i.val

private theorem monic_X_pow_mod (f : K[X]) (hf : f.Monic) :
    (X ^ f.natDegree) %ₘ f = -f.eraseLead := by
  have h := eraseLead_add_C_mul_X_pow f
  rw [hf, C_1, one_mul] at h
  have hd : (-f.eraseLead).degree < f.degree := by
    rw [degree_neg]
    exact degree_eraseLead_lt hf.ne_zero
  calc
    (X ^ f.natDegree) %ₘ f = (f + (-f.eraseLead)) %ₘ f := congrArg (· %ₘ f) (
      calc X ^ f.natDegree = (f.eraseLead + X ^ f.natDegree) + (-f.eraseLead) := by abel
           _ = f + (-f.eraseLead) := congrArg (· + (-f.eraseLead)) h)
    _ = -f.eraseLead := by
      rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hf).mpr dvd_rfl, zero_add, (modByMonic_eq_self_iff hf).mpr hd]

/-- The columns of the companion matrix represent multiplication by the residue class of X. -/
theorem companionMatrix_eq_toMatrix (f : K[X]) (hf : f.Monic) :
    companionMatrix f = LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis
      (AdjoinRoot.powerBasis' hf).basis (Algebra.lmul K _ (AdjoinRoot.root f)) := by
  ext i j
  rw [companionMatrix, LinearMap.toMatrix_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]
  change _ = (AdjoinRoot.powerBasisAux' hf).repr
    (AdjoinRoot.root f * AdjoinRoot.root f ^ j.val) i
  rw [← pow_succ', ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
  split_ifs with hj hi
  · have hdeg : (X ^ (j.val + 1) : K[X]).degree < f.degree := by
      rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hj
    rw [(modByMonic_eq_self_iff hf).mpr hdeg, coeff_X_pow, hi]
    simp
  · have hdeg : (X ^ (j.val + 1) : K[X]).degree < f.degree := by
      rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hj
    rw [(modByMonic_eq_self_iff hf).mpr hdeg, coeff_X_pow]
    simp [hi]
  · have hlast : j.val + 1 = f.natDegree := by omega
    rw [hlast, monic_X_pow_mod f hf, coeff_neg, eraseLead_coeff_of_ne _ i.isLt.ne]

theorem companionMatrix_minpoly (f : K[X]) (hf : f.Monic) :
    minpoly K (companionMatrix f) = f := by
  rw [companionMatrix_eq_toMatrix f hf]
  change minpoly K ((LinearMap.toMatrixAlgEquiv (AdjoinRoot.powerBasis' hf).basis)
    (Algebra.lmul K _ (AdjoinRoot.root f))) = f
  calc
    _ = minpoly K (Algebra.lmul K _ (AdjoinRoot.root f)) :=
      minpoly.algHom_eq (LinearMap.toMatrixAlgEquiv
        (AdjoinRoot.powerBasis' hf).basis).toAlgHom
        (LinearMap.toMatrixAlgEquiv (AdjoinRoot.powerBasis' hf).basis).injective _
    _ = minpoly K (AdjoinRoot.root f) :=
      minpoly.algHom_eq (Algebra.lmul K (AdjoinRoot f))
        (Algebra.lmul_injective (R := K) (A := AdjoinRoot f)) (AdjoinRoot.root f)
    _ = f := by rw [AdjoinRoot.minpoly_root hf.ne_zero, hf, inv_one, C_1, mul_one]

theorem companionMatrix_charpoly (f : K[X]) (hf : f.Monic) :
    (companionMatrix f).charpoly = f := by
  have hdvd := Matrix.minpoly_dvd_charpoly (companionMatrix f)
  rw [companionMatrix_minpoly f hf] at hdvd
  exact eq_of_monic_of_dvd_of_natDegree_le hf (Matrix.charpoly_monic _) hdvd
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])

theorem orbit_eq_span_pow [FiniteDimensional K V] (T : End K V) (v : V) :
    orbit T v = Submodule.span K (Set.range fun n : ℕ ↦ (T ^ n) v) := by
  apply le_antisymm
  · intro x hx
    have hsum := congrArg (orbit T v).subtype ((orbitBasis T v).sum_repr ⟨x, hx⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hsum
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [orbitBasis_apply]
    exact Submodule.subset_span ⟨i.val, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact (mem_orbit T v _).mpr ⟨X ^ n, by rw [aeval_X_pow]⟩

private theorem orbitEquiv_root_mul [FiniteDimensional K V] (T : End K V) (v : V)
    (x : AdjoinRoot (vectorMinpoly T v)) :
    (orbitEquiv T v (AdjoinRoot.root _ * x) : V) = T (orbitEquiv T v x : V) := by
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    rw [← AdjoinRoot.mk_X, ← map_mul, orbitEquiv_mk, orbitEquiv_mk, map_mul, aeval_X]
    rfl

set_option maxHeartbeats 750000 in
/-- In the powers of a cyclic vector, the matrix is the companion of its minimal relation. -/
theorem exists_cyclic_companion_basis [FiniteDimensional K V] (T : End K V) (v : V)
    (h : orbit T v = ⊤) :
    ∃ b : Basis (Fin (vectorMinpoly T v).natDegree) K V,
      (∀ i, b i = (T ^ i.val) v) ∧
        LinearMap.toMatrix b b T = companionMatrix (vectorMinpoly T v) := by
  let e := (orbitEquiv T v).trans ((LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv)
  let b : Basis (Fin (vectorMinpoly T v).natDegree) K (AdjoinRoot (vectorMinpoly T v)) :=
    (AdjoinRoot.powerBasis' (vectorMinpoly_monic T v)).basis
  refine ⟨b.map e, ?_, ?_⟩
  · intro i
    change (orbitBasis T v i : V) = (T ^ i.val) v
    exact orbitBasis_apply T v i
  · rw [companionMatrix_eq_toMatrix _ (vectorMinpoly_monic T v)]
    let L : End K (AdjoinRoot (vectorMinpoly T v)) :=
      Algebra.lmul K _ (AdjoinRoot.root _)
    have he (x : AdjoinRoot (vectorMinpoly T v)) : T (e x) = e (L x) :=
      (orbitEquiv_root_mul T v x).symm
    change LinearMap.toMatrix (b.map e) (b.map e) T = LinearMap.toMatrix b b L
    calc
      _ = LinearMap.toMatrix b (b.map e) (T ∘ₗ e.toLinearMap) :=
        LinearMap.toMatrix_map_left b (b.map e) T e
      _ = LinearMap.toMatrix b (b.map e) (e.toLinearMap ∘ₗ L) := by
        rw [show T ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ L from LinearMap.ext he]
      _ = _ := by
        rw [LinearMap.toMatrix_map_right]
        congr 1
        exact LinearMap.ext fun x ↦ e.symm_apply_apply (L x)

set_option backward.isDefEq.respectTransparency false in
theorem primary_internal_sum [FiniteDimensional K V] (T : End K V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → K[X])
    (hq : Pairwise fun i j ↦ IsCoprime (q i) (q j)) (hm : ∏ i, q i = minpoly K T) :
    DirectSum.IsInternal fun i ↦ (aeval T (q i)).ker := by
  let A : ι → Submodule K[X] (AEval' T) := fun i ↦ Submodule.torsionBy K[X] _ (q i)
  let e : Submodule K (AEval' T) ≃o Submodule K V :=
    Submodule.orderIsoMapComap (AEval'.of T).symm
  have hlocal : Module.IsTorsionBy K[X] (AEval' T) (∏ i, q i) := by
    intro x
    apply (AEval'.of T).symm.injective
    rw [Module.AEval.of_symm_smul, hm, minpoly.aeval, zero_smul, map_zero]
  have h := Submodule.torsionBy_isInternal
    (S := (Finset.univ : Finset ι)) (M := AEval' T) (fun _ _ _ _ hij ↦ hq hij) hlocal
  have hi : DirectSum.IsInternal A :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).mpr
      ⟨iSupIndep_iff_supIndep_univ.mpr
          (iSupIndep_comp_coe_iff_supIndep.mp h.submodule_iSupIndep),
        by
          calc
            iSup A = ⨆ i : (Finset.univ : Finset ι), A i := by
              apply le_antisymm
              · exact iSup_le fun i ↦ le_iSup (fun j : (Finset.univ : Finset ι) ↦ A j)
                  ⟨i, Finset.mem_univ i⟩
              · exact iSup_le fun i ↦ le_iSup A i.val
            _ = ⊤ := h.submodule_iSup_eq_top⟩
  have hA : (fun i ↦ (aeval T (q i)).ker) = fun i ↦ e ((A i).restrictScalars K) := by
    funext i
    ext x
    change (aeval T (q i)) x = 0 ↔ x ∈ ((A i).restrictScalars K).map
      (AEval'.of T).symm.toLinearMap
    rw [Submodule.mem_map]
    constructor
    · intro hx
      refine ⟨AEval'.of T x, ?_, (AEval'.of T).symm_apply_apply x⟩
      apply (AEval'.of T).symm.injective
      simpa [Module.End.smul_def] using hx
    · rintro ⟨y, hy, rfl⟩
      change q i • y = 0 at hy
      simpa [Module.End.smul_def] using congrArg (AEval'.of T).symm hy
  rw [hA]
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · apply iSupIndep.map_orderIso e
    intro i
    have hind := hi.submodule_iSupIndep i
    rw [disjoint_iff] at hind ⊢
    simpa only [Submodule.restrictScalars_inf, Submodule.restrictScalars_iSup,
      Submodule.restrictScalars_bot] using congrArg (Submodule.restrictScalars K) hind
  · rw [← e.map_iSup, ← Submodule.restrictScalars_iSup, hi.submodule_iSup_eq_top,
      Submodule.restrictScalars_top, e.map_top]

private theorem aeval_eq_of_factor_congruences [FiniteDimensional K V] (T : End K V)
    {ι : Type*} [Fintype ι] (q : ι → K[X])
    (hq : Pairwise fun i j ↦ IsCoprime (q i) (q j)) (hm : ∏ i, q i = minpoly K T)
    {g h : K[X]} (hgh : ∀ i, q i ∣ g - h) :
    aeval T g = aeval T h := by
  have hd := Fintype.prod_dvd_of_coprime (s := q) hq hgh
  rw [hm] at hd
  obtain ⟨a, ha⟩ := hd
  apply sub_eq_zero.mp
  rw [← map_sub, ha, map_mul, minpoly.aeval, zero_mul]

open scoped BigOperators in
/-- The Bézout representatives lift to the projections onto the primary kernels. -/
theorem primary_projections [FiniteDimensional K V] (T : End K V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → K[X])
    (hq : Pairwise fun i j ↦ IsCoprime (q i) (q j)) (hm : ∏ i, q i = minpoly K T) :
    ∃ u : ι → K[X],
      let h : ι → K[X] := fun i ↦ ∏ j ∈ Finset.univ.erase i, q j
      let E : ι → End K V := fun i ↦ aeval T (u i * h i)
      (∀ i, q i ∣ u i * h i - 1) ∧
      (∑ i, E i) = 1 ∧ (∀ i, E i ^ 2 = E i) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∀ i, (E i).range = (aeval T (q i)).ker) := by
  let h : ι → K[X] := fun i ↦ ∏ j ∈ Finset.univ.erase i, q j
  have hbez : ∀ i, IsCoprime (q i) (h i) := fun i ↦
    IsCoprime.prod_right_iff.mpr fun j hj ↦ hq (Finset.ne_of_mem_erase hj).symm
  choose a u hz using hbez
  let e : ι → K[X] := fun i ↦ u i * h i
  have hself (i : ι) : q i ∣ e i - 1 := by
    refine ⟨-a i, ?_⟩
    calc
      e i - 1 = e i - (a i * q i + u i * h i) := by rw [hz]
      _ = q i * (-a i) := by simp only [e]; ring
  have hother (i j : ι) (hji : j ≠ i) : q j ∣ e i :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr
      ⟨hji, Finset.mem_univ _⟩)) _
  refine ⟨u, hself, ?_, ?_, ?_, ?_⟩
  · change (∑ i, aeval T (e i)) = 1
    rw [← map_sum (aeval (R := K) T), ← map_one (aeval (R := K) T)]
    apply aeval_eq_of_factor_congruences T q hq hm
    intro j
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_assoc]
    exact dvd_add (Finset.dvd_sum fun i hi ↦ hother i j (Finset.ne_of_mem_erase hi).symm) (hself j)
  · intro i
    change aeval T (e i) ^ 2 = aeval T (e i)
    rw [← map_pow]
    apply aeval_eq_of_factor_congruences T q hq hm
    intro j
    by_cases hji : j = i
    · subst j
      rw [show e i ^ 2 - e i = e i * (e i - 1) by ring]
      exact dvd_mul_of_dvd_right (hself i) _
    · exact dvd_sub (dvd_pow (hother i j hji) (by decide)) (hother i j hji)
  · intro i j hij
    change aeval T (e i) * aeval T (e j) = 0
    rw [← map_mul, ← map_zero (aeval (R := K) T)]
    apply aeval_eq_of_factor_congruences T q hq hm
    intro k
    rw [sub_zero]
    by_cases hki : k = i
    · subst k
      exact dvd_mul_of_dvd_right (hother j i hij) _
    · exact dvd_mul_of_dvd_left (hother i k hki) _
  · intro i
    change (aeval T (e i)).range = (aeval T (q i)).ker
    have hprod : q i * h i = minpoly K T := (Finset.mul_prod_erase
      (s := Finset.univ) q (Finset.mem_univ i)).trans hm
    have hkill : aeval T (q i) * aeval T (e i) = 0 := by
      rw [← map_mul, show q i * e i = u i * minpoly K T by rw [← hprod]; simp [e, mul_left_comm],
        map_mul, minpoly.aeval, mul_zero]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun hkill x
    · intro x hx
      refine ⟨x, ?_⟩
      obtain ⟨b, hb⟩ := hself i
      have hfix : aeval T (e i) - 1 = aeval T b * aeval T (q i) := by
        rw [← map_mul, ← map_one (aeval (R := K) T), ← map_sub, hb, mul_comm]
      have hx' := LinearMap.congr_fun hfix x
      apply sub_eq_zero.mp
      simpa [LinearMap.sub_apply, LinearMap.mem_ker.mp hx] using hx'

private theorem range_eval_mul_of_bezout (T : End K V) {a b c d : K[X]}
    (hzero : aeval T (a * b) = 0) (hbez : c * a + d * b = 1) :
    (aeval T (c * a)).range = (aeval T b).ker := by
  have hkill : aeval T b * aeval T (c * a) = 0 := by
    rw [← map_mul, show b * (c * a) = (a * b) * c by ring, map_mul, hzero, zero_mul]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun hkill x
  · intro x hx
    refine ⟨x, ?_⟩
    have hsum : aeval T (c * a) + aeval T (d * b) = 1 := by
      rw [← map_add, hbez, map_one]
    have h := LinearMap.congr_fun hsum x
    change (aeval T (c * a)) x + (aeval T (d * b)) x = x at h
    rw [map_mul] at h
    simpa [Module.End.mul_apply, LinearMap.mem_ker.mp hx] using h

/-- Exercise 13.4. Explicit spectral projections for the two factors of the given polynomial. -/
theorem real_primary_projection_formulas {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (T : End ℝ W)
    (h : minpoly ℝ T = (X - 1) ^ 2 * (X + 1)) :
    let P : End ℝ W := (4 : ℝ)⁻¹ • (T - 1) ^ 2
    let Q := 1 - P
    P.range = (T + 1).ker ∧ Q.range = ((T - 1) ^ 2).ker ∧
      P ^ 2 = P ∧ Q ^ 2 = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧ P + Q = 1 := by
  let a : ℝ[X] := (X - 1) ^ 2
  let b : ℝ[X] := X + 1
  let c : ℝ[X] := C ((4 : ℝ)⁻¹)
  let d : ℝ[X] := c * (3 - X)
  have hc : c * 4 = 1 := by
    change C ((4 : ℝ)⁻¹) * (4 : ℝ[X]) = 1
    rw [← C_ofNat, ← map_mul]
    norm_num
  have hbez : c * a + d * b = 1 := by
    calc
      c * a + d * b = c * 4 := by dsimp [a, b, d]; ring
      _ = 1 := hc
  have hzero : aeval T (a * b) = 0 := by rw [show a * b = minpoly ℝ T from h.symm,
    minpoly.aeval]
  let P := aeval T (c * a)
  let Q := aeval T (d * b)
  have hP : P = (4 : ℝ)⁻¹ • (T - 1) ^ 2 := by
    simp [P, a, c, Algebra.smul_def]
  have hsum : P + Q = 1 := by
    change aeval T (c * a) + aeval T (d * b) = 1
    rw [← map_add, hbez, map_one]
  have hQ : Q = 1 - P := eq_sub_of_add_eq' hsum
  have hPQ : P * Q = 0 := by
    change aeval T (c * a) * aeval T (d * b) = 0
    rw [← map_mul, show c * a * (d * b) = (a * b) * (c * d) by ring,
      map_mul, hzero, zero_mul]
  have hQP : Q * P = 0 := by
    change aeval T (d * b) * aeval T (c * a) = 0
    rw [← map_mul, mul_comm, map_mul]
    exact hPQ
  have hPP : P ^ 2 = P := by
    calc
      P ^ 2 = P * (P + Q) := by rw [pow_two, mul_add, hPQ, add_zero]
      _ = P := by rw [hsum, mul_one]
  have hQQ : Q ^ 2 = Q := by
    calc
      Q ^ 2 = Q * (P + Q) := by rw [pow_two, mul_add, hQP, zero_add]
      _ = Q := by rw [hsum, mul_one]
  dsimp only
  rw [← hP, ← hQ]
  refine ⟨?_, ?_, hPP, hQQ, hPQ, hQP, hsum⟩
  · simpa [P, b] using range_eval_mul_of_bezout T hzero hbez
  · exact (show Q.range = (aeval T a).ker from range_eval_mul_of_bezout T
      (by rw [mul_comm b a]; exact hzero) (by simpa [add_comm] using hbez)).trans
      (by simp [a])

private theorem vectorMinpoly_eq_of_relation [FiniteDimensional K V] (T : End K V)
    (v : V) {f : K[X]} (hf : f.Monic) (h : ∀ r : K[X], (aeval T r) v = 0 ↔ f ∣ r) :
    vectorMinpoly T v = f :=
  (exists_unique_vector_minpoly T v).unique
    ⟨vectorMinpoly_monic T v, aeval_vector_eq_zero_iff T v⟩ ⟨hf, h⟩

/-- The direct sum of two companion operators on their polynomial quotient models. -/
noncomputable def blockCompanionEnd (f g : K[X]) : End K (AdjoinRoot f × AdjoinRoot g) :=
  Algebra.lmul K _ (AdjoinRoot.root f, AdjoinRoot.root g)

theorem blockCompanionEnd_toMatrix {f g : K[X]} (hf : f.Monic) (hg : g.Monic) :
    let b := (AdjoinRoot.powerBasis' hf).basis.prod (AdjoinRoot.powerBasis' hg).basis
    LinearMap.toMatrix b b (blockCompanionEnd f g) =
      Matrix.fromBlocks (companionMatrix f) 0 0 (companionMatrix g) := by
  have hprod : blockCompanionEnd f g =
      (Algebra.lmul K _ (AdjoinRoot.root f)).prodMap (Algebra.lmul K _ (AdjoinRoot.root g)) :=
    LinearMap.ext fun x ↦ rfl
  dsimp only
  rw [hprod, LinearMap.toMatrix_prodMap, ← companionMatrix_eq_toMatrix f hf,
    ← companionMatrix_eq_toMatrix g hg]
  rfl

private theorem block_aeval_apply (f g r : K[X]) (x : AdjoinRoot f × AdjoinRoot g) :
    (aeval (blockCompanionEnd f g) r) x =
      (AdjoinRoot.mk f r * x.1, AdjoinRoot.mk g r * x.2) := by
  unfold blockCompanionEnd
  rw [aeval_algHom_apply, aeval_prod_apply, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq]
  rfl

private theorem block_companion_finrank {f g : K[X]} (hf : f.Monic) (hg : g.Monic) :
    finrank K (AdjoinRoot f × AdjoinRoot g) = f.natDegree + g.natDegree := by
  letI : FiniteDimensional K (AdjoinRoot f) := hf.finite_adjoinRoot
  letI : FiniteDimensional K (AdjoinRoot g) := hg.finite_adjoinRoot
  rw [Module.finrank_prod, (AdjoinRoot.powerBasis' hf).finrank, (AdjoinRoot.powerBasis' hg).finrank]
  rfl

/-- For coprime blocks, the pair of first basis vectors has the product relation and is cyclic. -/
theorem coprime_blocks_cyclic {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hfg : IsCoprime f g) :
    letI : FiniteDimensional K (AdjoinRoot f) := hf.finite_adjoinRoot
    letI : FiniteDimensional K (AdjoinRoot g) := hg.finite_adjoinRoot
    let T := blockCompanionEnd f g
    let v : AdjoinRoot f × AdjoinRoot g := (1, 1)
    vectorMinpoly T v = f * g ∧ orbit T v = ⊤ ∧
      ∃ b : Basis (Fin (f * g).natDegree) K (AdjoinRoot f × AdjoinRoot g),
        (∀ i, b i = (T ^ i.val) v) ∧ LinearMap.toMatrix b b T = companionMatrix (f * g) := by
  letI : FiniteDimensional K (AdjoinRoot f) := hf.finite_adjoinRoot
  letI : FiniteDimensional K (AdjoinRoot g) := hg.finite_adjoinRoot
  let T := blockCompanionEnd f g
  let v : AdjoinRoot f × AdjoinRoot g := (1, 1)
  have hmin : vectorMinpoly T v = f * g := by
    apply vectorMinpoly_eq_of_relation T v (hf.mul hg)
    intro r
    rw [block_aeval_apply]
    change ((AdjoinRoot.mk f) r * 1, (AdjoinRoot.mk g) r * 1) = (0, 0) ↔ _
    rw [Prod.mk.injEq, mul_one, mul_one, AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero]
    exact ⟨fun h ↦ hfg.mul_dvd h.1 h.2, fun h ↦
      ⟨(dvd_mul_right f g).trans h, (dvd_mul_left g f).trans h⟩⟩
  have htop : orbit T v = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [orbit_finrank, hmin, natDegree_mul hf.ne_zero hg.ne_zero, block_companion_finrank hf hg]
  refine ⟨hmin, htop, ?_⟩
  rw [← hmin]
  exact exists_cyclic_companion_basis T v htop

/-- Exercise 13.3. The specified factors are coprime and their product has degree five.
Apply `coprime_blocks_cyclic` to the two monic factors. -/
theorem real_coprime_companion_factors :
    let p : ℝ[X] := X ^ 2 + 1
    let q : ℝ[X] := X - 1
    (p ^ 2).Monic ∧ q.Monic ∧ IsCoprime (p ^ 2) q ∧ (p ^ 2 * q).natDegree = 5 := by
  intro p q
  let c : ℝ[X] := C ((2 : ℝ)⁻¹)
  have hf : (p ^ 2).Monic :=
    (monic_X_pow_add_C (1 : ℝ) (by decide : (2 : ℕ) ≠ 0)).pow 2
  have hg : q.Monic := monic_X_sub_C (1 : ℝ)
  have hcop : IsCoprime p q := by
    refine ⟨c, -(c * (X + 1)), ?_⟩
    calc
      c * p + (-(c * (X + 1))) * q = c * 2 := by dsimp [p, q]; ring
      _ = 1 := by
        change C ((2 : ℝ)⁻¹) * (2 : ℝ[X]) = 1
        rw [← C_ofNat, ← map_mul]
        norm_num
  refine ⟨hf, hg, hcop.pow_left, ?_⟩
  rw [natDegree_mul hf.ne_zero hg.ne_zero, natDegree_pow,
    show p.natDegree = 2 by simpa [p] using natDegree_X_pow_add_C (r := (1 : ℝ)) (n := 2),
    show q.natDegree = 1 by simpa [q] using natDegree_X_sub_C (1 : ℝ)]

/-- Exercise 13.5. The repeated primary blocks attain both possible indicated relation
degrees at the displayed vectors, while every orbit has dimension below the full dimension. -/
theorem repeated_companion_primary_blocks {p : K[X]} (hp : p.Monic) (hip : Irreducible p) :
    letI : FiniteDimensional K (AdjoinRoot (p ^ 2)) := (hp.pow 2).finite_adjoinRoot
    letI : FiniteDimensional K (AdjoinRoot p) := hp.finite_adjoinRoot
    let T := blockCompanionEnd (p ^ 2) p
    minpoly K T = p ^ 2 ∧ (¬ ∃ v, orbit T v = ⊤) ∧
      vectorMinpoly T (0, 1) = p ∧ vectorMinpoly T (1, 0) = p ^ 2 ∧
      vectorMinpoly T (AdjoinRoot.mk (p ^ 2) p, 0) = p := by
  letI : FiniteDimensional K (AdjoinRoot (p ^ 2)) := (hp.pow 2).finite_adjoinRoot
  letI : FiniteDimensional K (AdjoinRoot p) := hp.finite_adjoinRoot
  let T := blockCompanionEnd (p ^ 2) p
  have hsmall : vectorMinpoly T (0, 1) = p := by
    apply vectorMinpoly_eq_of_relation T _ hp
    intro r
    rw [block_aeval_apply]
    change ((AdjoinRoot.mk (p ^ 2)) r * 0, (AdjoinRoot.mk p) r * 1) = (0, 0) ↔ _
    simp only [Prod.mk.injEq, mul_zero, mul_one, true_and, AdjoinRoot.mk_eq_zero]
  have hlarge : vectorMinpoly T (1, 0) = p ^ 2 := by
    apply vectorMinpoly_eq_of_relation T _ (hp.pow 2)
    intro r
    rw [block_aeval_apply]
    change ((AdjoinRoot.mk (p ^ 2)) r * 1, (AdjoinRoot.mk p) r * 0) = (0, 0) ↔ _
    simp only [Prod.mk.injEq, mul_zero, mul_one, and_true, AdjoinRoot.mk_eq_zero]
  have hzero : aeval T (p ^ 2) = 0 := by
    apply LinearMap.ext
    intro x
    rw [block_aeval_apply, AdjoinRoot.mk_eq_zero.mpr (dvd_rfl : p ^ 2 ∣ p ^ 2),
      AdjoinRoot.mk_eq_zero.mpr (dvd_pow (dvd_rfl : p ∣ p) (by decide : (2 : ℕ) ≠ 0))]
    simp
  have hmin : minpoly K T = p ^ 2 := by
    have hd := vectorMinpoly_dvd T (1, 0)
    rw [hlarge] at hd
    exact eq_of_monic_of_dvd_of_natDegree_le (hp.pow 2) (minpoly.monic (LinearMap.isIntegral T))
      hd (natDegree_le_of_dvd (minpoly.dvd K T hzero) (hp.pow 2).ne_zero)
  refine ⟨hmin, ?_, hsmall, hlarge, ?_⟩
  · rw [has_cyclic_vector_iff, hmin, block_companion_finrank (hp.pow 2) hp, natDegree_pow]
    have := hip.natDegree_pos
    omega
  · apply vectorMinpoly_eq_of_relation T _ hp
    intro r
    rw [block_aeval_apply]
    change ((AdjoinRoot.mk (p ^ 2)) r * (AdjoinRoot.mk (p ^ 2)) p,
      (AdjoinRoot.mk p) r * 0) = (0, 0) ↔ _
    simp only [Prod.mk.injEq, mul_zero, and_true]
    rw [← map_mul, AdjoinRoot.mk_eq_zero, pow_two, mul_dvd_mul_iff_right hp.ne_zero]

private theorem rational_cube_ne_two (x : ℚ) : x ^ 3 ≠ 2 := by
  intro hx
  have hr : aeval x (X ^ 3 - C (2 : ℤ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hx]
    norm_num
  obtain ⟨a, ha, _⟩ := exists_integer_of_is_root_of_monic
    (monic_X_pow_sub_C (2 : ℤ) (by decide : (3 : ℕ) ≠ 0)) hr
  have hcube : a ^ 3 = (2 : ℤ) := by
    rw [ha] at hx
    change (a : ℚ) ^ 3 = 2 at hx
    exact_mod_cast hx
  have hmono : StrictMono fun z : ℤ ↦ z ^ 3 := Odd.strictMono_pow (by decide : Odd 3)
  have ha_gt : (1 : ℤ) < a := hmono.lt_iff_lt.mp (by norm_num [hcube])
  have ha_lt : a < (2 : ℤ) := hmono.lt_iff_lt.mp (by norm_num [hcube])
  omega

/-- The rational shift sending the last standard coordinate to twice the first. -/
def rationalCubicShift : End ℚ (Fin 3 → ℚ) where
  toFun x := ![2 * x 2, x 0, x 1]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

private theorem rationalCubicShift_actions :
    let b := Pi.basisFun ℚ (Fin 3)
    rationalCubicShift (b 0) = b 1 ∧ rationalCubicShift (b 1) = b 2 ∧
      rationalCubicShift (b 2) = (2 : ℚ) • b 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [rationalCubicShift, Pi.basisFun_apply]

/-- Exercise 13.1. The rational shift is cyclic with characteristic and minimal
polynomial X^3-2 and no rational eigenvalue. -/
theorem rational_cubic_shift :
    let T := rationalCubicShift
    let b := Pi.basisFun ℚ (Fin 3)
    (∀ i : Fin 3, (T ^ i.val) (b 0) = b i) ∧ T (b 2) = (2 : ℚ) • b 0 ∧
      orbit T (b 0) = ⊤ ∧ vectorMinpoly T (b 0) = X ^ 3 - C 2 ∧
      minpoly ℚ T = X ^ 3 - C 2 ∧
      T.charpoly = X ^ 3 - C 2 ∧ ∀ x : ℚ, ¬T.HasEigenvalue x := by
  let T := rationalCubicShift
  let b := Pi.basisFun ℚ (Fin 3)
  obtain ⟨h0, h1, h2⟩ := rationalCubicShift_actions
  have hpow : ∀ i : Fin 3, (T ^ i.val) (b 0) = b i := by
    intro i
    fin_cases i
    · rfl
    · simpa [T, b] using h0
    · change (T ^ 2) (b 0) = b 2
      rw [pow_two, Module.End.mul_apply, show T (b 0) = b 1 from h0]
      exact h1
  have htop : orbit T (b 0) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (mem_orbit T (b 0) _).mpr ⟨X ^ i.val, by rw [aeval_X_pow, hpow]⟩
  let A : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 2; 1, 0, 0; 0, 1, 0]
  have hmat : LinearMap.toMatrix b b T = A := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      norm_num [A, b, T, rationalCubicShift, Pi.single_apply, Fin.ext_iff]
  have hchar : T.charpoly = X ^ 3 - C 2 := by
    rw [← LinearMap.charpoly_toMatrix T b, hmat, Matrix.charpoly, Matrix.det_fin_three]
    simp [A, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
    ring
  have hmin := ((has_cyclic_vector_iff_minpoly_eq_charpoly T).mp ⟨b 0, htop⟩).trans hchar
  refine ⟨hpow, h2, htop, (vectorMinpoly_eq_of_cyclic T (b 0) htop).trans hmin, hmin, hchar, ?_⟩
  intro x hx
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly T x).mp hx
  rw [hchar] at hroot
  apply rational_cube_ne_two x
  exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hroot)

/-- The rational diagonal operator with diagonal entries 2 and 3. -/
def rationalDiagonal : End ℚ (ℚ × ℚ) where
  toFun x := (2 * x.1, 3 * x.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' a x := by ext <;> simp [smul_eq_mul, mul_left_comm]

private theorem rationalDiagonal_pow (n : ℕ) (a b : ℚ) :
    (rationalDiagonal ^ n) (a, b) = (2 ^ n * a, 3 ^ n * b) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ', Module.End.mul_apply, hn]
    change (2 * (2 ^ n * a), 3 * (3 ^ n * b)) = _
    simp [pow_succ', mul_assoc]

/-- Exercise 13.2. Both coordinates must be nonzero for the diagonal orbit to span. -/
theorem rational_diagonal_cyclic_iff (a b : ℚ) :
    orbit rationalDiagonal (a, b) = ⊤ ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    rw [orbit_eq_span_pow] at h
    constructor
    · intro ha
      have hle : Submodule.span ℚ (Set.range fun n : ℕ ↦
          (rationalDiagonal ^ n) (a, b)) ≤ (LinearMap.fst ℚ ℚ ℚ).ker :=
        Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; simp [rationalDiagonal_pow, ha])
      rw [h] at hle
      have hbad : (1, 0) ∈ (LinearMap.fst ℚ ℚ ℚ).ker :=
        hle (Submodule.mem_top : (1, 0) ∈ (⊤ : Submodule ℚ (ℚ × ℚ)))
      exact one_ne_zero (show (1 : ℚ) = 0 from LinearMap.mem_ker.mp hbad)
    · intro hb
      have hle : Submodule.span ℚ (Set.range fun n : ℕ ↦
          (rationalDiagonal ^ n) (a, b)) ≤ (LinearMap.snd ℚ ℚ ℚ).ker :=
        Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; simp [rationalDiagonal_pow, hb])
      rw [h] at hle
      have hbad : (0, 1) ∈ (LinearMap.snd ℚ ℚ ℚ).ker :=
        hle (Submodule.mem_top : (0, 1) ∈ (⊤ : Submodule ℚ (ℚ × ℚ)))
      exact one_ne_zero (show (1 : ℚ) = 0 from LinearMap.mem_ker.mp hbad)
  · rintro ⟨ha, hb⟩
    apply top_unique
    rintro ⟨x, y⟩ _
    apply (mem_orbit _ _ _).mpr
    let c := 3 * x / a - 2 * y / b
    let d := y / b - x / a
    refine ⟨C c + C d * X, ?_⟩
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, LinearMap.add_apply, Module.End.mul_apply]
    change (c * a + d * (2 * a), c * b + d * (3 * b)) = (x, y)
    apply Prod.ext <;> dsimp [c, d] <;> field_simp <;> ring

/-- The basis (1,1), (2,3) obtained from the diagonal example. -/
theorem rational_diagonal_example_basis :
    ∃ b : Basis (Fin 2) ℚ (ℚ × ℚ), b 0 = (1, 1) ∧ b 1 = rationalDiagonal (b 0) ∧
      rationalDiagonal (b 0) = (2, 3) := by
  let e : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x ↦ (x.1 + 2 * x.2, x.1 + 3 * x.2)
      invFun := fun x ↦ (3 * x.1 - 2 * x.2, x.2 - x.1)
      left_inv := by intro x; apply Prod.ext <;> dsimp <;> ring
      right_inv := by intro x; apply Prod.ext <;> dsimp <;> ring
      map_add' := by intro x y; apply Prod.ext <;> dsimp <;> ring
      map_smul' := by intro a x; apply Prod.ext <;> dsimp <;> ring }
  refine ⟨(Basis.finTwoProd ℚ).map e, ?_, ?_, ?_⟩ <;>
    norm_num [e, rationalDiagonal, Basis.finTwoProd_zero, Basis.finTwoProd_one]

/-- An irreducible companion operator is cyclic on every nonzero vector. -/
theorem orbit_irreducible_companion {f : K[X]} (hirr : Irreducible f) (v : AdjoinRoot f) (hv : v ≠ 0) :
    orbit (Algebra.lmul K _ (AdjoinRoot.root f)) v = ⊤ := by
  letI : Fact (Irreducible f) := ⟨hirr⟩
  apply top_unique
  intro w _
  apply (mem_orbit _ _ _).mpr
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (g := f) (w / v)
  refine ⟨r, ?_⟩
  rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
  change AdjoinRoot.mk f r * v = w
  rw [hr, div_mul_cancel₀ _ hv]

/-- A pair of identical companion blocks has every orbit bounded by one block's dimension. -/
theorem repeated_identical_companion_orbit {f : K[X]} (hf : f.Monic) :
    letI : FiniteDimensional K (AdjoinRoot f) := hf.finite_adjoinRoot
    let T := blockCompanionEnd f f
    finrank K (AdjoinRoot f × AdjoinRoot f) = 2 * f.natDegree ∧
      ∀ v, finrank K (orbit T v) ≤ f.natDegree := by
  letI : FiniteDimensional K (AdjoinRoot f) := hf.finite_adjoinRoot
  let T := blockCompanionEnd f f
  have hzero : aeval T f = 0 := by
    apply LinearMap.ext
    intro x
    rw [block_aeval_apply, AdjoinRoot.mk_eq_zero.mpr (dvd_rfl : f ∣ f)]
    simp
  refine ⟨(block_companion_finrank hf hf).trans (two_mul _).symm, ?_⟩
  intro v
  rw [orbit_finrank]
  exact natDegree_le_of_dvd ((aeval_vector_eq_zero_iff T v f).mp (by rw [hzero]; rfl)) hf.ne_zero

/-- Example 13.2. The real companion of X²+1 is the quarter-turn matrix. -/
theorem real_quarter_turn_companion :
    let f : ℝ[X] := X ^ 2 + 1
    f.Monic ∧ (∀ x : ℝ, ¬ f.IsRoot x) ∧ Irreducible f ∧
      ∃ hd : f.natDegree = 2, Matrix.reindex (finCongr hd) (finCongr hd) (companionMatrix f) =
        !![0, -1; 1, 0] := by
  intro f
  have hm : f.Monic := monic_X_pow_add_C (1 : ℝ) (by decide : (2 : ℕ) ≠ 0)
  have hd : f.natDegree = 2 := by
    simpa [f] using (natDegree_X_pow_add_C (r := (1 : ℝ)) (n := 2))
  have hn (x : ℝ) : ¬ f.IsRoot x := by
    intro h
    have hx : x ^ 2 + 1 = 0 := by simpa [f, Polynomial.IsRoot] using h
    nlinarith [sq_nonneg x]
  refine ⟨hm, hn, irreducible_of_degree_le_three_of_not_isRoot (by simp [hd]) hn, hd, ?_⟩
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, companionMatrix, finCongr_symm_apply_coe, hd]
  fin_cases i <;> fin_cases j <;>
    norm_num [f, coeff_add, coeff_X_pow, coeff_one]

end MathLibrary.LinearAlgebra.CyclicCompanion
