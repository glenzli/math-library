import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.SlTwoTrivialCohomology

open CategoryTheory Limits Matrix LieAlgebra.SpecialLinear
open scoped Matrix
variable (k : Type*) [Field k] [CharZero k]

abbrev L := sl (Fin 2) k

/-- Coordinates of a genuine trace-zero two by two matrix. -/
def coord : L k →ₗ[k] (Fin 3 → k) where
  toFun M := ![M.val 0 0, M.val 0 1, M.val 1 0]
  map_add' M N := by ext i; fin_cases i <;> rfl
  map_smul' r M := by ext i; fin_cases i <;> rfl

def mat (a b c : k) : L k :=
  ⟨!![a,b;c,-a], by
    change Matrix.trace !![a,b;c,-a] = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

def matLin : (Fin 3 → k) →ₗ[k] L k where
  toFun v := mat k (v 0) (v 1) (v 2)
  map_add' v w := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat, add_comm]
  map_smul' r v := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat]

def coordEquiv : L k ≃ₗ[k] (Fin 3 → k) :=
  LinearEquiv.ofLinear (coord k) (matLin k)
    (by ext v i; fin_cases i <;> rfl)
    (by
      apply LinearMap.ext
      intro M
      apply Subtype.ext
      ext i j
      have h : Matrix.trace M.val = 0 := M.property
      rw [Matrix.trace, Fin.sum_univ_two] at h
      fin_cases i <;> fin_cases j <;> simp [coord, matLin, mat, Matrix.of_apply]
      change M.val 0 0 + M.val 1 1 = 0 at h
      exact neg_eq_of_add_eq_zero_right h)

noncomputable def slBasis : Module.Basis (Fin 3) k (L k) :=
  (Pi.basisFun k (Fin 3)).map (coordEquiv k).symm

def h : L k := mat k 1 0 0
def e : L k := mat k 0 1 0
def f : L k := mat k 0 0 1

omit [CharZero k] in
theorem basis_h : slBasis k 0 = h k := by
  apply (coordEquiv k).injective
  change coordEquiv k ((coordEquiv k).symm ((Pi.basisFun k (Fin 3)) 0)) = _
  rw [LinearEquiv.apply_symm_apply]
  ext j; fin_cases j <;> simp [Pi.basisFun_apply, h, coordEquiv, coord, mat]
omit [CharZero k] in
theorem basis_e : slBasis k 1 = e k := by
  apply (coordEquiv k).injective
  change coordEquiv k ((coordEquiv k).symm ((Pi.basisFun k (Fin 3)) 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  ext j; fin_cases j <;> simp [Pi.basisFun_apply, e, coordEquiv, coord, mat]
omit [CharZero k] in
theorem basis_f : slBasis k 2 = f k := by
  apply (coordEquiv k).injective
  change coordEquiv k ((coordEquiv k).symm ((Pi.basisFun k (Fin 3)) 2)) = _
  rw [LinearEquiv.apply_symm_apply]
  ext j; fin_cases j <;> simp [Pi.basisFun_apply, f, coordEquiv, coord, mat]

omit [CharZero k] in
theorem bracket_he : ⁅h k,e k⁆ = (2:k) • e k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [h, e, mat]

omit [CharZero k] in
theorem bracket_hf : ⁅h k,f k⁆ = -(2:k) • f k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [h, f, mat]

omit [CharZero k] in
theorem bracket_ef : ⁅e k,f k⁆ = h k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e, f, h, mat]

abbrev W (n : ℕ) := ⋀[k]^n (L k)

def bracketAlt : (L k) [⋀^Fin 2]→ₗ[k] (L k) where
  toFun v := ⁅v 0,v 1⁆
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update, add_lie, lie_add]
  map_update_smul' v i r x := by
    fin_cases i <;> simp [Function.update, smul_lie, lie_smul]
  map_eq_zero_of_eq' v i j heq hne := by
    fin_cases i <;> fin_cases j <;> simp_all

noncomputable def bracketMap : W k 2 →ₗ[k] L k :=
  exteriorPower.alternatingMapLinearEquiv (bracketAlt k)

omit [CharZero k] in
theorem bracketMap_ι (x y : L k) :
    bracketMap k (exteriorPower.ιMulti k 2 ![x,y]) = ⁅x,y⁆ := by
  rw [bracketMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

omit [CharZero k] in
theorem sl_finrank : Module.finrank k (L k) = 3 := by
  rw [Module.finrank_eq_card_basis (slBasis k), Fintype.card_fin]

noncomputable instance slFinite : FiniteDimensional k (L k) :=
  Module.Finite.of_basis (slBasis k)

omit [CharZero k] in
theorem ext_finrank (n : ℕ) : Module.finrank k (W k n) = Nat.choose 3 n := by
  rw [exteriorPower.finrank_eq, sl_finrank]

theorem bracket_surj : Function.Surjective (bracketMap k) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← (slBasis k).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · change slBasis k 0 ∈ (bracketMap k).range
    rw [basis_h]
    exact ⟨exteriorPower.ιMulti k 2 ![e k,f k], (bracketMap_ι k _ _).trans (bracket_ef k)⟩
  · change slBasis k 1 ∈ (bracketMap k).range
    rw [basis_e]
    refine ⟨(2:k)⁻¹ • exteriorPower.ιMulti k 2 ![h k,e k], ?_⟩
    rw [map_smul, bracketMap_ι, bracket_he, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  · change slBasis k 2 ∈ (bracketMap k).range
    rw [basis_f]
    refine ⟨(-(2:k))⁻¹ • exteriorPower.ιMulti k 2 ![h k,f k], ?_⟩
    rw [map_smul, bracketMap_ι, bracket_hf, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

theorem bracket_bijective : Function.Bijective (bracketMap k) := by
  have hf : Module.finrank k (W k 2) = Module.finrank k (L k) := by
    rw [ext_finrank,sl_finrank]; decide
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mpr (bracket_surj k), bracket_surj k⟩

noncomputable def bracketIso : W k 2 ≃ₗ[k] L k :=
  LinearEquiv.ofBijective (bracketMap k) (bracket_bijective k)

/-- The genuine degree-n cochains dual to the actual exterior power. -/
abbrev Co (n : ℕ) := Module.Dual k (W k n)

noncomputable def d1Equiv : Co k 1 ≃ₗ[k] Co k 2 :=
  ((bracketIso k).trans (exteriorPower.oneEquiv k (L k)).symm).dualMap.trans
    (LinearEquiv.neg k)

noncomputable def d1 : Co k 1 →ₗ[k] Co k 2 := (d1Equiv k).toLinearMap

theorem d1_formula (ω : Co k 1) (x y : L k) :
    d1 k ω (exteriorPower.ιMulti k 2 ![x,y]) =
      -ω (exteriorPower.ιMulti k 1 (fun _ => ⁅x,y⁆)) := by
  change -ω ((exteriorPower.oneEquiv k (L k)).symm
    (bracketMap k (exteriorPower.ιMulti k 2 ![x,y]))) = _
  rw [bracketMap_ι]
  congr 1

/-- The actual signed CE boundary expression on three arbitrary vectors
vanishes in the exterior square, by the bracket isomorphism and Jacobi. -/
theorem boundary_three_zero (x y z : L k) :
    -exteriorPower.ιMulti k 2 ![⁅x,y⁆,z] +
      exteriorPower.ιMulti k 2 ![⁅x,z⁆,y] -
      exteriorPower.ιMulti k 2 ![⁅y,z⁆,x] = 0 := by
  apply (bracketIso k).injective
  change bracketMap k _ = bracketMap k 0
  rw [map_zero, map_sub, map_add, map_neg, bracketMap_ι, bracketMap_ι, bracketMap_ι]
  rw [lie_lie x y z, ← lie_skew ⁅x,z⁆ y, ← lie_skew ⁅y,z⁆ x]
  abel

theorem d2_formula_zero (ω : Co k 2) (x y z : L k) :
    -ω (exteriorPower.ιMulti k 2 ![⁅x,y⁆,z]) +
      ω (exteriorPower.ιMulti k 2 ![⁅x,z⁆,y]) -
      ω (exteriorPower.ιMulti k 2 ![⁅y,z⁆,x]) = 0 := by
  rw [← map_neg, ← map_add, ← map_sub, boundary_three_zero, map_zero]

def Obj (n : ℕ) := ModuleCat.of k (Co k n)

noncomputable def d : ∀ n : ℕ, Obj k n ⟶ Obj k (n+1)
  | 1 => ModuleCat.ofHom (d1 k)
  | _ => 0

theorem d_square (n : ℕ) : d k n ≫ d k (n+1) = 0 := by
  rcases n with _ | _ | n <;> simp [d]

/-- Explicit Chevalley–Eilenberg cochain complex for this actual algebra and
trivial coefficients. Degree zero is trivial action, degree one is the
negative dual bracket, degree two is the verified signed zero formula, and
all higher differentials have zero codomain. -/
noncomputable def CE : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (Obj k) (d k) (d_square k)

omit [CharZero k] in
theorem co_finrank (n : ℕ) : Module.finrank k (Co k n) = Nat.choose 3 n := by
  rw [Subspace.dual_finrank_eq, ext_finrank]

omit [CharZero k] in
theorem co_subsingleton_high (n : ℕ) (hn : 3 < n) : Subsingleton (Co k n) := by
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [co_finrank, Nat.choose_eq_zero_of_lt hn]

theorem CE_d_succ (n : ℕ) : (CE k).d n (n+1) = d k n :=
  CochainComplex.of_d _ _ _ n

theorem CE_d0_zero : (CE k).d 0 (0+1) = 0 := by rw [CE_d_succ]; rfl

theorem CE_d1_eq : (CE k).d 1 (1+1) = ModuleCat.ofHom (d1 k) := by
  rw [CE_d_succ]
  rfl

theorem CE_d2_zero : (CE k).d 2 (2+1) = 0 := by rw [CE_d_succ]; rfl

theorem CE_high_d_zero (n : ℕ) (hn : 3 ≤ n) : (CE k).d n (n+1) = 0 := by
  rw [CE_d_succ]
  rcases n with _ | _ | n
  · omega
  · omega
  · rfl

theorem CE_d1_isIso : IsIso ((CE k).d 1 2) := by
  change IsIso ((CE k).d 1 (1+1))
  rw [CE_d_succ]
  exact (d1Equiv k).toModuleIso.isIso_hom

noncomputable def homology_zero_diffs (S : ShortComplex (ModuleCat k))
    (hf : S.f = 0) (hg : S.g = 0) : S.homology ≅ S.X₂ :=
  S.leftHomologyIso.symm ≪≫ (S.cyclesIsoLeftHomology hf).symm ≪≫ S.cyclesIsoX₂ hg

noncomputable def H0Iso : (CE k).homology 0 ≅ Obj k 0 := by
  refine (CE k).homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    homology_zero_diffs k _ ?_ ?_
  · change (CE k).d 0 0 = 0
    exact CochainComplex.of_d_ne _ _ _ (by decide)
  · change (CE k).d 0 (0+1) = 0
    rw [CE_d_succ]
    rfl

theorem H1_zero : IsZero ((CE k).homology 1) := by
  have hz : IsZero (((CE k).sc' 0 1 2).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    have hf : ((CE k).sc' 0 1 2).f = 0 := by
      change (CE k).d 0 (0+1) = 0
      rw [CE_d_succ]
      rfl
    apply (ShortComplex.exact_iff_mono _ hf).mpr
    change Mono ((CE k).d 1 2)
    letI := CE_d1_isIso k
    infer_instance
  exact hz.of_iso ((CE k).homologyIsoSc' 0 1 2 (by simp) (by simp))

theorem H2_zero : IsZero ((CE k).homology 2) := by
  have hz : IsZero (((CE k).sc' 1 2 3).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    have hg : ((CE k).sc' 1 2 3).g = 0 := by
      change (CE k).d 2 (2+1) = 0
      rw [CE_d_succ]
      rfl
    apply (ShortComplex.exact_iff_epi _ hg).mpr
    change Epi ((CE k).d 1 2)
    letI := CE_d1_isIso k
    infer_instance
  exact hz.of_iso ((CE k).homologyIsoSc' 1 2 3 (by simp) (by simp))

noncomputable def H3Iso : (CE k).homology 3 ≅ Obj k 3 := by
  refine (CE k).homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫
    homology_zero_diffs k _ ?_ ?_
  · change (CE k).d 2 (2+1) = 0
    rw [CE_d_succ]
    rfl
  · change (CE k).d 3 (3+1) = 0
    rw [CE_d_succ]
    rfl

theorem higher_zero (n : ℕ) (hn : 3 < n) : IsZero ((CE k).homology n) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact co_subsingleton_high k n hn

theorem H0_finrank : Module.finrank k ((CE k).homology 0) = 1 := by
  rw [(H0Iso k).toLinearEquiv.finrank_eq]
  exact (co_finrank k 0).trans rfl

theorem H3_finrank : Module.finrank k ((CE k).homology 3) = 1 := by
  rw [(H3Iso k).toLinearEquiv.finrank_eq]
  exact (co_finrank k 3).trans rfl

theorem all_finrank (n : ℕ) :
    Module.finrank k ((CE k).homology n) = if n = 0 ∨ n = 3 then 1 else 0 := by
  rcases n with _ | _ | _ | _ | n
  · simp [H0_finrank]
  · letI := ModuleCat.isZero_iff_subsingleton.mp (H1_zero k)
    simpa using (Module.finrank_zero_of_subsingleton (R := k) (M := (CE k).homology 1))
  · letI := ModuleCat.isZero_iff_subsingleton.mp (H2_zero k)
    simpa using (Module.finrank_zero_of_subsingleton (R := k) (M := (CE k).homology 2))
  · simp [H3_finrank]
  · have hz := higher_zero k (n+4) (by omega)
    letI := ModuleCat.isZero_iff_subsingleton.mp hz
    have h := Module.finrank_zero_of_subsingleton (R := k) (M := (CE k).homology (n+4))
    rw [if_neg (by omega)]
    exact h

end MathLibrary.HomologicalAlgebra.SlTwoTrivialCohomology
