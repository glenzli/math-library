import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.AbelianCharacterContraction

open CategoryTheory Limits Matrix
noncomputable section

variable {k V : Type*} [Field k] [LieRing V] [LieAlgebra k V]

def scalarAction (χ : V →ₗ[k] k) (x : V) (m : k) : k := χ x * m

abbrev scalarLieRingModule (χ : V →ₗ[k] k) (habel : ∀ x y : V, ⁅x,y⁆ = 0) :
    LieRingModule V k where
  bracket := scalarAction χ
  add_lie x y m := by simp [scalarAction, add_mul]
  lie_add x m n := by simp [scalarAction, mul_add]
  leibniz_lie x y m := by simp [scalarAction, habel]; ring

theorem scalarLieModule (χ : V →ₗ[k] k) (habel : ∀ x y : V, ⁅x,y⁆ = 0) :
    letI := scalarLieRingModule χ habel
    LieModule k V k := by
  letI := scalarLieRingModule χ habel
  constructor
  · intro r x m
    change scalarAction χ (r • x) m = r • scalarAction χ x m
    simp [scalarAction,smul_eq_mul,mul_assoc]
  · intro r x m
    change scalarAction χ x (r • m) = r • scalarAction χ x m
    simp [scalarAction,smul_eq_mul]; ring

/-- Actual alternating scalar cochains on the Lie algebra. -/
abbrev A (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (n : ℕ) :=
  V [⋀^Fin n]→ₗ[k] k

def exteriorDual (n : ℕ) : A k V n ≃ₗ[k] (⋀[k]^n V →ₗ[k] k) :=
  exteriorPower.alternatingMapLinearEquiv

/-- Signed action sum of the CE cochain differential, for abelian brackets. -/
def d (χ : V →ₗ[k] k) (n : ℕ) : A k V n →ₗ[k] A k V (n+1) :=
  AlternatingMap.alternatizeUncurryFinLM.comp (LinearMap.smulRightₗ (M := A k V n) χ)

theorem d_apply (χ : V →ₗ[k] k) (n : ℕ) (ω : A k V n) (w : Fin (n+1) → V) :
    d χ n ω w = ∑ i : Fin (n+1), (-1 : k)^(i:ℕ) * χ (w i) * ω (i.removeNth w) := by
  simp only [d,LinearMap.comp_apply,AlternatingMap.alternatizeUncurryFinLM_apply,
    AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp [LinearMap.smulRightₗ, LinearMap.smulRight_apply, smul_eq_mul,mul_assoc]

/-- The actual CE action term uses the actual coefficient Lie bracket.
At positive degree the genuine Lie-bracket terms indexed by pairs vanish. -/
theorem CE_formula_succ (χ : V →ₗ[k] k) (habel : ∀ x y : V, ⁅x,y⁆ = 0)
    (n : ℕ) (ω : A k V (n+1)) (w : Fin (n+2) → V) :
    letI := scalarLieRingModule χ habel
    d χ (n+1) ω w =
      (∑ i : Fin (n+2), (-1 : k)^(i:ℕ) * ⁅w i, ω (i.removeNth w)⁆) +
      ∑ i : Fin (n+1), ∑ j ≥ i, (-1 : k)^((i:ℕ)+(j:ℕ)+1) *
        ω (Matrix.vecCons ⁅w i.castSucc,w j.succ⁆
          (j.removeNth (i.castSucc.removeNth w))) := by
  letI := scalarLieRingModule χ habel
  rw [d_apply]
  have hz (i j : Fin (n+1)) :
      ω (Matrix.vecCons ⁅w i.castSucc,w j.succ⁆
        (j.removeNth (i.castSucc.removeNth w))) = 0 := by
    apply ω.map_coord_zero 0
    simp [habel]
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero]
  exact Finset.sum_congr rfl (fun i _ => by
    change (-1 : k)^(i:ℕ) * χ (w i) * ω (i.removeNth w) =
      (-1 : k)^(i:ℕ) * (χ (w i) * ω (i.removeNth w))
    rw [mul_assoc])

theorem CE_formula_zero (χ : V →ₗ[k] k) (habel : ∀ x y : V, ⁅x,y⁆ = 0)
    (ω : A k V 0) (w : Fin 1 → V) :
    letI := scalarLieRingModule χ habel
    d χ 0 ω w = ⁅w 0, ω ((0 : Fin 1).removeNth w)⁆ := by
  letI := scalarLieRingModule χ habel
  rw [d_apply]
  simp
  rfl

theorem d_square (χ : V →ₗ[k] k) (n : ℕ) (ω : A k V n) :
    d χ (n+1) (d χ n ω) = 0 := by
  let f : V →ₗ[k] V →ₗ[k] A k V n := χ.smulRight (χ.smulRight ω)
  have hs : ∀ x y : V, f x y = f y x := by
    intro x y
    simp [f,smul_smul,mul_comm]
  have h := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hs
  have he : χ.smulRight (d χ n ω) = AlternatingMap.alternatizeUncurryFinLM ∘ₗ f := by
    apply LinearMap.ext
    intro x
    change χ x • d χ n ω = AlternatingMap.alternatizeUncurryFinLM (f x)
    simp [f,d,LinearMap.smulRightₗ]
  change AlternatingMap.alternatizeUncurryFin (χ.smulRight (d χ n ω)) = 0
  rwa [he]

/-- Exactly contraction in the first coordinate. -/
def contract (v : V) (n : ℕ) : A k V (n+1) →ₗ[k] A k V n where
  toFun ω := ω.curryLeft v
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem contract_apply (v : V) (n : ℕ) (ω : A k V (n+1)) (w : Fin n → V) :
    contract v n ω w = ω (Matrix.vecCons v w) := rfl

omit [LieRing V] in
theorem remove_succ_cons (v : V) {n : ℕ} (i : Fin (n+1)) (w : Fin (n+1) → V) :
    i.succ.removeNth (Matrix.vecCons v w) = Matrix.vecCons v (i.removeNth w) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth]
  | succ j => simp [Fin.removeNth]

theorem contraction_identity (χ : V →ₗ[k] k) (v : V) (n : ℕ) (ω : A k V (n+1)) :
    contract v (n+1) (d χ (n+1) ω) + d χ n (contract v n ω) = χ v • ω := by
  ext w
  simp only [AlternatingMap.add_apply,AlternatingMap.smul_apply,smul_eq_mul,contract_apply,d_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Matrix.cons_val_zero,Fin.removeNth_zero,
    Fin.val_succ,Matrix.cons_val_succ,remove_succ_cons,pow_succ]
  have h : (∑ i : Fin (n+1), (-1 : k) ^ (i:ℕ) * -1 * χ (w i) *
      ω (Matrix.vecCons v (i.removeNth w))) =
      -(∑ i : Fin (n+1), (-1 : k) ^ (i:ℕ) * χ (w i) *
      ω (Matrix.vecCons v (i.removeNth w))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h]
  abel

theorem contraction_degree0 (χ : V →ₗ[k] k) (v : V) (ω : A k V 0) :
    contract v 0 (d χ 0 ω) = χ v • ω := by
  ext w
  simp [contract_apply,d_apply,Fin.removeNth_zero,smul_eq_mul]

theorem exists_normalized_vector (χ : V →ₗ[k] k) (hχ : χ ≠ 0) : ∃ v : V, χ v = 1 := by
  have hn : ∃ x : V, χ x ≠ 0 := by
    by_contra! h
    apply hχ
    ext x
    exact h x
  obtain ⟨x,hx⟩ := hn
  refine ⟨(χ x)⁻¹ • x, ?_⟩
  simp [smul_eq_mul,hx]

def Obj (n : ℕ) : ModuleCat k := ModuleCat.of k (A k V n)

def CE (χ : V →ₗ[k] k) : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (Obj (k:=k) (V:=V)) (fun n => ModuleCat.ofHom (d χ n)) (by
    intro n
    ext ω
    exact d_square χ n ω)

theorem CE_d_succ (χ : V →ₗ[k] k) (n : ℕ) :
    (CE χ).d n (n+1) = ModuleCat.ofHom (d χ n) :=
  CochainComplex.of_d _ _ _ n

theorem nonzero_H0 (χ : V →ₗ[k] k) (hχ : χ ≠ 0) :
    IsZero ((CE χ).homology 0) := by
  obtain ⟨v,hv⟩ := exists_normalized_vector χ hχ
  have hz : IsZero (((CE χ).sc' 0 0 1).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    have hf : ((CE χ).sc' 0 0 1).f = 0 := by
      change (CE χ).d 0 0 = 0
      exact CochainComplex.of_d_ne _ _ _ (by decide)
    apply (ShortComplex.exact_iff_mono _ hf).mpr
    change Mono ((CE χ).d 0 1)
    rw [CE_d_succ]
    rw [ModuleCat.mono_iff_injective]
    intro a b h
    change d χ 0 a = d χ 0 b at h
    have h' := congrArg (contract v 0) h
    rwa [contraction_degree0,contraction_degree0,hv,one_smul,one_smul] at h'
  exact hz.of_iso ((CE χ).homologyIsoSc' 0 0 1 (by simp) (by simp))

theorem nonzero_H_succ (χ : V →ₗ[k] k) (hχ : χ ≠ 0) (n : ℕ) :
    IsZero ((CE χ).homology (n+1)) := by
  obtain ⟨v,hv⟩ := exists_normalized_vector χ hχ
  have hz : IsZero (((CE χ).sc' n (n+1) (n+2)).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change LinearMap.range ((CE χ).d n (n+1)).hom =
      LinearMap.ker ((CE χ).d (n+1) (n+2)).hom
    rw [CE_d_succ,CE_d_succ]
    change LinearMap.range (d χ n) = LinearMap.ker (d χ (n+1))
    ext ω
    constructor
    · rintro ⟨η,rfl⟩
      exact LinearMap.mem_ker.mpr (d_square χ n η)
    · intro hω
      have h := contraction_identity χ v n ω
      rw [LinearMap.mem_ker.mp hω,map_zero,zero_add,hv,one_smul] at h
      exact ⟨contract v n ω,h⟩
  exact hz.of_iso ((CE χ).homologyIsoSc' n (n+1) (n+2) (by simp) (by simp))

theorem nonzero_H_all (χ : V →ₗ[k] k) (hχ : χ ≠ 0) (n : ℕ) :
    IsZero ((CE χ).homology n) := by
  cases n with
  | zero => exact nonzero_H0 χ hχ
  | succ n => exact nonzero_H_succ χ hχ n

theorem zero_d (n : ℕ) : d (0 : V →ₗ[k] k) n = 0 := by
  ext ω w
  simp [d_apply]

def homology_zero_diffs (S : ShortComplex (ModuleCat k))
    (hf : S.f = 0) (hg : S.g = 0) : S.homology ≅ S.X₂ :=
  S.leftHomologyIso.symm ≪≫ (S.cyclesIsoLeftHomology hf).symm ≪≫ S.cyclesIsoX₂ hg

def zero_H0 : (CE (0 : V →ₗ[k] k)).homology 0 ≅ Obj (k:=k) (V:=V) 0 := by
  refine (CE (0 : V →ₗ[k] k)).homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    homology_zero_diffs _ ?_ ?_
  · change (CE (0 : V →ₗ[k] k)).d 0 0 = 0
    exact CochainComplex.of_d_ne _ _ _ (by decide)
  · change (CE (0 : V →ₗ[k] k)).d 0 (0+1) = 0
    rw [CE_d_succ,zero_d]
    rfl

def zero_H_succ (n : ℕ) : (CE (0 : V →ₗ[k] k)).homology (n+1) ≅
    Obj (k:=k) (V:=V) (n+1) := by
  refine (CE (0 : V →ₗ[k] k)).homologyIsoSc' n (n+1) (n+2) (by simp) (by simp) ≪≫
    homology_zero_diffs _ ?_ ?_
  · change (CE (0 : V →ₗ[k] k)).d n (n+1) = 0
    rw [CE_d_succ,zero_d]
    rfl
  · change (CE (0 : V →ₗ[k] k)).d (n+1) ((n+1)+1) = 0
    rw [CE_d_succ,zero_d]
    rfl

/-- Every actual cochain remains in cohomology when the character is zero. -/
def zero_H_all (n : ℕ) : (CE (0 : V →ₗ[k] k)).homology n ≅
    ModuleCat.of k (⋀[k]^n V →ₗ[k] k) := by
  refine ?_ ≪≫ (exteriorDual (k:=k) (V:=V) n).toModuleIso
  cases n with
  | zero => exact zero_H0
  | succ n => exact zero_H_succ n

theorem zero_no_normalized_vector : ¬ ∃ v : V, (0 : V →ₗ[k] k) v = 1 := by
  simp

theorem zero_H0_not_zero : ¬ IsZero ((CE (0 : V →ₗ[k] k)).homology 0) := by
  intro h
  have hz := h.of_iso (zero_H_all (k:=k) (V:=V) 0).symm
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  let e := (exteriorPower.zeroEquiv k V).toLinearMap
  have he : e = 0 := hs.allEq e 0
  have hh := congrArg (fun f : ⋀[k]^0 V →ₗ[k] k =>
    f (exteriorPower.ιMulti k 0 (fun i : Fin 0 => Fin.elim0 i))) he
  simp [e,exteriorPower.zeroEquiv_ιMulti] at hh

end
end MathLibrary.HomologicalAlgebra.AbelianCharacterContraction
