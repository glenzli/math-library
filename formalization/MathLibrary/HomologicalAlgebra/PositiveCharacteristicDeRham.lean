import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.PositiveCharacteristicDeRham

open Polynomial KaehlerDifferential
noncomputable section
variable (k : Type*) [Field k]
abbrev P := Polynomial k
abbrev Ω1 := Ω[P k⁄k]

/-- Coordinate of the genuine Kähler module along dx. -/
def formCoord : Ω1 k →ₗ[P k] P k :=
  (Polynomial.derivative' (R:=k)).liftKaehlerDifferential

def dx : Ω1 k := KaehlerDifferential.D k (P k) Polynomial.X

def formOfPoly : P k →ₗ[P k] Ω1 k :=
  LinearMap.toSpanSingleton (P k) (Ω1 k) (dx k)

theorem formOfPoly_apply (f : P k) : formOfPoly k f = f • dx k := rfl

theorem formCoord_D (f : P k) :
    formCoord k (KaehlerDifferential.D k (P k) f) = Polynomial.derivative f := by
  exact Derivation.liftKaehlerDifferential_comp_D _ f

theorem formCoord_dx : formCoord k (dx k) = 1 := by
  rw [dx,formCoord_D,Polynomial.derivative_X]

theorem formCoord_formOfPoly (f : P k) :
    formCoord k (formOfPoly k f) = f := by
  rw [formOfPoly_apply,map_smul,formCoord_dx,smul_eq_mul,mul_one]

theorem formOfPoly_derivative (f : P k) :
    formOfPoly k (Polynomial.derivative f) = KaehlerDifferential.D k (P k) f := by
  have h : (formOfPoly k).compDer (Polynomial.derivative' (R:=k)) =
      KaehlerDifferential.D k (P k) := by
    apply Polynomial.derivation_ext
    change formOfPoly k (Polynomial.derivative Polynomial.X) = dx k
    rw [Polynomial.derivative_X,formOfPoly_apply,one_smul]
  exact DFunLike.congr_fun h f

theorem formOfPoly_formCoord (ω : Ω1 k) :
    formOfPoly k (formCoord k ω) = ω := by
  have h : (formOfPoly k).comp (formCoord k) = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro f
    change formOfPoly k (formCoord k (KaehlerDifferential.D k (P k) f)) =
      KaehlerDifferential.D k (P k) f
    rw [formCoord_D,formOfPoly_derivative]
  exact DFunLike.congr_fun h ω

def formsIso : Ω1 k ≃ₗ[P k] P k where
  toLinearMap := formCoord k
  invFun := formOfPoly k
  left_inv := formOfPoly_formCoord k
  right_inv := formCoord_formOfPoly k

def formsBasis : Module.Basis (Fin 1) (P k) (Ω1 k) :=
  (Module.Basis.singleton (Fin 1) (P k)).map (formsIso k).symm

theorem formsBasis_dx : formsBasis k 0 = dx k := by
  apply (formsIso k).injective
  change formsIso k ((formsIso k).symm ((Module.Basis.singleton (Fin 1) (P k)) 0)) =
    formCoord k (dx k)
  rw [LinearEquiv.apply_symm_apply,Module.Basis.singleton_apply,formCoord_dx]

/-- In one variable there are no higher exterior Kähler forms. -/
theorem higherForms_zero (n : ℕ) (hn : 1 < n) :
    Subsingleton (⋀[P k]^n (Ω1 k)) := by
  let b := (formsBasis k).exteriorPower n
  letI : IsEmpty (Set.powersetCard (Fin 1) n) := ⟨fun s => by
    have h := Finset.card_le_univ (s : Finset (Fin 1))
    rw [Set.powersetCard.card_eq s,Fintype.card_fin] at h
    omega⟩
  exact b.repr.subsingleton

/-- Actual universal de Rham differential in degree zero. -/
def dR : P k →ₗ[k] Ω1 k := (KaehlerDifferential.D k (P k)).toLinearMap

theorem dR_coord (f : P k) : formsIso k (dR k f) = Polynomial.derivative f :=
  formCoord_D k f

theorem dR_monomial (m : ℕ) :
    dR k (Polynomial.X ^ m) =
      formOfPoly k (Polynomial.monomial (m-1) (m:k)) := by
  apply (formsIso k).injective
  rw [dR_coord,Polynomial.derivative_X_pow]
  change Polynomial.C (m:k) * Polynomial.X ^ (m-1) =
    formCoord k (formOfPoly k (Polynomial.monomial (m-1) (m:k)))
  rw [formCoord_formOfPoly,Polynomial.C_mul_X_pow_eq_monomial]

/-- Euler contraction in the one-variable de Rham complex: iota(f dx)=x f. -/
def eulerContract : Ω1 k →ₗ[k] P k :=
  (LinearMap.mulLeft k Polynomial.X).comp ((formsIso k).restrictScalars k).toLinearMap

theorem eulerContract_apply (ω : Ω1 k) :
    eulerContract k ω = Polynomial.X * formCoord k ω := rfl

theorem euler_degree_zero (m : ℕ) :
    eulerContract k (dR k (Polynomial.X ^ m)) = (m:k) • (Polynomial.X ^ m : P k) := by
  rw [eulerContract_apply]
  change Polynomial.X * formsIso k (dR k (Polynomial.X ^ m)) = _
  rw [dR_coord,Polynomial.derivative_X_pow,Polynomial.smul_eq_C_mul]
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one,pow_succ]
    ring

theorem euler_degree_one (m : ℕ) :
    dR k (eulerContract k ((Polynomial.X ^ m : P k) • dx k)) =
      ((m+1:ℕ):k) • ((Polynomial.X ^ m : P k) • dx k) := by
  apply (formsIso k).injective
  rw [dR_coord,eulerContract_apply,map_smul,formCoord_dx,smul_eq_mul,mul_one,
    ← pow_succ']
  change Polynomial.derivative (Polynomial.X^(m+1)) =
    ((formsIso k).restrictScalars k) (((m+1:ℕ):k) • ((Polynomial.X ^ m : P k) • dx k))
  rw [map_smul]
  change Polynomial.derivative (Polynomial.X^(m+1)) =
    ((m+1:ℕ):k) • formCoord k ((Polynomial.X ^ m : P k) • dx k)
  rw [Polynomial.derivative_X_pow_succ,map_smul,formCoord_dx,smul_eq_mul,mul_one,
    Polynomial.smul_eq_C_mul,← Nat.cast_succ]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem p_pos : 0 < p := (Fact.out (p:=p.Prime)).pos

/-- Existing Mathlib expand/contract theorem gives the actual kernel k[x^p]. -/
theorem ker_dR : LinearMap.ker (dR k) =
    LinearMap.range ((Polynomial.expand k p).toLinearMap) := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hf
    have h' : Polynomial.derivative f = 0 := by
      rw [← dR_coord k f,hf,map_zero]
    exact ⟨Polynomial.contract p f,Polynomial.expand_contract p h' (p_pos p).ne'⟩
  · rintro ⟨g,rfl⟩
    apply (formsIso k).injective
    rw [dR_coord,map_zero]
    change Polynomial.derivative (Polynomial.expand k p g) = 0
    rw [Polynomial.derivative_expand]
    simp

/-- The missing exponents are p(n+1)-1; indexing by n≥0 removes the r≥1 side condition. -/
def residueIndex (n : ℕ) : ℕ := p*(n+1)-1

theorem residueIndex_succ (n : ℕ) :
    residueIndex p n + 1 = p*(n+1) := by
  have h : 0 < p*(n+1) := Nat.mul_pos (p_pos p) (Nat.succ_pos n)
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt h)

theorem residueIndex_inj : Function.Injective (residueIndex p) := by
  intro a b h
  have h' : p*(a+1) = p*(b+1) := by
    rw [← residueIndex_succ p a,← residueIndex_succ p b,h]
  exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_left (p_pos p) h')

theorem residueIndex_iff (j : ℕ) :
    p ∣ j+1 ↔ ∃ n : ℕ, residueIndex p n = j := by
  constructor
  · rintro ⟨r,hr⟩
    have hrp : 0 < r := by
      by_contra! h
      have : r=0 := by omega
      simp [this] at hr
    refine ⟨r-1,?_⟩
    rw [residueIndex,Nat.sub_add_cancel (show 1 ≤ r by omega),← hr]
    omega
  · rintro ⟨n,rfl⟩
    rw [residueIndex_succ]
    exact dvd_mul_right p (n+1)

/-- Retain precisely the coefficients which cannot occur in a derivative. -/
def residueProjection : P k →ₗ[k] ℕ →₀ k :=
  (Finsupp.lcomapDomain (R:=k) (M:=k) (residueIndex p) (residueIndex_inj p)).comp
    (Polynomial.toFinsuppIsoLinear k).toLinearMap

def residueSection : (ℕ →₀ k) →ₗ[k] P k :=
  (Polynomial.toFinsuppIsoLinear k).symm.toLinearMap.comp
    (Finsupp.lmapDomain k k (residueIndex p))

omit [Fact p.Prime] [CharP k p] in
theorem polynomial_single (n : ℕ) (c : k) :
    (Polynomial.toFinsuppIsoLinear k).symm (Finsupp.single n c) =
      Polynomial.monomial n c := by
  apply (Polynomial.toFinsuppIsoLinear k).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (Polynomial.toFinsupp_monomial n c).symm

omit [CharP k p] in
theorem residueSection_expand (v : ℕ →₀ k) :
    residueSection k p v =
      Polynomial.expand k p ((Polynomial.toFinsuppIsoLinear k).symm v) *
        Polynomial.X ^ (p-1) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    have hz : (Polynomial.toFinsuppIsoLinear k).symm 0 = 0 := (Polynomial.toFinsuppIsoLinear k).symm.map_zero
    rw [map_zero]
    change 0 = Polynomial.expand k p ((Polynomial.toFinsuppIsoLinear k).symm
      (0 : AddMonoidAlgebra k ℕ)) * Polynomial.X ^ (p-1)
    rw [hz,map_zero,zero_mul]
  | add a b ha hb =>
    have ha' : (Polynomial.toFinsuppIsoLinear k).symm (a+b) =
      (Polynomial.toFinsuppIsoLinear k).symm a + (Polynomial.toFinsuppIsoLinear k).symm b :=
        (Polynomial.toFinsuppIsoLinear k).symm.map_add a b
    rw [map_add,ha,hb,ha',map_add,add_mul]
  | single n c =>
    rw [residueSection,LinearMap.comp_apply]
    change (Polynomial.toFinsuppIsoLinear k).symm
      (Finsupp.mapDomain (residueIndex p) (Finsupp.single n c)) = _
    rw [Finsupp.mapDomain_single]
    change (Polynomial.toFinsuppIsoLinear k).symm (Finsupp.single (residueIndex p n) c) = _
    rw [polynomial_single,polynomial_single,Polynomial.expand_monomial,Polynomial.monomial_mul_X_pow]
    congr 1
    rw [residueIndex,Nat.mul_add,Nat.mul_one,Nat.mul_comm p n,
      Nat.add_sub_assoc (Nat.succ_le_of_lt (p_pos p))]

omit [CharP k p] in
theorem residueProjection_coeff (f : P k) (n : ℕ) :
    residueProjection k p f n = f.coeff (residueIndex p n) := rfl

omit [CharP k p] in
theorem residueProjection_section (v : ℕ →₀ k) :
    residueProjection k p (residueSection k p v) = v := by
  simp only [residueProjection,residueSection,LinearMap.comp_apply,LinearEquiv.coe_coe,
    ]
  exact Finsupp.leftInverse_lcomapDomain_mapDomain (R:=k) (M:=k) _ (residueIndex_inj p) v

omit [CharP k p] in
theorem residueProjection_surj : Function.Surjective (residueProjection k p) :=
  fun v => ⟨residueSection k p v,residueProjection_section k p v⟩

omit [Fact p.Prime] in
theorem derivative_range_iff (f : P k) :
    f ∈ LinearMap.range (Polynomial.derivative : P k →ₗ[k] P k) ↔
    ∀ j : ℕ, p ∣ j+1 → f.coeff j = 0 := by
  constructor
  · rintro ⟨g,rfl⟩ j hj
    rw [Polynomial.coeff_derivative,← Nat.cast_succ,(CharP.cast_eq_zero_iff k p (j+1)).mpr hj,mul_zero]
  · intro hf
    rw [f.as_sum_support]
    apply Submodule.sum_mem
    intro j hj
    have hnot : ¬ p ∣ j+1 := by
      intro h
      exact (Polynomial.mem_support_iff.mp hj) (hf j h)
    have h : ((j+1:ℕ):k) ≠ 0 := (CharP.cast_eq_zero_iff k p _).not.mpr hnot
    refine ⟨Polynomial.monomial (j+1) (f.coeff j / ((j+1:ℕ):k)),?_⟩
    rw [Polynomial.derivative_monomial_succ,← Nat.cast_succ,div_mul_cancel₀ _ h]

theorem derivative_range_eq_ker :
    LinearMap.range (Polynomial.derivative : P k →ₗ[k] P k) =
      LinearMap.ker (residueProjection k p) := by
  ext f
  rw [derivative_range_iff k p,LinearMap.mem_ker]
  constructor
  · intro hf
    ext n
    rw [residueProjection_coeff,Finsupp.zero_apply]
    exact hf _ ((residueIndex_iff p _).mpr ⟨n,rfl⟩)
  · intro h j hj
    obtain ⟨n,rfl⟩ := (residueIndex_iff p j).mp hj
    rw [← residueProjection_coeff k p,h,Finsupp.zero_apply]

/-- Projection on actual Kähler forms, not merely on a coordinate copy. -/
def formResidue : Ω1 k →ₗ[k] ℕ →₀ k :=
  (residueProjection k p).comp ((formsIso k).restrictScalars k).toLinearMap

omit [CharP k p] in
theorem formResidue_surj : Function.Surjective (formResidue k p) := by
  intro v
  refine ⟨formOfPoly k (residueSection k p v),?_⟩
  change residueProjection k p (formCoord k (formOfPoly k (residueSection k p v))) = v
  rw [formCoord_formOfPoly,residueProjection_section]

theorem range_dR_eq_ker :
    LinearMap.range (dR k) = LinearMap.ker (formResidue k p) := by
  ext ω
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨f,rfl⟩
    change residueProjection k p (formsIso k (dR k f)) = 0
    rw [dR_coord]
    apply LinearMap.mem_ker.mp
    rw [← derivative_range_eq_ker k p]
    exact ⟨f,rfl⟩
  · intro hω
    have h : formsIso k ω ∈ LinearMap.range (Polynomial.derivative : P k →ₗ[k] P k) := by
      rw [derivative_range_eq_ker k p,LinearMap.mem_ker]
      exact hω
    obtain ⟨f,hf⟩ := h
    refine ⟨f,(formsIso k).injective ?_⟩
    rw [dR_coord,hf]

/-- Actual H¹ is the cokernel of the universal derivation. -/
abbrev H1 := Ω1 k ⧸ LinearMap.range (dR k)

def H1Iso : H1 k ≃ₗ[k] ℕ →₀ k :=
  (Submodule.quotEquivOfEq _ _ (range_dR_eq_ker k p)).trans
    ((formResidue k p).quotKerEquivOfSurjective (formResidue_surj k p))

theorem H1Iso_mk (ω : Ω1 k) :
    H1Iso k p (Submodule.Quotient.mk ω) = formResidue k p ω := by
  rw [H1Iso,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

def H1Basis : Module.Basis ℕ k (H1 k) :=
  (Finsupp.basisSingleOne (R:=k)).map (H1Iso k p).symm

omit [CharP k p] in
theorem residueProjection_monomial (n : ℕ) :
    residueProjection k p (Polynomial.monomial (residueIndex p n) 1) = Finsupp.single n 1 := by
  ext m
  rw [residueProjection_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
  by_cases h : m=n
  · subst m; simp
  · have hn : residueIndex p n ≠ residueIndex p m :=
      fun he => h ((residueIndex_inj p he).symm)
    have hnm : n ≠ m := Ne.symm h
    simp [hn,hnm]

theorem H1Basis_monomial (n : ℕ) :
    H1Basis k p n =
      (Submodule.Quotient.mk (((Polynomial.X ^ residueIndex p n) : P k) • dx k) : H1 k) := by
  apply (H1Iso k p).injective
  rw [H1Iso_mk]
  change H1Iso k p ((H1Iso k p).symm (Finsupp.single n 1)) =
    residueProjection k p (formCoord k ((Polynomial.X ^ residueIndex p n) • dx k))
  rw [LinearEquiv.apply_symm_apply,map_smul,formCoord_dx,smul_eq_mul,mul_one]
  have h : Polynomial.monomial (residueIndex p n) (1:k) = Polynomial.X ^ residueIndex p n := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_1,one_mul]
  rw [← h]
  exact (residueProjection_monomial k p n).symm

theorem H1_representative (h : H1 k) :
    ∃ g : P k, h = Submodule.Quotient.mk
      ((Polynomial.expand k p g * Polynomial.X^(p-1)) • dx k) := by
  let v := H1Iso k p h
  refine ⟨(Polynomial.toFinsuppIsoLinear k).symm v,?_⟩
  apply (H1Iso k p).injective
  rw [H1Iso_mk,← residueSection_expand k p v]
  change v = residueProjection k p (formCoord k (residueSection k p v • dx k))
  rw [map_smul,formCoord_dx,smul_eq_mul,mul_one,residueProjection_section]

omit [Fact p.Prime] in
theorem positive_weight_not_unit : ¬ IsUnit (p:k) := by
  simp

theorem factorial_not_unit : ¬ IsUnit (p.factorial:k) := by
  have h : p ∣ p.factorial := Nat.dvd_factorial (p_pos p) le_rfl
  rw [(CharP.cast_eq_zero_iff k p _).mpr h]
  simp

omit [Fact p.Prime] in
theorem closed_Xp : dR k (Polynomial.X ^ p) = 0 := by
  rw [dR_monomial,CharP.cast_eq_zero k p,Polynomial.monomial_zero_right,map_zero]

omit [CharP k p] in
theorem Xp_not_constant (c : k) : (Polynomial.X ^ p : P k) ≠ Polynomial.C c := by
  intro he
  have h := congrArg (fun f : P k => f.coeff p) he
  change (Polynomial.X ^ p : P k).coeff p = (Polynomial.C c).coeff p at h
  rw [Polynomial.coeff_X_pow,if_pos rfl,Polynomial.coeff_C_ne_zero (p_pos p).ne'] at h
  exact one_ne_zero h

end
end MathLibrary.HomologicalAlgebra.PositiveCharacteristicDeRham
