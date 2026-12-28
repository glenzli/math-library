import MathLibrary.HomologicalAlgebra.HeisenbergCupPairing
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.HeisenbergExtensionConnecting

open CategoryTheory CategoryTheory.Category Limits HomologicalComplex
open MathLibrary.HomologicalAlgebra.HeisenbergTwistedCohomology
open MathLibrary.HomologicalAlgebra.HeisenbergCupPairing
open scoped Matrix
noncomputable section

variable (k : Type*) [Field k]

/-- Actual 2-dimensional coefficient module, ordered (m0,m1). -/
def nilAction (u : L k) (m : k × k) : k × k := (u 0 * m.2,0)

abbrev nilLieRingModule : LieRingModule (L k) (k × k) where
  bracket := nilAction k
  add_lie u v m := by ext <;> simp [nilAction,add_mul]
  lie_add u m n := by ext <;> simp [nilAction,mul_add]
  leibniz_lie u v m := by ext <;> simp [nilAction,bracket_formula]

theorem nilLieModule :
    letI := nilLieRingModule k
    LieModule k (L k) (k × k) := by
  letI := nilLieRingModule k
  constructor
  · intro r u m
    change nilAction k (r • u) m = r • nilAction k u m
    ext <;> simp [nilAction,smul_eq_mul,mul_assoc]
  · intro r u m
    change nilAction k u (r • m) = r • nilAction k u m
    ext <;> simp [nilAction,smul_eq_mul] <;> ring

theorem nilAction_x_m1 : nilAction k (x k) (0,1) = (1,0) := by simp [nilAction,x]
theorem nilAction_x_m0 : nilAction k (x k) (1,0) = (0,0) := by simp [nilAction,x]
theorem nilAction_y (m : k × k) : nilAction k (y k) m = 0 := by simp [nilAction,y]
theorem nilAction_z (m : k × k) : nilAction k (z k) m = 0 := by simp [nilAction,z]

theorem nilAction_submodule (u : L k) (a : k) :
    nilAction k u (a,0) = 0 := by simp [nilAction]
theorem nilAction_quotient (u : L k) (m : k × k) :
    (nilAction k u m).2 = 0 := rfl

/-- Actual exterior cochains with pair coefficients are componentwise duals. -/
def pairCoIso (n : ℕ) : (Co k n × Co k n) ≃ₗ[k] (W k n →ₗ[k] k × k) where
  toFun a := a.1.prod a.2
  invFun b := ((LinearMap.fst k k k).comp b,(LinearMap.snd k k k).comp b)
  left_inv a := by cases a; simp
  right_inv b := by ext u <;> rfl
  map_add' a b := by ext u <;> rfl
  map_smul' r a := by ext u <;> rfl

theorem pairCoIso_apply (n : ℕ) (a : Co k n × Co k n) (u : W k n) :
    pairCoIso k n a u = (a.1 u,a.2 u) := rfl

def wedgeA0 : Co k 0 →ₗ[k] Co k 1 where
  toFun w := coord0 k w • aForm k
  map_add' a b := by simp [add_smul]
  map_smul' r a := by simp [smul_eq_mul,mul_smul]

def wedgeA1 : Co k 1 →ₗ[k] Co k 2 where
  toFun w := wedge11 k (aForm k) w
  map_add' a b := by
    apply (coord2 k).injective
    simp only [wedge11_coord,map_add,Pi.add_apply]
    funext i; fin_cases i <;> simp [aForm]
  map_smul' r a := by
    apply (coord2 k).injective
    simp only [wedge11_coord,map_smul,Pi.smul_apply,smul_eq_mul]
    funext i; fin_cases i <;> simp [aForm]

def wedgeA2 : Co k 2 →ₗ[k] Co k 3 := wedge12 k (aForm k)

def wedgeA : ∀ n : ℕ, Co k n →ₗ[k] Co k (n+1)
  | 0 => wedgeA0 k
  | 1 => wedgeA1 k
  | 2 => wedgeA2 k
  | _ => 0

theorem aForm_eval (u : L k) :
    aForm k (exteriorPower.ιMulti k 1 (fun _ => u)) = u 0 := by
  rw [co1_formula]
  simp [aForm]

theorem wedgeA0_formula (a : Co k 0) (u : L k) :
    wedgeA0 k a (exteriorPower.ιMulti k 1 (fun _ => u)) =
      u 0 * a (exteriorPower.ιMulti k 0 (fun i => Fin.elim0 i)) := by
  change (coord0 k a • aForm k) _ = _
  rw [LinearMap.smul_apply,aForm_eval]
  change coord0 k a * u 0 = u 0 * coord0 k a
  ring

theorem wedgeA1_formula (a : Co k 1) (u v : L k) :
    wedgeA1 k a (exteriorPower.ιMulti k 2 ![u,v]) =
      u 0 * a (exteriorPower.ιMulti k 1 (fun _ => v)) -
      v 0 * a (exteriorPower.ιMulti k 1 (fun _ => u)) := by
  change wedge11 k (aForm k) a _ = _
  rw [wedge11_formula,aForm_eval,aForm_eval]

theorem wedgeA2_formula (a : Co k 2) (u v w : L k) :
    wedgeA2 k a (exteriorPower.ιMulti k 3 ![u,v,w]) =
      u 0 * a (exteriorPower.ιMulti k 2 ![v,w]) -
      v 0 * a (exteriorPower.ιMulti k 2 ![u,w]) +
      w 0 * a (exteriorPower.ιMulti k 2 ![u,v]) := by
  rw [wedgeA2,wedge12_formula,aForm_eval,aForm_eval,aForm_eval]

def td (n : ℕ) : Co k n →ₗ[k] Co k (n+1) :=
  (HeisenbergTwistedCohomology.d k 0 n).hom

theorem td0_zero : td k 0 = 0 := D0_zero k
theorem td2_zero : td k 2 = 0 := D2_zero k
theorem td1_eq : td k 1 = D1 k 0 := rfl

theorem td_square (n : ℕ) (a : Co k n) : td k (n+1) (td k n a) = 0 := by
  have h := d_square k 0 n
  exact congrArg (fun f : Obj k n ⟶ Obj k (n+2) => f a) h

theorem wedgeA_anticomm (n : ℕ) (a : Co k n) :
    td k (n+1) (wedgeA k n a) + wedgeA k (n+1) (td k n a) = 0 := by
  rcases n with _ | _ | _ | n
  · change D1 k 0 (wedgeA0 k a) + wedgeA1 k (D0 k 0 a) = 0
    rw [D0_zero,LinearMap.zero_apply,map_zero,add_zero]
    apply (coord2 k).injective
    rw [D1_coord,map_zero]
    change ![0*coord1 k (wedgeA0 k a) 1 - coord1 k (wedgeA0 k a) 2,
      0*coord1 k (wedgeA0 k a) 2,0] = _
    funext i; fin_cases i <;> simp [wedgeA0,aForm,Pi.smul_apply]
  · change D2 k 0 (wedgeA1 k a) + wedgeA2 k (D1 k 0 a) = 0
    rw [D2_zero,LinearMap.zero_apply,zero_add]
    apply (coord3 k).injective
    change coord3 k (wedge12 k (aForm k) (D1 k 0 a)) = _
    rw [wedge12_coord,D1_coord,map_zero]
    simp [aForm]
  · change (0 : Co k 3 →ₗ[k] Co k 4) (wedgeA2 k a) + (0 : Co k 3 →ₗ[k] Co k 4) (D2 k 0 a) = 0
    simp
  · change (0 : Co k (n+4) →ₗ[k] Co k (n+5)) (wedgeA k (n+3) a) +
      (0 : Co k (n+4) →ₗ[k] Co k (n+5)) (td k (n+3) a) = 0
    simp

def block (n : ℕ) : (Co k n × Co k n) →ₗ[k] (Co k (n+1) × Co k (n+1)) where
  toFun a := (td k n a.1 + wedgeA k n a.2,td k n a.2)
  map_add' a b := by
    apply Prod.ext
    · change td k n (a.1+b.1)+wedgeA k n (a.2+b.2) =
        td k n a.1+wedgeA k n a.2+(td k n b.1+wedgeA k n b.2)
      rw [map_add,map_add]; abel
    · exact map_add _ _ _
  map_smul' r a := by
    apply Prod.ext
    · change td k n (r • a.1)+wedgeA k n (r • a.2) =
        r • (td k n a.1+wedgeA k n a.2)
      simp [smul_add]
    · exact map_smul _ _ _

theorem block_square (n : ℕ) (a : Co k n × Co k n) :
    block k (n+1) (block k n a) = 0 := by
  apply Prod.ext
  · change td k (n+1) (td k n a.1 + wedgeA k n a.2) +
        wedgeA k (n+1) (td k n a.2) = 0
    rw [map_add,td_square,zero_add,wedgeA_anticomm]
  · exact td_square k n a.2

theorem block0_formula (a : Co k 0 × Co k 0) (u : L k) :
    pairCoIso k 1 (block k 0 a) (exteriorPower.ιMulti k 1 (fun _ => u)) =
      nilAction k u (pairCoIso k 0 a (exteriorPower.ιMulti k 0 (fun i => Fin.elim0 i))) := by
  apply Prod.ext
  · change (D0 k 0 a.1 + wedgeA0 k a.2) _ = u 0 * a.2 _
    rw [D0_zero,LinearMap.zero_apply,zero_add,wedgeA0_formula]
  · change D0 k 0 a.2 _ = 0
    rw [D0_zero]; rfl

theorem block1_formula (a : Co k 1 × Co k 1) (u v : L k) :
    pairCoIso k 2 (block k 1 a) (exteriorPower.ιMulti k 2 ![u,v]) =
      nilAction k u (pairCoIso k 1 a (exteriorPower.ιMulti k 1 (fun _ => v))) -
      nilAction k v (pairCoIso k 1 a (exteriorPower.ιMulti k 1 (fun _ => u))) -
      pairCoIso k 1 a (exteriorPower.ιMulti k 1 (fun _ => ⁅u,v⁆)) := by
  apply Prod.ext
  · change (D1 k 0 a.1 + wedgeA1 k a.2) _ =
      u 0 * a.2 _ - v 0 * a.2 _ - a.1 _
    rw [LinearMap.add_apply,D1_formula,wedgeA1_formula]
    simp [action]; ring
  · change D1 k 0 a.2 _ = 0-0-a.2 _
    rw [D1_formula]
    simp [action]

theorem block2_formula (a : Co k 2 × Co k 2) (u v w : L k) :
    pairCoIso k 3 (block k 2 a) (exteriorPower.ιMulti k 3 ![u,v,w]) =
      nilAction k u (pairCoIso k 2 a (exteriorPower.ιMulti k 2 ![v,w])) -
      nilAction k v (pairCoIso k 2 a (exteriorPower.ιMulti k 2 ![u,w])) +
      nilAction k w (pairCoIso k 2 a (exteriorPower.ιMulti k 2 ![u,v])) -
      pairCoIso k 2 a (exteriorPower.ιMulti k 2 ![⁅u,v⁆,w]) +
      pairCoIso k 2 a (exteriorPower.ιMulti k 2 ![⁅u,w⁆,v]) -
      pairCoIso k 2 a (exteriorPower.ιMulti k 2 ![⁅v,w⁆,u]) := by
  apply Prod.ext
  · change (D2 k 0 a.1 + wedgeA2 k a.2) _ =
      u 0*a.2 _ - v 0*a.2 _ + w 0*a.2 _ - a.1 _ + a.1 _ - a.1 _
    rw [LinearMap.add_apply,D2_formula,wedgeA2_formula]
    simp [action]; ring
  · change D2 k 0 a.2 _ = 0-0+0-a.2 _+a.2 _-a.2 _
    rw [D2_formula]
    simp [action]

def EObj (n : ℕ) := ModuleCat.of k (Co k n × Co k n)
def Ed (n : ℕ) : EObj k n ⟶ EObj k (n+1) := ModuleCat.ofHom (block k n)

theorem Ed_square (n : ℕ) : Ed k n ≫ Ed k (n+1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact block_square k n

/-- Actual coefficient CE complex via the actual componentwise dual iso. -/
def E : CochainComplex (ModuleCat k) ℕ := CochainComplex.of (EObj k) (Ed k) (Ed_square k)

theorem E_d_succ (n : ℕ) : (E k).d n (n+1) = Ed k n := CochainComplex.of_d _ _ _ n

def incl : C k ⟶ E k :=
  CochainComplex.ofHom (Obj k) (HeisenbergTwistedCohomology.d k 0) (d_square k 0)
    (EObj k) (Ed k) (Ed_square k)
    (fun n => ModuleCat.ofHom (LinearMap.inl k (Co k n) (Co k n))) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change block k n (a,0) = (td k n a,0)
      change (td k n a+wedgeA k n 0,td k n 0) = (td k n a,0)
      simp)

def proj : E k ⟶ C k :=
  CochainComplex.ofHom (EObj k) (Ed k) (Ed_square k)
    (Obj k) (HeisenbergTwistedCohomology.d k 0) (d_square k 0)
    (fun n => ModuleCat.ofHom (LinearMap.snd k (Co k n) (Co k n))) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl)

theorem incl_proj : incl k ≫ proj k = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

def S : ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  ShortComplex.mk (incl k) (proj k) (incl_proj k)

theorem S_shortExact : (S k).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change (LinearMap.inl k (Co k n) (Co k n)).range = (LinearMap.snd k (Co k n) (Co k n)).ker
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      rfl
    · intro h
      exact ⟨a.1,Prod.ext rfl h.symm⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro a b h
    exact congrArg Prod.fst h
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro a
    exact ⟨(0,a),rfl⟩

/-- Actual connecting morphism of the true short exact CE coefficient sequence. -/
def connecting (n : ℕ) : H k n ⟶ H k (n+1) := (S_shortExact k).δ n (n+1) rfl

/-- Closed cochain represented by the actual map from the rank-one scalar module. -/
def elem (n : ℕ) (a : Co k n) : ModuleCat.of k k ⟶ Obj k n :=
  ModuleCat.ofHom
    { toFun := fun r => r • a
      map_add' := by intro r s; simp [add_smul]
      map_smul' := by intro r s; simp [smul_eq_mul,mul_smul] }

def elemPair (n : ℕ) (a : Co k n) : ModuleCat.of k k ⟶ EObj k n :=
  ModuleCat.ofHom
    { toFun := fun r => (0,r • a)
      map_add' := by intro r s; ext <;> simp [add_smul]
      map_smul' := by intro r s; ext <;> simp [smul_eq_mul,mul_smul] }

theorem elem_closed (n : ℕ) (a : Co k n) (ha : td k n a = 0) :
    elem k n a ≫ (C k).d n (n+1) = 0 := by
  rw [CE_d_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change td k n (r • a) = 0
  rw [map_smul,ha,smul_zero]

theorem wedgeA_closed (n : ℕ) (a : Co k n) (ha : td k n a = 0) :
    td k (n+1) (wedgeA k n a) = 0 := by
  have h := wedgeA_anticomm k n a
  rw [ha,map_zero,add_zero] at h
  exact h

def classMor (n : ℕ) (a : Co k n) (ha : td k n a = 0) :
    ModuleCat.of k k ⟶ H k n :=
  (C k).liftCycles (elem k n a) (n+1) (by simp) (elem_closed k n a ha) ≫
    (C k).homologyπ n

def classVal (n : ℕ) (a : Co k n) (ha : td k n a = 0) : H k n :=
  classMor k n a ha 1

/-- The actual snake connecting map sends the lifted class to the actual
class of a∧ω, by the explicit middle lift (0,ω). -/
theorem connecting_classMor (n : ℕ) (a : Co k n) (ha : td k n a = 0) :
    classMor k n a ha ≫ connecting k n =
      classMor k (n+1) (wedgeA k n a) (wedgeA_closed k n a ha) := by
  have h2 : elemPair k n a ≫ (S k).g.f n = elem k n a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    rfl
  have h1 : elem k (n+1) (wedgeA k n a) ≫ (S k).f.f (n+1) =
      elemPair k n a ≫ (S k).X₂.d n (n+1) := by
    change elem k (n+1) (wedgeA k n a) ≫ (incl k).f (n+1) =
      elemPair k n a ≫ (E k).d n (n+1)
    rw [E_d_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (r • wedgeA k n a,0) = block k n (0,r • a)
    change (r • wedgeA k n a,0) = (td k n 0+wedgeA k n (r • a),td k n (r • a))
    simp [ha]
  exact (S_shortExact k).δ_eq n (n+1) rfl (elem k n a) (elem_closed k n a ha)
    (elemPair k n a) h2 (elem k (n+1) (wedgeA k n a)) h1 (n+2) (by simp)

theorem connecting_classVal (n : ℕ) (a : Co k n) (ha : td k n a = 0) :
    connecting k n (classVal k n a ha) =
      classVal k (n+1) (wedgeA k n a) (wedgeA_closed k n a ha) := by
  have h := congrArg (fun f : ModuleCat.of k k ⟶ H k (n+1) => f 1)
    (connecting_classMor k n a ha)
  exact h

/- Identifying the actual class map with the true degree-one kernel coordinate. -/
set_option backward.isDefEq.respectTransparency false in
theorem classMor1_kernel (a : Co k 1) (ha : td k 1 a = 0) :
    classMor k 1 a ha ≫ (H1ZIso k).hom ≫ ModuleCat.ofHom (Z1 k).subtype =
      elem k 1 a := by
  unfold classMor H1ZIso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyMapIso_hom, ShortComplex.homologyπ_naturality_assoc,
    ShortComplex.homologyπ_comp_leftHomologyIso_inv_assoc,
    ShortComplex.cyclesIsoLeftHomology_hom_inv_id_assoc]
  have hsub : ModuleCat.ofHom (Z1 k).subtype = (S1 k).moduleCatLeftHomologyData.i := rfl
  erw [hsub,ShortComplex.moduleCatCyclesIso_hom_i,ShortComplex.cyclesMap_i]
  have hτ : (sc1Iso k).hom.τ₂ = 𝟙 _ := rfl
  erw [hτ,comp_id,HomologicalComplex.cyclesIsoSc'_hom_iCycles,HomologicalComplex.liftCycles_i]


set_option backward.isDefEq.respectTransparency false in
theorem classVal1_eq (a : Co k 1) (ha : td k 1 a = 0) :
    classVal k 1 a ha = class1 k ⟨a,ha⟩ := by
  apply (H1ZIso k).toLinearEquiv.injective
  apply Subtype.ext
  have h := congrArg (fun f : ModuleCat.of k k ⟶ Obj k 1 => f.hom 1) (classMor1_kernel k a ha)
  dsimp only at h
  simp only [ModuleCat.hom_comp,LinearMap.coe_comp,Function.comp_apply] at h
  rw [class1,LinearEquiv.apply_symm_apply]
  have he : (elem k 1 a).hom 1 = a := by
    rw [elem,ModuleCat.hom_ofHom]
    exact one_smul k a
  change _ = (elem k 1 a).hom 1 at h
  exact h.trans he


@[reassoc] theorem S2_homologyι :
    (S2 k).rightHomologyIso.inv ≫ ((S2 k).opcyclesIsoRightHomology rfl).inv =
      (S2 k).homologyι := by
  rw [ShortComplex.homologyι]
  congr 1

set_option backward.isDefEq.respectTransparency false in
theorem classMor2_quotient (a : Co k 2) (ha : td k 2 a = 0) :
    classMor k 2 a ha ≫ (H2QIso k).hom = elem k 2 a ≫ ModuleCat.ofHom (D1 k 0).range.mkQ := by
  unfold classMor H2QIso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [S2_homologyι_assoc]
  simp only [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyMapIso_hom, ShortComplex.homologyπ_naturality_assoc,
    ShortComplex.homology_π_ι_assoc, ShortComplex.cyclesMap_i_assoc]
  erw [HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc,HomologicalComplex.liftCycles_i_assoc]
  change elem k 2 a ≫ 𝟙 _ ≫ _ = _
  erw [id_comp,ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem classVal2_eq (a : Co k 2) (ha : td k 2 a = 0) :
    classVal k 2 a ha = class2 k a := by
  apply (H2QIso k).toLinearEquiv.injective
  have h := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k (Q2 k) => f.hom 1)
    (classMor2_quotient k a ha)
  dsimp only at h
  simp only [ModuleCat.hom_comp,LinearMap.coe_comp,Function.comp_apply] at h
  rw [class2,LinearEquiv.apply_symm_apply]
  have he : (elem k 2 a).hom 1 = a := by
    rw [elem,ModuleCat.hom_ofHom]
    exact one_smul k a
  change _ = (D1 k 0).range.mkQ ((elem k 2 a).hom 1) at h
  rw [he] at h
  exact h


set_option backward.isDefEq.respectTransparency false in
theorem classMor3_form (a : Co k 3) (ha : td k 3 a = 0) :
    classMor k 3 a ha ≫ (HeisenbergCupPairing.H3Iso k).hom = elem k 3 a := by
  unfold classMor HeisenbergCupPairing.H3Iso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_comp_leftHomologyIso_inv_assoc,
    ShortComplex.cyclesIsoLeftHomology_hom_inv_id_assoc]
  erw [ShortComplex.cyclesIsoX₂_hom,HomologicalComplex.cyclesIsoSc'_hom_iCycles,HomologicalComplex.liftCycles_i]

set_option backward.isDefEq.respectTransparency false in
theorem classVal3_eq (a : Co k 3) (ha : td k 3 a = 0) :
    classVal k 3 a ha = class3 k a := by
  apply (HeisenbergCupPairing.H3Iso k).toLinearEquiv.injective
  have h := congrArg (fun f : ModuleCat.of k k ⟶ Obj k 3 => f.hom 1) (classMor3_form k a ha)
  dsimp only at h
  simp only [ModuleCat.hom_comp,LinearMap.coe_comp,Function.comp_apply] at h
  rw [class3,LinearEquiv.apply_symm_apply]
  have he : (elem k 3 a).hom 1 = a := by
    rw [elem,ModuleCat.hom_ofHom]
    exact one_smul k a
  exact h.trans he

theorem rep1_ha : rep1 k (ha k) = aForm k := by
  unfold rep1 ha class1
  rw [LinearEquiv.apply_symm_apply]

theorem rep1_classVal (b : H k 1) :
    classVal k 1 (rep1 k b) (rep1_closed k b) = b := by
  rw [classVal1_eq]
  have he : (⟨rep1 k b,rep1_closed k b⟩ : Z1 k) = (H1ZIso k).toLinearEquiv b := Subtype.ext rfl
  rw [class1,he,LinearEquiv.symm_apply_apply]

theorem connecting1_cup (b : H k 1) :
    connecting k 1 b = cup11 k (ha k) b := by
  have hb : td k 1 (rep1 k b) = 0 := rep1_closed k b
  have h := connecting_classVal k 1 (rep1 k b) hb
  rw [rep1_classVal,classVal2_eq] at h
  rw [cup11,rep1_ha]
  exact h

theorem connecting1_zero : connecting k 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change connecting k 1 a = 0
  rw [connecting1_cup,cup11_zero]

theorem connecting2_cup (b : H k 2) :
    connecting k 2 b = cup12 k (ha k) b := by
  rcases class2_surj k b with ⟨a,rfl⟩
  have ha' : td k 2 a = 0 := by rw [td2_zero]; rfl
  have h := connecting_classVal k 2 a ha'
  rw [classVal2_eq,classVal3_eq] at h
  rw [cup12_class2,rep1_ha]
  exact h

theorem connecting2_hac : connecting k 2 (hac k) = 0 := by
  rw [connecting2_cup]
  exact (pairing_matrix k).1

theorem connecting2_hbc : connecting k 2 (hbc k) = habc k := by
  rw [connecting2_cup]
  exact (pairing_matrix k).2.1

theorem connecting2_surj : Function.Surjective (connecting k 2) := by
  intro z
  refine ⟨H3Coord k z • hbc k, ?_⟩
  rw [map_smul,connecting2_hbc]
  apply (H3Coord k).injective
  simp [habc_coord,smul_eq_mul]

theorem connecting2_rank : Module.finrank k (connecting k 2).hom.range = 1 := by
  rw [LinearMap.range_eq_top.mpr (connecting2_surj k),finrank_top]
  exact (H3Coord k).finrank_eq.trans (Module.finrank_self k)

end
end MathLibrary.HomologicalAlgebra.HeisenbergExtensionConnecting
