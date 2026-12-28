import MathLibrary.HomologicalAlgebra.CyclicTotalComplex
import MathLibrary.HomologicalAlgebra.PIDSimultaneousExample
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Tactic

/-! # Exercise 34.5: actual homology of the finite signed tensor total.
Reuse the published cyclic linear cycle quotient, but connect it to an
actual chain complex and actual TensorProduct modules and tensor maps. -/
namespace MathLibrary.HomologicalAlgebra.PIDTensorTwoTermHomology
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex
open MathLibrary.HomologicalAlgebra
open MathLibrary.HomologicalAlgebra.PIDSimultaneousExample (homology_zero_of_iCycles_zero homology_zero_of_Xzero)
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1500000
local notation "Mod" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "ZZ" => ModuleCat.of ℤ (ℤ×ℤ)

/-- The signed integer matrices use textbook order (first-factor upper,
second-factor upper). The existing cyclic total uses arguments (b,a). -/
def row (a b : ℕ) : ZZ ⟶ Z := ModuleCat.ofHom (cyclicTotalBoundaryOne b a)
def col (a b : ℕ) : Z ⟶ ZZ := ModuleCat.ofHom (cyclicTotalBoundaryTwo b a)

theorem row_apply (a b : ℕ) (x : ℤ×ℤ) : row a b x = (a:ℤ)*x.1+(b:ℤ)*x.2 := rfl
theorem col_apply (a b : ℕ) (x : ℤ) : col a b x = (-(b:ℤ)*x,(a:ℤ)*x) := rfl

theorem matrix_square (a b : ℕ) : col a b ≫ row a b=0 :=
  ModuleCat.hom_ext (cyclic_total_d_squared b a)

abbrev G (a b : ℕ) := b.gcd a

theorem gcd_order (a b : ℕ) : G a b = a.gcd b := Nat.gcd_comm b a

theorem row_image (a b : ℕ) (z : ℤ) : (∃ x : ℤ×ℤ, row a b x=z) ↔ ((G a b:ℕ):ℤ)∣z := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨da,ha⟩ := Nat.gcd_dvd_right b a
    obtain ⟨db,hb⟩ := Nat.gcd_dvd_left b a
    refine ⟨(da:ℤ)*x.1+(db:ℤ)*x.2,?_⟩
    have ha' : (a:ℤ)=(G a b:ℤ)*(da:ℤ) := by exact_mod_cast ha
    have hb' : (b:ℤ)=(G a b:ℤ)*(db:ℤ) := by exact_mod_cast hb
    rw [← hx,row_apply,ha',hb']
    ring
  · rintro ⟨k,rfl⟩
    refine ⟨(k*Nat.gcdB b a,k*Nat.gcdA b a),?_⟩
    rw [row_apply]
    have h := Nat.gcd_eq_gcd_ab b a
    change (G a b:ℤ)=_ at h
    rw [h]
    ring

theorem row_range (a b : ℕ) : LinearMap.range (row a b).hom =
    (Ideal.span {((G a b:ℕ):ℤ)} : Submodule ℤ ℤ) := by
  ext z
  change (∃ x : ℤ×ℤ, row a b x=z) ↔ z∈Ideal.span {((G a b:ℕ):ℤ)}
  rw [row_image,Ideal.mem_span_singleton]

/-- Actual primitive kernel coordinate and actual boundary multiple, reusing
already verified cyclic quotient mathematics with the exact order. -/
def primitive (a b : ℕ) : ℤ×ℤ := cyclicCycleVector b a

theorem primitive_formula (a b : ℕ) : primitive a b =
    (-((b/G a b:ℕ):ℤ),((a/G a b:ℕ):ℤ)) := rfl

theorem kernel_primitive (a b : ℕ) (ha : a≠0) (x : ℤ×ℤ) : row a b x=0 ↔
    ∃ k : ℤ, x=k • primitive a b := by
  constructor
  · intro h
    let z : (cyclicTotalBoundaryOne b a).ker := ⟨x,h⟩
    let e := cyclicTotalCyclesEquiv b a ha
    refine ⟨e z,?_⟩
    have hz := e.symm_apply_apply z
    exact (congrArg Subtype.val hz).symm
  · rintro ⟨k,rfl⟩
    exact LinearMap.mem_ker.mp (Submodule.smul_mem _ _ (cyclic_cycle_vector_is_cycle b a))

theorem col_primitive (a b : ℕ) (z : ℤ) : col a b z = ((G a b:ℤ)*z) • primitive a b := by
  exact cyclic_total_boundary_eq_gcd_cycle b a z

/-- Actual three-degree chain complex after choosing integral coordinates. -/
def mObj : ℕ → Mod
  | 0 => Z
  | 1 => ZZ
  | 2 => Z
  | _+3 => 0

def mD (a b : ℕ) : ∀ j, mObj (j+1) ⟶ mObj j
  | 0 => row a b
  | 1 => col a b
  | _+2 => 0

theorem mSq (a b : ℕ) (j : ℕ) : mD a b (j+1) ≫ mD a b j=0 := by
  rcases j with _|_|j
  · exact matrix_square a b
  · simp [mD]
  · simp [mD]

def MatrixC (a b : ℕ) : ChainComplex Mod ℕ := ChainComplex.of mObj (mD a b) (mSq a b)

theorem MatrixC_d (a b : ℕ) (j : ℕ) : (MatrixC a b).d (j+1) j=mD a b j := ChainComplex.of_d _ _ _ j

/-- The actual degree-one homology is exactly the published signed cycle
quotient, not a separate numerical gcd assertion. -/
def matrixH1 (a b : ℕ) (ha : a≠0) : (MatrixC a b).homology 1 ≅ ModuleCat.of ℤ (ZMod (G a b)) := by
  let S := (MatrixC a b).sc' 2 1 0
  let h : (MatrixC a b).homology 1 ≅ S.homology :=
    (MatrixC a b).homologyIsoSc' 2 1 0 (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)
  refine h ≪≫ S.moduleCatHomologyIso ≪≫ ?_
  exact (cyclicTotalFirstHomology b a ha).toIntLinearEquiv.toModuleIso

/-- The actual degree-zero homology is the cokernel of the actual row. -/
def matrixH0 (a b : ℕ) : (MatrixC a b).homology 0 ≅ ModuleCat.of ℤ (ZMod (G a b)) := by
  let S := (MatrixC a b).sc' 1 0 0
  let e : (MatrixC a b).opcycles 0 ≅ S.opcycles :=
    (MatrixC a b).opcyclesIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero
  refine (MatrixC a b).isoHomologyι₀ ≪≫ e ≪≫ S.moduleCatOpcyclesIso ≪≫ ?_
  exact ((Submodule.quotEquivOfEq _ _ (row_range a b)).trans
    (Int.quotientSpanNatEquivZMod (G a b)).toAddEquiv.toIntLinearEquiv).toModuleIso

theorem matrixH2_zero (a b : ℕ) (ha : a≠0) : IsZero ((MatrixC a b).homology 2) := by
  apply homology_zero_of_iCycles_zero
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  let v : ℤ := (MatrixC a b).iCycles 2 z
  have h := congrArg (fun f : (MatrixC a b).cycles 2 ⟶ ZZ => f.hom z) ((MatrixC a b).iCycles_d 2 1)
  change (-(b:ℤ)*v,(a:ℤ)*v)=(0,0) at h
  have h2 := congrArg Prod.snd h
  change (a:ℤ)*v=0 at h2
  change v=0
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast ha)

theorem matrix_higher_zero (a b j : ℕ) (ha : a≠0) (hj : 2≤j) : IsZero ((MatrixC a b).homology j) := by
  rcases j with _|_|_|j
  · omega
  · omega
  · exact matrixH2_zero a b ha
  · apply homology_zero_of_Xzero
    exact isZero_zero Mod


/-- The actual tensor product of the two free rank-one terms. -/
abbrev T := ℤ ⊗[ℤ] ℤ
abbrev TZ := ModuleCat.of ℤ T
abbrev TT := ModuleCat.of ℤ (T×T)

def lid : T ≃ₗ[ℤ] ℤ := TensorProduct.lid ℤ ℤ

def pairCoord : (T×T) ≃ₗ[ℤ] (ℤ×ℤ) := LinearEquiv.prodCongr lid lid

/-- True tensor maps d_a⊗1 and 1⊗d_b of the original rank-one terms. -/
def tLeft (a : ℕ) : T →ₗ[ℤ] T := TensorProduct.map ((a:ℤ) • LinearMap.id) LinearMap.id

def tRight (b : ℕ) : T →ₗ[ℤ] T := TensorProduct.map LinearMap.id ((b:ℤ) • LinearMap.id)

theorem tLeft_tmul (a : ℕ) (x y : ℤ) : tLeft a (x ⊗ₜ[ℤ] y) = ((a:ℤ)*x) ⊗ₜ[ℤ] y := by
  exact TensorProduct.map_tmul ((a:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) x y

theorem tRight_tmul (b : ℕ) (x y : ℤ) : tRight b (x ⊗ₜ[ℤ] y) = x ⊗ₜ[ℤ] ((b:ℤ)*y) := by
  exact TensorProduct.map_tmul (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ((b:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x y

theorem lid_pure (x y : ℤ) : lid (x ⊗ₜ[ℤ] y)=x*y := TensorProduct.lid_tmul y x

theorem lid_tLeft (a : ℕ) (t : T) : lid (tLeft a t) = (a:ℤ)*lid t := by
  have h : lid.toLinearMap.comp (tLeft a) = (a:ℤ) • lid.toLinearMap := by
    apply TensorProduct.ext'; intro x y
    change lid (tLeft a (x ⊗ₜ[ℤ] y)) = (a:ℤ) * lid (x ⊗ₜ[ℤ] y)
    rw [tLeft_tmul,lid_pure,lid_pure]
    ring
  exact LinearMap.congr_fun h t

theorem lid_tRight (b : ℕ) (t : T) : lid (tRight b t) = (b:ℤ)*lid t := by
  have h : lid.toLinearMap.comp (tRight b) = (b:ℤ) • lid.toLinearMap := by
    apply TensorProduct.ext'; intro x y
    change lid (tRight b (x ⊗ₜ[ℤ] y)) = (b:ℤ) * lid (x ⊗ₜ[ℤ] y)
    rw [tRight_tmul,lid_pure,lid_pure]
    ring
  exact LinearMap.congr_fun h t

/-- In tensor total degree one, the first coordinate is the upper term of the
first factor and the second coordinate the upper term of the second. -/
def tRow (a b : ℕ) : (T×T) →ₗ[ℤ] T :=
  (tLeft a).comp (LinearMap.fst ℤ T T) + (tRight b).comp (LinearMap.snd ℤ T T)

/-- In degree two, vertical differential has sign (-1)^1 and horizontal
sign +1. These are actual maps on the tensor product, not just matrices. -/
def tCol (a b : ℕ) : T →ₗ[ℤ] (T×T) := (-(tRight b)).prod (tLeft a)

theorem tRow_coord (a b : ℕ) (z : T×T) : lid (tRow a b z)=row a b (pairCoord z) := by
  change lid (tLeft a z.1+tRight b z.2)= (a:ℤ)*lid z.1+(b:ℤ)*lid z.2
  rw [map_add,lid_tLeft,lid_tRight]

theorem tCol_coord (a b : ℕ) (z : T) : pairCoord (tCol a b z)=col a b (lid z) := by
  change (lid (-(tRight b z)),lid (tLeft a z))=(-((b:ℤ))*lid z,(a:ℤ)*lid z)
  rw [map_neg,lid_tRight,lid_tLeft,neg_mul]

theorem tensor_square (a b : ℕ) : (tRow a b).comp (tCol a b)=0 := by
  apply LinearMap.ext; intro z
  apply lid.injective
  change lid (tRow a b (tCol a b z)) = lid 0
  rw [tRow_coord,tCol_coord,map_zero]
  exact ConcreteCategory.congr_hom (matrix_square a b) (lid z)

/-- Explicit actual finite tensor total of the two rank-one two-term
complexes: degrees 2,1,0 are T, T⊕T, T with the signed tensor maps above. -/
def tObj : ℕ → Mod
  | 0 => TZ
  | 1 => TT
  | 2 => TZ
  | _+3 => 0

def tD (a b : ℕ) : ∀ j, tObj (j+1) ⟶ tObj j
  | 0 => ModuleCat.ofHom (tRow a b)
  | 1 => ModuleCat.ofHom (tCol a b)
  | _+2 => 0

theorem tSq (a b : ℕ) (j : ℕ) : tD a b (j+1) ≫ tD a b j=0 := by
  rcases j with _|_|j
  · exact ModuleCat.hom_ext (tensor_square a b)
  · simp [tD]
  · simp [tD]

def TensorC (a b : ℕ) : ChainComplex Mod ℕ := ChainComplex.of tObj (tD a b) (tSq a b)

theorem TensorC_d (a b : ℕ) (j : ℕ) : (TensorC a b).d (j+1) j=tD a b j := ChainComplex.of_d _ _ _ j

/-- The true change of modules from tensor factors to their integer bases. -/
def coordinate (j : ℕ) : tObj j ⟶ mObj j := match j with
  | 0 => ModuleCat.ofHom lid.toLinearMap
  | 1 => ModuleCat.ofHom pairCoord.toLinearMap
  | 2 => ModuleCat.ofHom lid.toLinearMap
  | _+3 => 0

def coordinateInv (j : ℕ) : mObj j ⟶ tObj j := match j with
  | 0 => ModuleCat.ofHom lid.symm.toLinearMap
  | 1 => ModuleCat.ofHom pairCoord.symm.toLinearMap
  | 2 => ModuleCat.ofHom lid.symm.toLinearMap
  | _+3 => 0

def tensorToMatrix (a b : ℕ) : TensorC a b ⟶ MatrixC a b :=
  ChainComplex.ofHom tObj (tD a b) (tSq a b) mObj (mD a b) (mSq a b) coordinate (by
    intro j; rcases j with _|_|_|j
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      exact (tRow_coord a b z).symm
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      exact (tCol_coord a b z).symm
    · simp [coordinate,tD,mD]
    · simp [coordinate,tD,mD])

def matrixToTensor (a b : ℕ) : MatrixC a b ⟶ TensorC a b :=
  ChainComplex.ofHom mObj (mD a b) (mSq a b) tObj (tD a b) (tSq a b) coordinateInv (by
    intro j; rcases j with _|_|_|j
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      apply lid.injective
      change lid (tRow a b (pairCoord.symm x)) = lid (lid.symm (row a b x))
      rw [tRow_coord,pairCoord.apply_symm_apply,lid.apply_symm_apply]
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      apply pairCoord.injective
      change pairCoord (tCol a b (lid.symm x))=pairCoord (pairCoord.symm (col a b x))
      rw [tCol_coord,lid.apply_symm_apply,pairCoord.apply_symm_apply]
    · simp [coordinateInv,tD,mD]
    · simp [coordinateInv,tD,mD])

/-- True chain isomorphism between the explicitly constructed signed
finite tensor total and the actual integer matrix chain. -/
def tensorMatrixIso (a b : ℕ) : TensorC a b ≅ MatrixC a b where
  hom := tensorToMatrix a b
  inv := matrixToTensor a b
  hom_inv_id := by
    ext j : 1; rcases j with _|_|_|j
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact lid.symm_apply_apply x
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact pairCoord.symm_apply_apply x
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact lid.symm_apply_apply x
    · exact (isZero_zero Mod).eq_of_src _ _
  inv_hom_id := by
    ext j : 1; rcases j with _|_|_|j
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact lid.apply_symm_apply x
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact pairCoord.apply_symm_apply x
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact lid.apply_symm_apply x
    · exact (isZero_zero Mod).eq_of_src _ _

/-- Actual homology of the true tensor total, by its actual signed matrix
isomorphism and the cycle quotient: no Künneth formula is used. -/
def tensorH0 (a b : ℕ) : (TensorC a b).homology 0 ≅ ModuleCat.of ℤ (ZMod (a.gcd b)) := by
  rw [← gcd_order a b]
  exact (homologyFunctor Mod (ComplexShape.down ℕ) 0).mapIso (tensorMatrixIso a b) ≪≫ matrixH0 a b

def tensorH1 (a b : ℕ) (ha : a≠0) : (TensorC a b).homology 1 ≅ ModuleCat.of ℤ (ZMod (a.gcd b)) := by
  rw [← gcd_order a b]
  exact (homologyFunctor Mod (ComplexShape.down ℕ) 1).mapIso (tensorMatrixIso a b) ≪≫ matrixH1 a b ha

theorem tensor_higher_zero (a b j : ℕ) (ha : a≠0) (hj : 2≤j) : IsZero ((TensorC a b).homology j) :=
  (matrix_higher_zero a b j ha hj).of_iso ((homologyFunctor Mod (ComplexShape.down ℕ) j).mapIso (tensorMatrixIso a b))


/-- The tensor factors' maps literally are the previous genuine P₀ differentials. -/
theorem tLeft_of_P0 (a : ℕ) : tLeft a = TensorProduct.map
    (show ℤ →ₗ[ℤ] ℤ from ((MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples.P0 (a:ℤ)).d 1 0).hom)
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  rfl

theorem tRight_of_P0 (b : ℕ) : tRight b = TensorProduct.map
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    (show ℤ →ₗ[ℤ] ℤ from ((MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples.P0 (b:ℤ)).d 1 0).hom) := by
  rfl

/-- For coprime positive factors both torsion homologies are actual zero objects. -/
theorem coprime_homology_zero (a b : ℕ) (ha : a≠0) (hg : a.gcd b=1) :
    IsZero ((TensorC a b).homology 0) ∧ IsZero ((TensorC a b).homology 1) := by
  have hz : IsZero (ModuleCat.of ℤ (ZMod (a.gcd b))) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    change Subsingleton (ZMod (a.gcd b))
    exact ZMod.subsingleton_iff.mpr hg
  exact ⟨hz.of_iso (tensorH0 a b),hz.of_iso (tensorH1 a b ha)⟩


/-- The actual degree-one product is the finite categorical direct sum of
its two tensor terms. -/
def middleBiprod : TZ ⊞ TZ ≅ TT := ModuleCat.biprodIsoProd TZ TZ

end
end MathLibrary.HomologicalAlgebra.PIDTensorTwoTermHomology
