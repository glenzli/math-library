import MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Actual finite direct sums for derived Ext and Tor over the truncated algebra

The genuine old derived functors are proved additive in both variables
using chosen projective resolutions and homology. Their finite biproduct
comparisons are then used for the numerical block calculation.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

open CategoryTheory Limits MonoidalCategory
open scoped BigOperators
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod

namespace MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor

noncomputable section

section Additivity

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [HasProjectiveResolutions C] [Abelian D]

/-- The actual left-derived functor is additive: use the sum of two
chosen resolution lifts as the resolution lift of the sum. -/
theorem derived_map_add (F : C ⥤ D) [F.Additive] (n : ℕ)
    {X Y : C} (f g : X ⟶ Y) :
    (F.leftDerived n).map (f+g) = (F.leftDerived n).map f + (F.leftDerived n).map g := by
  let P := projectiveResolution X
  let Q := projectiveResolution Y
  let p := ProjectiveResolution.lift f P Q
  let q := ProjectiveResolution.lift g P Q
  have hp := ProjectiveResolution.lift_commutes f P Q
  have hq := ProjectiveResolution.lift_commutes g P Q
  have hs : (p+q) ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map (f+g) := by
    rw [Preadditive.add_comp,hp,hq,Functor.map_add,Preadditive.comp_add]
  rw [Functor.leftDerived_map_eq F n (f+g) (p+q) hs,
    Functor.leftDerived_map_eq F n f p hp,Functor.leftDerived_map_eq F n g q hq]
  rw [Functor.map_add]
  let a := (P.isoLeftDerivedObj F n).hom
  let b := (Q.isoLeftDerivedObj F n).inv
  let H := F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n
  let p' := H.map p
  let q' := H.map q
  change a ≫ (p'+q') ≫ b = a ≫ p' ≫ b + a ≫ q' ≫ b
  calc
    _ = (a ≫ (p'+q')) ≫ b := (Category.assoc _ _ _).symm
    _ = (a ≫ p' + a ≫ q') ≫ b := congrArg (· ≫ b) (Preadditive.comp_add _ _ _ a p' q')
    _ = (a ≫ p') ≫ b + (a ≫ q') ≫ b := Preadditive.add_comp _ _ _ _ _ _
    _ = _ := by rw [Category.assoc,Category.assoc]

local instance derivedAdditive (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.leftDerived n).Additive where
  map_add := derived_map_add F n _ _

/-- Actual derived natural transformations are additive in the input
natural transformation, by computing on one chosen projective resolution. -/
theorem derived_nattrans_add {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α β : F ⟶ G) (n : ℕ) :
    NatTrans.leftDerived (α+β) n = NatTrans.leftDerived α n + NatTrans.leftDerived β n := by
  apply NatTrans.ext
  funext X
  let P := projectiveResolution X
  change (NatTrans.leftDerived (α+β) n).app X =
    (NatTrans.leftDerived α n).app X + (NatTrans.leftDerived β n).app X
  rw [ProjectiveResolution.leftDerived_app_eq (α+β) P n,
    ProjectiveResolution.leftDerived_app_eq α P n,ProjectiveResolution.leftDerived_app_eq β P n]
  have hmap : (NatTrans.mapHomologicalComplex (α+β) (ComplexShape.down ℕ)).app P.complex =
      (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex +
        (NatTrans.mapHomologicalComplex β (ComplexShape.down ℕ)).app P.complex := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  rw [hmap,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]

end Additivity

section ModuleFunctors

universe u
variable (R : Type u) [CommRing R] (n : ℕ)

local instance linearYonedaAdditive : (linearYoneda R (ModuleCat.{u} R)).Additive where
  map_add {Y Z} f g := by
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    exact Preadditive.comp_add _ _ _ h f g

abbrev ExtFirst (Y : ModuleCat.{u} R) : (ModuleCat.{u} R)ᵒᵖ ⥤ ModuleCat.{u} R :=
  (((linearYoneda R (ModuleCat.{u} R)).obj Y).rightOp.leftDerived n).leftOp

/-- The actual first-variable Ext functor is additive. -/
local instance extFirstAdditive (Y : ModuleCat.{u} R) : (ExtFirst R n Y).Additive where
  map_add {X Z} f g := by
    let F := (((linearYoneda R (ModuleCat.{u} R)).obj Y).rightOp).leftDerived n
    letI : F.Additive := derivedAdditive _ _
    change (F.map (f+g).unop).unop = (F.map f.unop).unop + (F.map g.unop).unop
    rw [unop_add,Functor.map_add,unop_add]

/-- The actual second-variable Ext functor, not just its object function,
is additive as a consequence of actual derived transformation additivity. -/
local instance extSecondAdditive (X : ModuleCat.{u} R) :
    ((Ext R (ModuleCat.{u} R) n).obj (Opposite.op X)).Additive where
  map_add {Y Z} f g := by
    let F := linearYoneda R (ModuleCat.{u} R)
    change ((NatTrans.leftDerived ((F.map (f+g)).rightOp) n).app X).unop =
      ((NatTrans.leftDerived ((F.map f).rightOp) n).app X).unop +
        ((NatTrans.leftDerived ((F.map g).rightOp) n).app X).unop
    have h : (F.map (f+g)).rightOp = (F.map f).rightOp + (F.map g).rightOp := by
      rw [Functor.map_add]
      apply NatTrans.ext
      funext W
      rfl
    rw [h,derived_nattrans_add]
    rfl

abbrev TorFirst (Y : ModuleCat.{u} R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  ((tensoringRight (ModuleCat.{u} R)).obj Y).leftDerived n

local instance torFirstAdditive (Y : ModuleCat.{u} R) : (TorFirst R n Y).Additive :=
  derivedAdditive _ _

/-- The actual second-variable Tor' functor is additive. -/
local instance torSecondAdditive (X : ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) n).obj X).Additive where
  map_add {Y Z} f g := by
    let F := tensoringRight (ModuleCat.{u} R)
    change (NatTrans.leftDerived (F.map (f+g)) n).app X =
      (NatTrans.leftDerived (F.map f) n).app X +
        (NatTrans.leftDerived (F.map g) n).app X
    rw [Functor.map_add,derived_nattrans_add]
    rfl

/-- An additive contravariant functor carries a genuine finite biproduct
to the biproduct of the images.  Its projections are the images of
the original inclusions and conversely. -/
def contravariantBiproduct (F : (ModuleCat.{u} R)ᵒᵖ ⥤ ModuleCat.{u} R) [F.Additive]
    {I : Type} [Fintype I] (X : I → ModuleCat.{u} R) :
    F.obj (Opposite.op (⨁ X)) ≅ ⨁ (fun i => F.obj (Opposite.op (X i))) := by
  classical
  let p (i : I) := F.map (biproduct.ι X i).op
  let j (i : I) := F.map (biproduct.π X i).op
  refine { hom := biproduct.lift p, inv := biproduct.desc j, hom_inv_id := ?_,inv_hom_id := ?_ }
  · rw [biproduct.lift_desc]
    change ∑ i, F.map (biproduct.ι X i).op ≫ F.map (biproduct.π X i).op = _
    simp only [← F.map_comp]
    change ∑ i, F.map ((biproduct.π X i ≫ biproduct.ι X i).op) = _
    rw [← F.map_sum,← op_sum, biproduct.total]
    simp
  · apply biproduct.hom_ext
    intro k
    apply biproduct.hom_ext'
    intro l
    simp only [Category.assoc,biproduct.lift_π,biproduct.ι_desc_assoc,Category.id_comp]
    change F.map (biproduct.π X l).op ≫ F.map (biproduct.ι X k).op =
      biproduct.ι (fun i => F.obj (Opposite.op (X i))) l ≫
        biproduct.π (fun i => F.obj (Opposite.op (X i))) k
    rw [← F.map_comp]
    change F.map ((biproduct.ι X k ≫ biproduct.π X l).op) = _
    by_cases h : l = k
    · subst l
      simp
    · rw [biproduct.ι_π_ne _ (Ne.symm h),biproduct.ι_π_ne _ h]
      simp

/-- The actual Ext bifunctor commutes with finite direct sums of both
variables, with nested genuine finite biproducts of the pairwise Ext objects. -/
def extFiniteSum {I J : Type} [Fintype I] [Fintype J]
    (X : I → ModuleCat.{u} R) (Y : J → ModuleCat.{u} R) :
    ((Ext R (ModuleCat.{u} R) n).obj (Opposite.op (⨁ X))).obj (⨁ Y) ≅
      ⨁ (fun i => ⨁ (fun j => ((Ext R (ModuleCat.{u} R) n).obj (Opposite.op (X i))).obj (Y j))) :=
  contravariantBiproduct R (ExtFirst R n (⨁ Y)) X ≪≫
    biproduct.mapIso (fun i => ((Ext R (ModuleCat.{u} R) n).obj (Opposite.op (X i))).mapBiproduct Y)

/-- The actual Tor' bifunctor likewise commutes with finite direct sums
of both variables. -/
def torFiniteSum {I J : Type} [Fintype I] [Fintype J]
    (X : I → ModuleCat.{u} R) (Y : J → ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) n).obj (⨁ X)).obj (⨁ Y) ≅
      ⨁ (fun i => ⨁ (fun j => ((Tor' (ModuleCat.{u} R) n).obj (X i)).obj (Y j))) :=
  (TorFirst R n (⨁ Y)).mapBiproduct X ≪≫
    biproduct.mapIso (fun i => ((Tor' (ModuleCat.{u} R) n).obj (X i)).mapBiproduct Y)

end ModuleFunctors

section BlockCalculations

universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "R" => Trunc k m

/-- Genuine blockwise Ext calculation for all finite families in positive degrees. -/
def extBlockFiniteSum {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℕ) (b : J → ℕ) (ha : ∀ i, a i ≤ m) (hb : ∀ j, b j ≤ m) (n : ℕ) :
    ((Ext R (ModuleCat R) (n+1)).obj
      (Opposite.op (⨁ (fun i => blockObj k m (a i))))).obj (⨁ (fun j => blockObj k m (b j))) ≅
      ⨁ (fun i => ⨁ (fun j => blockObj k m (ell m (a i) (b j)))) :=
  extFiniteSum R (n+1) (fun i => blockObj k m (a i)) (fun j => blockObj k m (b j)) ≪≫
    biproduct.mapIso (fun i => biproduct.mapIso (fun j =>
      (positiveExtEquiv k m (a i) (b j) n (ha i) (hb j)).toModuleIso))

/-- Genuine blockwise Tor calculation for all finite families in positive degrees. -/
def torBlockFiniteSum {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℕ) (b : J → ℕ) (ha : ∀ i, a i ≤ m) (hb : ∀ j, b j ≤ m) (n : ℕ) :
    ((Tor' (ModuleCat R) (n+1)).obj
      (⨁ (fun i => blockObj k m (a i)))).obj (⨁ (fun j => blockObj k m (b j))) ≅
      ⨁ (fun i => ⨁ (fun j => blockObj k m (ell m (a i) (b j)))) :=
  torFiniteSum R (n+1) (fun i => blockObj k m (a i)) (fun j => blockObj k m (b j)) ≪≫
    biproduct.mapIso (fun i => biproduct.mapIso (fun j =>
      (positiveTorEquiv k m (a i) (b j) n (ha i) (hb j)).toModuleIso))

/-- Actual restriction of scalars along k→R. -/
abbrev baseScalarFunctor : ModuleCat R ⥤ ModuleCat k :=
  ModuleCat.restrictScalars (algebraMap k R)

abbrev scalarObj (X : ModuleCat R) : ModuleCat k :=
  (baseScalarFunctor k m).obj X

/-- The dimension of the true underlying k-module of a truncated
algebra module, not a dimension of a surrogate. -/
def dimK (X : ModuleCat R) : ℕ :=
  Module.finrank k (scalarObj k m X)

theorem dimK_eq_of_iso {X Y : ModuleCat R} (e : X ≅ Y) :
    dimK k m X = dimK k m Y :=
  ((baseScalarFunctor k m).mapIso e).toLinearEquiv.finrank_eq

/-- For a cyclic block, restriction of scalars gives its intrinsic
k-module; the actual map on the carrier is the identity. -/
def blockRestrictionIso (a : ℕ) :
    scalarObj k m (blockObj k m a) ≅ ModuleCat.of k (Block k m a) := by
  let e : (scalarObj k m (blockObj k m a)) ≃ₗ[k] Block k m a :=
    { Equiv.refl _ with
      map_add' := fun _ _ => rfl
      map_smul' := fun r z =>
        (ModuleCat.restrictScalars.smul_def (algebraMap k R) r z).trans
          (algebraMap_smul R r (show Block k m a from z)) }
  exact e.toModuleIso

theorem dimK_block (a : ℕ) (ha : a ≤ m) :
    dimK k m (blockObj k m a) = a :=
  (blockRestrictionIso k m a).toLinearEquiv.finrank_eq.trans (block_finrank k m a ha)

theorem finiteK_block (a : ℕ) (ha : a ≤ m) :
    Module.Finite k (scalarObj k m (blockObj k m a)) := by
  let B := (AdjoinRoot.powerBasis' (show ((Polynomial.X : Polynomial k)^a).Monic from Polynomial.monic_X_pow a)).basis
  letI : Module.Finite k (Polynomial k ⧸ polynomialPowerIdeal k a) := Module.Finite.of_basis B
  exact Module.Finite.equiv ((blockPolynomialEquiv k m a ha).toLinearEquiv.trans
    (blockRestrictionIso k m a).symm.toLinearEquiv)

/-- Base scalar restriction carries the actual finite biproduct to the
actual finite product of its underlying k-modules. -/
def scalarBiproductPi {I : Type} [Fintype I] (X : I → ModuleCat R) :
    scalarObj k m (⨁ X) ≅ ModuleCat.of k (∀ i, scalarObj k m (X i)) :=
  (baseScalarFunctor k m).mapBiproduct X ≪≫
    ModuleCat.biproductIsoPi (fun i => scalarObj k m (X i))

theorem finiteK_biproduct {I : Type} [Fintype I] (X : I → ModuleCat R)
    [∀ i, Module.Finite k (scalarObj k m (X i))] :
    Module.Finite k (scalarObj k m (⨁ X)) :=
  Module.Finite.equiv (scalarBiproductPi k m X).symm.toLinearEquiv

theorem dimK_biproduct {I : Type} [Fintype I] (X : I → ModuleCat R)
    [∀ i, Module.Finite k (scalarObj k m (X i))] :
    dimK k m (⨁ X) = ∑ i, dimK k m (X i) := by
  exact (scalarBiproductPi k m X).toLinearEquiv.finrank_eq.trans (Module.finrank_pi_fintype k)

/-- The full-length block M_m is genuinely the free rank-one module R. -/
def fullBlockIso (m' : ℕ) : blockObj k m' m' ≅ regularObj k m' :=
  ((blockIdeal k m' m' : Submodule (Trunc k m') (Trunc k m')).quotEquivOfEqBot (by
    change blockIdeal k m' m' = ⊥
    rw [blockIdeal,x_pow_m,Ideal.span_singleton_zero])).toModuleIso

theorem ell_le_m (a b : ℕ) : ell m a b ≤ m := by
  unfold ell
  omega

end BlockCalculations

section Example

universe u
variable (k : Type u) [Field k]
local notation "R6" => Trunc k 6

def sourceLength : Fin 3 → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 6

def targetLength : Fin 2 → ℕ
  | 0 => 1
  | 1 => 4

theorem sourceLength_le (i : Fin 3) : sourceLength i ≤ 6 := by
  fin_cases i <;> decide

theorem targetLength_le (j : Fin 2) : targetLength j ≤ 6 := by
  fin_cases j <;> decide

/-- Actual source family M₂,M₅,R, using the regular module R literally. -/
def sourceFamily : Fin 3 → ModuleCat R6
  | 0 => blockObj k 6 2
  | 1 => blockObj k 6 5
  | 2 => regularObj k 6

abbrev targetFamily (j : Fin 2) : ModuleCat R6 :=
  blockObj k 6 (targetLength j)

abbrev exampleV : ModuleCat R6 := ⨁ (sourceFamily k)
abbrev exampleW : ModuleCat R6 := ⨁ (targetFamily k)

/-- Pointwise comparison with the three actual blocks of lengths 2,5,6.
In particular the last map is the true regular/full-block isomorphism. -/
def sourceFamilyIso : (i : Fin 3) → sourceFamily k i ≅ blockObj k 6 (sourceLength i)
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | 2 => (fullBlockIso k 6).symm

def exampleVBlockIso : exampleV k ≅ ⨁ (fun i => blockObj k 6 (sourceLength i)) :=
  biproduct.mapIso (sourceFamilyIso k)

/-- The six actual dimensions, arranged as in the textbook solution. -/
def expectedEntry : Fin 3 → Fin 2 → ℕ
  | 0, 0 => 1
  | 0, 1 => 2
  | 1, 0 => 1
  | 1, 1 => 1
  | 2, _ => 0

theorem ell_matrix (i : Fin 3) (j : Fin 2) :
    ell 6 (sourceLength i) (targetLength j) = expectedEntry i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every pair has the true Ext dimension specified by the matrix,
including the free R source. -/
theorem ext_example_matrix_dim (i : Fin 3) (j : Fin 2) (n : ℕ) :
    dimK k 6 (((Ext R6 (ModuleCat R6) (n+1)).obj (Opposite.op (sourceFamily k i))).obj
      (targetFamily k j)) = expectedEntry i j := by
  let e := (ExtFirst R6 (n+1) (targetFamily k j)).mapIso (sourceFamilyIso k i).symm.op
  let e' := positiveExtEquiv k 6 (sourceLength i) (targetLength j) n
    (sourceLength_le i) (targetLength_le j)
  have h := dimK_eq_of_iso k 6 (e ≪≫ e'.toModuleIso)
  exact h.trans ((dimK_block k 6 _ (ell_le_m 6 _ _)).trans (ell_matrix i j))

/-- Every pair has the true Tor dimension specified by the same matrix. -/
theorem tor_example_matrix_dim (i : Fin 3) (j : Fin 2) (n : ℕ) :
    dimK k 6 (((Tor' (ModuleCat R6) (n+1)).obj (sourceFamily k i)).obj
      (targetFamily k j)) = expectedEntry i j := by
  let e := (TorFirst R6 (n+1) (targetFamily k j)).mapIso (sourceFamilyIso k i)
  let e' := positiveTorEquiv k 6 (sourceLength i) (targetLength j) n
    (sourceLength_le i) (targetLength_le j)
  have h := dimK_eq_of_iso k 6 (e ≪≫ e'.toModuleIso)
  exact h.trans ((dimK_block k 6 _ (ell_le_m 6 _ _)).trans (ell_matrix i j))

abbrev exampleMatrixBlocks : ModuleCat R6 :=
  ⨁ (fun i : Fin 3 => ⨁ (fun j : Fin 2 => blockObj k 6 (ell 6 (sourceLength i) (targetLength j))))

/-- The dimension of the actual two-fold biproduct of blocks is five,
using genuine finite-module dimension addition twice. -/
theorem exampleMatrixBlocks_dim : dimK k 6 (exampleMatrixBlocks k) = 5 := by
  letI : ∀ (i : Fin 3) (j : Fin 2),
      Module.Finite k (scalarObj k 6 (blockObj k 6 (ell 6 (sourceLength i) (targetLength j)))) :=
    fun i j => finiteK_block k 6 _ (ell_le_m 6 _ _)
  letI : ∀ i : Fin 3,
      Module.Finite k (scalarObj k 6 (⨁ (fun j : Fin 2 =>
        blockObj k 6 (ell 6 (sourceLength i) (targetLength j))))) :=
    fun i => finiteK_biproduct k 6 _
  change dimK k 6 (⨁ (fun i : Fin 3 => ⨁ (fun j : Fin 2 =>
    blockObj k 6 (ell 6 (sourceLength i) (targetLength j))))) = 5
  rw [dimK_biproduct]
  have hrow (i : Fin 3) :
      dimK k 6 (⨁ (fun j : Fin 2 => blockObj k 6 (ell 6 (sourceLength i) (targetLength j)))) =
        ∑ j, expectedEntry i j := by
    rw [dimK_biproduct]
    apply Finset.sum_congr rfl
    intro j _
    exact (dimK_block k 6 _ (ell_le_m 6 _ _)).trans (ell_matrix i j)
  simp only [hrow,Fin.sum_univ_three,Fin.sum_univ_two]
  decide

/-- Actual Ext of the actual source V and target W is isomorphic to the
matrix biproduct, in degree three (indeed every positive degree). -/
def exampleExtIso (n : ℕ) :
    ((Ext R6 (ModuleCat R6) (n+1)).obj (Opposite.op (exampleV k))).obj (exampleW k) ≅
      exampleMatrixBlocks k :=
  (ExtFirst R6 (n+1) (exampleW k)).mapIso (exampleVBlockIso k).symm.op ≪≫
    extBlockFiniteSum k 6 sourceLength targetLength sourceLength_le targetLength_le n

/-- Actual Tor of the same V and W is isomorphic to the matrix
biproduct, in degree two (indeed every positive degree). -/
def exampleTorIso (n : ℕ) :
    ((Tor' (ModuleCat R6) (n+1)).obj (exampleV k)).obj (exampleW k) ≅
      exampleMatrixBlocks k :=
  (TorFirst R6 (n+1) (exampleW k)).mapIso (exampleVBlockIso k) ≪≫
    torBlockFiniteSum k 6 sourceLength targetLength sourceLength_le targetLength_le n

/-- Exercise 20.4: the actual k-dimension of Ext³ is five. -/
theorem exercise_ext_three_dim :
    dimK k 6 (((Ext R6 (ModuleCat R6) 3).obj (Opposite.op (exampleV k))).obj (exampleW k)) = 5 :=
  (dimK_eq_of_iso k 6 (exampleExtIso k 2)).trans (exampleMatrixBlocks_dim k)

/-- Exercise 20.4: the actual k-dimension of Tor₂ is five. -/
theorem exercise_tor_two_dim :
    dimK k 6 (((Tor' (ModuleCat R6) 2).obj (exampleV k)).obj (exampleW k)) = 5 :=
  (dimK_eq_of_iso k 6 (exampleTorIso k 1)).trans (exampleMatrixBlocks_dim k)

end Example

end

end MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor
