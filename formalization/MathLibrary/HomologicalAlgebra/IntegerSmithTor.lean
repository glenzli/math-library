import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# Tor and the tensor product of the integral Smith presentation

The same two-term free resolution supplies the kernel, cokernel, and both representatives
of the connecting map with the coefficient sequence for multiplication by six.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory MathLibrary.HomologicalAlgebra
open scoped Matrix TensorProduct

namespace MathLibrary.HomologicalAlgebra.IntegerSmithTor

variable {B : Type*} [AddCommGroup B]

private abbrev first : B × B →ₗ[ℤ] B := LinearMap.fst ℤ B B
private abbrev second : B × B →ₗ[ℤ] B := LinearMap.snd ℤ B B

def A (B : Type*) [AddCommGroup B] : B × B →ₗ[ℤ] B × B :=
  LinearMap.prod ((2 : ℤ) • first + (4 : ℤ) • second)
    ((4 : ℤ) • first + (2 : ℤ) • second)

def U (B : Type*) [AddCommGroup B] : B × B →ₗ[ℤ] B × B :=
  first.prod ((2 : ℤ) • first - second)

def V (B : Type*) [AddCommGroup B] : B × B →ₗ[ℤ] B × B :=
  LinearMap.prod (first - (2 : ℤ) • second) second

def Vinv (B : Type*) [AddCommGroup B] : B × B →ₗ[ℤ] B × B :=
  LinearMap.prod (first + (2 : ℤ) • second) second

def D (B : Type*) [AddCommGroup B] : B × B →ₗ[ℤ] B × B :=
  LinearMap.prod ((2 : ℤ) • first) ((6 : ℤ) • second)

theorem U_squared : (U B).comp (U B) = LinearMap.id := by
  ext x <;> simp [U]

theorem V_Vinv : (V B).comp (Vinv B) = LinearMap.id := by
  ext x <;> simp [V, Vinv]

theorem Vinv_V : (Vinv B).comp (V B) = LinearMap.id := by
  ext x <;> simp [V, Vinv]

theorem smith : (U B).comp ((A B).comp (V B)) = D B := by
  ext x <;> simp [U, A, V, D] <;> abel

private def matrixU : (B × B) ≃ₗ[ℤ] B × B := LinearEquiv.ofLinear _ _ U_squared U_squared
private def matrixV : (B × B) ≃ₗ[ℤ] B × B := LinearEquiv.ofLinear _ _ V_Vinv Vinv_V

private theorem A_injective : Function.Injective (A ℤ) := by
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
  have h₁ : 2 * x₁ + 4 * x₂ = 2 * y₁ + 4 * y₂ := by
    simpa [A, zsmul_eq_mul] using congrArg Prod.fst h
  have h₂ : 4 * x₁ + 2 * x₂ = 4 * y₁ + 2 * y₂ := by
    simpa [A, zsmul_eq_mul] using congrArg Prod.snd h
  exact Prod.ext (by omega) (by omega)

def presented : ModuleCat ℤ := ModuleCat.of ℤ ((ℤ × ℤ) ⧸ (A ℤ).range)

def sequence : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (A ℤ)) (ModuleCat.ofHom (A ℤ).range.mkQ) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x))

theorem sequence_shortExact : sequence.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ p : ℤ × ℤ, (A ℤ).range.mkQ p = 0 ↔ ∃ q, (A ℤ) q = p
    intro p
    exact Submodule.Quotient.mk_eq_zero _
  · rw [ModuleCat.mono_iff_injective]
    exact A_injective
  · rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _

noncomputable def projectiveResolution : ProjectiveResolution presented := by
  letI : Projective sequence.X₁ := by
    change Projective (ModuleCat.of ℤ (ℤ × ℤ))
    infer_instance
  letI : Projective sequence.X₂ := by
    change Projective (ModuleCat.of ℤ (ℤ × ℤ))
    infer_instance
  exact twoTermProjectiveResolution sequence sequence_shortExact

noncomputable def tensorCoordinatesAdd (B : ModuleCat ℤ) :
    ((ℤ × ℤ) ⊗[ℤ] B) ≃+ B × B :=
  (TensorProduct.prodLeft ℤ ℤ ℤ ℤ B).toAddEquiv.trans
    ((TensorProduct.lid ℤ B).toAddEquiv.prodCongr (TensorProduct.lid ℤ B).toAddEquiv)

noncomputable def tensorCoordinates (B : ModuleCat ℤ) :
    ((ℤ × ℤ) ⊗[ℤ] B) ≃ₗ[ℤ] B × B :=
  (tensorCoordinatesAdd B).toIntLinearEquiv

@[simp] theorem tensorCoordinates_tmul (B : ModuleCat ℤ) (x y : ℤ) (b : B) :
    tensorCoordinates B ((x, y) ⊗ₜ[ℤ] b) = (x • b, y • b) := by
  rw [tensorCoordinates, AddEquiv.coe_toIntLinearEquiv, tensorCoordinatesAdd, AddEquiv.trans_apply]
  have h : (TensorProduct.prodLeft ℤ ℤ ℤ ℤ B).toAddEquiv ((x, y) ⊗ₜ[ℤ] b) =
      (x ⊗ₜ[ℤ] b, y ⊗ₜ[ℤ] b) :=
    TensorProduct.prodLeft_tmul ℤ ℤ ℤ ℤ B x y b
  rw [h]
  change ((TensorProduct.lid ℤ B) (x ⊗ₜ[ℤ] b), (TensorProduct.lid ℤ B) (y ⊗ₜ[ℤ] b)) = _
  simp
  constructor <;> first
    | rfl
    | apply int_smul_eq_zsmul

theorem tensorDifferential (B : ModuleCat ℤ) :
    (tensorCoordinates B).toLinearMap.comp ((tensorRight B).map sequence.f).hom =
      (A B).comp (tensorCoordinates B).toLinearMap := by
  let u : ((ℤ × ℤ) ⊗[ℤ] B) →ₗ[ℤ] B × B :=
    (tensorCoordinates B).toLinearMap.comp ((tensorRight B).map sequence.f).hom
  let v : ((ℤ × ℤ) ⊗[ℤ] B) →ₗ[ℤ] B × B :=
    (A B).comp (tensorCoordinates B).toLinearMap
  change u = v
  apply LinearMap.ext
  intro q
  induction q using TensorProduct.induction_on with
  | zero => rw [u.map_zero, v.map_zero]
  | tmul q b =>
      obtain ⟨x, y⟩ := q
      change tensorCoordinates B ((A ℤ) (x, y) ⊗ₜ[ℤ] b) =
        A B (tensorCoordinates B ((x, y) ⊗ₜ[ℤ] b))
      rw [tensorCoordinates_tmul B x y b]
      change tensorCoordinates B
        (((2 : ℤ) • x + (4 : ℤ) • y, (4 : ℤ) • x + (2 : ℤ) • y) ⊗ₜ[ℤ] b) =
        ((2 : ℤ) • (x • b) + (4 : ℤ) • (y • b),
          (4 : ℤ) • (x • b) + (2 : ℤ) • (y • b))
      rw [tensorCoordinates_tmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      simp only [add_zsmul, mul_zsmul]
      rfl
  | add x y hx hy => rw [u.map_add, v.map_add, hx, hy]

noncomputable def tensorCoordinatesIso (B : ModuleCat ℤ) :
    (tensorRight B).obj sequence.X₁ ≅ ModuleCat.of ℤ (B × B) :=
  (tensorCoordinates B).toModuleIso

theorem tensorDifferential_comm (B : ModuleCat ℤ) :
    (tensorRight B).map sequence.f ≫ (tensorCoordinatesIso B).hom =
      (tensorCoordinatesIso B).hom ≫ ModuleCat.ofHom (A B) :=
  ModuleCat.hom_ext (tensorDifferential B)

noncomputable def actualTorOldKernel (B : ModuleCat ℤ) :
    ((Tor' (ModuleCat ℤ) 1).obj presented).obj B ≅ ModuleCat.of ℤ (A B).ker := by
  letI : Projective sequence.X₁ := by
    change Projective (ModuleCat.of ℤ (ℤ × ℤ))
    infer_instance
  letI : Projective sequence.X₂ := by
    change Projective (ModuleCat.of ℤ (ℤ × ℤ))
    infer_instance
  exact leftDerived_one_of_twoTerm (tensorRight B) sequence sequence_shortExact ≪≫
    kernel.mapIso _ _ (tensorCoordinatesIso B) (tensorCoordinatesIso B) (tensorDifferential_comm B) ≪≫
    ModuleCat.kernelIsoKer _

noncomputable def actualTensorOldCokernel (B : ModuleCat ℤ) :
    (tensorRight B).obj presented ≅ ModuleCat.of ℤ ((B × B) ⧸ (A B).range) := by
  let F := tensorRight B
  letI : F.IsLeftAdjoint := Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight B)
  let hC := sequence_shortExact.gIsCokernel
  let hF := CokernelCofork.mapIsColimit _ hC F
  let E : F.obj sequence.X₃ ≅ cokernel (F.map sequence.f) :=
    IsColimit.coconePointUniqueUpToIso hF (colimit.isColimit _)
  exact E ≪≫ cokernel.mapIso _ _ (tensorCoordinatesIso B) (tensorCoordinatesIso B)
    (tensorDifferential_comm B) ≪≫ ModuleCat.cokernelIsoRangeQuotient _

private theorem smithSquare : (U B).comp (A B) = (D B).comp (Vinv B) := by
  apply LinearMap.ext
  intro x
  have hi := DFunLike.congr_fun (V_Vinv (B := B)) x
  change V B (Vinv B x) = x at hi
  simpa only [LinearMap.comp_apply, hi] using DFunLike.congr_fun (smith (B := B)) (Vinv B x)

private theorem U_maps_range :
    (A B).range.map (U B) = (D B).range := by
  rw [← LinearMap.range_comp, smithSquare]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.2 (matrixV (B := B)).symm.surjective

private noncomputable def smithQuotientEquiv (B : Type*) [AddCommGroup B] :
    ((B × B) ⧸ (A B).range) ≃ₗ[ℤ] ((B × B) ⧸ (D B).range) :=
  Submodule.Quotient.equiv _ _ (matrixU (B := B)) U_maps_range

private noncomputable def smithKernelEquiv (B : Type*) [AddCommGroup B] :
    (A B).ker ≃+ (D B).ker where
  toFun x := ⟨Vinv B x.val, by
    change D B (Vinv B x.val) = 0
    have h : U B (A B x.val) = D B (Vinv B x.val) :=
      DFunLike.congr_fun (smithSquare (B := B)) x.val
    exact h.symm.trans ((congrArg (U B) x.property).trans (map_zero _))⟩
  invFun y := ⟨V B y.val, by
    apply (matrixU (B := B)).injective
    change U B (A B (V B y.val)) = U B 0
    have h : U B (A B (V B y.val)) = D B y.val := DFunLike.congr_fun (smith (B := B)) y.val
    exact h.trans (y.property.trans (map_zero _).symm)⟩
  left_inv x := Subtype.ext (DFunLike.congr_fun (V_Vinv (B := B)) x.val)
  right_inv x := Subtype.ext (DFunLike.congr_fun (Vinv_V (B := B)) x.val)
  map_add' x y := Subtype.ext (map_add (Vinv B) x.val y.val)

private abbrev scalarLinear (B : Type*) [AddCommGroup B] (n : ℤ) : B →ₗ[ℤ] B :=
  n • LinearMap.id

private abbrev scalarKernel (B : Type*) [AddCommGroup B] (n : ℤ) : AddSubgroup B :=
  (scalarLinear B n).ker.toAddSubgroup

private def diagonalKernelEquiv (B : Type*) [AddCommGroup B] :
    (D B).ker ≃+ (scalarKernel B 2 × scalarKernel B 6) where
  toFun x := (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2, congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1, x.2), Prod.ext x.1.property x.2.property⟩
  left_inv x := Subtype.ext (Prod.eta _)
  right_inv x := by
    rcases x with ⟨x, y⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := rfl

noncomputable def actualTorSmith (B : ModuleCat ℤ) :
    ((Tor' (ModuleCat ℤ) 1).obj presented).obj B ≃+
      (scalarKernel B 2 × scalarKernel B 6) :=
  (actualTorOldKernel B).toLinearEquiv.toAddEquiv.trans
    ((smithKernelEquiv B).trans (diagonalKernelEquiv B))

private abbrev scalarQuotient (B : Type*) [AddCommGroup B] (n : ℤ) :=
  B ⧸ (scalarLinear B n).range

private def diagonalQuotientMap (B : Type*) [AddCommGroup B] :
    B × B →ₗ[ℤ] scalarQuotient B 2 × scalarQuotient B 6 :=
  (((scalarLinear B 2).range.mkQ).comp first).prod
    (((scalarLinear B 6).range.mkQ).comp second)

private theorem diagonalQuotientMap_ker (B : Type*) [AddCommGroup B] :
    (D B).range = (diagonalQuotientMap B).ker := by
  ext p
  constructor
  · rintro ⟨q, hq⟩
    subst p
    change (((scalarLinear B 2).range.mkQ) ((scalarLinear B 2) q.1),
      ((scalarLinear B 6).range.mkQ) ((scalarLinear B 6) q.2)) = (0, 0)
    exact Prod.ext
      ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ q.1))
      ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ q.2))
  · intro hp
    change (((scalarLinear B 2).range.mkQ) p.1,
      ((scalarLinear B 6).range.mkQ) p.2) = (0, 0) at hp
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hp)
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hp)
    exact ⟨(x, y), Prod.ext hx hy⟩

private theorem diagonalQuotientMap_surjective (B : Type*) [AddCommGroup B] :
    Function.Surjective (diagonalQuotientMap B) := by
  rintro ⟨x, y⟩
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective ((scalarLinear B 2).range) x
  obtain ⟨q, hq⟩ := Submodule.mkQ_surjective ((scalarLinear B 6).range) y
  exact ⟨(p, q), Prod.ext hp hq⟩

private noncomputable def diagonalQuotientEquiv (B : Type*) [AddCommGroup B] :
    ((B × B) ⧸ (D B).range) ≃ₗ[ℤ] (scalarQuotient B 2 × scalarQuotient B 6) :=
  Submodule.quotEquivOfEq _ _ (diagonalQuotientMap_ker B) ≪≫ₗ
    (diagonalQuotientMap B).quotKerEquivOfSurjective (diagonalQuotientMap_surjective B)

noncomputable def actualTensorSmith (B : ModuleCat ℤ) :
    (tensorRight B).obj presented ≃ₗ[ℤ] (scalarQuotient B 2 × scalarQuotient B 6) :=
  (actualTensorOldCokernel B).toLinearEquiv ≪≫ₗ smithQuotientEquiv B ≪≫ₗ diagonalQuotientEquiv B

private def residue (n : ℕ) : ℤ →ₗ[ℤ] ZMod n :=
  (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap

private theorem residue_ker (n : ℕ) :
    (scalarLinear ℤ n).range = (residue n).ker := by
  ext x
  change (∃ y : ℤ, (n : ℤ) * y = x) ↔ (x : ZMod n) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact exists_congr (fun _ => eq_comm)

private noncomputable def scalarQuotientIntEquiv (n : ℕ) :
    scalarQuotient ℤ n ≃ₗ[ℤ] ZMod n :=
  Submodule.quotEquivOfEq _ _ (residue_ker n) ≪≫ₗ
    (residue n).quotKerEquivOfSurjective ZMod.intCast_surjective

noncomputable def presentedCoordinates : presented ≃ₗ[ℤ] ZMod 2 × ZMod 6 :=
  smithQuotientEquiv ℤ ≪≫ₗ diagonalQuotientEquiv ℤ ≪≫ₗ
    (scalarQuotientIntEquiv 2).prodCongr (scalarQuotientIntEquiv 6)

private abbrev I := ModuleCat.of ℤ ℤ
private abbrev N₆ := ModuleCat.of ℤ (ZMod 6)

noncomputable def coefficientChains : ModuleCat ℤ ⥤ ChainComplex (ModuleCat ℤ) ℕ where
  obj B := ((tensorRight B).mapHomologicalComplex _).obj projectiveResolution.complex
  map f := ((NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat ℤ)).map f) _).app
    projectiveResolution.complex)
  map_id B := by ext i; simp
  map_comp f g := by ext i; simp

instance : coefficientChains.PreservesZeroMorphisms where
  map_zero _ _ := by
    ext i
    simp [coefficientChains]
    rfl

noncomputable abbrev coefficientSequence : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  (cyclicIntegerSequence 6).map coefficientChains

theorem coefficientSequence_shortExact : coefficientSequence.ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  let G := projectiveResolution.complex.X i
  letI : Projective G := projectiveResolution.projective i
  letI : Module.Flat ℤ G := inferInstance
  change ((cyclicIntegerSequence 6).map (tensorLeft G)).ShortExact
  exact (cyclicIntegerSequence_shortExact (m := 6) (by decide)).map_of_exact (tensorLeft G)

private def pointMap {B : ModuleCat ℤ} (b : B) : I ⟶ B :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ B b)

private theorem pointMap_comp {B E : ModuleCat ℤ} (b : B) (f : B ⟶ E) :
    pointMap b ≫ f = pointMap (f.hom b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact f.hom.map_smul r b

private theorem pointMap_zero {B : ModuleCat ℤ} : pointMap (0 : B) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  simp [pointMap]

private noncomputable def rightPoint (v : ℤ × ℤ) : I ⟶ coefficientSequence.X₃.X 1 :=
  pointMap (v ⊗ₜ[ℤ] (1 : ZMod 6))

private noncomputable def middlePoint (v : ℤ × ℤ) : I ⟶ coefficientSequence.X₂.X 1 :=
  pointMap (v ⊗ₜ[ℤ] (1 : ℤ))

private noncomputable def leftPoint (w : ℤ × ℤ) : I ⟶ coefficientSequence.X₁.X 0 :=
  pointMap (w ⊗ₜ[ℤ] (1 : ℤ))

private theorem rightPoint_cycle (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    rightPoint v ≫ coefficientSequence.X₃.d 1 0 = 0 := by
  rw [rightPoint, pointMap_comp]
  have hp : (coefficientSequence.X₃.d 1 0).hom (v ⊗ₜ[ℤ] (1 : ZMod 6)) = 0 := by
    change A ℤ v ⊗ₜ[ℤ] (1 : ZMod 6) = 0
    rw [h, TensorProduct.smul_tmul]
    have hs : (6 : ℤ) • (1 : ZMod 6) = 0 := by decide
    rw [hs, TensorProduct.tmul_zero]
  exact (congrArg pointMap hp).trans pointMap_zero

private theorem middlePoint_lift (v : ℤ × ℤ) :
    middlePoint v ≫ coefficientSequence.g.f 1 = rightPoint v := by
  rw [middlePoint, rightPoint, pointMap_comp]
  rfl

private theorem leftPoint_lift (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    leftPoint w ≫ coefficientSequence.f.f 0 = middlePoint v ≫ coefficientSequence.X₂.d 1 0 := by
  rw [leftPoint, middlePoint, pointMap_comp, pointMap_comp]
  congr 1
  change w ⊗ₜ[ℤ] ((6 : ℤ) • (1 : ℤ)) = A ℤ v ⊗ₜ[ℤ] (1 : ℤ)
  rw [h, TensorProduct.smul_tmul]

noncomputable def relationCycle (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    I ⟶ coefficientSequence.X₃.cycles 1 :=
  coefficientSequence.X₃.liftCycles (rightPoint v) 0
    (ChainComplex.next_nat_succ 0) (rightPoint_cycle v w h)

private noncomputable def boundaryCycle (w : ℤ × ℤ) : I ⟶ coefficientSequence.X₁.cycles 0 :=
  coefficientSequence.X₁.liftCycles (leftPoint w) 0 ChainComplex.next_nat_zero
    (by rw [HomologicalComplex.shape _ _ _ (by decide), comp_zero])

theorem connectingCycles (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    relationCycle v w h ≫ coefficientSequence.X₃.homologyπ 1 ≫
      coefficientSequence_shortExact.δ 1 0 (by decide) =
    boundaryCycle w ≫ coefficientSequence.X₁.homologyπ 0 :=
  coefficientSequence_shortExact.δ_eq 1 0 (by decide) (rightPoint v)
    (rightPoint_cycle v w h) (middlePoint v) (middlePoint_lift v) (leftPoint w)
    (leftPoint_lift v w h) 0 ChainComplex.next_nat_zero

private theorem resolution_π₀ : projectiveResolution.π.f 0 = sequence.g := by
  simp [projectiveResolution, twoTermProjectiveResolution]

noncomputable def coefficientH0Iso :
    coefficientSequence.X₁.homology 0 ≅ presented := by
  let F := tensorRight I
  letI : F.IsLeftAdjoint := Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight I)
  exact (projectiveResolution.isoLeftDerivedObj F 0).symm ≪≫
    F.leftDerivedZeroIsoSelf.app presented ≪≫ ρ_ presented

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientH0Iso_hom :
    coefficientH0Iso.hom = coefficientSequence.X₁.homologyι 0 ≫
      projectiveResolution.fromLeftDerivedZero' (tensorRight I) ≫ (ρ_ presented).hom := by
  change ((projectiveResolution.isoLeftDerivedObj (tensorRight I) 0).inv ≫
    (tensorRight I).fromLeftDerivedZero.app presented ≫ (ρ_ presented).hom) = _
  rw [projectiveResolution.fromLeftDerivedZero_eq (tensorRight I)]
  simp only [assoc, Iso.inv_hom_id_assoc]
  rfl

/-- A cycle with old relation coordinates, transported to the actual degree-one Tor object. -/
noncomputable def relationClass (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    I ⟶ ((Tor' (ModuleCat ℤ) 1).obj presented).obj N₆ :=
  relationCycle v w h ≫ coefficientSequence.X₃.homologyπ 1 ≫
    (projectiveResolution.isoLeftDerivedObj (tensorRight N₆) 1).inv

/-- The degree-one connecting map from the sequence of second tensor factors. -/
noncomputable def matrixConnecting :
    ((Tor' (ModuleCat ℤ) 1).obj presented).obj N₆ ⟶ presented :=
  (projectiveResolution.isoLeftDerivedObj (tensorRight N₆) 1).hom ≫
    coefficientSequence_shortExact.δ 1 0 (by decide) ≫ coefficientH0Iso.hom

set_option backward.isDefEq.respectTransparency false in
/-- Divide the image of an integral lift by six and take its class in the presentation cokernel. -/
theorem matrixConnecting_vector (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    relationClass v w h ≫ matrixConnecting = pointMap (sequence.g.hom w) := by
  unfold relationClass matrixConnecting
  simp only [assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% connectingCycles v w h, coefficientH0Iso_hom]
  simp only [HomologicalComplex.homology_π_ι_assoc, boundaryCycle,
    HomologicalComplex.liftCycles_i_assoc]
  have hp : coefficientSequence.X₁.pOpcycles 0 ≫
      projectiveResolution.fromLeftDerivedZero' (tensorRight I) =
      (tensorRight I).map sequence.g :=
    (ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero' projectiveResolution (tensorRight I)).trans
      (congrArg (tensorRight I).map resolution_π₀)
  rw [reassoc_of% hp, leftPoint, pointMap_comp]
  change pointMap ((ρ_ presented).hom.hom (sequence.g.hom w ⊗ₜ[ℤ] (1 : ℤ))) = _
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul]

private theorem firstLift : A ℤ (3, 0) = (6 : ℤ) • ((1, 2) : ℤ × ℤ) := by decide
private theorem secondLift : A ℤ (-2, 1) = (6 : ℤ) • ((0, -1) : ℤ × ℤ) := by decide

theorem matrixConnecting_first :
    relationClass (3, 0) (1, 2) firstLift ≫ matrixConnecting = pointMap (sequence.g.hom (1, 2)) :=
  matrixConnecting_vector (3, 0) (1, 2) firstLift

theorem matrixConnecting_second :
    relationClass (-2, 1) (0, -1) secondLift ≫ matrixConnecting = pointMap (sequence.g.hom (0, -1)) :=
  matrixConnecting_vector (-2, 1) (0, -1) secondLift

private theorem quotientSmith_mk (B : Type*) [AddCommGroup B] (x : B × B) :
    smithQuotientEquiv B ((A B).range.mkQ x) = (D B).range.mkQ (U B x) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem quotientDiagonal_mk (B : Type*) [AddCommGroup B] (x : B × B) :
    diagonalQuotientEquiv B ((D B).range.mkQ x) =
      ((scalarLinear B 2).range.mkQ x.1, (scalarLinear B 6).range.mkQ x.2) := by
  change diagonalQuotientEquiv B (Submodule.Quotient.mk x) = _
  rw [diagonalQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem integerResidue_mk (n : ℕ) (x : ℤ) :
    scalarQuotientIntEquiv n ((scalarLinear ℤ n).range.mkQ x) = (x : ZMod n) := by
  change scalarQuotientIntEquiv n (Submodule.Quotient.mk x) = _
  rw [scalarQuotientIntEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem presentedCoordinates_mk (x : ℤ × ℤ) :
    presentedCoordinates (sequence.g.hom x) = (((U ℤ x).1 : ZMod 2), ((U ℤ x).2 : ZMod 6)) := by
  let e := (scalarQuotientIntEquiv 2).prodCongr (scalarQuotientIntEquiv 6)
  calc
    _ = e (diagonalQuotientEquiv ℤ (smithQuotientEquiv ℤ ((A ℤ).range.mkQ x))) := rfl
    _ = e (diagonalQuotientEquiv ℤ ((D ℤ).range.mkQ (U ℤ x))) :=
      congrArg (fun q => e (diagonalQuotientEquiv ℤ q)) (quotientSmith_mk ℤ x)
    _ = e ((scalarLinear ℤ 2).range.mkQ (U ℤ x).1, (scalarLinear ℤ 6).range.mkQ (U ℤ x).2) :=
      congrArg e (quotientDiagonal_mk ℤ (U ℤ x))
    _ = _ := by
      change (scalarQuotientIntEquiv 2 ((scalarLinear ℤ (↑(2 : ℕ))).range.mkQ (U ℤ x).1),
        scalarQuotientIntEquiv 6 ((scalarLinear ℤ (↑(6 : ℕ))).range.mkQ (U ℤ x).2)) = _
      exact congrArg₂ Prod.mk (integerResidue_mk 2 (U ℤ x).1) (integerResidue_mk 6 (U ℤ x).2)

theorem matrixConnecting_first_coordinate :
    presentedCoordinates ((relationClass (3, 0) (1, 2) firstLift ≫ matrixConnecting).hom (1 : ℤ)) =
      (1, 0) := by
  rw [matrixConnecting_first]
  change presentedCoordinates ((1 : ℤ) • sequence.g.hom (1, 2)) = _
  rw [one_smul, presentedCoordinates_mk]
  decide

theorem matrixConnecting_second_coordinate :
    presentedCoordinates ((relationClass (-2, 1) (0, -1) secondLift ≫ matrixConnecting).hom (1 : ℤ)) =
      (0, 1) := by
  rw [matrixConnecting_second]
  change presentedCoordinates ((1 : ℤ) • sequence.g.hom (0, -1)) = _
  rw [one_smul, presentedCoordinates_mk]
  decide

def firstOldVector : ZMod 6 × ZMod 6 := (3, 0)

def secondOldVector : ZMod 6 × ZMod 6 := (-2, 1)

theorem oldVectors_are_cycles :
    A (ZMod 6) firstOldVector = 0 ∧ A (ZMod 6) secondOldVector = 0 := by decide

theorem firstOldVector_order : addOrderOf firstOldVector = 2 := by
  rw [addOrderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨by decide, ?_⟩
  intro m hm hm₀
  interval_cases m
  decide

theorem secondOldVector_order : addOrderOf secondOldVector = 6 := by
  rw [addOrderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm₀
  interval_cases m <;> decide

theorem oldVectors_generate_kernel :
    ∀ z : ZMod 6 × ZMod 6, A (ZMod 6) z = 0 →
      ∃ (i : Fin 2) (j : Fin 6), z = i.val • firstOldVector + j.val • secondOldVector := by
  decide

/-- The two basis changes are integral unimodular matrices. -/
theorem smithDeterminants :
    Matrix.det !![(1 : ℤ), 0; 2, -1] = -1 ∧
      Matrix.det !![(1 : ℤ), -2; 0, 1] = 1 := by
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  decide

theorem oldVectors_from_V :
    V (ZMod 6) (3, 0) = firstOldVector ∧ V (ZMod 6) (0, 1) = secondOldVector := by decide

set_option backward.isDefEq.respectTransparency false in
/-- The class belongs to the actual Tor object via the displayed cycle in the fixed resolution. -/
theorem relationClass_rep (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    relationClass v w h ≫ (projectiveResolution.isoLeftDerivedObj (tensorRight N₆) 1).hom =
      relationCycle v w h ≫ coefficientSequence.X₃.homologyπ 1 := by
  simp only [relationClass, assoc, Iso.inv_hom_id, comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The class uses the reduction of the lift in the original relation coordinates. -/
theorem relationCycle_old_coordinate (v w : ℤ × ℤ) (h : A ℤ v = (6 : ℤ) • w) :
    tensorCoordinates N₆
      ((relationCycle v w h ≫ coefficientSequence.X₃.iCycles 1).hom (1 : ℤ)) =
      ((v.1 : ZMod 6), (v.2 : ZMod 6)) := by
  rw [relationCycle, HomologicalComplex.liftCycles_i]
  change tensorCoordinates N₆ ((1 : ℤ) • (v ⊗ₜ[ℤ] (1 : ZMod 6))) = _
  rw [one_smul]
  obtain ⟨x, y⟩ := v
  rw [tensorCoordinates_tmul]
  change (x • (1 : ZMod 6), y • (1 : ZMod 6)) = ((x : ZMod 6), (y : ZMod 6))
  have hx : x • (1 : ZMod 6) = (x : ZMod 6) := by rw [zsmul_eq_mul, mul_one]
  have hy : y • (1 : ZMod 6) = (y : ZMod 6) := by rw [zsmul_eq_mul, mul_one]
  exact congrArg₂ Prod.mk hx hy

end MathLibrary.HomologicalAlgebra.IntegerSmithTor
