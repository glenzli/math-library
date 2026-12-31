import MathLibrary.SheafTheory.ModuleSheafTensor
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! # The stalk of a presheaf of modules over the stalk ring -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} (R : X.Presheaf CommRingCat.{u})

private abbrev forgetCoefficients := R ⋙ forget₂ CommRingCat.{u} RingCat.{u}

private abbrev moduleUnderlying (M : PresheafOfModules.{u} (forgetCoefficients R)) :
    X.Presheaf AddCommGrpCat.{u} :=
  M.presheaf

variable (M : PresheafOfModules.{u} (forgetCoefficients R)) (x : X)

local instance moduleSectionModule (V : (Opens X)ᵒᵖ) :
    Module (R.obj V) ((moduleUnderlying R M).obj V) :=
  (M.obj V).isModule

private structure ScalarGermRepresentatives (a : R.stalk x) (m : (moduleUnderlying R M).stalk x) where
  neighborhood : Opens X
  mem : x ∈ neighborhood
  localScalar : R.obj (op neighborhood)
  localVector : (moduleUnderlying R M).obj (op neighborhood)
  scalar_germ : R.germ neighborhood x mem localScalar = a
  vector_germ : (moduleUnderlying R M).germ neighborhood x mem localVector = m

private theorem scalarGermRepresentatives_nonempty (a : R.stalk x) (m : (moduleUnderlying R M).stalk x) :
    Nonempty (ScalarGermRepresentatives R M x a m) := by
  obtain ⟨U, hxU, a', ha⟩ := R.germ_exist x a
  obtain ⟨V, hxV, m', hm⟩ := (moduleUnderlying R M).germ_exist x m
  let i := Opens.infLELeft U V
  let j := Opens.infLERight U V
  exact ⟨⟨U ⊓ V, ⟨hxU, hxV⟩, R.map i.op a', (moduleUnderlying R M).map j.op m',
    (R.germ_res_apply i x ⟨hxU, hxV⟩ a').trans ha,
    ((moduleUnderlying R M).germ_res_apply j x ⟨hxU, hxV⟩ m').trans hm⟩⟩

private def scalarGermRepresentatives (a : R.stalk x) (m : (moduleUnderlying R M).stalk x) :
    ScalarGermRepresentatives R M x a m :=
  Classical.choice (scalarGermRepresentatives_nonempty R M x a m)

private def stalkScalar (a : R.stalk x) (m : (moduleUnderlying R M).stalk x) : (moduleUnderlying R M).stalk x :=
  let p := scalarGermRepresentatives R M x a m
  (moduleUnderlying R M).germ p.neighborhood x p.mem (p.localScalar • p.localVector)

private theorem moduleSection_res_smul {U V : Opens X} (i : U ⟶ V)
    (a : R.obj (op V)) (m : (moduleUnderlying R M).obj (op V)) :
    (moduleUnderlying R M).map i.op (a • m) = R.map i.op a • (moduleUnderlying R M).map i.op m :=
  M.map_smul i.op a m

private theorem refine_res_eq {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
    (P : X.Presheaf C) {U V W : Opens X} {s : ToType (P.obj (op U))}
    {t : ToType (P.obj (op V))} (i : W ⟶ U) (j : W ⟶ V)
    (h : P.map i.op s = P.map j.op t) {T : Opens X} (k : T ⟶ W)
    (i' : T ⟶ U) (j' : T ⟶ V) :
    P.map i'.op s = P.map j'.op t := by
  rw [Subsingleton.elim i' (k ≫ i), Subsingleton.elim j' (k ≫ j), op_comp, op_comp,
    P.map_comp, P.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h]

private theorem stalkScalar_germ {V : Opens X} (hx : x ∈ V)
    (a : R.obj (op V)) (m : (moduleUnderlying R M).obj (op V)) :
    stalkScalar R M x (R.germ V x hx a) ((moduleUnderlying R M).germ V x hx m) =
      (moduleUnderlying R M).germ V x hx (a • m) := by
  let p := scalarGermRepresentatives R M x (R.germ V x hx a) ((moduleUnderlying R M).germ V x hx m)
  obtain ⟨S, hxS, i, j, ha⟩ :=
    R.germ_eq x p.mem hx p.localScalar a p.scalar_germ
  obtain ⟨T, hxT, k, l, hm⟩ :=
    (moduleUnderlying R M).germ_eq x p.mem hx p.localVector m p.vector_germ
  let W := S ⊓ T
  let i' : W ⟶ p.neighborhood := Opens.infLELeft S T ≫ i
  let j' : W ⟶ V := Opens.infLELeft S T ≫ j
  have hA := refine_res_eq R i j ha (Opens.infLELeft S T) i' j'
  have hM := refine_res_eq (moduleUnderlying R M) k l hm (Opens.infLERight S T) i' j'
  apply (moduleUnderlying R M).germ_ext W ⟨hxS, hxT⟩ i' j'
  rw [moduleSection_res_smul, moduleSection_res_smul, hA, hM]

private theorem simultaneous_scalar_vector_germs (a b : R.stalk x) (m n : (moduleUnderlying R M).stalk x) :
    ∃ (W : Opens X) (hx : x ∈ W) (a' b' : R.obj (op W)) (m' n' : (moduleUnderlying R M).obj (op W)),
      R.germ W x hx a' = a ∧ R.germ W x hx b' = b ∧
        (moduleUnderlying R M).germ W x hx m' = m ∧ (moduleUnderlying R M).germ W x hx n' = n := by
  let p := scalarGermRepresentatives R M x a m
  let q := scalarGermRepresentatives R M x b n
  let W := p.neighborhood ⊓ q.neighborhood
  let i := Opens.infLELeft p.neighborhood q.neighborhood
  let j := Opens.infLERight p.neighborhood q.neighborhood
  have hx : x ∈ W := ⟨p.mem, q.mem⟩
  exact ⟨W, hx, R.map i.op p.localScalar, R.map j.op q.localScalar,
    (moduleUnderlying R M).map i.op p.localVector, (moduleUnderlying R M).map j.op q.localVector,
    (R.germ_res_apply i x hx p.localScalar).trans p.scalar_germ,
    (R.germ_res_apply j x hx q.localScalar).trans q.scalar_germ,
    ((moduleUnderlying R M).germ_res_apply i x hx p.localVector).trans p.vector_germ,
    ((moduleUnderlying R M).germ_res_apply j x hx q.localVector).trans q.vector_germ⟩

/-- The stalk of the underlying abelian-group presheaf is a module over the coefficient
stalk. The scalar action is induced by scalar multiplication on a common neighborhood.

Math Workspace anchor: h-62b443405f536049 -/
@[reducible]
def moduleStalkModule : Module (R.stalk x) ((moduleUnderlying R M).stalk x) where
  smul := stalkScalar R M x
  one_smul m := by
    obtain ⟨W, hx, m', rfl⟩ := (moduleUnderlying R M).germ_exist x m
    change stalkScalar R M x 1 ((moduleUnderlying R M).germ W x hx m') = (moduleUnderlying R M).germ W x hx m'
    rw [← map_one (R.germ W x hx).hom, stalkScalar_germ, one_smul]
  mul_smul a b m := by
    obtain ⟨W, hx, a', b', m', _, rfl, rfl, rfl, _⟩ :=
      simultaneous_scalar_vector_germs R M x a b m m
    change stalkScalar R M x (R.germ W x hx a' * R.germ W x hx b')
        ((moduleUnderlying R M).germ W x hx m') =
      stalkScalar R M x (R.germ W x hx a')
        (stalkScalar R M x (R.germ W x hx b') ((moduleUnderlying R M).germ W x hx m'))
    rw [← map_mul (R.germ W x hx).hom, stalkScalar_germ, stalkScalar_germ, stalkScalar_germ, mul_smul]
  smul_zero a := by
    obtain ⟨W, hx, a', rfl⟩ := R.germ_exist x a
    change stalkScalar R M x (R.germ W x hx a') 0 = 0
    rw [← map_zero ((moduleUnderlying R M).germ W x hx).hom, stalkScalar_germ, smul_zero]
  smul_add a m n := by
    obtain ⟨W, hx, a', _, m', n', rfl, _, rfl, rfl⟩ :=
      simultaneous_scalar_vector_germs R M x a a m n
    change stalkScalar R M x (R.germ W x hx a')
        ((moduleUnderlying R M).germ W x hx m' + (moduleUnderlying R M).germ W x hx n') =
      stalkScalar R M x (R.germ W x hx a') ((moduleUnderlying R M).germ W x hx m') +
        stalkScalar R M x (R.germ W x hx a') ((moduleUnderlying R M).germ W x hx n')
    rw [← map_add ((moduleUnderlying R M).germ W x hx).hom, stalkScalar_germ, stalkScalar_germ,
      stalkScalar_germ, smul_add, map_add]
  add_smul a b m := by
    obtain ⟨W, hx, a', b', m', _, rfl, rfl, rfl, _⟩ :=
      simultaneous_scalar_vector_germs R M x a b m m
    change stalkScalar R M x (R.germ W x hx a' + R.germ W x hx b') ((moduleUnderlying R M).germ W x hx m') =
      stalkScalar R M x (R.germ W x hx a') ((moduleUnderlying R M).germ W x hx m') +
        stalkScalar R M x (R.germ W x hx b') ((moduleUnderlying R M).germ W x hx m')
    rw [← map_add (R.germ W x hx).hom, stalkScalar_germ, stalkScalar_germ, stalkScalar_germ,
      add_smul, map_add]
  zero_smul m := by
    obtain ⟨W, hx, m', rfl⟩ := (moduleUnderlying R M).germ_exist x m
    change stalkScalar R M x 0 ((moduleUnderlying R M).germ W x hx m') = 0
    rw [← map_zero (R.germ W x hx).hom, stalkScalar_germ, zero_smul, map_zero]

attribute [local instance] moduleStalkModule

/-- The stalk action sends a pair of germs with a common neighborhood to the germ
of their sectionwise scalar product.

Math Workspace anchor: h-62b443405f536049 -/
theorem moduleStalk_germ_smul {V : Opens X} (hx : x ∈ V)
    (a : R.obj (op V)) (m : (moduleUnderlying R M).obj (op V)) :
    R.germ V x hx a • (moduleUnderlying R M).germ V x hx m = (moduleUnderlying R M).germ V x hx (a • m) :=
  stalkScalar_germ R M x hx a m

/-- Stalks of module presheaves form a functor to modules over the coefficient stalk ring.

Math Workspace anchor: h-62b443405f536049 -/
def modulePresheafStalkFunctor : PresheafOfModules.{u} (forgetCoefficients R) ⥤ ModuleCat (R.stalk x) where
  obj M := ModuleCat.of (R.stalk x) ((moduleUnderlying R M).stalk x)
  map {M N} f := ModuleCat.ofHom
    { toFun := (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf (forgetCoefficients R)).map f)
      map_add' := map_add _
      map_smul' := by
        intro a m
        obtain ⟨W, hx, a', _, m', _, rfl, _, rfl, _⟩ :=
          simultaneous_scalar_vector_germs R M x a a m m
        let φ : moduleUnderlying R M ⟶ moduleUnderlying R N :=
          (PresheafOfModules.toPresheaf (forgetCoefficients R)).map f
        change (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ
            (stalkScalar R M x (R.germ W x hx a') ((moduleUnderlying R M).germ W x hx m')) =
          stalkScalar R N x (R.germ W x hx a') ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ
            ((moduleUnderlying R M).germ W x hx m'))
        have h₁ := Presheaf.stalkFunctor_map_germ_apply W x hx φ (a' • m')
        have h₂ := Presheaf.stalkFunctor_map_germ_apply W x hx φ m'
        rw [stalkScalar_germ, h₁, h₂, stalkScalar_germ]
        let fW : (moduleUnderlying R M).obj (op W) →ₗ[R.obj (op W)]
            (moduleUnderlying R N).obj (op W) := (f.app (op W)).hom
        exact congrArg ((moduleUnderlying R N).germ W x hx) (map_smul fW a' m') }
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    let T := PresheafOfModules.toPresheaf (forgetCoefficients R) ⋙
      Presheaf.stalkFunctor AddCommGrpCat.{u} x
    change T.map (𝟙 M) s = s
    rw [T.map_id M]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    let T := PresheafOfModules.toPresheaf (forgetCoefficients R) ⋙
      Presheaf.stalkFunctor AddCommGrpCat.{u} x
    change T.map (f ≫ g) s = T.map g (T.map f s)
    rw [T.map_comp, ConcreteCategory.comp_apply]

/-- The stalk functor for module sheaves takes values in modules over the structure
ring stalk.

Math Workspace anchor: h-62b443405f536049 -/
def moduleSheafStalkFunctor (S : X.Sheaf CommRingCat.{u}) (x : X) :
    SheafOfModules.{u} (moduleCoefficientRingSheaf S) ⥤ ModuleCat (S.presheaf.stalk x) :=
  SheafOfModules.forget _ ⋙ modulePresheafStalkFunctor S.presheaf x

/-- Forgetting the stalk module structure gives the stalk of the underlying abelian-group sheaf.

Math Workspace anchor: h-62b443405f536049 -/
def moduleSheafStalkUnderlyingIso (S : X.Sheaf CommRingCat.{u}) (x : X) :
    moduleSheafStalkFunctor S x ⋙ forget₂ (ModuleCat (S.presheaf.stalk x)) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf (moduleCoefficientRingSheaf S) ⋙
        TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
  Iso.refl _

end

end MathLibrary.SheafTheory
