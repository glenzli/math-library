import MathLibrary.SheafTheory.ModuleStalks

/-! # Taking a stalk commutes with the pointwise tensor of module presheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace
open scoped MonoidalCategory TensorProduct

universe u

noncomputable section

variable {X : TopCat.{u}} (R : X.Presheaf CommRingCat.{u})

private abbrev coefficients := R ⋙ forget₂ CommRingCat.{u} RingCat.{u}

private abbrev additivePresheaf (M : PresheafOfModules.{u} (coefficients R)) :
    X.Presheaf AddCommGrpCat.{u} := M.presheaf

variable (M N : PresheafOfModules.{u} (coefficients R)) (x : X)

private abbrev tensorPresheaf := PresheafOfModules.Monoidal.tensorObj (R := R) M N
private abbrev tensorAdditive := additivePresheaf R (tensorPresheaf R M N)

attribute [local instance] moduleStalkModule

local instance sectionModule (P : PresheafOfModules.{u} (coefficients R)) (V : (Opens X)ᵒᵖ) :
    Module (R.obj V) ((additivePresheaf R P).obj V) :=
  (P.obj V).isModule

private structure TensorGermRepresentatives (m : (additivePresheaf R M).stalk x)
    (n : (additivePresheaf R N).stalk x) where
  neighborhood : Opens X
  mem : x ∈ neighborhood
  leftSection : (additivePresheaf R M).obj (op neighborhood)
  rightSection : (additivePresheaf R N).obj (op neighborhood)
  left_germ : (additivePresheaf R M).germ neighborhood x mem leftSection = m
  right_germ : (additivePresheaf R N).germ neighborhood x mem rightSection = n

private theorem tensorGermRepresentatives_nonempty (m : (additivePresheaf R M).stalk x)
    (n : (additivePresheaf R N).stalk x) :
    Nonempty (TensorGermRepresentatives R M N x m n) := by
  obtain ⟨U, hxU, m', hm⟩ := (additivePresheaf R M).germ_exist x m
  obtain ⟨V, hxV, n', hn⟩ := (additivePresheaf R N).germ_exist x n
  let i := Opens.infLELeft U V
  let j := Opens.infLERight U V
  exact ⟨⟨U ⊓ V, ⟨hxU, hxV⟩, (additivePresheaf R M).map i.op m', (additivePresheaf R N).map j.op n',
    ((additivePresheaf R M).germ_res_apply i x ⟨hxU, hxV⟩ m').trans hm,
    ((additivePresheaf R N).germ_res_apply j x ⟨hxU, hxV⟩ n').trans hn⟩⟩

private def tensorGermRepresentatives (m : (additivePresheaf R M).stalk x)
    (n : (additivePresheaf R N).stalk x) : TensorGermRepresentatives R M N x m n :=
  Classical.choice (tensorGermRepresentatives_nonempty R M N x m n)

private def germOfTensor (m : (additivePresheaf R M).stalk x)
    (n : (additivePresheaf R N).stalk x) : (tensorAdditive R M N).stalk x :=
  let r := tensorGermRepresentatives R M N x m n
  (tensorAdditive R M N).germ r.neighborhood x r.mem (r.leftSection ⊗ₜ[R.obj (op r.neighborhood)]
    r.rightSection)

private theorem tensor_res_tmul {V W : Opens X} (i : W ⟶ V)
    (m : (additivePresheaf R M).obj (op V)) (n : (additivePresheaf R N).obj (op V)) :
    (tensorAdditive R M N).map i.op (m ⊗ₜ[R.obj (op V)] n) =
      (additivePresheaf R M).map i.op m ⊗ₜ[R.obj (op W)] (additivePresheaf R N).map i.op n :=
  PresheafOfModules.Monoidal.tensorObj_map_tmul (R := R) i.op m n

private theorem module_refine_res_eq (P : X.Presheaf AddCommGrpCat.{u}) {U V W : Opens X}
    {s : P.obj (op U)} {t : P.obj (op V)} (i : W ⟶ U) (j : W ⟶ V)
    (h : P.map i.op s = P.map j.op t) {T : Opens X} (k : T ⟶ W)
    (i' : T ⟶ U) (j' : T ⟶ V) : P.map i'.op s = P.map j'.op t := by
  rw [Subsingleton.elim i' (k ≫ i), Subsingleton.elim j' (k ≫ j), op_comp, op_comp,
    P.map_comp, P.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h]

private theorem germOfTensor_germ {V : Opens X} (hx : x ∈ V)
    (m : (additivePresheaf R M).obj (op V)) (n : (additivePresheaf R N).obj (op V)) :
    germOfTensor R M N x ((additivePresheaf R M).germ V x hx m) ((additivePresheaf R N).germ V x hx n) =
      (tensorAdditive R M N).germ V x hx (m ⊗ₜ[R.obj (op V)] n) := by
  let p := tensorGermRepresentatives R M N x
    ((additivePresheaf R M).germ V x hx m) ((additivePresheaf R N).germ V x hx n)
  obtain ⟨S, hxS, i, j, hm⟩ :=
    (additivePresheaf R M).germ_eq x p.mem hx p.leftSection m p.left_germ
  obtain ⟨T, hxT, k, l, hn⟩ :=
    (additivePresheaf R N).germ_eq x p.mem hx p.rightSection n p.right_germ
  let W := S ⊓ T
  let i' : W ⟶ p.neighborhood := Opens.infLELeft S T ≫ i
  let j' : W ⟶ V := Opens.infLELeft S T ≫ j
  have hM := module_refine_res_eq (additivePresheaf R M) i j hm (Opens.infLELeft S T) i' j'
  have hN := module_refine_res_eq (additivePresheaf R N) k l hn (Opens.infLERight S T) i' j'
  apply (tensorAdditive R M N).germ_ext W ⟨hxS, hxT⟩ i' j'
  rw [tensor_res_tmul, tensor_res_tmul, hM, hN]

private theorem simultaneous_tensor_germs (a : R.stalk x)
    (m m' : (additivePresheaf R M).stalk x) (n n' : (additivePresheaf R N).stalk x) :
    ∃ (W : Opens X) (hx : x ∈ W) (a₀ : R.obj (op W))
      (m₀ m₁ : (additivePresheaf R M).obj (op W)) (n₀ n₁ : (additivePresheaf R N).obj (op W)),
      R.germ W x hx a₀ = a ∧ (additivePresheaf R M).germ W x hx m₀ = m ∧
        (additivePresheaf R M).germ W x hx m₁ = m' ∧
        (additivePresheaf R N).germ W x hx n₀ = n ∧
        (additivePresheaf R N).germ W x hx n₁ = n' := by
  obtain ⟨V, hxV, a₀, ha⟩ := R.germ_exist x a
  let p := tensorGermRepresentatives R M N x m n
  let q := tensorGermRepresentatives R M N x m' n'
  let W := V ⊓ p.neighborhood ⊓ q.neighborhood
  let iV : W ⟶ V :=
    Opens.infLELeft (V ⊓ p.neighborhood) q.neighborhood ≫ Opens.infLELeft V p.neighborhood
  let iP : W ⟶ p.neighborhood :=
    Opens.infLELeft (V ⊓ p.neighborhood) q.neighborhood ≫ Opens.infLERight V p.neighborhood
  let iQ : W ⟶ q.neighborhood := Opens.infLERight (V ⊓ p.neighborhood) q.neighborhood
  have hx : x ∈ W := ⟨⟨hxV, p.mem⟩, q.mem⟩
  exact ⟨W, hx, R.map iV.op a₀, (additivePresheaf R M).map iP.op p.leftSection,
    (additivePresheaf R M).map iQ.op q.leftSection, (additivePresheaf R N).map iP.op p.rightSection,
    (additivePresheaf R N).map iQ.op q.rightSection,
    (R.germ_res_apply iV x hx a₀).trans ha,
    ((additivePresheaf R M).germ_res_apply iP x hx p.leftSection).trans p.left_germ,
    ((additivePresheaf R M).germ_res_apply iQ x hx q.leftSection).trans q.left_germ,
    ((additivePresheaf R N).germ_res_apply iP x hx p.rightSection).trans p.right_germ,
    ((additivePresheaf R N).germ_res_apply iQ x hx q.rightSection).trans q.right_germ⟩

/-- The inverse tensor-stalk comparison sends a pure tensor of germs to the germ of
their tensor on a common neighborhood.

Math Workspace anchor: h-d5e2e537977c15e9 -/
def tensorGermsToStalk :
    (additivePresheaf R M).stalk x ⊗[R.stalk x] (additivePresheaf R N).stalk x →ₗ[R.stalk x]
      (tensorAdditive R M N).stalk x :=
  TensorProduct.lift (LinearMap.mk₂ (R.stalk x) (germOfTensor R M N x)
    (by
      intro m m' n
      obtain ⟨W, hx, _, m₀, m₁, n₀, _, _, rfl, rfl, rfl, _⟩ :=
        simultaneous_tensor_germs R M N x 0 m m' n n
      rw [← map_add ((additivePresheaf R M).germ W x hx).hom, germOfTensor_germ,
        germOfTensor_germ, germOfTensor_germ]
      erw [TensorProduct.add_tmul (R := R.obj (op W)) m₀ m₁ n₀, map_add]
      rfl)
    (by
      intro a m n
      obtain ⟨W, hx, a₀, m₀, _, n₀, _, rfl, rfl, _, rfl, _⟩ :=
        simultaneous_tensor_germs R M N x a m m n n
      rw [moduleStalk_germ_smul, germOfTensor_germ, germOfTensor_germ, moduleStalk_germ_smul]
      exact congrArg ((tensorAdditive R M N).germ W x hx)
        (TensorProduct.smul_tmul' (R := R.obj (op W)) a₀ m₀ n₀).symm)
    (by
      intro m n n'
      obtain ⟨W, hx, _, m₀, _, n₀, n₁, _, rfl, _, rfl, rfl⟩ :=
        simultaneous_tensor_germs R M N x 0 m m n n'
      rw [← map_add ((additivePresheaf R N).germ W x hx).hom, germOfTensor_germ,
        germOfTensor_germ, germOfTensor_germ]
      erw [TensorProduct.tmul_add (R := R.obj (op W)) m₀ n₀ n₁, map_add]
      rfl)
    (by
      intro a m n
      obtain ⟨W, hx, a₀, m₀, _, n₀, _, rfl, rfl, _, rfl, _⟩ :=
        simultaneous_tensor_germs R M N x a m m n n
      rw [moduleStalk_germ_smul, germOfTensor_germ, germOfTensor_germ, moduleStalk_germ_smul]
      exact congrArg ((tensorAdditive R M N).germ W x hx)
        (TensorProduct.tmul_smul (R := R.obj (op W)) a₀ m₀ n₀)))

/-- The inverse comparison is represented by ordinary pure tensors on each neighborhood.

Math Workspace anchor: h-d5e2e537977c15e9 -/
theorem tensorGermsToStalk_tmul_germ {V : Opens X} (hx : x ∈ V)
    (m : (additivePresheaf R M).obj (op V)) (n : (additivePresheaf R N).obj (op V)) :
    tensorGermsToStalk R M N x ((additivePresheaf R M).germ V x hx m ⊗ₜ[R.stalk x]
        (additivePresheaf R N).germ V x hx n) =
      (tensorAdditive R M N).germ V x hx (m ⊗ₜ[R.obj (op V)] n) := by
  rw [tensorGermsToStalk, TensorProduct.lift.tmul]
  exact germOfTensor_germ R M N x hx m n

private abbrev germTensor :=
  (additivePresheaf R M).stalk x ⊗[R.stalk x] (additivePresheaf R N).stalk x

private def sectionToGermTensor (V : Opens X) (hx : x ∈ V) :
    (tensorAdditive R M N).obj (op V) ⟶ AddCommGrpCat.of (germTensor R M N x) := by
  letI : Module (R.obj (op V)) (germTensor R M N x) :=
    Module.compHom _ (R.germ V x hx).hom
  let l := (additivePresheaf R M).germ V x hx
  let r := (additivePresheaf R N).germ V x hx
  let b : (additivePresheaf R M).obj (op V) →ₗ[R.obj (op V)]
      (additivePresheaf R N).obj (op V) →ₗ[R.obj (op V)] germTensor R M N x :=
    LinearMap.mk₂ (R.obj (op V)) (fun m n => l m ⊗ₜ[R.stalk x] r n)
      (by
        intro m m' n
        change l (m + m') ⊗ₜ[R.stalk x] r n = l m ⊗ₜ[R.stalk x] r n + l m' ⊗ₜ[R.stalk x] r n
        erw [map_add l.hom, TensorProduct.add_tmul])
      (by
        intro a m n
        change l (a • m) ⊗ₜ[R.stalk x] r n = R.germ V x hx a • (l m ⊗ₜ[R.stalk x] r n)
        rw [← moduleStalk_germ_smul R M x hx]
        exact (TensorProduct.smul_tmul' (R := R.stalk x) _ _ _).symm)
      (by
        intro m n n'
        change l m ⊗ₜ[R.stalk x] r (n + n') = l m ⊗ₜ[R.stalk x] r n + l m ⊗ₜ[R.stalk x] r n'
        erw [map_add r.hom, TensorProduct.tmul_add])
      (by
        intro a m n
        change l m ⊗ₜ[R.stalk x] r (a • n) = R.germ V x hx a • (l m ⊗ₜ[R.stalk x] r n)
        rw [← moduleStalk_germ_smul R N x hx, TensorProduct.tmul_smul])
  exact AddCommGrpCat.ofHom (TensorProduct.lift b).toAddMonoidHom

private theorem sectionToGermTensor_tmul (V : Opens X) (hx : x ∈ V)
    (m : (additivePresheaf R M).obj (op V)) (n : (additivePresheaf R N).obj (op V)) :
    sectionToGermTensor R M N x V hx (m ⊗ₜ[R.obj (op V)] n) =
      (additivePresheaf R M).germ V x hx m ⊗ₜ[R.stalk x] (additivePresheaf R N).germ V x hx n :=
  rfl

private theorem sectionToGermTensor_naturality {V W : Opens X} (i : W ⟶ V) (hx : x ∈ W) :
    (tensorAdditive R M N).map i.op ≫ sectionToGermTensor R M N x W hx =
      sectionToGermTensor R M N x V (i.le hx) := by
  apply AddCommGrpCat.ext
  intro t
  change (additivePresheaf R M).obj (op V) ⊗[R.obj (op V)] (additivePresheaf R N).obj (op V) at t
  change sectionToGermTensor R M N x W hx ((tensorAdditive R M N).map i.op t) =
    sectionToGermTensor R M N x V (i.le hx) t
  induction t using TensorProduct.induction_on with
  | zero => erw [map_zero]
  | tmul m n =>
    erw [tensor_res_tmul R M N i m n, sectionToGermTensor_tmul, sectionToGermTensor_tmul,
      (additivePresheaf R M).germ_res_apply i x hx m,
      (additivePresheaf R N).germ_res_apply i x hx n]
  | add s t hs ht => erw [map_add, map_add, map_add, hs, ht]

private def germTensorCocone :
    Cocone ((OpenNhds.inclusion x).op ⋙ tensorAdditive R M N) where
  pt := AddCommGrpCat.of (germTensor R M N x)
  ι :=
    { app V := sectionToGermTensor R M N x V.unop.1 V.unop.2
      naturality V W i := by
        let j := (OpenNhds.inclusion x).map i.unop
        change (tensorAdditive R M N).map j.op ≫ sectionToGermTensor R M N x W.unop.1 W.unop.2 =
          sectionToGermTensor R M N x V.unop.1 V.unop.2 ≫ 𝟙 _
        rw [Category.comp_id]
        exact sectionToGermTensor_naturality R M N x j W.unop.2 }

private def stalkToGermTensor :
    (tensorAdditive R M N).stalk x →+ germTensor R M N x :=
  (colimit.desc _ (germTensorCocone R M N x)).hom

private theorem stalkToGermTensor_germ (V : Opens X) (hx : x ∈ V)
    (t : (tensorAdditive R M N).obj (op V)) :
    stalkToGermTensor R M N x ((tensorAdditive R M N).germ V x hx t) =
      sectionToGermTensor R M N x V hx t :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (germTensorCocone R M N x) (op (⟨V, hx⟩ : OpenNhds x))) t

private theorem stalkToGermTensor_leftInverse :
    Function.LeftInverse (stalkToGermTensor R M N x) (tensorGermsToStalk R M N x) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul m n =>
    let p := tensorGermRepresentatives R M N x m n
    have h := congrArg₂ (fun a b => a ⊗ₜ[R.stalk x] b) p.left_germ p.right_germ
    have hp := tensorGermsToStalk_tmul_germ R M N x p.mem p.leftSection p.rightSection
    exact (congrArg (fun z => stalkToGermTensor R M N x (tensorGermsToStalk R M N x z)) h.symm).trans
      ((congrArg (stalkToGermTensor R M N x) hp).trans
        ((stalkToGermTensor_germ R M N x p.neighborhood p.mem _).trans
          ((sectionToGermTensor_tmul R M N x p.neighborhood p.mem _ _).trans h)))
  | add s t hs ht => rw [map_add, map_add, hs, ht]

private theorem stalkToGermTensor_rightInverse :
    Function.RightInverse (stalkToGermTensor R M N x) (tensorGermsToStalk R M N x) := by
  intro y
  obtain ⟨V, hx, t, rfl⟩ := (tensorAdditive R M N).germ_exist x y
  rw [stalkToGermTensor_germ]
  change (additivePresheaf R M).obj (op V) ⊗[R.obj (op V)] (additivePresheaf R N).obj (op V) at t
  induction t using TensorProduct.induction_on with
  | zero => erw [map_zero, map_zero]
  | tmul m n =>
    erw [sectionToGermTensor_tmul R M N x V hx m n, tensorGermsToStalk_tmul_germ]
    rfl
  | add s t hs ht => erw [map_add, map_add, map_add, hs, ht]

/-- The stalk of the pointwise tensor is linearly equivalent to the tensor of the stalks
over the coefficient stalk ring.

Math Workspace anchor: h-d5e2e537977c15e9 -/
def presheafTensorStalkLinearEquiv :
    (tensorAdditive R M N).stalk x ≃ₗ[R.stalk x] germTensor R M N x :=
  (LinearEquiv.ofBijective (tensorGermsToStalk R M N x)
    ⟨(stalkToGermTensor_leftInverse R M N x).injective,
      (stalkToGermTensor_rightInverse R M N x).surjective⟩).symm

/-- The canonical comparison takes a germ of a pure tensor to the pure tensor of
the two germs.

Math Workspace anchor: h-d5e2e537977c15e9 -/
theorem presheafTensorStalkLinearEquiv_germ_tmul {V : Opens X} (hx : x ∈ V)
    (m : (additivePresheaf R M).obj (op V)) (n : (additivePresheaf R N).obj (op V)) :
    presheafTensorStalkLinearEquiv R M N x
        ((tensorAdditive R M N).germ V x hx (m ⊗ₜ[R.obj (op V)] n)) =
      (additivePresheaf R M).germ V x hx m ⊗ₜ[R.stalk x] (additivePresheaf R N).germ V x hx n := by
  let e := presheafTensorStalkLinearEquiv R M N x
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact (tensorGermsToStalk_tmul_germ R M N x hx m n).symm

private theorem stalkMap_germ {P Q : PresheafOfModules.{u} (coefficients R)} (f : P ⟶ Q)
    {V : Opens X} (hx : x ∈ V) (s : (additivePresheaf R P).obj (op V)) :
    (modulePresheafStalkFunctor R x).map f ((additivePresheaf R P).germ V x hx s) =
      (additivePresheaf R Q).germ V x hx (f.app (op V) s) := by
  let φ : additivePresheaf R P ⟶ additivePresheaf R Q := (PresheafOfModules.toPresheaf _).map f
  exact Presheaf.stalkFunctor_map_germ_apply V x hx φ s

/-- The canonical tensor comparison is natural in both presheaves of modules.

Math Workspace anchor: h-d5e2e537977c15e9 -/
theorem presheafTensorStalk_naturality
    {P Q : PresheafOfModules.{u} (coefficients R)} (f : M ⟶ P) (g : N ⟶ Q)
    (t : (tensorAdditive R M N).stalk x) :
    presheafTensorStalkLinearEquiv R P Q x ((modulePresheafStalkFunctor R x).map
        (PresheafOfModules.Monoidal.tensorHom (R := R) f g) t) =
      TensorProduct.map ((modulePresheafStalkFunctor R x).map f).hom
        ((modulePresheafStalkFunctor R x).map g).hom (presheafTensorStalkLinearEquiv R M N x t) := by
  obtain ⟨V, hx, s, rfl⟩ := (tensorAdditive R M N).germ_exist x t
  change (additivePresheaf R M).obj (op V) ⊗[R.obj (op V)] (additivePresheaf R N).obj (op V) at s
  let T := (modulePresheafStalkFunctor R x).map (PresheafOfModules.Monoidal.tensorHom (R := R) f g)
  let U := TensorProduct.map ((modulePresheafStalkFunctor R x).map f).hom
    ((modulePresheafStalkFunctor R x).map g).hom
  change presheafTensorStalkLinearEquiv R P Q x (T ((tensorAdditive R M N).germ V x hx s)) =
    U (presheafTensorStalkLinearEquiv R M N x ((tensorAdditive R M N).germ V x hx s))
  induction s using TensorProduct.induction_on with
  | zero =>
    erw [map_zero, map_zero, map_zero, map_zero]
    exact U.map_zero.symm
  | tmul m n =>
    letI : MonoidalCategoryStruct (ModuleCat.{u} ((coefficients R).obj (op V))) :=
      @ModuleCat.MonoidalCategory.instMonoidalCategoryStruct (R.obj (op V)) inferInstance
    have h := stalkMap_germ R x (PresheafOfModules.Monoidal.tensorHom (R := R) f g) hx
      (m ⊗ₜ[R.obj (op V)] n)
    have hf := stalkMap_germ R x f hx m
    have hg := stalkMap_germ R x g hx n
    erw [h, presheafTensorStalkLinearEquiv_germ_tmul R M N x hx m n]
    change presheafTensorStalkLinearEquiv R P Q x
      ((tensorAdditive R P Q).germ V x hx ((f.app (op V) ⊗ₘ g.app (op V)) (m ⊗ₜ[R.obj (op V)] n))) =
      U ((additivePresheaf R M).germ V x hx m ⊗ₜ[R.stalk x] (additivePresheaf R N).germ V x hx n)
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul,
      presheafTensorStalkLinearEquiv_germ_tmul, TensorProduct.map_tmul, hf, hg]
    rfl
  | add s s' hs hs' =>
    erw [map_add, map_add, map_add, map_add, map_add, hs, hs']
    rfl

end

end MathLibrary.SheafTheory
