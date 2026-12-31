import MathLibrary.SheafTheory.OpenExtensionByZero
import MathLibrary.SheafTheory.PullbackStalks

/-! # The adjunction and exactness of extension by zero -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} (U : Opens X)

private abbrev Subspace := (Opens.toTopCat X).obj U
private abbrev push := TopCat.Sheaf.pushforward AddCommGrpCat.{u} U.inclusion'
private abbrev res := U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}
private abbrev R := Opens.map U.inclusion'
private abbrev L := U.isOpenEmbedding.functor
private abbrev inside (V : Opens X) := (L U).obj ((R U).obj V)

private theorem inside_le (V : Opens X) : inside U V ≤ V := by
  rw [show inside U V = V ⊓ U from Opens.functor_map_eq_inf U V]
  exact inf_le_left

private theorem inside_le_open (V : Opens X) : inside U V ≤ U := by
  rw [show inside U V = V ⊓ U from Opens.functor_map_eq_inf U V]
  exact inf_le_right

private abbrev insideInclusion (V : Opens X) : inside U V ⟶ V := homOfLE (inside_le U V)

private theorem mem_inside {V : Opens X} {x : X} (hxV : x ∈ V) (hxU : x ∈ U) :
    x ∈ inside U V := by
  rw [show inside U V = V ⊓ U from Opens.functor_map_eq_inf U V]
  exact ⟨hxV, hxU⟩

variable {U}

private theorem res_res (P : X.Presheaf AddCommGrpCat.{u}) {S T V : Opens X}
    (a : S ⟶ T) (b : T ⟶ V) (c : S ⟶ V) (s : P.obj (op V)) :
    P.map a.op (P.map b.op s) = P.map c.op s := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, Subsingleton.elim (a ≫ b) c]

private theorem section_ext_of_locally_eq (G : X.Sheaf AddCommGrpCat.{u}) {V : Opens X}
    {s t : G.presheaf.obj (op V)}
    (h : ∀ x ∈ V, ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ V),
      G.presheaf.map i.op s = G.presheaf.map i.op t) : s = t := by
  apply TopCat.Presheaf.section_ext G V s t
  intro x hx
  obtain ⟨W, hW, i, hi⟩ := h x hx
  exact G.presheaf.germ_ext W hW i i hi

variable {F F' : (Subspace U).Sheaf AddCommGrpCat.{u}} {G : X.Sheaf AddCommGrpCat.{u}}

private abbrev Raw (F : (Subspace U).Sheaf AddCommGrpCat.{u}) (V : Opens X) :=
  ((push U).obj F).presheaf.obj (op V)

private def mapZeroExtension (f : F ⟶ F') : openExtensionByZero F ⟶ openExtensionByZero F' :=
  ObjectProperty.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun := fun s => ⟨((push U).map f).1.app V s.1, by
            intro x hx hxU
            obtain ⟨W, hW, i, hi⟩ := s.2 x hx hxU
            refine ⟨W, hW, i, ?_⟩
            rw [← NatTrans.naturality_apply, hi, map_zero]⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' s t := Subtype.ext (map_add _ s.1 t.1) }
      naturality _ _ i := by
        apply AddCommGrpCat.ext
        intro s
        exact Subtype.ext (NatTrans.naturality_apply ((push U).map f).1 i s.1) }

/-- The extension-by-zero functor along the inclusion of an open subspace.

Math Workspace anchor: h-d83d20b1a081d67c -/
def openExtensionByZeroFunctor (U : Opens X) : (Subspace U).Sheaf AddCommGrpCat.{u} ⥤ X.Sheaf AddCommGrpCat.{u} where
  obj := openExtensionByZero
  map := mapZeroExtension
  map_id F := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.ext
    intro s
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.ext
    intro s
    rfl

instance openExtensionByZeroFunctor_additive (U : Opens X) :
    (openExtensionByZeroFunctor U).Additive where
  map_add := by
    intro F F' f g
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.ext
    intro s
    rfl

private def insideSection (α : F ⟶ (res U).obj G) (V : Opens X) (s : Raw F V) :
    G.presheaf.obj (op (inside U V)) :=
  α.1.app (op ((R U).obj V)) s

private theorem insideSection_res (α : F ⟶ (res U).obj G) {W V : Opens X} (i : W ⟶ V)
    (s : Raw F V) :
    G.presheaf.map ((L U).map ((R U).map i)).op (insideSection α V s) =
      insideSection α W (((push U).obj F).presheaf.map i.op s) :=
  (NatTrans.naturality_apply α.1 ((R U).map i).op s).symm

private theorem insideSection_zero_res (α : F ⟶ (res U).obj G)
    {T W V : Opens X} (a : T ⟶ inside U V) (b : T ⟶ W) (i : W ⟶ V) {s : Raw F V}
    (hz : ((push U).obj F).presheaf.map i.op s = 0) :
    G.presheaf.map a.op (insideSection α V s) = 0 := by
  let k : T ⟶ inside U W := homOfLE (show T ≤ inside U W by
    rw [show inside U W = W ⊓ U from Opens.functor_map_eq_inf U W]
    exact le_inf b.le (a.le.trans (inside_le_open U V)))
  rw [← res_res G.presheaf k ((L U).map ((R U).map i)) a,
    insideSection_res α i s, hz]
  let φ : Raw F W →+ G.presheaf.obj (op (inside U W)) := (α.1.app (op ((R U).obj W))).hom
  change G.presheaf.map k.op (φ 0) = 0
  rw [map_zero φ, map_zero]

private abbrev ZeroOpen (F : (Subspace U).Sheaf AddCommGrpCat.{u}) (V : Opens X) (s : Raw F V) :=
  { W : Σ W : Opens X, W ⟶ V // ((push U).obj F).presheaf.map W.2.op s = 0 }

private def gluingOpen (F : (Subspace U).Sheaf AddCommGrpCat.{u}) (V : Opens X) (s : Raw F V) :
    Option (ZeroOpen F V s) → Opens X
  | none => inside U V
  | some W => W.1.1

private def gluingOpenInclusion (F : (Subspace U).Sheaf AddCommGrpCat.{u}) (V : Opens X) (s : Raw F V) :
    ∀ i, gluingOpen F V s i ⟶ V
  | none => insideInclusion U V
  | some W => W.1.2

private theorem gluingOpen_cover {V : Opens X} (s : openExtensionByZeroSections F V) :
    V ≤ iSup (gluingOpen F V s.1) := by
  intro x hx
  apply Opens.mem_iSup.mpr
  by_cases hU : x ∈ U
  · exact ⟨none, mem_inside U hx hU⟩
  · obtain ⟨W, hW, i, hi⟩ := s.2 x hx hU
    exact ⟨some ⟨⟨W, i⟩, hi⟩, hW⟩

private def gluingSection (α : F ⟶ (res U).obj G) (V : Opens X) (s : Raw F V) :
    ∀ i, G.presheaf.obj (op (gluingOpen F V s i))
  | none => insideSection α V s
  | some _ => 0

private theorem gluingSection_compatible (α : F ⟶ (res U).obj G) (V : Opens X) (s : Raw F V) :
    G.presheaf.IsCompatible (gluingOpen F V s) (gluingSection α V s) := by
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      rw [Subsingleton.elim (Opens.infLELeft (gluingOpen F V s none) _)
        (Opens.infLERight _ _)]
    | some W =>
      change G.presheaf.map (Opens.infLELeft (inside U V) W.1.1).op (insideSection α V s) =
        G.presheaf.map (Opens.infLERight (inside U V) W.1.1).op 0
      rw [map_zero]
      exact insideSection_zero_res α (Opens.infLELeft _ _) (Opens.infLERight _ _) W.1.2 W.2
  | some W =>
    cases j with
    | none =>
      change G.presheaf.map (Opens.infLELeft W.1.1 (inside U V)).op 0 =
        G.presheaf.map (Opens.infLERight W.1.1 (inside U V)).op (insideSection α V s)
      rw [map_zero]
      exact (insideSection_zero_res α (Opens.infLERight _ _) (Opens.infLELeft _ _) W.1.2 W.2).symm
    | some T =>
      change G.presheaf.map (Opens.infLELeft W.1.1 T.1.1).op 0 =
        G.presheaf.map (Opens.infLERight W.1.1 T.1.1).op 0
      rw [map_zero, map_zero]

private theorem gluingSection_exists (α : F ⟶ (res U).obj G) (V : Opens X)
    (s : openExtensionByZeroSections F V) :
    ∃ g : G.presheaf.obj (op V), ∀ i,
      G.presheaf.map (gluingOpenInclusion F V s.1 i).op g = gluingSection α V s.1 i :=
  (G.existsUnique_gluing' (gluingOpen F V s.1) V (gluingOpenInclusion F V s.1)
    (gluingOpen_cover s) (gluingSection α V s.1) (gluingSection_compatible α V s.1)).exists

private def glueExtension (α : F ⟶ (res U).obj G) (V : Opens X)
    (s : openExtensionByZeroSections F V) : G.presheaf.obj (op V) :=
  (gluingSection_exists α V s).choose

private theorem glueExtension_inside (α : F ⟶ (res U).obj G) {V : Opens X}
    (s : openExtensionByZeroSections F V) :
    G.presheaf.map (insideInclusion U V).op (glueExtension α V s) = insideSection α V s.1 :=
  (gluingSection_exists α V s).choose_spec none

private theorem glueExtension_zero (α : F ⟶ (res U).obj G) {V W : Opens X} (i : W ⟶ V)
    (s : openExtensionByZeroSections F V) (h : ((push U).obj F).presheaf.map i.op s.1 = 0) :
    G.presheaf.map i.op (glueExtension α V s) = 0 :=
  (gluingSection_exists α V s).choose_spec (some ⟨⟨W, i⟩, h⟩)

private theorem glueExtension_add (α : F ⟶ (res U).obj G) {V : Opens X}
    (s t : openExtensionByZeroSections F V) :
    glueExtension α V (s + t) = glueExtension α V s + glueExtension α V t := by
  apply section_ext_of_locally_eq G
  intro x hx
  by_cases hxU : x ∈ U
  · refine ⟨inside U V, mem_inside U hx hxU, insideInclusion U V, ?_⟩
    rw [map_add, glueExtension_inside, glueExtension_inside, glueExtension_inside]
    let φ : Raw F V →+ G.presheaf.obj (op (inside U V)) := (α.1.app (op ((R U).obj V))).hom
    exact map_add φ s.1 t.1
  · obtain ⟨W, hW, i, hi⟩ := s.2 x hx hxU
    obtain ⟨T, hT, j, hj⟩ := t.2 x hx hxU
    let k := Opens.infLELeft W T ≫ i
    let P := ((push U).obj F).presheaf
    have hsk : P.map k.op s.1 = 0 := by
      rw [← res_res P (Opens.infLELeft W T) i k, hi, map_zero]
    have htk : P.map k.op t.1 = 0 := by
      rw [← res_res P (Opens.infLERight W T) j k, hj, map_zero]
    have hstk : P.map k.op (s + t).1 = 0 := by
      change P.map k.op (s.1 + t.1) = 0
      rw [map_add, hsk, htk, zero_add]
    exact ⟨W ⊓ T, ⟨hW, hT⟩, k, by
      rw [map_add, glueExtension_zero α k (s + t) hstk, glueExtension_zero α k s hsk,
        glueExtension_zero α k t htk, zero_add]⟩

private theorem glueExtension_res (α : F ⟶ (res U).obj G) {W V : Opens X} (j : W ⟶ V)
    (s : openExtensionByZeroSections F V) :
    G.presheaf.map j.op (glueExtension α V s) =
      glueExtension α W ((openExtensionByZero F).presheaf.map j.op s) := by
  let P := ((push U).obj F).presheaf
  let t : openExtensionByZeroSections F W := (openExtensionByZero F).presheaf.map j.op s
  change G.presheaf.map j.op (glueExtension α V s) = glueExtension α W t
  apply section_ext_of_locally_eq G
  intro x hx
  by_cases hxU : x ∈ U
  · refine ⟨inside U W, mem_inside U hx hxU, insideInclusion U W, ?_⟩
    rw [res_res G.presheaf (insideInclusion U W) j (insideInclusion U W ≫ j),
      ← res_res G.presheaf ((L U).map ((R U).map j)) (insideInclusion U V)
        (insideInclusion U W ≫ j), glueExtension_inside, glueExtension_inside,
      insideSection_res]
    rfl
  · obtain ⟨T, hT, i, hi⟩ := s.2 x (j.le hx) hxU
    let a := Opens.infLELeft W T
    let b := Opens.infLERight W T
    have hta : P.map a.op t.1 = 0 := by
      change P.map a.op (P.map j.op s.1) = 0
      rw [res_res P a j (b ≫ i), ← res_res P b i (b ≫ i), hi, map_zero]
    refine ⟨W ⊓ T, ⟨hx, hT⟩, a, ?_⟩
    rw [res_res G.presheaf a j (b ≫ i), ← res_res G.presheaf b i (b ≫ i),
      glueExtension_zero α i s hi, glueExtension_zero α a t hta, map_zero]

/-- A morphism from the original sheaf to the restricted target extends by gluing
its values on the open subspace to zero on the complement neighborhoods.

Math Workspace anchor: h-d83d20b1a081d67c -/
def extendMorphismByZero (α : F ⟶ (res U).obj G) : openExtensionByZero F ⟶ G :=
  ObjectProperty.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun := glueExtension α V.unop
          map_zero' := by
            have h := glueExtension_zero α (𝟙 V.unop) 0 (map_zero _)
            simpa only [op_id, CategoryTheory.Functor.map_id] using h
          map_add' := glueExtension_add α }
      naturality _ _ i := by
        apply AddCommGrpCat.ext
        intro s
        exact (glueExtension_res α i.unop s).symm }

private def zeroRestrictionIso (F : (Subspace U).Sheaf AddCommGrpCat.{u}) :
    (res U).obj (openExtensionByZero F) ≅ F :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (openExtensionByZeroRestrictionIso F)

private def restrictMorphismFromZero (τ : openExtensionByZero F ⟶ G) :
    F ⟶ (res U).obj G :=
  (zeroRestrictionIso F).inv ≫ (res U).map τ

private theorem zeroRestrictionIso_inv_val
    (W : Opens (Subspace U)) (s : F.presheaf.obj (op W)) :
    (((zeroRestrictionIso F).inv.1.app (op W) s) :
        openExtensionByZeroSections F ((L U).obj W)).1 =
      F.presheaf.map (eqToHom (congrArg op (Opens.map_functor_eq W).symm)) s := by
  rfl

private theorem restrictMorphismFromZero_inside (τ : openExtensionByZero F ⟶ G) {V : Opens X}
    (s : openExtensionByZeroSections F V) :
    insideSection (restrictMorphismFromZero τ) V s.1 =
      G.presheaf.map (insideInclusion U V).op (τ.1.app (op V) s) := by
  let W := (R U).obj V
  have he : (zeroRestrictionIso F).inv.1.app (op W) s.1 =
      (openExtensionByZero F).presheaf.map (insideInclusion U V).op s := by
    apply Subtype.ext
    rw [zeroRestrictionIso_inv_val]
    change F.presheaf.map (eqToHom _) s.1 =
      F.presheaf.map (((R U).map (insideInclusion U V)).op) s.1
    congr 1
  change (τ.1.app (op (inside U V))) ((zeroRestrictionIso F).inv.1.app (op W) s.1) = _
  rw [he]
  exact NatTrans.naturality_apply τ.1 (insideInclusion U V).op s

private theorem restrictionHom_ext {σ τ : F ⟶ (res U).obj G}
    (h : ∀ (V : Opens X), V ≤ U → ∀ s : Raw F V,
      insideSection σ V s = insideSection τ V s) : σ = τ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext W
  have hcomp (V : Opens X) (hV : V ≤ U) :
      σ.1.app (op ((R U).obj V)) = τ.1.app (op ((R U).obj V)) := by
    apply AddCommGrpCat.ext
    exact h V hV
  have hle : (L U).obj W.unop ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have he : op ((R U).obj ((L U).obj W.unop)) = W :=
    (congrArg op (Opens.map_functor_eq W.unop)).trans (op_unop W)
  exact Eq.ndrec (motive := fun T => σ.1.app T = τ.1.app T)
    (hcomp ((L U).obj W.unop) hle) he

private theorem restrictMorphismFromZero_extend (α : F ⟶ (res U).obj G) :
    restrictMorphismFromZero (extendMorphismByZero α) = α := by
  apply restrictionHom_ext
  intro V hV s
  let t : openExtensionByZeroSections F V := ⟨s, fun x hx hn => (hn (hV hx)).elim⟩
  exact (restrictMorphismFromZero_inside (extendMorphismByZero α) t).trans
    (glueExtension_inside α t)

private theorem restrictMorphismFromZero_injective :
    Function.Injective (restrictMorphismFromZero (F := F) (G := G)) := by
  intro τ₁ τ₂ h
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro s
  apply section_ext_of_locally_eq G
  intro x hx
  by_cases hxU : x ∈ U
  · refine ⟨inside U V.unop, mem_inside U hx hxU, insideInclusion U V.unop, ?_⟩
    rw [← restrictMorphismFromZero_inside τ₁ s, ← restrictMorphismFromZero_inside τ₂ s, h]
  · change openExtensionByZeroSections F V.unop at s
    obtain ⟨W, hW, i, hi⟩ := s.2 x hx hxU
    have hz : (openExtensionByZero F).presheaf.map i.op s = 0 := Subtype.ext hi
    refine ⟨W, hW, i, ?_⟩
    change G.presheaf.map i.op (τ₁.1.app (op V.unop) s) =
      G.presheaf.map i.op (τ₂.1.app (op V.unop) s)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hz, map_zero, map_zero]

private theorem restrictMorphismFromZero_comp_left (f : F' ⟶ F) (τ : openExtensionByZero F ⟶ G) :
    restrictMorphismFromZero ((openExtensionByZeroFunctor U).map f ≫ τ) =
      f ≫ restrictMorphismFromZero τ := by
  apply restrictionHom_ext
  intro V hV s
  let t : openExtensionByZeroSections F' V := ⟨s, fun x hx hn => (hn (hV hx)).elim⟩
  let t' : openExtensionByZeroSections F V := ((openExtensionByZeroFunctor U).map f).1.app (op V) t
  exact (restrictMorphismFromZero_inside ((openExtensionByZeroFunctor U).map f ≫ τ) t).trans
    (restrictMorphismFromZero_inside τ t').symm

private def zeroHomEquiv (F : (Subspace U).Sheaf AddCommGrpCat.{u})
    (G : X.Sheaf AddCommGrpCat.{u}) :
    (openExtensionByZero F ⟶ G) ≃ (F ⟶ (res U).obj G) :=
  Equiv.ofBijective restrictMorphismFromZero
    ⟨restrictMorphismFromZero_injective,
      fun α => ⟨extendMorphismByZero α, restrictMorphismFromZero_extend α⟩⟩

private def zeroAdjunctionToRestriction (U : Opens X) :
    openExtensionByZeroFunctor U ⊣ res U :=
  Adjunction.mkOfHomEquiv
    { homEquiv := zeroHomEquiv
      homEquiv_naturality_left_symm := fun {_ F G} f g => by
        rw [Equiv.symm_apply_eq]
        change _ = restrictMorphismFromZero (_ ≫ _)
        rw [restrictMorphismFromZero_comp_left]
        exact congrArg (fun h => f ≫ h) ((zeroHomEquiv F G).apply_symm_apply g).symm
      homEquiv_naturality_right := fun f g => by
        change restrictMorphismFromZero (f ≫ g) = restrictMorphismFromZero f ≫ (res U).map g
        simp [restrictMorphismFromZero, Functor.map_comp, Category.assoc] }

/-- Extension by zero is left adjoint to the usual inverse image along the open inclusion.

Math Workspace anchor: h-d83d20b1a081d67c -/
def openExtensionByZeroAdjunction (U : Opens X) :
    openExtensionByZeroFunctor U ⊣ TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion' :=
  (zeroAdjunctionToRestriction U).ofNatIsoRight
    (U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).symm

private def zeroRestrictionNatIso (U : Opens X) :
    openExtensionByZeroFunctor U ⋙ res U ≅ 𝟭 _ := by
  let a := zeroAdjunctionToRestriction U
  have h (F : (Subspace U).Sheaf AddCommGrpCat.{u}) :
      a.unit.app F = (zeroRestrictionIso F).inv := by
    change restrictMorphismFromZero (𝟙 (openExtensionByZero F)) = _
    simp [restrictMorphismFromZero]
  haveI (F : (Subspace U).Sheaf AddCommGrpCat.{u}) : IsIso (a.unit.app F) := by
    rw [h F]
    infer_instance
  letI := NatIso.isIso_of_isIso_app a.unit
  exact (asIso a.unit).symm

/-- The comparison with the original sheaf after restriction is natural in that sheaf.

Math Workspace anchor: h-d83d20b1a081d67c -/
def openExtensionByZeroPullbackNatIso (U : Opens X) :
    openExtensionByZeroFunctor U ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion' ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (openExtensionByZeroFunctor U)
    (U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}) ≪≫ zeroRestrictionNatIso U

/-- At an interior point, the stalk of extension by zero is naturally the original stalk.

Math Workspace anchor: h-d83d20b1a081d67c -/
def openExtensionByZeroStalkNatIso (x : Subspace U) :
    openExtensionByZeroFunctor U ⋙ TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        Presheaf.stalkFunctor AddCommGrpCat.{u} (U.inclusion' x) ≅
      TopCat.Sheaf.forget AddCommGrpCat.{u} (Subspace U) ⋙
        Presheaf.stalkFunctor AddCommGrpCat.{u} x := by
  let E := openExtensionByZeroFunctor U
  let I := TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion'
  let T := TopCat.Sheaf.forget AddCommGrpCat.{u} (Subspace U) ⋙
    Presheaf.stalkFunctor AddCommGrpCat.{u} x
  exact (Functor.isoWhiskerLeft E
      (sheafPullbackStalkNatIso AddCommGrpCat.{u} U.inclusion' x)).symm ≪≫
    (Functor.associator E I T).symm ≪≫
    Functor.isoWhiskerRight (openExtensionByZeroPullbackNatIso U) T ≪≫ Functor.leftUnitor T

/-- Extension by zero sends exact complexes to exact complexes of abelian-group sheaves.

Math Workspace anchor: h-d83d20b1a081d67c -/
theorem openExtensionByZero_exact (S : ShortComplex ((Subspace U).Sheaf AddCommGrpCat.{u}))
    (hS : S.Exact) : (S.map (openExtensionByZeroFunctor U)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  by_cases hx : x ∈ U
  · exact ShortComplex.exact_of_iso (S.mapNatIso (openExtensionByZeroStalkNatIso ⟨x, hx⟩).symm)
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS ⟨x, hx⟩)
  · exact ShortComplex.exact_of_isZero_X₂ _ (openExtensionByZero_isZero_stalk S.X₂ hx)

end

end MathLibrary.SheafTheory
