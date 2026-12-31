import MathLibrary.SheafTheory.PresheafGluing
import Mathlib.Topology.Sheaves.Stalks

/-! # The sectionwise equalizer and its stalks -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

variable {X : TopCat.{u}} {F G : X.Presheaf (Type u)}

/-- The presheaf of sections on which two presheaf morphisms agree.

Math Workspace anchor: h-6dc1bb5bfcc9c7d5 -/
def equalizerPresheaf (α β : F ⟶ G) : X.Presheaf (Type u) where
  obj U := {s : F.obj U // α.app U s = β.app U s}
  map i s := ⟨F.map i s.1, by
    calc
      α.app _ (F.map i s.1) = G.map i (α.app _ s.1) :=
        FunctorToTypes.naturality F G α i s.1
      _ = G.map i (β.app _ s.1) := congrArg (G.map i) s.2
      _ = β.app _ (F.map i s.1) := (FunctorToTypes.naturality F G β i s.1).symm⟩
  map_id _ := by
    funext s
    exact Subtype.ext (FunctorToTypes.map_id_apply F s.1)
  map_comp i j := by
    funext s
    exact Subtype.ext (FunctorToTypes.map_comp_apply F i j s.1)

/-- Forget the equalizer condition on a section.

Math Workspace anchor: h-6dc1bb5bfcc9c7d5 -/
def equalizerInclusion (α β : F ⟶ G) : equalizerPresheaf α β ⟶ F where
  app _ := Subtype.val
  naturality _ _ _ := rfl

/-- A sectionwise equalizer of maps of sheaves is a sheaf.

Math Workspace anchor: h-6dc1bb5bfcc9c7d5 -/
theorem equalizerPresheaf_isSheaf (α β : F ⟶ G) (hF : F.IsSheaf) (hG : G.IsSheaf) :
    (equalizerPresheaf α β).IsSheaf := by
  apply Presheaf.isSheaf_of_isSheafUniqueGluing_types
  intro ι U sf hs
  obtain ⟨s, hsg, hsu⟩ := hF.isSheafUniqueGluing_types
    (fun i => (sf i).1) (fun i j => congrArg Subtype.val (hs i j))
  have heq : α.app (op (iSup U)) s = β.app (op (iSup U)) s := by
    apply ((isSheaf_iff_restrictionToMatching_bijective G).mp hG U).1
    apply Subtype.ext
    funext i
    let r := (Opens.leSupr U i).op
    change G.map r (α.app _ s) = G.map r (β.app _ s)
    calc
      G.map r (α.app _ s) = α.app _ (F.map r s) :=
        (FunctorToTypes.naturality F G α r s).symm
      _ = α.app _ (sf i).1 := congrArg (α.app (op (U i))) (hsg i)
      _ = β.app _ (sf i).1 := (sf i).2
      _ = β.app _ (F.map r s) := congrArg (β.app (op (U i))) (hsg i).symm
      _ = G.map r (β.app _ s) := FunctorToTypes.naturality F G β r s
  refine ⟨⟨s, heq⟩, fun i => Subtype.ext (hsg i), ?_⟩
  intro t ht
  exact Subtype.ext (hsu t.1 (fun i => congrArg Subtype.val (ht i)))

/-- The inclusion of the sectionwise equalizer remains injective on stalks.

Math Workspace anchor: h-6dc1bb5bfcc9c7d5 -/
theorem equalizerInclusion_stalk_injective (α β : F ⟶ G) (x : X) :
    Function.Injective ((Presheaf.stalkFunctor (Type u) x).map (equalizerInclusion α β)) :=
  Presheaf.stalkFunctor_map_injective_of_app_injective (f := equalizerInclusion α β)
    (fun _ _ _ h => Subtype.ext h) x

/-- The image of the stalk of the sectionwise equalizer consists of all germs on which
the two induced stalk maps agree.

Math Workspace anchor: h-6dc1bb5bfcc9c7d5 -/
theorem equalizerInclusion_stalk_range (α β : F ⟶ G) (x : X) :
    Set.range ((Presheaf.stalkFunctor (Type u) x).map (equalizerInclusion α β)) =
      {a | (Presheaf.stalkFunctor (Type u) x).map α a =
        (Presheaf.stalkFunctor (Type u) x).map β a} := by
  let K := equalizerPresheaf α β
  let T := Presheaf.stalkFunctor (Type u) x
  ext a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨U, hx, s, rfl⟩ := K.germ_exist x z
    have h : T.map (equalizerInclusion α β) (K.germ U x hx s) = F.germ U x hx s.1 :=
      Presheaf.stalkFunctor_map_germ_apply U x hx (equalizerInclusion α β) s
    change T.map α (T.map (equalizerInclusion α β) (K.germ U x hx s)) =
      T.map β (T.map (equalizerInclusion α β) (K.germ U x hx s))
    rw [h]
    exact (Presheaf.stalkFunctor_map_germ_apply U x hx α s.1).trans
      ((congrArg (G.germ U x hx) s.2).trans
        (Presheaf.stalkFunctor_map_germ_apply U x hx β s.1).symm)
  · intro h
    change T.map α a = T.map β a at h
    obtain ⟨U, hx, s, rfl⟩ := F.germ_exist x a
    have hα := Presheaf.stalkFunctor_map_germ_apply U x hx α s
    have hβ := Presheaf.stalkFunctor_map_germ_apply U x hx β s
    obtain ⟨W, hxW, i, j, heq⟩ :=
      G.germ_eq x hx hx (α.app (op U) s) (β.app (op U) s) (hα.symm.trans (h.trans hβ))
    have hj : j = i := Subsingleton.elim _ _
    subst j
    let t : K.obj (op W) := ⟨F.map i.op s, by
      calc
        α.app (op W) (F.map i.op s) = G.map i.op (α.app (op U) s) :=
          FunctorToTypes.naturality F G α i.op s
        _ = G.map i.op (β.app (op U) s) := heq
        _ = β.app (op W) (F.map i.op s) := (FunctorToTypes.naturality F G β i.op s).symm⟩
    refine ⟨K.germ W x hxW t, ?_⟩
    exact (Presheaf.stalkFunctor_map_germ_apply W x hxW (equalizerInclusion α β) t).trans
      (F.germ_res_apply i x hxW s)

/-- The stalk inclusion is a bijection onto the equalizer subset of the ambient stalk.

Math Workspace anchor: h-6dc1bb5bfcc9c7d5 -/
noncomputable def equalizerStalkEquiv (α β : F ⟶ G) (x : X) :
    (equalizerPresheaf α β).stalk x ≃
      {a : F.stalk x // (Presheaf.stalkFunctor (Type u) x).map α a =
        (Presheaf.stalkFunctor (Type u) x).map β a} :=
  (Equiv.ofInjective _ (equalizerInclusion_stalk_injective α β x)).trans
    (Equiv.setCongr (equalizerInclusion_stalk_range α β x))

/-- The stalk equivalence keeps the actual image of the equalizer inclusion.

Math Workspace anchor: h-6dc1bb5bfcc9c7d5 -/
theorem equalizerStalkEquiv_apply (α β : F ⟶ G) (x : X) (a : (equalizerPresheaf α β).stalk x) :
    (equalizerStalkEquiv α β x a).1 =
      (Presheaf.stalkFunctor (Type u) x).map (equalizerInclusion α β) a := rfl

end MathLibrary.SheafTheory
