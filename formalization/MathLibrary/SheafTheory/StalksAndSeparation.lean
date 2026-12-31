import MathLibrary.SheafTheory.PresheafGluing
import Mathlib.Topology.Sheaves.PresheafOfFunctions
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Separated presheaves, minimal neighborhoods, and agreement of germs -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

variable {X : TopCat.{u}} {F : X.Presheaf (Type u)}

/-- Lemma 2.3. Equality of all germs of two sections implies equality in a separated
presheaf, including on the empty open.

Math Workspace anchor: h-de92ec362939728c -/
theorem eq_of_germ_eq_of_isSeparated
    (hF : Presieve.IsSeparated (Opens.grothendieckTopology X) F)
    (U : Opens X) (s t : F.obj (op U))
    (h : ∀ x : U, F.germ U x.1 x.2 s = F.germ U x.1 x.2 t) : s = t := by
  choose W hW i j heq using fun x : U => F.germ_eq x.1 x.2 x.2 s t (h x)
  have hsup : iSup W = U :=
    le_antisymm (iSup_le fun x => (i x).le)
      (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩)
  let k : iSup W ⟶ U := eqToHom hsup
  letI : IsIso (F.map k.op) := by dsimp [k]; infer_instance
  apply ((CategoryTheory.isIso_iff_bijective (F.map k.op)).mp inferInstance).1
  apply (isSeparated_iff_coverRestrictions_injective F).mp hF W
  funext x
  change F.map (Opens.leSupr W x).op (F.map k.op s) =
    F.map (Opens.leSupr W x).op (F.map k.op t)
  rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, ← op_comp]
  rw [Subsingleton.elim (Opens.leSupr W x ≫ k) (i x)]
  have hres := heq x
  rwa [Subsingleton.elim (j x) (i x)] at hres

/-- Exercise 2.1. Sections on the smallest open neighborhood map bijectively to the stalk.

Math Workspace anchor: h-5e0b551f165704d4 -/
theorem germ_bijective_of_le_all_neighborhoods (F : X.Presheaf (Type u)) {x : X}
    {N : Opens X} (hx : x ∈ N) (hmin : ∀ U : Opens X, x ∈ U → N ≤ U) :
    Function.Bijective (F.germ N x hx) := by
  constructor
  · intro s t h
    obtain ⟨W, hxW, i, j, heq⟩ := F.germ_eq x hx hx s t h
    have hWN : W = N := le_antisymm i.le (hmin W hxW)
    subst W
    rw [Subsingleton.elim i (𝟙 N), Subsingleton.elim j (𝟙 N), op_id] at heq
    change F.map (𝟙 (op N)) s = F.map (𝟙 (op N)) t at heq
    simpa only [FunctorToTypes.map_id_apply] using heq
  · intro a
    obtain ⟨U, hxU, s, rfl⟩ := F.germ_exist x a
    let i : N ⟶ U := homOfLE (hmin U hxU)
    exact ⟨F.map i.op s, F.germ_res_apply i x hx s⟩

/-- The singleton containing the open point of the Sierpiński space.

Math Workspace anchor: h-5e0b551f165704d4 -/
def sierpinskiOpenPoint : Opens Prop := ⟨{True}, isOpen_singleton_true⟩

/-- Exercise 2.1. At the closed point of the two-point space, the stalk is the space
of global sections.

Math Workspace anchor: h-5e0b551f165704d4 -/
theorem sierpinski_germ_false_bijective (F : (TopCat.of Prop).Presheaf (Type 0)) :
    Function.Bijective (F.germ ⊤ False (by trivial)) := by
  apply germ_bijective_of_le_all_neighborhoods
  intro U hU
  have h := U.isOpen.mem_nhds hU
  rw [nhds_false] at h
  intro y _
  change y ∈ (U : Set Prop)
  rw [Filter.mem_top.mp h]
  exact Set.mem_univ y

/-- Exercise 2.1. At the open point of the two-point space, the stalk is the sections
on its open singleton.

Math Workspace anchor: h-5e0b551f165704d4 -/
theorem sierpinski_germ_true_bijective (F : (TopCat.of Prop).Presheaf (Type 0)) :
    Function.Bijective (F.germ sierpinskiOpenPoint True (by rfl)) := by
  apply germ_bijective_of_le_all_neighborhoods
  intro U hU y hy
  change y = True at hy
  exact hy ▸ hU

/-- The set of points where two sections define the same germ.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
def germAgreementSet {U : Opens X} (s t : F.obj (op U)) : Set X :=
  {x | ∃ hx : x ∈ U, F.germ U x hx s = F.germ U x hx t}

/-- Exercise 2.4. Equality of two germs persists on an open neighborhood of the point.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
theorem isOpen_germAgreementSet {U : Opens X} (s t : F.obj (op U)) :
    IsOpen (germAgreementSet (F := F) s t) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hx, hst⟩
  obtain ⟨W, hxW, i, j, heq⟩ := F.germ_eq x hx hx s t hst
  exact ⟨W, fun y hy => ⟨i.le hy, F.germ_ext W hy i j heq⟩, W.isOpen, hxW⟩

/-- Regard the germ-agreement set as an open subset of the base space.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
def germAgreementOpen {U : Opens X} (s t : F.obj (op U)) : Opens X :=
  ⟨germAgreementSet (F := F) s t, isOpen_germAgreementSet (F := F) s t⟩

/-- The germ-agreement open lies in the domain of the two sections.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
theorem germAgreementOpen_le {U : Opens X} (s t : F.obj (op U)) :
    germAgreementOpen (F := F) s t ≤ U := fun _ hx => hx.choose

/-- Exercise 2.4. A subopen lies in the germ-agreement open exactly when the actual
restricted sections agree there, for a separated presheaf.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
theorem le_germAgreementOpen_iff
    (hF : Presieve.IsSeparated (Opens.grothendieckTopology X) F)
    {U V : Opens X} (i : V ⟶ U) (s t : F.obj (op U)) :
    V ≤ germAgreementOpen (F := F) s t ↔ F.map i.op s = F.map i.op t := by
  constructor
  · intro h
    apply eq_of_germ_eq_of_isSeparated hF V
    intro x
    obtain ⟨hx, heq⟩ := h x.2
    exact (F.germ_res_apply i x.1 x.2 s).trans
      (heq.trans (F.germ_res_apply i x.1 x.2 t).symm)
  · intro h x hx
    exact ⟨i.le hx, F.germ_ext V hx i i h⟩

/-- The largest subopen on which two sections in a separated presheaf agree.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
theorem isGreatest_germAgreementOpen
    (hF : Presieve.IsSeparated (Opens.grothendieckTopology X) F)
    {U : Opens X} (s t : F.obj (op U)) :
    IsGreatest {V : Opens X | ∃ i : V ⟶ U, F.map i.op s = F.map i.op t}
      (germAgreementOpen (F := F) s t) := by
  refine ⟨⟨homOfLE (germAgreementOpen_le (F := F) s t), ?_⟩, ?_⟩
  · exact (le_germAgreementOpen_iff hF _ s t).mp le_rfl
  · rintro V ⟨i, h⟩
    exact (le_germAgreementOpen_iff hF i s t).mpr h

private abbrev realPresheaf := TopCat.presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)

/-- The entire-open identity section of the continuous-function sheaf on the real line.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
def realGlobalIdentity : realPresheaf.obj (op ⊤) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The entire-open zero section of the continuous-function sheaf on the real line.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
def realGlobalZero : realPresheaf.obj (op ⊤) :=
  TopCat.ofHom ⟨fun _ => 0, continuous_const⟩

/-- Exercise 2.4. The identity and zero functions have different germs at every real point.

Math Workspace anchor: h-af2ef51fc3f600a5 -/
theorem germAgreementOpen_real_identity_zero :
    germAgreementOpen (F := realPresheaf) realGlobalIdentity realGlobalZero = ⊥ := by
  ext x
  change x ∈ germAgreementOpen (F := realPresheaf) realGlobalIdentity realGlobalZero ↔ False
  refine ⟨?_, False.elim⟩
  rintro ⟨hx, hst⟩
  obtain ⟨W, hxW, i, j, heq⟩ := realPresheaf.germ_eq x hx hx _ _ hst
  have hW : (W : Set ℝ) ⊆ {0} := by
    intro y hy
    exact congrArg (fun k : (Opens.toTopCat (TopCat.of ℝ)).obj W ⟶ TopCat.of ℝ => k ⟨y, hy⟩) heq
  have hx₀ : x = 0 := hW hxW
  have hset : (W : Set ℝ) = {0} :=
    hW.antisymm (Set.singleton_subset_iff.mpr (hx₀ ▸ hxW))
  have hopen : IsOpen ({0} : Set ℝ) := hset ▸ W.isOpen
  exact (not_isOpen_singleton (0 : ℝ) hopen).elim

end MathLibrary.SheafTheory
