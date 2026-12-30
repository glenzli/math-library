import Mathlib.Topology.Homotopy.Basic

namespace MathLibrary.AlgebraicTopology

open Topology unitInterval

noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The pairs identified in the disjoint union that presents a mapping cylinder. -/
inductive MappingCylinderGlue (f : C(X, Y)) : (X × I ⊕ Y) → (X × I ⊕ Y) → Prop
  | zero (x : X) : MappingCylinderGlue f (.inl (x, 0)) (.inr (f x))

/-- The mapping cylinder has the quotient topology on `(X × I) ⊕ Y`. -/
abbrev MappingCylinder (f : C(X, Y)) := Quot (MappingCylinderGlue f)

namespace MappingCylinder

variable (f : C(X, Y))

def quotient_map : C(X × I ⊕ Y, MappingCylinder f) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem quotient_map_isQuotientMap : IsQuotientMap (quotient_map f) :=
  isQuotientMap_quot_mk

/-- The quotient map on the cylinder summand. -/
def cylinder : C(X × I, MappingCylinder f) :=
  (quotient_map f).comp ⟨Sum.inl, continuous_inl⟩

/-- The map from the target summand. -/
def base : C(Y, MappingCylinder f) :=
  (quotient_map f).comp ⟨Sum.inr, continuous_inr⟩

/-- The map from the top of the cylinder. -/
def top : C(X, MappingCylinder f) :=
  (cylinder f).comp ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩

@[simp] theorem cylinder_zero (x : X) : cylinder f (x, 0) = base f (f x) :=
  Quot.sound (MappingCylinderGlue.zero x)

/-- Continuous maps on the two summands descend when they agree at every glued pair. -/
def lift (g : C(X × I, Z)) (h : C(Y, Z)) (agree : ∀ x, g (x, 0) = h (f x)) :
    C(MappingCylinder f, Z) := by
  let respects : ∀ a b, MappingCylinderGlue f a b → Sum.elim g h a = Sum.elim g h b := by
    intro a b hab
    cases hab with
    | zero x => exact agree x
  exact ⟨Quot.lift (Sum.elim g h) respects,
    continuous_quot_lift respects (continuous_sum_dom.mpr ⟨g.continuous, h.continuous⟩)⟩

/-- Collapsing each cylinder line sends it to its attaching point. -/
def retraction : C(MappingCylinder f, Y) :=
  lift f (f.comp ContinuousMap.fst) (ContinuousMap.id Y) (fun _ => rfl)

@[simp] theorem retraction_cylinder (x : X) (t : I) : retraction f (cylinder f (x, t)) = f x :=
  rfl

@[simp] theorem retraction_comp_base : (retraction f).comp (base f) = ContinuousMap.id Y :=
  ContinuousMap.ext fun _ => rfl

@[simp] theorem retraction_comp_top : (retraction f).comp (top f) = f :=
  ContinuousMap.ext fun _ => rfl

theorem base_embedding : IsEmbedding (base f) :=
  (show Function.LeftInverse (retraction f) (base f) from fun _ => rfl).isEmbedding
    (retraction f).continuous (base f).continuous

open Classical in
private def unglued_coordinate : MappingCylinder f → Option X :=
  Quot.lift (Sum.elim (fun p : X × I => if p.2 = 0 then none else some p.1) (fun _ => none)) (by
    intro a b hab
    cases hab with
    | zero x => simp)

private theorem unglued_coordinate_top (x : X) : unglued_coordinate f (top f x) = some x := by
  classical
  change (if (1 : I) = 0 then none else some x) = some x
  simp

/-- An open subset of the top extends to the same open strip above time zero. -/
private theorem open_strip {U : Set X} (hU : IsOpen U) :
    IsOpen (unglued_coordinate f ⁻¹' (Option.some '' U)) := by
  classical
  apply (quotient_map_isQuotientMap f).isOpen_preimage.mp
  rw [isOpen_sum_iff]
  have left_eq : Sum.inl ⁻¹' ((quotient_map f) ⁻¹' (unglued_coordinate f ⁻¹' (Option.some '' U))) =
      Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' ({(0 : I)}ᶜ : Set I) := by
    ext ⟨x, t⟩
    by_cases ht : t = 0 <;> simp [quotient_map, unglued_coordinate, Set.mem_image, ht]
  have right_eq : Sum.inr ⁻¹' ((quotient_map f) ⁻¹' (unglued_coordinate f ⁻¹' (Option.some '' U))) =
      (∅ : Set Y) := by
    ext y
    simp [quotient_map, unglued_coordinate, Set.mem_image]
  rw [left_eq, right_eq]
  exact ⟨(hU.preimage continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd),
    isOpen_empty⟩

theorem top_embedding : IsEmbedding (top f) := by
  refine ⟨(isInducing_iff _).mpr (TopologicalSpace.ext_iff.mpr fun U => ?_), ?_⟩
  · rw [isOpen_induced_iff]
    constructor
    · intro hU
      refine ⟨unglued_coordinate f ⁻¹' (Option.some '' U), open_strip f hU, ?_⟩
      ext x
      simp [unglued_coordinate_top, Set.mem_image]
    · rintro ⟨V, hV, rfl⟩
      exact hV.preimage (top f).continuous
  · intro x y hxy
    have h := congrArg (unglued_coordinate f) hxy
    simpa only [unglued_coordinate_top, Option.some.injEq] using h

private def shrink_time (s t : I) : I := unitInterval.symm s * t

private theorem continuous_shrink_time : Continuous (fun p : I × I => shrink_time p.1 p.2) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun p : I × I => (1 - (p.1 : ℝ)) * (p.2 : ℝ))
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)

private def contract_at (s : I) : C(MappingCylinder f, MappingCylinder f) :=
  lift f ((cylinder f).comp ⟨fun p => (p.1, shrink_time s p.2), continuous_fst.prodMk
    (continuous_shrink_time.comp (continuous_const.prodMk continuous_snd))⟩) (base f) (by
      intro x
      change cylinder f (x, shrink_time s 0) = base f (f x)
      rw [shrink_time, mul_zero, cylinder_zero])

private theorem continuous_contract :
    Continuous (fun p : I × MappingCylinder f => contract_at f p.1 p.2) := by
  apply (quotient_map_isQuotientMap f).continuous_lift_prod_right
  let onSummands : (I × (X × I)) ⊕ (I × Y) → MappingCylinder f :=
    Sum.elim (fun p => cylinder f (p.2.1, shrink_time p.1 p.2.2)) (fun p => base f p.2)
  have continuous_onSummands : Continuous onSummands := by
    refine continuous_sum_dom.mpr ⟨?_, (base f).continuous.comp continuous_snd⟩
    exact (cylinder f).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_shrink_time.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have formula : (fun p : I × (X × I ⊕ Y) => contract_at f p.1 (quotient_map f p.2)) =
      onSummands ∘ Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨s, p | y⟩ <;> rfl
  rw [formula]
  exact continuous_onSummands.comp Homeomorph.prodSumDistrib.continuous

/-- Math Workspace anchor: h-2929ebe5265aabf7. Contract the mapping cylinder onto the target
summand by multiplying its cylinder coordinate by `1 - s` and fixing that summand. -/
def deformation :
    (ContinuousMap.id (MappingCylinder f)).HomotopyRel ((base f).comp (retraction f))
      (Set.range (base f)) where
  toHomotopy :=
    { toFun := fun p => contract_at f p.1 p.2
      continuous_toFun := continuous_contract f
      map_zero_left := by
        intro z
        refine Quot.inductionOn z ?_
        rintro (⟨x, t⟩ | y)
        · change cylinder f (x, shrink_time 0 t) = cylinder f (x, t)
          rw [shrink_time, unitInterval.symm_zero, one_mul]
        · rfl
      map_one_left := by
        intro z
        refine Quot.inductionOn z ?_
        rintro (⟨x, t⟩ | y)
        · change cylinder f (x, shrink_time 1 t) = base f (f x)
          rw [shrink_time, unitInterval.symm_one, zero_mul, cylinder_zero]
        · rfl }
  prop' := by
    rintro _ _ ⟨y, rfl⟩
    rfl

theorem deformation_cylinder (s t : I) (x : X) :
    deformation f (s, cylinder f (x, t)) = cylinder f (x, unitInterval.symm s * t) := rfl

theorem deformation_base (s : I) (y : Y) : deformation f (s, base f y) = base f y := rfl

/-- Math Workspace anchor: h-166ecef45d4f0f1c. The mapping cylinder of the identity is the
product cylinder, with the target summand at time zero. -/
def id_homeomorph (X : Type*) [TopologicalSpace X] :
    MappingCylinder (ContinuousMap.id X) ≃ₜ X × I := by
  let bottom : C(X, X × I) := ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩
  let collapse := lift (ContinuousMap.id X) (ContinuousMap.id (X × I)) bottom (fun _ => rfl)
  refine
    { toFun := collapse
      invFun := cylinder (ContinuousMap.id X)
      left_inv := ?_
      right_inv := fun _ => rfl
      continuous_toFun := collapse.continuous
      continuous_invFun := (cylinder (ContinuousMap.id X)).continuous }
  intro z
  refine Quot.inductionOn z ?_
  rintro (⟨x, t⟩ | y)
  · rfl
  · exact cylinder_zero (ContinuousMap.id X) y

theorem id_homeomorph_cylinder (x : X) (t : I) :
    id_homeomorph X (cylinder (ContinuousMap.id X) (x, t)) = (x, t) := rfl

theorem id_homeomorph_base (x : X) :
    id_homeomorph X (base (ContinuousMap.id X) x) = (x, 0) := rfl

theorem id_homeomorph_symm_apply (p : X × I) :
    (id_homeomorph X).symm p = cylinder (ContinuousMap.id X) p := rfl

theorem id_homeomorph_base_range :
    Set.range (id_homeomorph X ∘ base (ContinuousMap.id X)) = Set.univ ×ˢ {(0 : I)} := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨y, h⟩
    change (y, 0) = (x, t) at h
    exact ⟨Set.mem_univ _, Set.mem_singleton_iff.mpr (congrArg Prod.snd h).symm⟩
  · rintro ⟨_, ht⟩
    obtain rfl := Set.mem_singleton_iff.mp ht
    exact ⟨x, rfl⟩

end MappingCylinder

end

end MathLibrary.AlgebraicTopology
