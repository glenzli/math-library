import MathLibrary.AlgebraicTopology.DiskCylinderRetraction

namespace MathLibrary.AlgebraicTopology.DiskCellAttachment

open DiskCylinderRetraction (Disk)
open Relation Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]
variable {Y : Type*} [TopologicalSpace Y] {ι : Type*}

abbrev Interior (E : Type*) [NormedAddCommGroup E] := ↥(Metric.ball (0 : E) 1)

abbrev Boundary (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)

abbrev DiskSum (E : Type*) [NormedAddCommGroup E] (ι : Type*) (Y : Type*) :=
  Y ⊕ (Σ _ : ι, Disk E)

variable (φ : ι → C(Boundary E, Y))

/-- The generating identifications in the disjoint union, one for each boundary point. -/
def identification (a b : DiskSum E ι Y) : Prop :=
  ∃ (i : ι) (x : Boundary E), a = .inr ⟨i, inclusion Metric.sphere_subset_closedBall x⟩ ∧
    b = .inl (φ i x)

private theorem mem_ball_of_not_mem_sphere (x : Disk E)
    (hx : (x : E) ∉ Metric.sphere 0 1) : (x : E) ∈ Metric.ball 0 1 :=
  lt_of_le_of_ne x.property hx

open scoped Classical in
private def label : DiskSum E ι Y → Y ⊕ (Σ _ : ι, Interior E)
  | .inl y => .inl y
  | .inr ⟨i, x⟩ =>
    if h : (x : E) ∈ Metric.sphere 0 1 then .inl (φ i ⟨(x : E), h⟩)
    else .inr ⟨i, ⟨(x : E), mem_ball_of_not_mem_sphere x h⟩⟩

private theorem label_boundary (i : ι) (x : Boundary E) :
    label φ (.inr ⟨i, inclusion Metric.sphere_subset_closedBall x⟩) = .inl (φ i x) := by
  simp only [label, dif_pos x.property]

private theorem label_interior (i : ι) (x : Interior E) :
    label φ (.inr ⟨i, inclusion Metric.ball_subset_closedBall x⟩) = .inr ⟨i, x⟩ := by
  have hx : (x : E) ∉ Metric.sphere 0 1 :=
    fun h => (ne_of_lt (Metric.mem_ball.mp x.property)) (Metric.mem_sphere.mp h)
  simp only [label, dif_neg hx]

private def representative : Y ⊕ (Σ _ : ι, Interior E) → DiskSum E ι Y
  | .inl y => .inl y
  | .inr ⟨i, x⟩ => .inr ⟨i, inclusion Metric.ball_subset_closedBall x⟩

private theorem eqvGen_representative (a : DiskSum E ι Y) :
    EqvGen (identification φ) a (representative (label φ a)) := by
  rcases a with y | ⟨i, x⟩
  · exact EqvGen.refl _
  · by_cases hx : (x : E) ∈ Metric.sphere 0 1
    · apply EqvGen.rel
      exact ⟨i, ⟨(x : E), hx⟩, rfl, by simp only [label, dif_pos hx, representative]⟩
    · simpa only [label, dif_neg hx, representative] using
        (EqvGen.refl (r := identification φ) (Sum.inr ⟨i, x⟩))

/-- Each class is an old point with all boundary points attached to it, or one interior point. -/
private theorem identification_eqvGen_iff {a b : DiskSum E ι Y} :
    EqvGen (identification φ) a b ↔ label φ a = label φ b := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨i, x, rfl, rfl⟩ := h
      exact label_boundary φ i x
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · intro h
    have hb := eqvGen_representative φ b
    rw [← h] at hb
    exact EqvGen.trans _ _ _ (eqvGen_representative φ a) (EqvGen.symm _ _ hb)

/-- Math Workspace anchor: h-ff25d147b280f8d3. Attach the disks using the quotient topology
for the generated boundary identifications. -/
abbrev Attachment := Quotient (EqvGen.setoid (identification φ))

private def projection (a : DiskSum E ι Y) : Attachment φ :=
  Quotient.mk (EqvGen.setoid (identification φ)) a

private theorem projection_eq_iff {a b : DiskSum E ι Y} :
    projection φ a = projection φ b ↔ label φ a = label φ b :=
  ⟨fun h => (identification_eqvGen_iff φ).mp (Quotient.exact h),
    fun h => Quotient.sound ((identification_eqvGen_iff φ).mpr h)⟩

/-- Inclusion of the space to which the disks are attached. -/
def baseInclusion (y : Y) : Attachment φ := projection φ (.inl y)

/-- The characteristic map is the inclusion of the given disk followed by the quotient. -/
def characteristic (i : ι) (x : Disk E) : Attachment φ := projection φ (.inr ⟨i, x⟩)

theorem characteristic_boundary (i : ι) (x : Boundary E) :
    characteristic φ i (inclusion Metric.sphere_subset_closedBall x) = baseInclusion φ (φ i x) :=
  Quotient.sound (EqvGen.rel _ _ ⟨i, x, rfl, rfl⟩)

theorem continuous_characteristic (i : ι) : Continuous (characteristic φ i) :=
  continuous_quotient_mk'.comp (continuous_inr.comp continuous_sigmaMk)

private theorem continuous_baseInclusion : Continuous (baseInclusion φ) :=
  continuous_quotient_mk'.comp continuous_inl

private theorem baseInclusion_injective : Function.Injective (baseInclusion φ) := by
  intro x y h
  exact Sum.inl.inj ((projection_eq_iff φ).mp h)

private theorem characteristic_eq_base {i : ι} {d : Disk E} {y : Y} :
    characteristic φ i d = baseInclusion φ y ↔
      ∃ x : Boundary E, (x : E) = (d : E) ∧ φ i x = y := by
  constructor
  · intro h
    have he := (projection_eq_iff φ).mp h
    change label φ (.inr ⟨i, d⟩) = .inl y at he
    simp only [label] at he
    split at he
    · exact ⟨⟨(d : E), by assumption⟩, rfl, Sum.inl.inj he⟩
    · contradiction
  · rintro ⟨x, hx, rfl⟩
    have hd : d = inclusion Metric.sphere_subset_closedBall x := Subtype.ext hx.symm
    rw [hd, characteristic_boundary]

theorem isOpen_attachment_iff (U : Set (Attachment φ)) :
    IsOpen U ↔ IsOpen (baseInclusion φ ⁻¹' U) ∧ ∀ i, IsOpen (characteristic φ i ⁻¹' U) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage, isOpen_sum_iff, isOpen_sigma_iff]
  rfl

private theorem isClosed_attachment_iff (F : Set (Attachment φ)) :
    IsClosed F ↔ IsClosed (baseInclusion φ ⁻¹' F) ∧ ∀ i, IsClosed (characteristic φ i ⁻¹' F) := by
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage, isClosed_sum_iff, isClosed_sigma_iff]
  rfl

/-- The old space is a closed embedded subspace of the attachment. -/
theorem isClosedEmbedding_baseInclusion : IsClosedEmbedding (baseInclusion φ) := by
  refine .of_continuous_injective_isClosedMap (continuous_baseInclusion φ)
    (baseInclusion_injective φ) fun F hF => ?_
  rw [isClosed_attachment_iff, preimage_image_eq _ (baseInclusion_injective φ)]
  refine ⟨hF, fun i => ?_⟩
  have he : characteristic φ i ⁻¹' (baseInclusion φ '' F) =
      inclusion Metric.sphere_subset_closedBall '' (φ i ⁻¹' F) := by
    ext d
    constructor
    · rintro ⟨y, hy, hd⟩
      obtain ⟨x, hx, rfl⟩ := (characteristic_eq_base φ).mp hd.symm
      exact ⟨x, hy, Subtype.ext hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ i x, hx, (characteristic_boundary φ i x).symm⟩
  rw [he]
  exact Metric.isClosed_sphere.isClosedMap_inclusion Metric.sphere_subset_closedBall _
    (hF.preimage (φ i).continuous)

/-- The characteristic map restricted to the open disk. -/
def openCharacteristic (i : ι) (x : Interior E) : Attachment φ :=
  characteristic φ i (inclusion Metric.ball_subset_closedBall x)

private theorem characteristic_eq_openCharacteristic {i j : ι} {d : Disk E} {x : Interior E} :
    characteristic φ j d = openCharacteristic φ i x ↔ j = i ∧ (d : E) = (x : E) := by
  constructor
  · intro h
    have he := (projection_eq_iff φ).mp h
    change label φ (.inr ⟨j, d⟩) =
      label φ (.inr ⟨i, inclusion Metric.ball_subset_closedBall x⟩) at he
    rw [label_interior, label] at he
    split at he
    · contradiction
    · have hp := Sum.inr.inj he
      exact ⟨congrArg Sigma.fst hp, congrArg (fun p : Σ _ : ι, Interior E => (p.2 : E)) hp⟩
  · rintro ⟨rfl, h⟩
    have hd : d = inclusion Metric.ball_subset_closedBall x := Subtype.ext h
    exact congrArg (characteristic φ _) hd

private theorem base_ne_openCharacteristic (y : Y) (i : ι) (x : Interior E) :
    baseInclusion φ y ≠ openCharacteristic φ i x := by
  intro h
  have he := (projection_eq_iff φ).mp h
  change Sum.inl y = label φ (.inr ⟨i, inclusion Metric.ball_subset_closedBall x⟩) at he
  rw [label_interior] at he
  contradiction

theorem isOpenMap_openCharacteristic (i : ι) : IsOpenMap (openCharacteristic φ i) := by
  intro U hU
  rw [isOpen_attachment_iff]
  constructor
  · have h : baseInclusion φ ⁻¹' (openCharacteristic φ i '' U) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro y ⟨x, _, h⟩
      exact base_ne_openCharacteristic φ y i x h.symm
    rw [h]
    exact isOpen_empty
  · intro j
    by_cases hji : j = i
    · subst j
      have h : characteristic φ i ⁻¹' (openCharacteristic φ i '' U) =
          inclusion Metric.ball_subset_closedBall '' U := by
        ext d
        constructor
        · rintro ⟨x, hx, he⟩
          exact ⟨x, hx, Subtype.ext ((characteristic_eq_openCharacteristic φ).mp he.symm).2.symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [h]
      exact Metric.isOpen_ball.isOpenMap_inclusion Metric.ball_subset_closedBall U hU
    · have h : characteristic φ j ⁻¹' (openCharacteristic φ i '' U) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        rintro d ⟨x, _, h⟩
        exact hji ((characteristic_eq_openCharacteristic φ).mp h.symm).1
      rw [h]
      exact isOpen_empty

theorem isOpenEmbedding_openCharacteristic (i : ι) :
    IsOpenEmbedding (openCharacteristic φ i) :=
  .of_continuous_injective_isOpenMap
    ((continuous_characteristic φ i).comp (continuous_inclusion Metric.ball_subset_closedBall))
    (fun _ _ h => Subtype.ext ((characteristic_eq_openCharacteristic φ).mp h).2)
    (isOpenMap_openCharacteristic φ i)

/-- Each open cell inherits the open disk topology from its characteristic map. -/
def openCellHomeomorph (i : ι) : Interior E ≃ₜ range (openCharacteristic φ i) :=
  (isOpenEmbedding_openCharacteristic φ i).isEmbedding.toHomeomorph

/-- The closed zero-dimensional disk consists of one point and its boundary is empty. -/
theorem zero_disk_and_boundary :
    Nonempty (Disk (EuclideanSpace ℝ (Fin 0))) ∧ Subsingleton (Disk (EuclideanSpace ℝ (Fin 0))) ∧
      IsEmpty (Boundary (EuclideanSpace ℝ (Fin 0))) := by
  refine ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩, inferInstance, ⟨fun x => ?_⟩⟩
  have hx : (x : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
  have h := Metric.mem_sphere.mp x.property
  rw [hx, dist_self] at h
  exact zero_ne_one h

end

end MathLibrary.AlgebraicTopology.DiskCellAttachment
