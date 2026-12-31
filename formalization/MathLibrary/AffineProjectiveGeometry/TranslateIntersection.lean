import MathLibrary.AffineProjectiveGeometry.AffineLinesAndPlanes

namespace MathLibrary.AffineProjectiveGeometry.TranslateIntersection

open AffineLinesAndPlanes (Space3)
open AffineSubspace

section General

variable {k E P : Type*} [Ring k] [AddCommGroup E] [Module k E] [AddTorsor E P]
variable {p q r : P} {W U : Submodule k E}

/-- Once a common point is given, the direction of the intersection is the intersection of the directions. -/
theorem translate_inf_direction (hr : r ∈ mk' p W ⊓ mk' q U) :
    (mk' p W ⊓ mk' q U).direction = W ⊓ U := by
  simpa only [direction_mk'] using direction_inf_of_mem_inf hr

/-- Math Workspace anchor: h-be73e0149a591240. An intersection with a common point is the
translate of the common directions at that point. -/
theorem translate_inf_eq (hr : r ∈ mk' p W ⊓ mk' q U) : mk' p W ⊓ mk' q U = mk' r (W ⊓ U) := by
  rw [← translate_inf_direction hr]
  exact (mk'_eq hr).symm

/-- Two translates in the same direction coincide exactly when the base-point difference is in it. -/
theorem parallel_eq_iff : mk' p W = mk' q W ↔ q -ᵥ p ∈ W := by
  constructor
  · intro h
    exact mem_mk'.mp (h.symm ▸ self_mem_mk' q W)
  · intro h
    have hq : q ∈ mk' p W := mem_mk'.mpr h
    simpa only [direction_mk'] using (mk'_eq hq).symm

/-- A decomposition of the base-point difference constructs a common point from its first term. -/
theorem point_of_decomposition {w v : E} (hw : w ∈ W) (hv : v ∈ U) (h : q -ᵥ p = w + v) :
    w +ᵥ p ∈ mk' p W ⊓ mk' q U := by
  refine (mem_inf_iff _ _ _).mpr ⟨vadd_mem_mk' p hw, ?_⟩
  have hq : q = v +ᵥ (w +ᵥ p) := by
    calc
      q = (q -ᵥ p) +ᵥ p := (vsub_vadd q p).symm
      _ = _ := by rw [h, add_comm w v, add_vadd]
  have hr : w +ᵥ p = (-v) +ᵥ q := by rw [hq, ← add_vadd, neg_add_cancel, zero_vadd]
  rw [hr]
  exact vadd_mem_mk' q (U.neg_mem hv)

/-- Math Workspace anchor: h-5a352833484b2b32. Two translates meet exactly when the
base-point difference lies in the sum of directions. -/
theorem common_point_iff : ((mk' p W ⊓ mk' q U : AffineSubspace k P) : Set P).Nonempty ↔ q -ᵥ p ∈ W ⊔ U := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hp, hq⟩ := (mem_inf_iff _ _ _).mp hr
    refine Submodule.mem_sup.mpr ⟨r -ᵥ p, mem_mk'.mp hp, q -ᵥ r, ?_, ?_⟩
    · rw [← neg_vsub_eq_vsub_rev]
      exact U.neg_mem (mem_mk'.mp hq)
    · rw [add_comm, vsub_add_vsub_cancel]
  · intro h
    obtain ⟨w, hw, v, hv, he⟩ := Submodule.mem_sup.mp h
    exact ⟨w +ᵥ p, point_of_decomposition hw hv he.symm⟩

/-- Parallel translates are disjoint exactly when their base-point difference is outside the direction. -/
theorem parallel_disjoint_iff : Disjoint (mk' p W : Set P) (mk' q W : Set P) ↔ q -ᵥ p ∉ W := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  change ¬((mk' p W ⊓ mk' q W : AffineSubspace k P) : Set P).Nonempty ↔ _
  rw [common_point_iff, sup_idem]

end General

noncomputable section

/-- The direction vector of the fixed line in exercise 1.5. -/
def fixedVector : Space3 := (1, 1, 0)

/-- The direction vector of the varying line. -/
def movingVector : Space3 := (1, 0, 1)

/-- The fixed line with base point `(1,0,1)`. -/
def fixedLine : AffineSubspace ℝ Space3 := mk' (1, 0, 1) (ℝ ∙ fixedVector)

/-- The moving line with base point `(0,a,2)`. -/
def movingLine (a : ℝ) : AffineSubspace ℝ Space3 := mk' (0, a, 2) (ℝ ∙ movingVector)

/-- Applying the sum-of-directions criterion gives exactly one intersection parameter. -/
theorem intersection_parameter (a : ℝ) :
    ((fixedLine ⊓ movingLine a : AffineSubspace ℝ Space3) : Set Space3).Nonempty ↔ a = -2 := by
  rw [fixedLine, movingLine, common_point_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have h₁ := congrArg (fun x : Space3 => x.1) h
    have h₂ := congrArg (fun x : Space3 => x.2.1) h
    have h₃ := congrArg (fun x : Space3 => x.2.2) h
    norm_num [fixedVector, movingVector, vsub_eq_sub, smul_eq_mul] at h₁ h₂ h₃
    linarith
  · rintro rfl
    refine ⟨(-2 : ℝ) • fixedVector, Submodule.mem_span_singleton.mpr ⟨-2, rfl⟩,
      (1 : ℝ) • movingVector, Submodule.mem_span_singleton.mpr ⟨1, rfl⟩, ?_⟩
    ext <;> norm_num [fixedVector, movingVector, vsub_eq_sub, smul_eq_mul]

/-- The two line directions have zero intersection. -/
theorem intersect_directions : (ℝ ∙ fixedVector) ⊓ (ℝ ∙ movingVector) = (⊥ : Submodule ℝ Space3) := by
  ext x
  rw [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨t, he⟩ := Submodule.mem_span_singleton.mp hv
    have h₂ := congrArg (fun p : Space3 => p.2.1) he
    norm_num [fixedVector, movingVector, smul_eq_mul] at h₂
    rw [← h₂, zero_smul]
  · rintro rfl
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- The common point realized by the two line parameters `-2` and `-1`. -/
def crossingPoint : Space3 := (-1, -2, 1)

/-- The explicit point belongs to both translated lines. -/
theorem crossingPoint_mem : crossingPoint ∈ fixedLine ⊓ movingLine (-2) := by
  rw [mem_inf_iff, fixedLine, movingLine, mem_mk', mem_mk', Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  constructor
  · refine ⟨-2, ?_⟩
    ext <;> norm_num [fixedVector, crossingPoint, vsub_eq_sub, smul_eq_mul]
  · refine ⟨-1, ?_⟩
    ext <;> norm_num [movingVector, crossingPoint, vsub_eq_sub, smul_eq_mul]

/-- At the intersection parameter, the common point is unique. -/
theorem intersection_singleton :
    ((fixedLine ⊓ movingLine (-2) : AffineSubspace ℝ Space3) : Set Space3) = {crossingPoint} := by
  have h := translate_inf_eq (p := ((1, 0, 1) : Space3)) (q := ((0, -2, 2) : Space3))
    (W := ℝ ∙ fixedVector) (U := ℝ ∙ movingVector) crossingPoint_mem
  change fixedLine ⊓ movingLine (-2) = mk' crossingPoint ((ℝ ∙ fixedVector) ⊓ (ℝ ∙ movingVector)) at h
  rw [h, intersect_directions]
  ext x
  change x ∈ mk' crossingPoint (⊥ : Submodule ℝ Space3) ↔ x ∈ ({crossingPoint} : Set Space3)
  rw [mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq, Set.mem_singleton_iff]

/-- All other parameters give an empty intersection. -/
theorem intersection_empty {a : ℝ} (ha : a ≠ -2) : fixedLine ⊓ movingLine a = ⊥ := by
  apply (AffineSubspace.coe_eq_bot_iff _).mp
  rw [← Set.not_nonempty_iff_eq_empty, intersection_parameter]
  exact ha

end

end MathLibrary.AffineProjectiveGeometry.TranslateIntersection
