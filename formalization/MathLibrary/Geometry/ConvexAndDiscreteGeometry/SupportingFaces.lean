import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceProjection
import Mathlib.Analysis.Convex.Exposed

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The face cut out by a supporting level is its intersection with the original set.
Math Workspace anchor: h-e3d199b9d8158b6d
-/
def supportFace (C : Set E) (a : E) (b : ℝ) : Set E := C ∩ normalHyperplane a b

/--
The supporting-face level condition is equality in the corresponding inequality.
Math Workspace anchor: h-e3d199b9d8158b6d
-/
theorem mem_supportFace {C : Set E} {a x : E} {b : ℝ} :
    x ∈ supportFace C a b ↔ x ∈ C ∧ ⟪a, x⟫ = b := by
  exact and_congr_right fun _ => mem_normalHyperplane

/--
For a normal vector, the supporting-hyperplane definition is equivalent to validity and contact.
Math Workspace anchor: h-e3d199b9d8158b6d
-/
theorem isSupportingHyperplane_inner_iff {C : Set E} {a : E} {b : ℝ} :
    IsSupportingHyperplane C (innerSL ℝ a).toLinearMap b ↔
      a ≠ 0 ∧ C ⊆ innerHalfspace a b ∧ (supportFace C a b).Nonempty := by
  constructor
  · intro h
    obtain ⟨hside, x, hx, heq⟩ := supportingHyperplane_side h
    refine ⟨?_, hside, ⟨x, mem_supportFace.mpr ⟨hx, heq⟩⟩⟩
    rintro rfl
    apply h.1
    ext y
    simp
  · rintro ⟨ha, hside, x, hx⟩
    obtain ⟨hxC, heq⟩ := mem_supportFace.mp hx
    refine ⟨?_, supportValue_eq_of_isGreatest ⟨⟨x, hxC, heq⟩, ?_⟩, ⟨x, hxC, heq⟩⟩
    · intro hzero
      have h := LinearMap.congr_fun hzero a
      change ⟪a, a⟫ = 0 at h
      rw [real_inner_self_eq_norm_sq] at h
      exact (pow_pos (norm_pos_iff.mpr ha) 2).ne' h
    · rintro _ ⟨y, hy, rfl⟩
      exact hside hy

/--
The book calls a proper supporting face exposed. Contact is included in the supporting condition.
Math Workspace anchor: h-e3d199b9d8158b6d
-/
def IsProperExposedFace (C F : Set E) : Prop :=
  F ≠ C ∧ ∃ a : E, ∃ b : ℝ,
    IsSupportingHyperplane C (innerSL ℝ a).toLinearMap b ∧ F = supportFace C a b

/--
The equality set of a valid row is the Mathlib exposed set for the corresponding functional.
Math Workspace anchor: h-0217014f1df19227
-/
theorem supportFace_isExposed {C : Set E} {a : E} {b : ℝ} (hside : C ⊆ innerHalfspace a b) :
    IsExposed ℝ C (supportFace C a b) := by
  rintro ⟨p, hp⟩
  obtain ⟨hpC, heq⟩ := mem_supportFace.mp hp
  refine ⟨innerSL ℝ a, ?_⟩
  ext x
  rw [mem_supportFace]
  change (x ∈ C ∧ ⟪a, x⟫ = b) ↔ x ∈ C ∧ ∀ y ∈ C, ⟪a, y⟫ ≤ ⟪a, x⟫
  constructor
  · rintro ⟨hx, hxlevel⟩
    exact ⟨hx, fun y hy => hxlevel ▸ hside hy⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, le_antisymm (hside hx) (heq ▸ hmax p hpC)⟩

/--
A nonempty proper equality set of a valid row is a convex face exposed by a supporting hyperplane.
Math Workspace anchor: h-0217014f1df19227
-/
theorem valid_level_properExposedFace {C : Set E} {a : E} {b : ℝ} (hC : Convex ℝ C)
    (hside : C ⊆ innerHalfspace a b) (hcontact : (supportFace C a b).Nonempty)
    (hproper : supportFace C a b ≠ C) :
    IsProperExposedFace C (supportFace C a b) ∧
      Convex ℝ (supportFace C a b) ∧ IsExtreme ℝ C (supportFace C a b) := by
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := hcontact
    have hb : (0 : ℝ) = b := by simpa only [inner_zero_left] using (mem_supportFace.mp hp).2
    apply hproper
    ext x
    simp [mem_supportFace, ← hb]
  have hExp := supportFace_isExposed hside
  exact ⟨⟨hproper, a, b, isSupportingHyperplane_inner_iff.mpr ⟨ha, hside, hcontact⟩, rfl⟩,
    hExp.convex hC, hExp.isExtreme⟩

/--
A positive linear combination of valid rows stays valid, and equality holds exactly when all the
participating rows are equalities.
Math Workspace anchor: h-50f4734a9cc6677f
-/
theorem weighted_supportFace (rows : Finset ι) (w : ι → ℝ) (a : ι → E) (b : ι → ℝ) {C : Set E}
    (hw : ∀ i ∈ rows, 0 < w i) (hvalid : ∀ i ∈ rows, C ⊆ innerHalfspace (a i) (b i)) :
    C ⊆ innerHalfspace (∑ i ∈ rows, w i • a i) (∑ i ∈ rows, w i * b i) ∧
      supportFace C (∑ i ∈ rows, w i • a i) (∑ i ∈ rows, w i * b i) =
        {x ∈ C | ∀ i ∈ rows, ⟪a i, x⟫ = b i} := by
  have hslack (x : E) : (∑ i ∈ rows, w i * b i) - ⟪∑ i ∈ rows, w i • a i, x⟫ =
      ∑ i ∈ rows, w i * (b i - ⟪a i, x⟫) := by
    simp only [sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib, mul_sub]
  have hnonneg (x : E) (hx : x ∈ C) (i : ι) (hi : i ∈ rows) :
      0 ≤ w i * (b i - ⟪a i, x⟫) :=
    mul_nonneg (hw i hi).le (sub_nonneg.mpr (hvalid i hi hx))
  refine ⟨?_, ?_⟩
  · intro x hx
    exact sub_nonneg.mp ((Finset.sum_nonneg (hnonneg x hx)).trans_eq (hslack x).symm)
  · ext x
    simp only [mem_supportFace, mem_setOf_eq]
    refine and_congr_right fun hx => ⟨?_, ?_⟩
    · intro heq i hi
      have hzero : ∑ j ∈ rows, w j * (b j - ⟪a j, x⟫) = 0 := by
        rw [← hslack, heq, sub_self]
      have hiZero := (Finset.sum_eq_zero_iff_of_nonneg (hnonneg x hx)).mp hzero i hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hiZero).resolve_left (hw i hi).ne')).symm
    · intro heq
      have hs : ∑ i ∈ rows, w i * (b i - ⟪a i, x⟫) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [heq i hi, sub_self, mul_zero]
      exact (sub_eq_zero.mp ((hslack x).trans hs)).symm

/--
When the simultaneous equality set is nonempty and proper, the combined row exposes it.
Math Workspace anchor: h-50f4734a9cc6677f
-/
theorem weighted_levels_properExposed (rows : Finset ι) (w : ι → ℝ) (a : ι → E) (b : ι → ℝ)
    {C : Set E} (hC : Convex ℝ C) (hw : ∀ i ∈ rows, 0 < w i)
    (hvalid : ∀ i ∈ rows, C ⊆ innerHalfspace (a i) (b i))
    (hne : {x ∈ C | ∀ i ∈ rows, ⟪a i, x⟫ = b i}.Nonempty)
    (hproper : {x ∈ C | ∀ i ∈ rows, ⟪a i, x⟫ = b i} ≠ C) :
    IsProperExposedFace C {x ∈ C | ∀ i ∈ rows, ⟪a i, x⟫ = b i} := by
  obtain ⟨hbound, hface⟩ := weighted_supportFace rows w a b hw hvalid
  rw [← hface] at hne hproper ⊢
  exact (valid_level_properExposedFace hC hbound hne hproper).1

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
