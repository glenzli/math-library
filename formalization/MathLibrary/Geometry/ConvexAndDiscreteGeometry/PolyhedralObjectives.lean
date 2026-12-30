import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralDirections
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingFaces
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
At a vertex of a polyhedron with another point, the sum of the active normals is nonzero and the
sum of their right-hand sides is attained only at that vertex.
Math Workspace anchor: h-a6e20010c4d2fd6c
-/
theorem extremePoint_activeSum_uniqueMax {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p : E}
    (hp : p ∈ (polyhedron rows a b).extremePoints ℝ) (hanother : ∃ q ∈ polyhedron rows a b, q ≠ p) :
    let I := activeRows rows a b p
    let c := ∑ i ∈ I, a i
    let β := ∑ i ∈ I, b i
    I.Nonempty ∧ c ≠ 0 ∧ polyhedron rows a b ⊆ innerHalfspace c β ∧
      supportFace (polyhedron rows a b) c β = {p} := by
  let I := activeRows rows a b p
  let c := ∑ i ∈ I, a i
  let β := ∑ i ∈ I, b i
  have hk := (mem_extremePoints_iff_activeKernel_eq_bot hp.1).mp hp
  have hside (i : ι) (hi : i ∈ I) : polyhedron rows a b ⊆ innerHalfspace (a i) (b i) :=
    fun _ hx => mem_polyhedron.mp hx i (mem_activeRows.mp hi).1
  obtain ⟨hbound, hface⟩ := weighted_supportFace I (fun _ => (1 : ℝ)) a b (fun _ _ => zero_lt_one) hside
  simp only [one_smul, one_mul] at hbound hface
  have hsingle : {x ∈ polyhedron rows a b | ∀ i ∈ I, ⟪a i, x⟫ = b i} = {p} := by
    ext x
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, hlevel⟩
      have hd : x - p ∈ activeKernel rows a b p := by
        apply mem_activeKernel.mpr
        intro i hi
        rw [inner_sub_right, hlevel i hi, (mem_activeRows.mp hi).2, sub_self]
      rw [hk, Submodule.mem_bot] at hd
      exact sub_eq_zero.mp hd
    · rintro rfl
      exact ⟨hp.1, fun _ hi => (mem_activeRows.mp hi).2⟩
  have hs : supportFace (polyhedron rows a b) c β = {p} := hface.trans hsingle
  have hpface : p ∈ supportFace (polyhedron rows a b) c β := hs.symm ▸ mem_singleton p
  have hβ := (mem_supportFace.mp hpface).2
  have hc : c ≠ 0 := by
    intro hzero
    obtain ⟨q, hq, hqp⟩ := hanother
    have hqface : q ∈ supportFace (polyhedron rows a b) c β := by
      refine mem_supportFace.mpr ⟨hq, ?_⟩
      simpa only [hzero, inner_zero_left] using hβ
    exact hqp (mem_singleton_iff.mp (hs ▸ hqface))
  have hI : I.Nonempty := by
    by_contra hempty
    exact hc (by simp [c, Finset.not_nonempty_iff_eq_empty.mp hempty])
  exact ⟨hI, hc, hbound, hs⟩

/--
On a polyhedron with another feasible point, a feasible point is extreme if and only if it is
the unique maximizer of a nonzero linear objective.
Math Workspace anchor: h-a6e20010c4d2fd6c
-/
theorem mem_extremePoints_iff_exists_unique_normal_maximum {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {p : E} (hp : p ∈ polyhedron rows a b) (hanother : ∃ q ∈ polyhedron rows a b, q ≠ p) :
    p ∈ (polyhedron rows a b).extremePoints ℝ ↔
      ∃ c : E, c ≠ 0 ∧ IsMaxOn (fun x => ⟪c, x⟫) (polyhedron rows a b) p ∧
        supportFace (polyhedron rows a b) c ⟪c, p⟫ = {p} := by
  constructor
  · intro he
    let I := activeRows rows a b p
    let c := ∑ i ∈ I, a i
    let β := ∑ i ∈ I, b i
    obtain ⟨_, hc, hbound, hface⟩ := extremePoint_activeSum_uniqueMax he hanother
    change c ≠ 0 at hc
    change polyhedron rows a b ⊆ innerHalfspace c β at hbound
    change supportFace (polyhedron rows a b) c β = {p} at hface
    have hplevel := (mem_supportFace.mp (hface.symm ▸ mem_singleton p)).2
    rw [← hplevel] at hbound hface
    exact ⟨c, hc, isMaxOn_iff.mpr hbound, hface⟩
  · rintro ⟨c, _, hmax, hface⟩
    have hside : polyhedron rows a b ⊆ innerHalfspace c ⟪c, p⟫ := isMaxOn_iff.mp hmax
    have hne : (supportFace (polyhedron rows a b) c ⟪c, p⟫).Nonempty :=
      ⟨p, mem_supportFace.mpr ⟨hp, rfl⟩⟩
    have hproper : supportFace (polyhedron rows a b) c ⟪c, p⟫ ≠ polyhedron rows a b := by
      intro hwhole
      obtain ⟨q, hq, hqp⟩ := hanother
      have hqface : q ∈ supportFace (polyhedron rows a b) c ⟪c, p⟫ := hwhole.symm ▸ hq
      exact hqp (mem_singleton_iff.mp (hface ▸ hqface))
    have hf := (valid_level_properExposedFace (convex_polyhedron rows a b) hside hne hproper).2.2
    rw [hface] at hf
    exact isExtreme_singleton.mp hf

/--
In a singleton the unique point is extreme and maximizes every linear objective uniquely. Its
equality set is the whole set, so it is not a proper exposed face.
Math Workspace anchor: h-a6e20010c4d2fd6c
-/
theorem singleton_unique_normal_maximum (p c : E) :
    p ∈ ({p} : Set E).extremePoints ℝ ∧
      IsMaxOn (fun x => ⟪c, x⟫) ({p} : Set E) p ∧ supportFace {p} c ⟪c, p⟫ = {p} ∧
      ¬ IsProperExposedFace {p} (supportFace {p} c ⟪c, p⟫) := by
  have hface : supportFace {p} c ⟪c, p⟫ = {p} := by
    ext x
    simp only [mem_supportFace, mem_singleton_iff]
    exact ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩
  refine ⟨by simp, isMaxOn_iff.mpr ?_, hface, fun h => h.1 hface⟩
  intro x hx
  obtain rfl := mem_singleton_iff.mp hx
  exact le_rfl

private theorem real_inner_one_coordinate (x : ℝ) : ⟪(1 : ℝ), x⟫ = x := by
  change x * (1 : ℝ) = x
  exact mul_one x

/--
The opposing inequalities `x ≤ 0` and `-x ≤ 0` give a singleton with active-normal sum zero.
Math Workspace anchor: h-a6e20010c4d2fd6c
-/
theorem singleton_zero_activeSum_example :
    let rows : Finset (Fin 2) := Finset.univ
    let a : Fin 2 → ℝ := ![1, -1]
    let b : Fin 2 → ℝ := fun _ => 0
    polyhedron rows a b = {0} ∧ (∑ i ∈ activeRows rows a b 0, a i) = 0 := by
  let rows : Finset (Fin 2) := Finset.univ
  let a : Fin 2 → ℝ := ![1, -1]
  let b : Fin 2 → ℝ := fun _ => 0
  change polyhedron rows a b = {0} ∧ (∑ i ∈ activeRows rows a b 0, a i) = 0
  constructor
  · ext x
    rw [mem_polyhedron, mem_singleton_iff]
    constructor
    · intro hx
      have h₁ := hx (0 : Fin 2) (Finset.mem_univ _)
      have h₂ := hx (1 : Fin 2) (Finset.mem_univ _)
      change ⟪(1 : ℝ), x⟫ ≤ 0 at h₁
      change ⟪(-1 : ℝ), x⟫ ≤ 0 at h₂
      norm_num [real_inner_one_coordinate] at h₁ h₂
      linarith
    · rintro rfl i _
      simp [b]
  · have hI : activeRows rows a b 0 = rows := by
      ext i
      simp [mem_activeRows, b]
    rw [hI]
    change (∑ i : Fin 2, a i) = 0
    rw [Fin.sum_univ_two]
    change (1 : ℝ) + (-1) = 0
    norm_num

private theorem planePoint_inner_y (p : EuclideanSpace ℝ (Fin 2)) : ⟪planePoint 0 1, p⟫ = p 1 := by
  have he : planePoint 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [planePoint, PiLp.single_apply]
  rw [he]
  exact (EuclideanSpace.inner_single_left (𝕜 := ℝ) (1 : Fin 2) 1 p).trans (by simp)

/--
The strip `0 ≤ y ≤ 1` as a two-row polyhedron in the Euclidean plane.
Math Workspace anchor: h-8760bb23d55e3429
-/
def chapterStrip : Set (EuclideanSpace ℝ (Fin 2)) :=
  polyhedron (Finset.univ : Finset (Fin 2)) ![-planePoint 0 1, planePoint 0 1] ![0, 1]

/--
The strip row table is equivalent to the two inequalities on the second coordinate.
Math Workspace anchor: h-8760bb23d55e3429
-/
theorem mem_chapterStrip {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ chapterStrip ↔ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  rw [chapterStrip, mem_polyhedron]
  constructor
  · intro h
    have h₀ := h (0 : Fin 2) (Finset.mem_univ _)
    have h₁ := h (1 : Fin 2) (Finset.mem_univ _)
    change ⟪-planePoint 0 1, p⟫ ≤ 0 at h₀
    change ⟪planePoint 0 1, p⟫ ≤ 1 at h₁
    rw [inner_neg_left, planePoint_inner_y, neg_nonpos] at h₀
    exact ⟨h₀, planePoint_inner_y p ▸ h₁⟩
  · rintro ⟨h₀, h₁⟩ i _
    fin_cases i
    · change ⟪-planePoint 0 1, p⟫ ≤ 0
      simpa only [inner_neg_left, planePoint_inner_y, neg_nonpos] using h₀
    · change ⟪planePoint 0 1, p⟫ ≤ 1
      simpa only [planePoint_inner_y] using h₁

/--
The strip has no vertex, and its maximum second coordinate is one on its whole upper line.
Math Workspace anchor: h-8760bb23d55e3429
-/
theorem chapterStrip_optimum :
    chapterStrip.extremePoints ℝ = ∅ ∧
      IsMaxOn (fun p : EuclideanSpace ℝ (Fin 2) => p 1) chapterStrip (planePoint 0 1) ∧
      (planePoint 0 1) 1 = 1 ∧
      supportFace chapterStrip (planePoint 0 1) 1 = {p | p 1 = 1} ∧
      IsProperExposedFace chapterStrip (supportFace chapterStrip (planePoint 0 1) 1) := by
  have hline : ContainsAffineLine chapterStrip := by
    refine ⟨planePoint 0 0, planePoint 1 0, planePoint_ne_zero (by norm_num), ?_⟩
    intro t
    rw [mem_chapterStrip, planePoint_smul]
    norm_num [planePoint]
  have hone : (planePoint 0 1) 1 = 1 := by simp [planePoint]
  have hface : supportFace chapterStrip (planePoint 0 1) 1 = {p | p 1 = 1} := by
    ext p
    rw [mem_supportFace, mem_chapterStrip, planePoint_inner_y, mem_setOf_eq]
    exact ⟨And.right, fun h => ⟨⟨h.symm ▸ zero_le_one, h.symm ▸ le_rfl⟩, h⟩⟩
  have hside : chapterStrip ⊆ innerHalfspace (planePoint 0 1) 1 := by
    intro p hp
    change ⟪planePoint 0 1, p⟫ ≤ 1
    rw [planePoint_inner_y]
    exact (mem_chapterStrip.mp hp).2
  have hne : (supportFace chapterStrip (planePoint 0 1) 1).Nonempty :=
    ⟨planePoint 0 1, hface.symm ▸ hone⟩
  have hproper : supportFace chapterStrip (planePoint 0 1) 1 ≠ chapterStrip := by
    intro h
    have h0 : planePoint 0 0 ∈ chapterStrip := mem_chapterStrip.mpr (by norm_num [planePoint])
    have h0face : planePoint 0 0 ∈ supportFace chapterStrip (planePoint 0 1) 1 := h.symm ▸ h0
    have h0level : (planePoint 0 0) 1 = 1 :=
      show planePoint 0 0 ∈ {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1} from hface ▸ h0face
    norm_num [planePoint] at h0level
  refine ⟨extremePoints_eq_empty_of_containsAffineLine hline, isMaxOn_iff.mpr ?_, hone, hface, ?_⟩
  · rw [hone]
    exact fun _ hp => (mem_chapterStrip.mp hp).2
  · exact (valid_level_properExposedFace (convex_polyhedron _ _ _) hside hne hproper).1

/--
The nonnegative ray is unbounded above and has the vertex zero, where its active normal spans.
Math Workspace anchor: h-8760bb23d55e3429
-/
theorem nonnegative_ray_vertex :
    (0 : ℝ) ∈ (Ici (0 : ℝ)).extremePoints ℝ ∧ ¬ BddAbove (Ici (0 : ℝ)) ∧
      activeNormalSpan (Finset.univ : Finset Unit) (fun _ => (-1 : ℝ)) (fun _ => 0) 0 = ⊤ := by
  let rows : Finset Unit := Finset.univ
  let a : Unit → ℝ := fun _ => -1
  let b : Unit → ℝ := fun _ => 0
  have hP : polyhedron rows a b = Ici (0 : ℝ) := by
    ext x
    simp [mem_polyhedron, rows, a, b, real_inner_one_coordinate]
  have hp : (0 : ℝ) ∈ polyhedron rows a b := hP.symm ▸ mem_Ici.mpr le_rfl
  have hk : activeKernel rows a b 0 = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro d hd
    have hi : () ∈ activeRows rows a b 0 := by simp [mem_activeRows, rows, b]
    have hz := mem_activeKernel.mp hd () hi
    simpa [a, real_inner_one_coordinate] using hz
  have he := (mem_extremePoints_iff_activeKernel_eq_bot hp).mpr hk
  exact ⟨hP ▸ he, not_bddAbove_Ici (0 : ℝ),
    (activeKernel_eq_bot_iff_activeNormalSpan_eq_top rows a b 0).mp hk⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
