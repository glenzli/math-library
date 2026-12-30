import MathLibrary.Geometry.ConvexAndDiscreteGeometry.CompactSupport
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem compactSupport_real_interval_one {a b : ℝ} (hab : a ≤ b) :
    compactSupport (Icc a b) (1 : ℝ) = b := by
  have heval (x : ℝ) : ⟪(1 : ℝ), x⟫ = x := by
    change x * (1 : ℝ) = x
    exact mul_one x
  calc
    compactSupport (Icc a b) (1 : ℝ) = ⟪(1 : ℝ), b⟫ := by
      apply compactSupport_eq_of_maximizer (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
      intro x hx
      rw [heval, heval]
      exact hx.2
    _ = b := heval b

/--
Negating `[1,2]` gives `[-2,-1]`, whose positive-direction support is `-1`, whereas the original
support multiplied by `-1` is `-2`.
Math Workspace anchor: h-6241cc1554ff7335
-/
theorem compactSupport_negative_interval :
    let K := Icc (1 : ℝ) 2
    (-1 : ℝ) • K = Icc (-2) (-1) ∧ compactSupport ((-1 : ℝ) • K) (1 : ℝ) = -1 ∧
      (-1 : ℝ) * compactSupport K (1 : ℝ) = -2 := by
  have hneg : (-1 : ℝ) • Icc (1 : ℝ) 2 = Icc (-2) (-1) := by
    ext x
    simp only [Set.mem_smul_set, neg_one_smul, mem_Icc]
    constructor
    · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx₁, hx₂⟩
      exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
  refine ⟨hneg, ?_, ?_⟩
  · rw [hneg]
    exact compactSupport_real_interval_one (by norm_num)
  · rw [compactSupport_real_interval_one (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num

private theorem compactSupport_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u p q : E) : compactSupport ({p, q} : Set E) u = max ⟪u, p⟫ ⟪u, q⟫ := by
  have hbound : ∀ z ∈ ({p, q} : Set E), ⟪u, z⟫ ≤ max ⟪u, p⟫ ⟪u, q⟫ := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  rcases le_total ⟪u, p⟫ ⟪u, q⟫ with hp | hq
  · rw [max_eq_right hp] at hbound ⊢
    exact compactSupport_eq_of_maximizer (by simp) hbound
  · rw [max_eq_left hq] at hbound ⊢
    exact compactSupport_eq_of_maximizer (by simp) hbound

private theorem inner_planePoint_one_zero (u : Plane) : ⟪u, planePoint 1 0⟫ = u 0 := by
  have he : planePoint 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [planePoint, PiLp.single_apply]
  rw [real_inner_comm (planePoint 1 0) u, he]
  exact (EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 2) 1 u).trans (by simp)

/--
The two endpoints of the horizontal segment and the segment itself have support `|u₀|` in every
direction. Only the segment contains the origin, and the endpoint set is not convex.
Math Workspace anchor: h-959cdf61f6084b70
-/
theorem compactSupport_endpoints_and_segment :
    let K : Set Plane := {planePoint (-1) 0, planePoint 1 0}
    let L := segment ℝ (planePoint (-1) 0) (planePoint 1 0)
    IsCompact K ∧ IsCompact L ∧ Convex ℝ L ∧
      (∀ u : Plane, compactSupport K u = |u 0| ∧ compactSupport L u = |u 0|) ∧
      planePoint 0 0 ∈ L ∧ planePoint 0 0 ∉ K ∧ ¬ Convex ℝ K := by
  let K : Set Plane := {planePoint (-1) 0, planePoint 1 0}
  let L := segment ℝ (planePoint (-1) 0) (planePoint 1 0)
  have hne : K.Nonempty := ⟨planePoint 1 0, by simp [K]⟩
  have hHull : convexHull ℝ K = L := convexHull_pair _ _
  have hfinite : K.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  have hcompactL : IsCompact L := by
    rw [← hHull]
    exact hfinite.isCompact_convexHull ℝ
  have hsame (u : Plane) : compactSupport L u = compactSupport K u := by
    rw [← hHull]
    change (supportValue (convexHull ℝ K) (innerSL ℝ u).toLinearMap).toReal =
      (supportValue K (innerSL ℝ u).toLinearMap).toReal
    rw [supportValue_convexHull hne]
  have hvalues (u : Plane) : compactSupport K u = |u 0| := by
    have hneg : planePoint (-1) 0 = -planePoint 1 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [planePoint]
    change compactSupport ({planePoint (-1) 0, planePoint 1 0} : Set Plane) u = |u 0|
    rw [compactSupport_pair, hneg, inner_neg_right, inner_planePoint_one_zero, abs_eq_max_neg, max_comm]
  have hmid : planePoint 0 0 ∈ L := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [planePoint]
  have hmissing : planePoint 0 0 ∉ K := by
    intro hp
    change planePoint 0 0 ∈ ({planePoint (-1) 0, planePoint 1 0} : Set Plane) at hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with h | h
    · have hx := congrArg (fun p : Plane => p 0) h
      norm_num [planePoint] at hx
    · have hx := congrArg (fun p : Plane => p 0) h
      norm_num [planePoint] at hx
  refine ⟨hfinite.isCompact, hcompactL, convex_segment _ _,
    fun u => ⟨hvalues u, (hsame u).trans (hvalues u)⟩, hmid, hmissing, ?_⟩
  intro hconv
  exact hmissing ((convexHull_min Subset.rfl hconv) (hHull.symm ▸ hmid))

/--
For the compact set `{0,1}`, the sum of two copies is `{0,1,2}` but dilation by two gives `{0,2}`.
Math Workspace anchor: h-cd05c9c7d0c9370c
-/
theorem twoPoint_dilation_counterexample :
    let K : Set ℝ := {0, 1}
    K.Nonempty ∧ IsCompact K ∧ ¬ Convex ℝ K ∧
      K + K = {0, 1, 2} ∧ (2 : ℝ) • K = {0, 2} ∧
      (1 : ℝ) • K + (1 : ℝ) • K ≠ (1 + 1 : ℝ) • K := by
  let K : Set ℝ := {0, 1}
  have hadd : K + K = {0, 1, 2} := by
    ext x
    simp only [K, Set.mem_add, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by norm_num⟩
      · exact ⟨0, Or.inl rfl, 1, Or.inr rfl, by norm_num⟩
      · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, by norm_num⟩
  have hscale : (2 : ℝ) • K = {0, 2} := by
    simp [K, Set.smul_set_insert, smul_eq_mul]
  have hne : K + K ≠ (2 : ℝ) • K := by
    rw [hadd, hscale]
    intro h
    have hx : (1 : ℝ) ∈ ({0, 1, 2} : Set ℝ) := by simp
    rw [h] at hx
    norm_num at hx
  have hfail : (1 : ℝ) • K + (1 : ℝ) • K ≠ (1 + 1 : ℝ) • K := by
    simpa only [one_smul, one_add_one_eq_two] using hne
  have hfinite : K.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  refine ⟨⟨0, mem_insert _ _⟩, hfinite.isCompact, ?_, hadd, hscale, hfail⟩
  exact fun hconv => hfail (hconv.add_smul zero_le_one zero_le_one).symm

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
