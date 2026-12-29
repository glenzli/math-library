import MathLibrary.GeometricMeasureTheory.SmoothGraph.SmoothGraphArea
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ProperSpace

open Function MeasureTheory Metric Set WithLp
open scoped NNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- A closed coordinate cube in the Euclidean domain: its coordinate
distances from the center are bounded by the same radius.

Math Workspace anchor: h-aca309df0beed2e7
-/
def euclideanCoordinateClosedCube {m : ℕ} (c : 𝔼[m]) (r : ℝ) : Set 𝔼[m] :=
  ofLp ⁻¹' closedBall (ofLp c) r

/-- The cube consists of the closed coordinate intervals with half-side length `r`.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem mem_euclideanCoordinateClosedCube {m : ℕ} {c x : 𝔼[m]} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ euclideanCoordinateClosedCube c r ↔ ∀ i, x i ∈ Icc (c i - r) (c i + r) := by
  rw [euclideanCoordinateClosedCube, mem_preimage, closedBall_pi _ hr]
  constructor
  · intro hx i
    simpa only [Real.closedBall_eq_Icc] using hx i (mem_univ i)
  · intro hx i _
    simpa only [Real.closedBall_eq_Icc] using hx i

private theorem isCompact_euclideanCoordinateClosedCube {m : ℕ} (c : 𝔼[m]) (r : ℝ) :
    IsCompact (euclideanCoordinateClosedCube c r) := by
  have h := (isCompact_closedBall (ofLp c) r).image (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ))
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨ofLp x, hx, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [euclideanCoordinateClosedCube] using hz

private theorem convex_euclideanCoordinateClosedCube {m : ℕ} (c : 𝔼[m]) (r : ℝ) :
    Convex ℝ (euclideanCoordinateClosedCube c r) :=
  (convex_closedBall _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap

/-- An open subset of Euclidean space is covered by countably many closed
coordinate cubes contained in the open set.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem isOpen_exists_countable_euclideanCoordinateClosedCubes {m : ℕ} {U : Set 𝔼[m]} (hU : IsOpen U) :
    ∃ (c : ℕ → 𝔼[m]) (r : ℕ → ℝ),
      (U.Nonempty → ∀ i, 0 < r i) ∧
      (∀ i, euclideanCoordinateClosedCube (c i) (r i) ⊆ U) ∧
      (⋃ i, euclideanCoordinateClosedCube (c i) (r i)) = U := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzWith K (toLp 2 : (Fin m → ℝ) → 𝔼[m]) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 (fun _ : Fin m => ℝ)⟩
  have hNeighborhood (c : U) : ∃ t > (0 : ℝ), ball (c : 𝔼[m]) t ⊆ U :=
    Metric.isOpen_iff.mp hU c c.property
  choose R hR hRU using hNeighborhood
  let r (c : U) := R c / (2 * ((K : ℝ) + 1))
  have hr (c : U) : 0 < r c := div_pos (hR c) (by positivity)
  let B (c : U) : Set 𝔼[m] := ofLp ⁻¹' ball (ofLp (c : 𝔼[m])) (r c)
  have hBopen (c : U) : IsOpen (B c) :=
    isOpen_ball.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))
  have hz (c : U) : (c : 𝔼[m]) ∈ B c := mem_ball_self (hr c)
  have hBQ (c : U) : B c ⊆ euclideanCoordinateClosedCube (c : 𝔼[m]) (r c) :=
    fun _ hx => ball_subset_closedBall hx
  have hQU (c : U) : euclideanCoordinateClosedCube (c : 𝔼[m]) (r c) ⊆ U := by
    intro y hy
    have hy' : dist (ofLp y) (ofLp (c : 𝔼[m])) ≤ r c := hy
    have hdist : dist y (c : 𝔼[m]) ≤ (K : ℝ) * r c := by
      simpa only [toLp_ofLp] using hK.dist_le_mul_of_le hy'
    have hsmall : (K : ℝ) * r c < R c := by
      have hden : 0 < 2 * ((K : ℝ) + 1) := by positivity
      dsimp [r]
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith only [hR c, mul_nonneg (show 0 ≤ (K : ℝ) from K.coe_nonneg) (hR c).le]
    exact hRU c (hdist.trans_lt hsmall)
  obtain ⟨T, hTcount, hCover⟩ := TopologicalSpace.isOpen_iUnion_countable B hBopen
  have hEach (x : 𝔼[m]) (hx : x ∈ U) : ∃ c ∈ T, x ∈ B c := by
    have hh : x ∈ ⋃ c, B c := mem_iUnion.mpr ⟨⟨x, hx⟩, hz ⟨x, hx⟩⟩
    rw [← hCover] at hh
    obtain ⟨c, hc⟩ := mem_iUnion.mp hh
    obtain ⟨hcT, hxB⟩ := mem_iUnion.mp hc
    exact ⟨c, hcT, hxB⟩
  by_cases hTne : Nonempty T
  · letI : Nonempty T := hTne
    letI : Countable T := hTcount.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat T
    refine ⟨fun i => ((e i).1 : 𝔼[m]), fun i => r (e i).1, fun _ i => hr (e i).1,
      fun i => hQU (e i).1, ?_⟩
    apply (iUnion_subset fun i => hQU (e i).1).antisymm
    intro x hx
    obtain ⟨c, hcT, hxB⟩ := hEach x hx
    obtain ⟨i, hi⟩ := he ⟨c, hcT⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [hi]
    exact hBQ c hxB
  · have hEmpty : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨c, hcT, _⟩ := hEach x hx
      exact hTne ⟨⟨c, hcT⟩⟩
    refine ⟨fun _ => 0, fun _ => -1, ?_, ?_, ?_⟩ <;>
      simp [euclideanCoordinateClosedCube, hEmpty]

/-- On a compact convex subset of the open parameter domain the graph
parameterization is Lipschitz.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem smoothEuclideanGraph_lipschitzOn_compactConvex {m k : ℕ} {u : 𝔼[m] → 𝔼[k]}
    {U Q : Set 𝔼[m]} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hQ : IsCompact Q) (hConvex : Convex ℝ Q) (hQU : Q ⊆ U) :
    ∃ K : ℝ≥0, LipschitzOnWith K (euclideanGraph u) Q := by
  have hg := contDiffOn_euclideanGraph hu
  have hn : ContinuousOn (fun x => ‖fderiv ℝ (euclideanGraph u) x‖₊) Q :=
    continuous_nnnorm.comp_continuousOn ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hQU)
  obtain ⟨K, hK⟩ := hQ.bddAbove_image hn
  refine ⟨K, hConvex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℝ)
    (f' := fderiv ℝ (euclideanGraph u)) ?_ ?_⟩
  · intro x hx
    have hDiff := ((hg.differentiableOn (by norm_num)) x (hQU hx)).differentiableAt (hU.mem_nhds (hQU hx))
    exact hDiff.hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    exact hK ⟨x, hx, rfl⟩

/-- Countable Euclidean rectifiability means coverage by countably many
Lipschitz images of Borel source subsets up to a null set for the normalized
Hausdorff measure of the given dimension.

Math Workspace anchor: h-aca309df0beed2e7
-/
def countablyEuclideanRectifiable {n : ℕ} (m : ℕ) (S : Set 𝔼[n]) : Prop :=
  ∃ (P : ℕ → Set 𝔼[m]) (g : ℕ → 𝔼[m] → 𝔼[n]) (K : ℕ → ℝ≥0),
    (∀ i, MeasurableSet (P i) ∧ LipschitzOnWith (K i) (g i) (P i)) ∧
      (normalizedHausdorffMeasure m : Measure 𝔼[n]) (S \ ⋃ i, g i '' P i) = 0

/-- A smooth graph is exactly covered by countably many Lipschitz images of
closed Borel coordinate cubes.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem smoothEuclideanGraph_countableLipschitzImages {m k : ℕ} {u : 𝔼[m] → 𝔼[k]} {U : Set 𝔼[m]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) :
    ∃ (c : ℕ → 𝔼[m]) (r : ℕ → ℝ) (K : ℕ → ℝ≥0),
      (U.Nonempty → ∀ i, 0 < r i) ∧
      (∀ i, MeasurableSet (euclideanCoordinateClosedCube (c i) (r i)) ∧
        euclideanCoordinateClosedCube (c i) (r i) ⊆ U ∧
        LipschitzOnWith (K i) (euclideanGraph u) (euclideanCoordinateClosedCube (c i) (r i))) ∧
      euclideanGraph u '' U = ⋃ i, euclideanGraph u '' euclideanCoordinateClosedCube (c i) (r i) := by
  obtain ⟨c, r, hr, hSub, hCover⟩ := isOpen_exists_countable_euclideanCoordinateClosedCubes hU
  have hLocal (i : ℕ) : ∃ K : ℝ≥0,
      LipschitzOnWith K (euclideanGraph u) (euclideanCoordinateClosedCube (c i) (r i)) :=
    smoothEuclideanGraph_lipschitzOn_compactConvex hU hu
      (isCompact_euclideanCoordinateClosedCube (c i) (r i))
      (convex_euclideanCoordinateClosedCube (c i) (r i)) (hSub i)
  choose K hK using hLocal
  refine ⟨c, r, K, hr, fun i => ⟨(isCompact_euclideanCoordinateClosedCube _ _).measurableSet, hSub i, hK i⟩, ?_⟩
  rw [← hCover, image_iUnion]

/-- Every continuously differentiable graph on an open Euclidean domain
is countably rectifiable in the parameter dimension.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem smoothEuclideanGraph_countablyRectifiable {m k : ℕ} {u : 𝔼[m] → 𝔼[k]} {U : Set 𝔼[m]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) :
    countablyEuclideanRectifiable m (euclideanGraph u '' U) := by
  obtain ⟨c, r, K, _, h, hcover⟩ := smoothEuclideanGraph_countableLipschitzImages hU hu
  refine ⟨fun i => euclideanCoordinateClosedCube (c i) (r i), fun _ => euclideanGraph u, K,
    fun i => ⟨(h i).1, (h i).2.2⟩, ?_⟩
  rw [← hcover, diff_self, measure_empty]

end MathLibrary.GeometricMeasureTheory
