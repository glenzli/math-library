import MathLibrary.GeometricMeasureTheory.GridProducts.AlignedGridProducts
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.GeometricMeasureTheory

open Set Metric
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Join the two coordinate vectors in the genuine Euclidean ambient space of
summed dimension.

Math Workspace anchor: h-3c06dd106675ea2f
-/
def euclideanProductJoin {d k : ℕ} (p : 𝔼[d] × 𝔼[k]) : 𝔼[d+k] :=
  WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)

/-- Split a vector of the ambient Euclidean space into the two coordinate
vectors of the factors.

Math Workspace anchor: h-3c06dd106675ea2f
-/
def euclideanProductSplit {d k : ℕ} (z : 𝔼[d+k]) : 𝔼[d] × 𝔼[k] :=
  (WithLp.toLp 2 (fun i => z (Fin.castAdd k i)), WithLp.toLp 2 (fun i => z (Fin.natAdd d i)))

theorem euclideanProductSplit_join {d k : ℕ} (p : 𝔼[d] × 𝔼[k]) :
    euclideanProductSplit (euclideanProductJoin p) = p := by
  apply Prod.ext <;> simp [euclideanProductSplit, euclideanProductJoin]

theorem euclideanProductJoin_split {d k : ℕ} (z : 𝔼[d+k]) :
    euclideanProductJoin (euclideanProductSplit z) = z := by
  apply WithLp.ofLp_injective
  funext i
  induction i using Fin.addCases with
  | left i => simp [euclideanProductJoin, euclideanProductSplit]
  | right i => simp [euclideanProductJoin, euclideanProductSplit]

/-- The product in the book is the exact joined image of the Cartesian
product, in the ambient Euclidean space with summed dimension.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem alignedEuclideanProduct_eq_join_image {d k : ℕ} (E : Set 𝔼[d]) (F : Set 𝔼[k]) :
    alignedEuclideanProduct E F = euclideanProductJoin '' (E ×ˢ F) := by
  ext z
  change euclideanProductSplit z ∈ E ×ˢ F ↔ _
  constructor
  · intro hz
    exact ⟨euclideanProductSplit z, hz, euclideanProductJoin_split z⟩
  · rintro ⟨p, hp, rfl⟩
    rwa [euclideanProductSplit_join]

/-- Ambient Euclidean distance has the sum of the squared coordinate
 distances, including for the constant-coordinate slices.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem euclideanProductJoin_dist_sq {d k : ℕ} (p q : 𝔼[d] × 𝔼[k]) :
    dist (euclideanProductJoin p) (euclideanProductJoin q)^2 =
      dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_add]
  simp [euclideanProductJoin]

theorem continuous_euclideanProductJoin {d k : ℕ} : Continuous (@euclideanProductJoin d k) := by
  have hLip : LipschitzWith 2 (@euclideanProductJoin d k) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (euclideanProductJoin p) (euclideanProductJoin q) ≤ 2 * dist p q
    apply (sq_le_sq₀ dist_nonneg (by positivity)).1
    rw [euclideanProductJoin_dist_sq]
    have hLeft := (sq_le_sq₀ (a := dist p.1 q.1) (b := dist p q) dist_nonneg dist_nonneg).2
      (by rw [Prod.dist_eq]; exact le_max_left _ _)
    have hRight := (sq_le_sq₀ (a := dist p.2 q.2) (b := dist p q) dist_nonneg dist_nonneg).2
      (by rw [Prod.dist_eq]; exact le_max_right _ _)
    nlinarith only [hLeft, hRight, sq_nonneg (dist p q)]
  exact hLip.continuous

theorem isCompact_alignedEuclideanProduct {d k : ℕ} {E : Set 𝔼[d]} {F : Set 𝔼[k]}
    (hE : IsCompact E) (hF : IsCompact F) : IsCompact (alignedEuclideanProduct E F) := by
  rw [alignedEuclideanProduct_eq_join_image]
  exact (hE.prod hF).image continuous_euclideanProductJoin

/-- Each coordinate projection decreases ambient Euclidean distance.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem euclideanProductSplit_dist_le {d k : ℕ} (x y : 𝔼[d+k]) :
    dist (euclideanProductSplit (d := d) (k := k) x).1 (euclideanProductSplit y).1 ≤ dist x y ∧
    dist (euclideanProductSplit (d := d) (k := k) x).2 (euclideanProductSplit y).2 ≤ dist x y := by
  have h := euclideanProductJoin_dist_sq (euclideanProductSplit (d := d) (k := k) x)
    (euclideanProductSplit y)
  rw [euclideanProductJoin_split, euclideanProductJoin_split] at h
  refine ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_, (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_⟩
  · linarith only [h, sq_nonneg (dist (euclideanProductSplit (d := d) (k := k) x).2 (euclideanProductSplit y).2)]
  · linarith only [h, sq_nonneg (dist (euclideanProductSplit (d := d) (k := k) x).1 (euclideanProductSplit y).1)]

/-- The true ambient Euclidean closed ball lies in the product of coordinate
closed balls of the same radius.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem euclideanProductJoin_preimage_closedBall_subset {d k : ℕ} (z : 𝔼[d+k]) (r : ℝ) :
    euclideanProductJoin ⁻¹' closedBall z r ⊆
      closedBall (euclideanProductSplit (d := d) (k := k) z).1 r ×ˢ
      closedBall (euclideanProductSplit z).2 r := by
  intro p hp
  have hpDist : dist (euclideanProductJoin p) z ≤ r := hp
  have h := euclideanProductSplit_dist_le (d := d) (k := k) (euclideanProductJoin p) z
  rw [euclideanProductSplit_join] at h
  exact ⟨h.1.trans hpDist, h.2.trans hpDist⟩

/-- A fixed point in the second factor gives a genuine isometric copy of the
first factor in the ambient product.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem isometry_euclideanProductJoin_left {d k : ℕ} (y : 𝔼[k]) :
    Isometry (fun x : 𝔼[d] => euclideanProductJoin (x,y)) := by
  apply Isometry.of_dist_eq
  intro x x'
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
  simpa using euclideanProductJoin_dist_sq (x,y) (x',y)

/-- A fixed point in the first factor gives a genuine isometric copy of the
second factor in the ambient product.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem isometry_euclideanProductJoin_right {d k : ℕ} (x : 𝔼[d]) :
    Isometry (fun y : 𝔼[k] => euclideanProductJoin (x,y)) := by
  apply Isometry.of_dist_eq
  intro y y'
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
  simpa using euclideanProductJoin_dist_sq (x,y) (x,y')

/-- When the second factor is nonempty, the isometric slice gives the first
factor's dimension as a lower bound.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem dimH_left_le_alignedEuclideanProduct {d k : ℕ} (E : Set 𝔼[d]) {F : Set 𝔼[k]} (hF : F.Nonempty) :
    dimH E ≤ dimH (alignedEuclideanProduct E F) := by
  obtain ⟨y, hy⟩ := hF
  rw [← (isometry_euclideanProductJoin_left (d := d) y).dimH_image E, alignedEuclideanProduct_eq_join_image]
  refine dimH_mono ?_
  rintro z ⟨x, hx, rfl⟩
  exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩

/-- When the first factor is nonempty, the corresponding slice gives the
second factor's dimension as a lower bound.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem dimH_right_le_alignedEuclideanProduct {d k : ℕ} {E : Set 𝔼[d]} (F : Set 𝔼[k]) (hE : E.Nonempty) :
    dimH F ≤ dimH (alignedEuclideanProduct E F) := by
  obtain ⟨x, hx⟩ := hE
  rw [← (isometry_euclideanProductJoin_right (k := k) x).dimH_image F, alignedEuclideanProduct_eq_join_image]
  refine dimH_mono ?_
  rintro z ⟨y, hy, rfl⟩
  exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩

end MathLibrary.GeometricMeasureTheory
