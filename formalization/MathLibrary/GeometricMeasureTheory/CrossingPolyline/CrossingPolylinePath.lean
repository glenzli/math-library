import MathLibrary.GeometricMeasureTheory.Polyline.PolygonalVariation
import Mathlib.Geometry.Euclidean.Volume.Measure

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The five prescribed vertices, indexed by their integer parameter times. -/
def crossingPolylineNode : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![(-1 : ℝ), -1]
  | 1 => WithLp.toLp 2 ![(1 : ℝ), 1]
  | 2 => WithLp.toLp 2 ![(-1 : ℝ), 1]
  | 3 => WithLp.toLp 2 ![(1 : ℝ), -1]
  | _ => WithLp.toLp 2 ![(0 : ℝ), 0]

/-- Affine interpolation between consecutive vertices at consecutive integer times. -/
def crossingPolylineAffine (i : ℕ) : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (AffineMap.lineMap (crossingPolylineNode i) (crossingPolylineNode (i+1))).comp
    (AffineMap.lineMap (-(i : ℝ)) (1 - (i : ℝ)))

private theorem crossingPolylineAffine_apply (i : ℕ) (t : ℝ) :
    crossingPolylineAffine i t = AffineMap.lineMap (crossingPolylineNode i)
      (crossingPolylineNode (i+1)) (t - (i : ℝ)) := by
  change AffineMap.lineMap (crossingPolylineNode i) (crossingPolylineNode (i+1))
    (AffineMap.lineMap (-(i : ℝ)) (1 - (i : ℝ)) t) = _
  congr 1
  rw [AffineMap.lineMap_apply_ring']
  ring

/-- The actual four affine legs of the crossing and folding Euclidean polyline.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
def crossingPolyline (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then crossingPolylineAffine 0 t
  else if t ≤ 2 then crossingPolylineAffine 1 t
  else if t ≤ 3 then crossingPolylineAffine 2 t
  else crossingPolylineAffine 3 t

/-- The curve agrees with the prescribed affine interpolation on every closed leg.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem crossingPolyline_piecewise_affine (i : ℕ) (hi : i < 4) :
    EqOn crossingPolyline (crossingPolylineAffine i) (Icc (i : ℝ) ((i+1 : ℕ) : ℝ)) := by
  intro t ht
  interval_cases i
  · norm_num at ht
    simp only [crossingPolyline, if_pos ht.2]
  · norm_num at ht
    by_cases h : t ≤ 1
    · have he : t = 1 := le_antisymm h ht.1
      subst t
      norm_num [crossingPolyline, crossingPolylineAffine_apply]
    · simp only [crossingPolyline, if_neg h, if_pos ht.2]
  · norm_num at ht
    have h₁ : ¬ t ≤ 1 := by linarith only [ht.1]
    by_cases h : t ≤ 2
    · have he : t = 2 := le_antisymm h ht.1
      subst t
      norm_num [crossingPolyline, crossingPolylineAffine_apply]
    · simp only [crossingPolyline, if_neg h₁, if_neg h, if_pos ht.2]
  · norm_num at ht
    have h₁ : ¬ t ≤ 1 := by linarith only [ht.1]
    have h₂ : ¬ t ≤ 2 := by linarith only [ht.1]
    by_cases h : t ≤ 3
    · have he : t = 3 := le_antisymm h ht.1
      subst t
      norm_num [crossingPolyline, crossingPolylineAffine_apply]
    · simp only [crossingPolyline, if_neg h₁, if_neg h₂, if_neg h]

/-- The curve visits the prescribed nodes at the actual times from zero through four.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem crossingPolyline_nodes (i : ℕ) (hi : i ≤ 4) : crossingPolyline (i : ℝ) = crossingPolylineNode i := by
  by_cases h : i < 4
  · have hle : (i : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast i.le_succ
    rw [crossingPolyline_piecewise_affine i h (left_mem_Icc.2 hle), crossingPolylineAffine_apply,
      sub_self, AffineMap.lineMap_apply_zero]
  · have hei : i = 4 := by omega
    subst i
    norm_num [crossingPolyline, crossingPolylineAffine_apply]

/-- The four affine pieces agree at their nodes and give a continuous curve on its full domain.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem continuousOn_crossingPolyline : ContinuousOn crossingPolyline (Icc 0 4) := by
  have hp (i : ℕ) (hi : i < 4) :
      ContinuousOn crossingPolyline (Icc (i : ℝ) ((i+1 : ℕ) : ℝ)) := by
    have h : Continuous (crossingPolylineAffine i) :=
      AffineMap.lineMap_continuous.comp AffineMap.lineMap_continuous
    exact h.continuousOn.congr (crossingPolyline_piecewise_affine i hi)
  have h₀ : ContinuousOn crossingPolyline (Icc 0 1) := by simpa using hp 0 (by omega)
  have h₁ : ContinuousOn crossingPolyline (Icc 1 2) := by simpa using hp 1 (by omega)
  have h₂ : ContinuousOn crossingPolyline (Icc 2 3) := by simpa using hp 2 (by omega)
  have h₃ : ContinuousOn crossingPolyline (Icc 3 4) := by simpa using hp 3 (by omega)
  have h01 : ContinuousOn crossingPolyline (Icc 0 2) := by
    have h := h₀.union_of_isClosed h₁ isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)] at h
  have h012 : ContinuousOn crossingPolyline (Icc 0 3) := by
    have h := h01.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num)] at h
  have h := h012.union_of_isClosed h₃ isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 3 by norm_num) (show (3 : ℝ) ≤ 4 by norm_num)] at h

/-- Each leg has precisely the closed segment between its two prescribed vertices as image.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem crossingPolyline_image_node_interval (i : ℕ) (hi : i < 4) :
    crossingPolyline '' Icc (i : ℝ) ((i+1 : ℕ) : ℝ) =
      segment ℝ (crossingPolylineNode i) (crossingPolylineNode (i+1)) := by
  have hle : (i : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast i.le_succ
  have hEq := crossingPolyline_piecewise_affine i hi
  rw [hEq.image_eq, ← segment_eq_Icc hle, image_segment,
    ← hEq (left_mem_Icc.2 hle), ← hEq (right_mem_Icc.2 hle),
    crossingPolyline_nodes i hi.le, crossingPolyline_nodes (i+1) (Nat.succ_le_of_lt hi)]

/-- Its parameter variation counts every leg, including the final retracing leg. -/
theorem eVariationOn_crossingPolyline_eq_node_sum :
    eVariationOn crossingPolyline (Icc 0 4) =
      ∑ i ∈ Finset.range 4, edist (crossingPolylineNode (i+1)) (crossingPolylineNode i) := by
  have hmono : StrictMono (fun i : ℕ => (i : ℝ)) := Nat.strictMono_cast
  have ht := hmono.strictMonoOn (Iic 4)
  calc
    _ = ∑ i ∈ Finset.range 4, edist (crossingPolyline ((i+1 : ℕ) : ℝ)) (crossingPolyline (i : ℝ)) := by
      simpa only [Nat.cast_zero, Nat.cast_ofNat] using
        eVariationOn_Icc_eq_sum_of_piecewise_affine crossingPolyline ht
          (fun i hi => ⟨crossingPolylineAffine i, crossingPolyline_piecewise_affine i (Finset.mem_range.mp hi)⟩)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      rw [crossingPolyline_nodes (i+1) hi', crossingPolyline_nodes i (i.le_succ.trans hi')]

end

end MathLibrary.GeometricMeasureTheory
