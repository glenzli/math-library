import MathLibrary.Analysis.McShaneWhitneyExtensions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The exact Euclidean loss of the coordinatewise upper envelope

The two specified data values are the endpoints of a unit-speed line.
Independently taking their scalar upper envelopes produces an extension
whose Euclidean Lipschitz constant is the square root of the dimension.
-/

namespace MathLibrary.Analysis.EuclideanUpperEnvelopeExample

open Set
open scoped BigOperators NNReal

noncomputable section

local notation "Space" m => EuclideanSpace ℝ (Fin m)

variable {m : ℕ}

def endpointSet : Set ℝ := {0, 1}

private theorem zero_mem_endpointSet : (0 : ℝ) ∈ endpointSet := mem_insert 0 {1}

private theorem one_mem_endpointSet : (1 : ℝ) ∈ endpointSet :=
  mem_insert_of_mem 0 (mem_singleton 1)

private theorem endpointSet_nonempty : endpointSet.Nonempty :=
  ⟨0, zero_mem_endpointSet⟩

/-- The natural unit-speed line restricts to the prescribed two data values. -/
def euclideanEndpointData (hm : 0 < m) (x : ℝ) : Space m :=
  x • (PiLp.single 2 (⟨0, hm⟩ : Fin m) (1 : ℝ) : Space m)

theorem euclideanEndpointData_zero (hm : 0 < m) : euclideanEndpointData hm 0 = 0 := by
  simp [euclideanEndpointData]

theorem euclideanEndpointData_one (hm : 0 < m) :
    euclideanEndpointData hm 1 = PiLp.single 2 (⟨0, hm⟩ : Fin m) (1 : ℝ) := by
  simp [euclideanEndpointData]

theorem euclideanEndpointData_isometry (hm : 0 < m) :
    Isometry (euclideanEndpointData hm) := by
  apply Isometry.of_dist_eq
  intro x y
  have hUnit : ‖(PiLp.single 2 (⟨0, hm⟩ : Fin m) (1 : ℝ) : Space m)‖ = 1 := by
    rw [PiLp.norm_single]
    exact norm_one
  simp only [euclideanEndpointData, dist_eq_norm, ← sub_smul, norm_smul, hUnit, mul_one]

theorem lipschitzOnWith_euclideanEndpointData_iff (hm : 0 < m) {K : ℝ≥0} :
    LipschitzOnWith K (euclideanEndpointData hm) endpointSet ↔ 1 ≤ K := by
  constructor
  · intro h
    have hDist := h.dist_le_mul 0 zero_mem_endpointSet 1 one_mem_endpointSet
    rw [(euclideanEndpointData_isometry hm).dist_eq] at hDist
    have hOne : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
    rw [hOne, mul_one] at hDist
    exact_mod_cast hDist
  · intro hK
    exact ((euclideanEndpointData_isometry hm).lipschitz.weaken hK).lipschitzOnWith

/-- Apply the actual upper McShane–Whitney envelope independently in each coordinate. -/
def euclideanUpperEnvelope (hm : 0 < m) (x : ℝ) : Space m :=
  WithLp.toLp 2 (fun i => mcShaneWhitneyUpper endpointSet 1
    (fun a => euclideanEndpointData hm a i) x)

private theorem endpointCoordinate_lipschitz (hm : 0 < m) (i : Fin m) :
    LipschitzWith 1 (fun x : ℝ => euclideanEndpointData hm x i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [(euclideanEndpointData_isometry hm).dist_eq, NNReal.coe_one, one_mul] using
    (PiLp.dist_apply_le (euclideanEndpointData hm x) (euclideanEndpointData hm y) i)

private theorem upperEnvelope_coordinate_lipschitz (hm : 0 < m) (i : Fin m) :
    LipschitzWith 1 (fun x : ℝ => euclideanUpperEnvelope hm x i) :=
  (mcShaneWhitney_extremal_extensions endpointSet_nonempty
    (endpointCoordinate_lipschitz hm i).lipschitzOnWith).2.2.1

theorem euclideanUpperEnvelope_eqOn (hm : 0 < m) :
    EqOn (euclideanUpperEnvelope hm) (euclideanEndpointData hm) endpointSet := by
  intro x hx
  apply PiLp.ext
  intro i
  exact (mcShaneWhitney_extremal_extensions endpointSet_nonempty
    (endpointCoordinate_lipschitz hm i).lipschitzOnWith).2.2.2.1 hx

private theorem mcShaneWhitneyUpper_endpointSet (f : ℝ → ℝ) (x : ℝ) :
    mcShaneWhitneyUpper endpointSet 1 f x = min (f 0 + dist 0 x) (f 1 + dist 1 x) := by
  have hRange : (range fun a : endpointSet => f a + ((1 : ℝ≥0) : ℝ) * dist (a : ℝ) x) =
      (fun a : ℝ => f a + dist a x) '' endpointSet := by
    ext t
    simp only [mem_range, mem_image, NNReal.coe_one, one_mul, Subtype.exists, exists_prop]
  rw [mcShaneWhitneyUpper, hRange, endpointSet, image_insert_eq, image_singleton, csInf_pair]

/-- On the negative half-line every chosen coordinate equals minus the parameter. -/
theorem euclideanUpperEnvelope_of_neg (hm : 0 < m) {x : ℝ} (hx : x < 0) :
    euclideanUpperEnvelope hm x = WithLp.toLp 2 (fun _ => -x) := by
  have hDist0 : dist (0 : ℝ) x = -x := by
    rw [Real.dist_eq, zero_sub, abs_of_pos (neg_pos.mpr hx)]
  have hDist1 : dist (1 : ℝ) x = 1 - x := by
    rw [Real.dist_eq, abs_of_pos (by linarith : 0 < 1 - x)]
  apply PiLp.ext
  intro i
  change mcShaneWhitneyUpper endpointSet 1 (fun a => euclideanEndpointData hm a i) x = -x
  rw [mcShaneWhitneyUpper_endpointSet, hDist0, hDist1,
    euclideanEndpointData_zero, PiLp.zero_apply, zero_add, euclideanEndpointData_one]
  have hOne : 0 ≤ (PiLp.single 2 (⟨0, hm⟩ : Fin m) (1 : ℝ) : Space m) i := by
    rw [PiLp.single_apply]
    split_ifs <;> norm_num
  exact min_eq_left (by linarith)

theorem euclideanUpperEnvelope_dist_zero_of_neg (hm : 0 < m) {x : ℝ} (hx : x < 0) :
    dist (euclideanUpperEnvelope hm x) (euclideanUpperEnvelope hm 0) =
      Real.sqrt (m : ℝ) * (-x) := by
  have hAtZero := (euclideanUpperEnvelope_eqOn hm zero_mem_endpointSet).trans
    (euclideanEndpointData_zero hm)
  calc
    _ = Real.sqrt (∑ _i : Fin m, (-x) ^ 2) := by
      rw [euclideanUpperEnvelope_of_neg hm hx, hAtZero, EuclideanSpace.dist_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change (dist (-x) 0) ^ 2 = _
      rw [Real.dist_eq, sub_zero, abs_of_pos (neg_pos.mpr hx)]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (neg_nonneg.mpr hx.le)]

theorem euclideanUpperEnvelope_lipschitz (hm : 0 < m) :
    LipschitzWith ⟨Real.sqrt (m : ℝ), Real.sqrt_nonneg _⟩ (euclideanUpperEnvelope hm) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change _ ≤ Real.sqrt (m : ℝ) * dist x y
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt ((m : ℝ) * dist x y ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _i : Fin m, dist x y ^ 2 := by
          refine Finset.sum_le_sum fun i _ => (sq_le_sq₀ dist_nonneg dist_nonneg).mpr ?_
          simpa only [NNReal.coe_one, one_mul] using (upperEnvelope_coordinate_lipschitz hm i).dist_le_mul x y
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg]

/-- The upper envelope has least Euclidean Lipschitz constant exactly the square root of m. -/
theorem euclideanUpperEnvelope_lipschitzWith_iff (hm : 0 < m) {K : ℝ≥0} :
    LipschitzWith K (euclideanUpperEnvelope hm) ↔ Real.sqrt (m : ℝ) ≤ (K : ℝ) := by
  constructor
  · intro hK
    have h := hK.dist_le_mul (-1) 0
    rw [euclideanUpperEnvelope_dist_zero_of_neg hm (by norm_num : (-1 : ℝ) < 0)] at h
    have hOne : dist (-1 : ℝ) 0 = 1 := by norm_num [Real.dist_eq]
    rw [hOne] at h
    norm_num at h
    exact h
  · intro hK
    exact (euclideanUpperEnvelope_lipschitz hm).weaken (show
      (⟨Real.sqrt (m : ℝ), Real.sqrt_nonneg _⟩ : ℝ≥0) ≤ K from hK)

end

end MathLibrary.Analysis.EuclideanUpperEnvelopeExample
