import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Lattice

/-!
# The barycentric trajectory of an elementary collapse

A point of the simplex on a face is represented in the ambient coordinate space by extending
its barycentric coordinates by zero. During the collapse, every coordinate in the free face
loses the same amount, and the opposite vertex receives the sum of these losses.
-/

namespace MathLibrary.Topology.SimplicialCollapse

open Finset Set
open scoped BigOperators

noncomputable section

variable {V : Type*}

section Simplex

variable [Fintype V]

/-- The simplex on a face in the ambient space of barycentric coordinates. -/
def face_simplex (s : Finset V) : Set (V → ℝ) :=
  stdSimplex ℝ V ∩ {x | ∀ w ∉ s, x w = 0}

theorem face_simplex_mono {s s' : Finset V} (h : s ⊆ s') : face_simplex s ⊆ face_simplex s' :=
  fun _ hx => ⟨hx.1, fun w hw => hx.2 w fun hw' => hw (h hw')⟩

theorem is_closed_face_simplex (s : Finset V) : IsClosed (face_simplex s) := by
  refine (isClosed_stdSimplex ℝ V).inter ?_
  have h : {x : V → ℝ | ∀ w ∉ s, x w = 0} = ⋂ w ∉ s, {x | x w = 0} := by
    ext x
    simp
  rw [h]
  exact isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply w) continuous_const

end Simplex

variable {τ : Finset V}

/-- The smallest of the coordinates of a point on the nonempty free face. -/
def face_min (hτ : τ.Nonempty) (x : V → ℝ) : ℝ := τ.inf' hτ x

theorem face_min_eq_zero_iff (hτ : τ.Nonempty) {x : V → ℝ} (hx : ∀ w, 0 ≤ x w) :
    face_min hτ x = 0 ↔ ∃ w ∈ τ, x w = 0 := by
  constructor
  · intro hm
    obtain ⟨w, hw, him⟩ := τ.exists_mem_eq_inf' hτ x
    exact ⟨w, hw, him.symm.trans hm⟩
  · rintro ⟨w, hw, hz⟩
    exact le_antisymm (hz ▸ Finset.inf'_le x hw) (τ.le_inf' hτ x fun u _ => hx u)

variable [DecidableEq V]

/-- One unit of displacement removes one unit from each free-face coordinate and adds their
sum at the opposite vertex. -/
private def direction (τ : Finset V) (v w : V) : ℝ :=
  (if w = v then (τ.card : ℝ) else 0) - (if w ∈ τ then 1 else 0)

private theorem sum_direction [Fintype V] (τ : Finset V) (v : V) :
    ∑ w, direction τ v w = 0 := by
  simp [direction, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem,
    Finset.sum_const, nsmul_eq_mul]

/-- The ambient barycentric formula for elementary collapse. -/
def trajectory (hτ : τ.Nonempty) (v : V) (t : ℝ) (x : V → ℝ) (w : V) : ℝ :=
  x w + (t * face_min hτ x) * direction τ v w

theorem trajectory_apply_free (hτ : τ.Nonempty) {v w : V} (hv : v ∉ τ) (hw : w ∈ τ)
    (t : ℝ) (x : V → ℝ) :
    trajectory hτ v t x w = x w - t * face_min hτ x := by
  have hwv : w ≠ v := fun e => hv (e ▸ hw)
  simp [trajectory, direction, hwv, hw, sub_eq_add_neg]

theorem trajectory_apply_apex (hτ : τ.Nonempty) {v : V} (hv : v ∉ τ)
    (t : ℝ) (x : V → ℝ) :
    trajectory hτ v t x v = x v + t * face_min hτ x * (τ.card : ℝ) := by
  simp [trajectory, direction, hv]

theorem trajectory_apply_outside (hτ : τ.Nonempty) {v w : V} (hw : w ∉ insert v τ)
    (t : ℝ) (x : V → ℝ) : trajectory hτ v t x w = x w := by
  have h := not_or.mp (Finset.mem_insert.not.mp hw)
  simp [trajectory, direction, h.1, h.2]

theorem trajectory_zero (hτ : τ.Nonempty) (v : V) (x : V → ℝ) :
    trajectory hτ v 0 x = x := by
  ext w
  simp [trajectory]

theorem trajectory_of_face_min_eq_zero (hτ : τ.Nonempty) (v : V) (t : ℝ) {x : V → ℝ}
    (hx : face_min hτ x = 0) : trajectory hτ v t x = x := by
  ext w
  simp [trajectory, hx]

theorem continuous_trajectory (hτ : τ.Nonempty) (v : V) :
    Continuous (fun p : unitInterval × (V → ℝ) => trajectory hτ v (p.1 : ℝ) p.2) := by
  have hm : Continuous (fun x : V → ℝ => face_min hτ x) :=
    Continuous.finset_inf'_apply hτ (fun w _ => continuous_apply w)
  refine continuous_pi fun w => ?_
  exact ((continuous_apply w).comp continuous_snd).add
    (((continuous_subtype_val.comp continuous_fst).mul (hm.comp continuous_snd)).mul
      continuous_const)

theorem trajectory_one_has_zero (hτ : τ.Nonempty) {v : V} (hv : v ∉ τ) (x : V → ℝ) :
    ∃ w ∈ τ, trajectory hτ v 1 x w = 0 := by
  obtain ⟨w, hw, hm⟩ := τ.exists_mem_eq_inf' hτ x
  exact ⟨w, hw, by simp [trajectory_apply_free hτ hv hw, face_min, hm]⟩
variable [Fintype V]

theorem trajectory_mem_face_simplex (hτ : τ.Nonempty) {v : V} (hv : v ∉ τ)
    {x : V → ℝ} (hx : x ∈ face_simplex (insert v τ)) (t : unitInterval) :
    trajectory hτ v (t : ℝ) x ∈ face_simplex (insert v τ) := by
  have hm : 0 ≤ face_min hτ x := τ.le_inf' hτ x (fun w _ => hx.1.1 w)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w
    by_cases hw : w ∈ τ
    · rw [trajectory_apply_free hτ hv hw]
      have hmw : face_min hτ x ≤ x w := τ.inf'_le x hw
      have ht := mul_le_mul_of_nonneg_right (unitInterval.le_one t) hm
      rw [one_mul] at ht
      exact sub_nonneg.mpr (ht.trans hmw)
    · by_cases hwv : w = v
      · subst w
        rw [trajectory_apply_apex hτ hv]
        exact add_nonneg (hx.1.1 _) (mul_nonneg (mul_nonneg (unitInterval.nonneg t) hm)
          (Nat.cast_nonneg _))
      · rw [trajectory_apply_outside hτ (Finset.mem_insert.not.mpr (not_or.mpr ⟨hwv, hw⟩))]
        exact hx.1.1 w
  · change ∑ w, (x w + ((t : ℝ) * face_min hτ x) * direction τ v w) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_direction, mul_zero, add_zero]
    exact hx.1.2
  · intro w hw
    rw [trajectory_apply_outside hτ hw]
    exact hx.2 w hw


end

end MathLibrary.Topology.SimplicialCollapse
