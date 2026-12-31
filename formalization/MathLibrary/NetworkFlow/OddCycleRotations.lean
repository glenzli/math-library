import MathLibrary.NetworkFlow.FractionalCycleExamples

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.FractionalCycles

/-- Distances of the `k` alternating edges from the start of a cycle of length `2k+1`. -/
def alternatingOffset (k : ℕ) (i : Fin k) : Fin (2 * k + 1) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

private theorem alternatingOffset_injective (k : ℕ) : Function.Injective (alternatingOffset k) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  change 2 * i.val = 2 * j.val at hval
  omega

private theorem alternatingOffset_add_one_ne (k : ℕ) (i j : Fin k) :
    alternatingOffset k i + 1 ≠ alternatingOffset k j := by
  intro h
  have hi := i.isLt
  have hone : (1 : Fin (2 * k + 1)).val = 1 := by
    change 1 % (2 * k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval := congrArg Fin.val h
  rw [Fin.val_add, hone] at hval
  change (2 * i.val + 1) % (2 * k + 1) = 2 * j.val at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- The matching obtained by taking alternating edges from a specified cyclic start. -/
def rotatingEdges (k : ℕ) (start : Fin (2 * k + 1)) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.image fun i : Fin k => start + alternatingOffset k i

private theorem rotatingEdges_index_injective (k : ℕ) (start : Fin (2 * k + 1)) :
    Function.Injective (fun i : Fin k => start + alternatingOffset k i) :=
  fun _ _ h => alternatingOffset_injective k (add_left_cancel h)

theorem rotatingEdges_card (k : ℕ) (start : Fin (2 * k + 1)) : (rotatingEdges k start).card = k := by
  rw [rotatingEdges, Finset.card_image_of_injective _ (rotatingEdges_index_injective k start)]
  simp

def rotatingVector (k : ℕ) (start : Fin (2 * k + 1)) (e : Fin (2 * k + 1)) : ℝ :=
  if e ∈ rotatingEdges k start then 1 else 0

/-- Every alternating rotation is a genuine matching on the same odd cycle. -/
theorem rotatingVector_isMatching (k : ℕ) (start : Fin (2 * k + 1)) : IsMatching (rotatingVector k start) := by
  have hnot (e : Fin (2 * k + 1)) (he : e ∈ rotatingEdges k start) : e + 1 ∉ rotatingEdges k start := by
    intro he'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he'
    apply alternatingOffset_add_one_ne k i j
    apply add_left_cancel (a := start)
    rw [← add_assoc, hi, hj]
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩
  · by_cases h : e ∈ rotatingEdges k start <;> simp [rotatingVector, h]
  · by_cases h : e ∈ rotatingEdges k start
    · simp [rotatingVector, h, hnot e h]
    · by_cases h' : e + 1 ∈ rotatingEdges k start <;> simp [rotatingVector, h, h']
  · by_cases h : e ∈ rotatingEdges k start <;> simp [rotatingVector, h]

def weightedTotal {n : ℕ} (w x : Fin n → ℝ) : ℝ := ∑ e, w e * x e

theorem weightedTotal_rotatingVector (k : ℕ) (start : Fin (2 * k + 1)) (w : Fin (2 * k + 1) → ℝ) :
    weightedTotal w (rotatingVector k start) = ∑ i : Fin k, w (start + alternatingOffset k i) := by
  calc
    _ = ∑ e ∈ rotatingEdges k start, w e := by simp [weightedTotal, rotatingVector, mul_ite]
    _ = _ := by
      rw [rotatingEdges, Finset.sum_image (rotatingEdges_index_injective k start).injOn]

/-- Over every rotation, each original edge is selected with multiplicity exactly `k`. -/
theorem sum_rotating_weights (k : ℕ) (w : Fin (2 * k + 1) → ℝ) :
    (∑ start, weightedTotal w (rotatingVector k start)) = (k : ℝ) * ∑ e, w e := by
  simp only [weightedTotal_rotatingVector, Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * k + 1))))]
  have h (i : Fin k) : (∑ start, w (start + alternatingOffset k i)) = ∑ e, w e :=
    Equiv.sum_comp (Equiv.addRight (alternatingOffset k i)) w
  simp [h]

theorem sum_rotating_entries (k : ℕ) (e : Fin (2 * k + 1)) :
    (∑ start, rotatingVector k start e) = (k : ℝ) := by
  simpa [weightedTotal, ite_mul] using sum_rotating_weights k (fun j => if j = e then 1 else 0)

/-- The rotation bound of Equation (14.2), for arbitrary real edge weights on one odd cycle.

Math Workspace anchor: h-3f962a7bcf16824c -/
theorem exists_rotation_weight_ge_mean (k : ℕ) (w : Fin (2 * k + 1) → ℝ) :
    ∃ start, (k : ℝ) / (2 * k + 1 : ℕ) * (∑ e, w e) ≤ weightedTotal w (rotatingVector k start) := by
  classical
  let eval := fun start => weightedTotal w (rotatingVector k start)
  obtain ⟨start, _, hmax⟩ := Finset.exists_max_image Finset.univ eval ⟨0, Finset.mem_univ _⟩
  have hsum : (k : ℝ) * (∑ e, w e) ≤ (2 * k + 1 : ℕ) * eval start := by
    rw [← sum_rotating_weights]
    simpa [eval] using Finset.sum_le_sum (s := Finset.univ) hmax
  refine ⟨start, ?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [eval, mul_comm] using hsum)

/-- The same rotation bound relative to the half-occupied odd cycle. -/
theorem exists_rotation_weight_ge_half_fraction (k : ℕ) (w : Fin (2 * k + 1) → ℝ) :
    ∃ start, (2 * (k : ℝ) / (2 * k + 1 : ℕ)) * weightedTotal w half ≤
      weightedTotal w (rotatingVector k start) := by
  obtain ⟨start, h⟩ := exists_rotation_weight_ge_mean k w
  refine ⟨start, ?_⟩
  convert h using 1
  simp only [weightedTotal, half, ← Finset.sum_mul]
  ring

end MathLibrary.NetworkFlow.FractionalCycles
