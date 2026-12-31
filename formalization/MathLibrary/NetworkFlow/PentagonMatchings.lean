import MathLibrary.NetworkFlow.OddCycleRotations
import MathLibrary.NetworkFlow.OddCutMatching

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.FractionalCycles.Pentagon

private theorem sum_five (f : Fin 5 → ℝ) :
    (∑ e, f e) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The weights in Exercise 14.4, in the book's cyclic ordering. -/
def weights : Fin 5 → ℝ := ![4, 5, 6, 4, 5]

def pairWeights : Fin 5 → ℝ := ![10, 9, 11, 8, 10]

theorem rotating_pair_weights (start : Fin 5) :
    weightedTotal weights (rotatingVector 2 start) = pairWeights start := by
  calc
    _ = ∑ i : Fin 2, weights (start + alternatingOffset 2 i) := weightedTotal_rotatingVector 2 start weights
    _ = _ := by
      rw [Fin.sum_univ_two]
      fin_cases start
      · change (4 : ℝ) + 6 = 10
        norm_num
      · change (5 : ℝ) + 4 = 9
        norm_num
      · change (6 : ℝ) + 5 = 11
        norm_num
      · change (4 : ℝ) + 4 = 8
        norm_num
      · change (5 : ℝ) + 5 = 10
        norm_num

private theorem extend_to_pair (S : Finset (Fin 5)) (hS : ∀ i, ¬ (i ∈ S ∧ i + 1 ∈ S)) :
    ∃ start : Fin 5, S ⊆ rotatingEdges 2 start :=
  (by decide : ∀ S : Finset (Fin 5), (∀ i, ¬ (i ∈ S ∧ i + 1 ∈ S)) → ∃ s : Fin 5, S ⊆ rotatingEdges 2 s) S hS

private theorem weighted_le_of_matching {x : Fin 5 → ℝ} (hx : IsMatching x) : weightedTotal weights x ≤ 11 := by
  classical
  let S := Finset.univ.filter (fun e => x e = 1)
  have hedge (e : Fin 5) : x e = if e ∈ S then 1 else 0 := by
    rcases hx.2 e with h | h <;> simp [S, h]
  have hS (i : Fin 5) : ¬ (i ∈ S ∧ i + 1 ∈ S) := by
    rintro ⟨hi, hj⟩
    have hb := hx.1.2 i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [hi, hj] at hb
    norm_num at hb
  obtain ⟨start, hstart⟩ := extend_to_pair S hS
  have hnonneg (i : Fin 5) : 0 ≤ weights i := by fin_cases i <;> norm_num [weights]
  calc
    weightedTotal weights x = ∑ e ∈ S, weights e := by
      simp [weightedTotal, hedge, mul_ite]
    _ ≤ ∑ e ∈ rotatingEdges 2 start, weights e :=
      Finset.sum_le_sum_of_subset_of_nonneg hstart (fun e _ _ => hnonneg e)
    _ = weightedTotal weights (rotatingVector 2 start) := by
      simp [weightedTotal, rotatingVector, mul_ite]
    _ ≤ 11 := by
      rw [rotating_pair_weights]
      fin_cases start <;> norm_num [pairWeights]

private theorem weighted_le_of_fractional {x : Fin 5 → ℝ} (hx : Feasible x) : weightedTotal weights x ≤ 12 := by
  have h0 : x 0 + x 1 ≤ 1 := hx.2 0
  have h1 : x 1 + x 2 ≤ 1 := hx.2 1
  have h2 : x 2 + x 3 ≤ 1 := hx.2 2
  have h3 : x 3 + x 4 ≤ 1 := hx.2 3
  have h4 : x 4 + x 0 ≤ 1 := hx.2 4
  rw [weightedTotal, sum_five]
  change 4 * x 0 + (5 * x 1 + (6 * x 2 + (4 * x 3 + 5 * x 4))) ≤ 12
  linarith

/-- Exercise 14.4, the weighted fractional and integral optima are exactly 12 and 11.

Math Workspace anchor: h-ea55aa1e5c62bcfe -/
theorem weighted_optima : Feasible (half (n := 5)) ∧ weightedTotal weights half = 12 ∧
    (∀ x, Feasible x → weightedTotal weights x ≤ 12) ∧
    IsMatching (rotatingVector 2 2) ∧ weightedTotal weights (rotatingVector 2 2) = 11 ∧
    ∀ x, IsMatching x → weightedTotal weights x ≤ 11 := by
  refine ⟨half_feasible, ?_, fun _ => weighted_le_of_fractional, rotatingVector_isMatching 2 2, ?_,
    fun _ => weighted_le_of_matching⟩
  · rw [weightedTotal, sum_five]
    change 4 * (1 / 2 : ℝ) + (5 * (1 / 2) + (6 * (1 / 2) + (4 * (1 / 2) + 5 * (1 / 2)))) = 12
    norm_num
  · rw [rotating_pair_weights]
    rfl

/-- Exercise 14.4, the mean weight of the rotations is `48/5`.

Math Workspace anchor: h-c2351d544553125f -/
theorem rotation_average : (∑ start, weightedTotal weights (rotatingVector 2 start)) / 5 = 48 / 5 := by
  have h : (∑ start : Fin 5, weightedTotal weights (rotatingVector 2 start)) =
      (2 : ℝ) * (∑ e : Fin 5, weights e) := sum_rotating_weights 2 weights
  rw [h, sum_five]
  change (2 : ℝ) * (4 + (5 + (6 + (4 + 5)))) / 5 = 48 / 5
  norm_num

section OddSetExercise

open OddCutMatching

/-- The five edges connect vertices `e` and `e-1` in cyclic order. -/
def graph : Network (Fin 5) (Fin 5) where
  tail e := e
  head := ![4, 0, 1, 2, 3]

/-- The two summands in the cyclic degree constraint are the two incident edges. -/
theorem graph_incidence (x : Fin 5 → ℝ) (v : Fin 5) : incidenceWeight graph x v = x v + x (v + 1) := by
  unfold incidenceWeight Network.outflow Network.inflow
  rw [sum_five, sum_five]
  fin_cases v <;> simp (config := {decide := true})

/-- The ordinary fractional matching constraints together with all odd-set inequalities. -/
def OddSetFeasible (x : Fin 5 → ℝ) : Prop := Feasible x ∧ ∀ S : Finset (Fin 5), Odd S.card →
  (∑ e ∈ internalEdges graph S, x e) ≤ (S.card - 1 : ℝ) / 2

/-- The maximum degree-feasible uniform assignment is `1/2`. -/
theorem uniform_degree_feasible_iff (rho : ℝ) : Feasible (fun _ : Fin 5 => rho) ↔ 0 ≤ rho ∧ rho ≤ 1 / 2 := by
  constructor
  · intro h
    exact ⟨h.1 0, by linarith [h.2 0]⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨fun _ => h₀, fun _ => by linarith⟩

private theorem matching_odd_set_bound {x : Fin 5 → ℝ} (hx : IsMatching x) (S : Finset (Fin 5)) (hS : Odd S.card) :
    (∑ e ∈ internalEdges graph S, x e) ≤ (S.card - 1 : ℝ) / 2 := by
  classical
  let selected := (internalEdges graph S).filter (fun e => x e = 1)
  have hwork : (∑ e ∈ internalEdges graph S, x e) = (selected.card : ℝ) := by
    calc
      _ = ∑ e ∈ internalEdges graph S, if x e = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        rcases hx.2 e with h | h <;> simp [h]
      _ = _ := by simp [selected]
  have hdegree : (∑ v ∈ S, incidenceWeight graph x v) ≤ (S.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := S) (fun v _ => (graph_incidence x v).trans_le (hx.1.2 v))
  have hcut : 0 ≤ cutWeight graph x S := Finset.sum_nonneg (fun e _ => hx.1.1 e)
  rw [sum_incidenceWeight, hwork] at hdegree
  have hcard : 2 * selected.card ≤ S.card := by
    exact_mod_cast (show (2 : ℝ) * (selected.card : ℝ) ≤ (S.card : ℝ) by linarith)
  obtain ⟨m, hm⟩ := hS
  have hlt : 2 * selected.card + 1 ≤ S.card := by omega
  have hreal : (2 : ℝ) * (selected.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hlt
  rw [hwork]
  linarith

/-- Exercise 16.1, the five genuine rotating matchings average to the vector of weights `2/5`.

Math Workspace anchor: h-a5dabe3c30ddb9fe -/
theorem uniform_odd_set_optimum_is_average :
    (∀ s : Fin 5, IsMatching (rotatingVector 2 s)) ∧
      (fun _ : Fin 5 => (2 / 5 : ℝ)) = (1 / 5 : ℝ) • ∑ s : Fin 5, rotatingVector 2 s := by
  refine ⟨rotatingVector_isMatching 2, ?_⟩
  funext e
  have h : (∑ s : Fin 5, rotatingVector 2 s e) = (2 : ℝ) := sum_rotating_entries 2 e
  rw [Pi.smul_apply, Finset.sum_apply, h]
  norm_num

private theorem average_odd_set_feasible : OddSetFeasible (fun _ => (2 / 5 : ℝ)) := by
  refine ⟨(uniform_degree_feasible_iff _).mpr (by norm_num), fun S hS => ?_⟩
  have ⟨hmatch, heq⟩ := uniform_odd_set_optimum_is_average
  have hsum : (∑ s : Fin 5, ∑ e ∈ internalEdges graph S, rotatingVector 2 s e) ≤
      5 * ((S.card - 1 : ℝ) / 2) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun s _ => matching_odd_set_bound (hmatch s) S hS)
  conv_lhs =>
    arg 2
    rw [heq]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  linarith

/-- Exercise 16.1, the maximum uniform assignment satisfying every odd-set bound is `2/5`.

Math Workspace anchor: h-1b90e9689906392c -/
theorem uniform_odd_set_feasible_iff (rho : ℝ) : OddSetFeasible (fun _ => rho) ↔ 0 ≤ rho ∧ rho ≤ 2 / 5 := by
  constructor
  · intro h
    have hu := h.2 Finset.univ (by norm_num [Nat.odd_iff])
    simp [internalEdges, nsmul_eq_mul] at hu
    exact ⟨h.1.1 0, by linarith⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨(uniform_degree_feasible_iff rho).mpr ⟨h₀, by linarith⟩, fun S hS => ?_⟩
    exact (Finset.sum_le_sum (fun _ _ => h₁)).trans (average_odd_set_feasible.2 S hS)

end OddSetExercise

end MathLibrary.NetworkFlow.FractionalCycles.Pentagon
