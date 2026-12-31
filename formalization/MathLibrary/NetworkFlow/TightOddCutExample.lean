import MathLibrary.NetworkFlow.OddCutMatching
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.OddCutMatching.TrianglePair

/-- Vertices are `a,b,c,d,e,f`. Edges are `ab,ac,bc,de,df,ef,ad,be`, in that order. -/
def graph : Network (Fin 6) (Fin 8) where
  tail := ![0, 0, 1, 3, 3, 4, 0, 1]
  head := ![1, 2, 2, 4, 5, 5, 3, 4]

/-- The perfect matching using the `ad` crossing edge. -/
def throughAD : Fin 8 → ℝ := ![0, 0, 1, 0, 0, 1, 1, 0]

/-- The perfect matching using the `be` crossing edge. -/
def throughBE : Fin 8 → ℝ := ![0, 1, 0, 0, 1, 0, 0, 1]

private theorem sum_eight (f : Fin 8 → ℝ) :
    (∑ e, f e) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem throughAD_perfect : IsPerfectVector graph throughAD := by
  constructor
  · intro e
    fin_cases e <;> norm_num [throughAD]
  · intro v
    fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, throughAD, sum_eight] <;>
      simp (config := {decide := true})

theorem throughBE_perfect : IsPerfectVector graph throughBE := by
  constructor
  · intro e
    fin_cases e <;> norm_num [throughBE]
  · intro v
    fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, throughBE, sum_eight] <;>
      simp (config := {decide := true})

theorem cut_weight_left_triangle (x : Fin 8 → ℝ) : cutWeight graph x {0, 1, 2} = x 6 + x 7 := by
  have h : crossingEdges graph {0, 1, 2} = {6, 7} := by
    ext e
    fin_cases e <;> decide
  rw [cutWeight, h, Finset.sum_pair (by decide)]

/-- Exercise 16.3, a tight cut between the triangles forces the stated two-matching decomposition.

Math Workspace anchor: h-6fa0073aaddd4c65 -/
theorem tight_cut_decomposition {x : Fin 8 → ℝ} (hx : x ∈ PerfectRelaxation graph)
    (htight : cutWeight graph x {0, 1, 2} = 1) :
    x 6 ∈ Set.Icc (0 : ℝ) 1 ∧ x 7 = 1 - x 6 ∧
      x 0 = 0 ∧ x 1 = 1 - x 6 ∧ x 2 = x 6 ∧
      x 3 = 0 ∧ x 4 = 1 - x 6 ∧ x 5 = x 6 ∧
      x = x 6 • throughAD + (1 - x 6) • throughBE := by
  rw [cut_weight_left_triangle] at htight
  have h0 := hx.2.1 0
  have h1 := hx.2.1 1
  have h2 := hx.2.1 2
  have h3 := hx.2.1 3
  have h4 := hx.2.1 4
  have h5 := hx.2.1 5
  norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, sum_eight] at h0 h1 h2 h3 h4 h5
  simp (config := {decide := true}) at h0 h1 h2 h3 h4 h5
  have h7 : x 7 = 1 - x 6 := by linarith
  have hab : x 0 = 0 := by linarith
  have hac : x 1 = 1 - x 6 := by linarith
  have hbc : x 2 = x 6 := by linarith
  have hde : x 3 = 0 := by linarith
  have hdf : x 4 = 1 - x 6 := by linarith
  have hef : x 5 = x 6 := by linarith
  refine ⟨⟨hx.1 6, by linarith [hx.1 7]⟩, h7, hab, hac, hbc, hde, hdf, hef, ?_⟩
  funext e
  fin_cases e <;> norm_num [Pi.add_apply, Pi.smul_apply, throughAD, throughBE, hab, hac, hbc, hde, hdf, hef, h7] <;>
    first | exact hab | exact hac | exact hbc | exact hde | exact hdf | exact hef | exact h7 | rfl

/-- Each contraction is a triangle with a fourth vertex adjacent to its first and second vertices.
The fourth vertex represents the collapsed opposite triangle. -/
def contraction : Network (Fin 4) (Fin 5) where
  tail := ![0, 0, 1, 0, 1]
  head := ![1, 2, 2, 3, 3]

def contractionAD : Fin 5 → ℝ := ![0, 0, 1, 1, 0]
def contractionBE : Fin 5 → ℝ := ![0, 1, 0, 0, 1]

def leftRestriction (x : Fin 8 → ℝ) : Fin 5 → ℝ := ![x 0, x 1, x 2, x 6, x 7]
def rightRestriction (x : Fin 8 → ℝ) : Fin 5 → ℝ := ![x 3, x 4, x 5, x 6, x 7]

theorem contractionAD_perfect : IsPerfectVector contraction contractionAD := by
  constructor
  · intro e
    fin_cases e <;> norm_num [contractionAD]
  · intro v
    fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, contraction,
      contractionAD, Fin.sum_univ_succ] <;> simp (config := {decide := true})

theorem contractionBE_perfect : IsPerfectVector contraction contractionBE := by
  constructor
  · intro e
    fin_cases e <;> norm_num [contractionBE]
  · intro v
    fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, contraction,
      contractionBE, Fin.sum_univ_succ] <;> simp (config := {decide := true})

/-- Both actual contractions have the same `ad` and `be` weights at a tight cut. -/
theorem both_contractions_decompose {x : Fin 8 → ℝ} (hx : x ∈ PerfectRelaxation graph)
    (htight : cutWeight graph x {0, 1, 2} = 1) :
    leftRestriction x = x 6 • contractionAD + (1 - x 6) • contractionBE ∧
      rightRestriction x = x 6 • contractionAD + (1 - x 6) • contractionBE := by
  obtain ⟨_, hb, h0, h1, h2, h3, h4, h5, _⟩ := tight_cut_decomposition hx htight
  constructor <;> funext e <;> fin_cases e <;>
    norm_num [leftRestriction, rightRestriction, Pi.add_apply, Pi.smul_apply, contractionAD, contractionBE,
      hb, h0, h1, h2, h3, h4, h5]

/-- Each contracted graph chooses `ad` with the first weight and `be` with the second. -/
def crossingChoiceWeight (lambda : ℝ) : Fin 2 → ℝ := ![lambda, 1 - lambda]

def mismatchProbability (lambda : ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then crossingChoiceWeight lambda i * crossingChoiceWeight lambda j else 0

/-- The actual independent product assigns the two mismatches the same contribution.

Math Workspace anchor: h-39cec0d72ef58c67 -/
theorem mismatch_probability (lambda : ℝ) : mismatchProbability lambda = 2 * lambda * (1 - lambda) := by
  norm_num [mismatchProbability, crossingChoiceWeight, Fin.sum_univ_two]
  ring

theorem mismatch_probability_pos {lambda : ℝ} (h₀ : 0 < lambda) (h₁ : lambda < 1) :
    0 < mismatchProbability lambda := by
  rw [mismatch_probability]
  exact mul_pos (mul_pos (by norm_num) h₀) (sub_pos.mpr h₁)

/-- The label-conditioned coupling assigns zero weight to different choices of the crossing edge. -/
theorem conditioned_mismatch_zero (lambda : ℝ) {i j : Fin 2} (hne : i ≠ j) :
    TightCutCoupling.gluedWeight (crossingChoiceWeight lambda) (crossingChoiceWeight lambda)
      id id (crossingChoiceWeight lambda) i j = 0 := by
  simp [TightCutCoupling.gluedWeight, hne]

end MathLibrary.NetworkFlow.OddCutMatching.TrianglePair
