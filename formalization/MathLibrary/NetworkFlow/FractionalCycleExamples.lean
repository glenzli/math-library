import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Set

namespace MathLibrary.NetworkFlow.FractionalCycles

variable {n : ℕ}

/-- In cyclic order, the edges incident to vertex `i` are indexed by `i` and `i + 1`. -/
def Feasible [NeZero n] (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, x i + x (i + 1) ≤ 1

/-- A feasible zero-one vector is the incidence vector of a matching. -/
def IsMatching [NeZero n] (x : Fin n → ℝ) : Prop := Feasible x ∧ ∀ i, x i = 0 ∨ x i = 1

def edgeTotal (x : Fin n → ℝ) : ℝ := ∑ i, x i

noncomputable def half : Fin n → ℝ := fun _ => 1 / 2

theorem half_feasible [NeZero n] : Feasible (half (n := n)) := by
  constructor <;> intro i <;> norm_num [half]

/-- Summing all vertex capacity constraints counts every edge twice. -/
theorem edgeTotal_le_half_card [NeZero n] {x : Fin n → ℝ} (hx : Feasible x) :
    edgeTotal x ≤ (n : ℝ) / 2 := by
  have hshift : (∑ i, x (i + 1)) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) x
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx.2 i)
  rw [Finset.sum_add_distrib, hshift] at h
  simp at h
  unfold edgeTotal
  linarith

section Triangle

/-- The nonnegative three-dimensional simplex given by the odd-set inequality. -/
def triangleSimplex : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ edgeTotal x ≤ 1}

def unitEdge (i : Fin 3) : Fin 3 → ℝ := fun j => if j = i then 1 else 0

def triangleCorners : Set (Fin 3 → ℝ) := insert 0 (Set.range unitEdge)

private theorem unit_edge_total (i : Fin 3) : edgeTotal (unitEdge i) = 1 := by
  simp [edgeTotal, unitEdge]

private theorem triangle_corners_subset_simplex : triangleCorners ⊆ triangleSimplex := by
  intro x hx
  rcases hx with rfl | ⟨i, rfl⟩
  · exact ⟨fun _ => le_rfl, by simp [edgeTotal]⟩
  · refine ⟨fun j => ?_, (unit_edge_total i).le⟩
    by_cases h : j = i <;> simp [unitEdge, h]

/-- Adding the triangle's odd-set inequality gives exactly the nonnegative simplex. -/
theorem triangle_after_cut : {x | Feasible (n := 3) x ∧ edgeTotal x ≤ 1} = triangleSimplex := by
  ext x
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro hx
    have h : x 0 + x 1 + x 2 ≤ 1 := by
      simpa [edgeTotal, Fin.sum_univ_succ, add_assoc] using hx.2
    refine ⟨⟨hx.1, fun i => ?_⟩, hx.2⟩
    fin_cases i
    · change x 0 + x 1 ≤ 1
      linarith [hx.1 2]
    · change x 1 + x 2 ≤ 1
      linarith [hx.1 0]
    · change x 2 + x 0 ≤ 1
      linarith [hx.1 1]

private theorem triangle_simplex_convex : Convex ℝ triangleSimplex := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · have xle := mul_le_mul_of_nonneg_left hx.2 ha
    have yle := mul_le_mul_of_nonneg_left hy.2 hb
    unfold edgeTotal at xle yle
    simp only [edgeTotal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    linarith

/-- Each feasible point of the strengthened triangle is a convex combination of its four corners. -/
theorem triangle_simplex_eq_convexHull : triangleSimplex = convexHull ℝ triangleCorners := by
  refine subset_antisymm (fun x hx => ?_) (convexHull_min triangle_corners_subset_simplex triangle_simplex_convex)
  let w : Option (Fin 3) → ℝ := fun i => i.elim (1 - edgeTotal x) x
  let z : Option (Fin 3) → Fin 3 → ℝ := fun i => i.elim 0 unitEdge
  refine mem_convexHull_of_exists_fintype w z (fun i => ?_) ?_ (fun i => ?_) ?_
  · cases i with
    | none => exact sub_nonneg.mpr hx.2
    | some i => exact hx.1 i
  · simp [w, Fintype.sum_option, edgeTotal]
  · cases i with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  · funext j
    simp [w, z, Fintype.sum_option, Finset.sum_apply, unitEdge, mul_ite]

private theorem triangle_simplex_upper {x : Fin 3 → ℝ} (hx : x ∈ triangleSimplex) (i : Fin 3) : x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

private theorem triangle_corner_extreme {x : Fin 3 → ℝ} (hx : x ∈ triangleCorners) :
    x ∈ triangleSimplex.extremePoints ℝ := by
  have h01 (i : Fin 3) : x i = 0 ∨ x i = 1 := by
    rcases hx with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · by_cases h : i = j <;> simp [unitEdge, h]
  refine mem_extremePoints_iff_left.mpr ⟨triangle_corners_subset_simplex hx, ?_⟩
  intro y hy z hz hv
  obtain ⟨a, b, ha, hb, hs, heq⟩ := hv
  funext i
  have hi : a * y i + b * z i = x i := congrFun heq i
  rcases h01 i with hzero | hone
  · rw [hzero] at hi ⊢
    by_contra hn
    have hypos := lt_of_le_of_ne (hy.1 i) (Ne.symm hn)
    linarith [mul_pos ha hypos, mul_nonneg hb.le (hz.1 i)]
  · rw [hone] at hi ⊢
    by_contra hn
    have hylt := lt_of_le_of_ne (triangle_simplex_upper hy i) hn
    have hyle := mul_lt_mul_of_pos_left hylt ha
    have hzle := mul_le_mul_of_nonneg_left (triangle_simplex_upper hz i) hb.le
    linarith

/-- Exercise 14.1, after the odd-set cut the vertices are zero and exactly the three unit vectors.

Math Workspace anchor: h-180200cf66fb20f0 -/
theorem triangle_vertices_after_cut :
    ({x | Feasible (n := 3) x ∧ edgeTotal x ≤ 1} : Set (Fin 3 → ℝ)).extremePoints ℝ = triangleCorners := by
  rw [triangle_after_cut]
  refine subset_antisymm ?_ (fun _ => triangle_corner_extreme)
  rw [triangle_simplex_eq_convexHull]
  exact extremePoints_convexHull_subset

/-- The triangle odd-set inequality is valid for all its actual matchings. -/
theorem triangle_odd_set_valid {x : Fin 3 → ℝ} (hx : IsMatching x) : edgeTotal x ≤ 1 := by
  have h := edgeTotal_le_half_card hx.1
  rcases hx.2 0 with h0 | h0 <;> rcases hx.2 1 with h1 | h1 <;> rcases hx.2 2 with h2 | h2 <;>
    norm_num [edgeTotal, Fin.sum_univ_succ, h0, h1, h2] at h <;>
    norm_num [edgeTotal, Fin.sum_univ_succ, h0, h1, h2]

/-- Exercise 14.1, the half vector attains the fractional maximum, while a single edge is optimal integrally.

Math Workspace anchor: h-2e8132cb528e09c8 -/
theorem triangle_optima :
    IsMaxOn edgeTotal {x | Feasible (n := 3) x} half ∧ edgeTotal (half (n := 3)) = 3 / 2 ∧
      IsMaxOn edgeTotal {x | IsMatching (n := 3) x} (unitEdge 0) ∧ edgeTotal (unitEdge 0) = 1 ∧
      half (n := 3) ∉ triangleSimplex := by
  have hhalf : edgeTotal (half (n := 3)) = 3 / 2 := by norm_num [edgeTotal, half]
  refine ⟨fun x hx => ?_, hhalf, fun x hx => ?_, unit_edge_total 0, fun hx => ?_⟩
  · rw [hhalf]
    exact edgeTotal_le_half_card hx
  · rw [unit_edge_total]
    exact triangle_odd_set_valid hx
  · have h := hx.2
    rw [hhalf] at h
    norm_num at h

theorem triangle_optimal_single_edge_feasible : IsMatching (unitEdge 0) := by
  refine ⟨?_, fun i => ?_⟩
  · have h : unitEdge 0 ∈ triangleSimplex := triangle_corners_subset_simplex (Or.inr ⟨0, rfl⟩)
    have he : unitEdge 0 ∈ ({x | Feasible (n := 3) x ∧ edgeTotal x ≤ 1} : Set (Fin 3 → ℝ)) := by
      rwa [triangle_after_cut]
    exact he.1
  · by_cases h : i = 0 <;> simp [unitEdge, h]

end Triangle

section Square

def alternatingSquare (s : ℝ) : Fin 4 → ℝ := ![s, 1 - s, s, 1 - s]

/-- Exercise 14.2, every feasible four-cycle vector tight at all vertices has alternating weights.

Math Workspace anchor: h-71c5c625398b67b0 -/
theorem square_tight_iff (x : Fin 4 → ℝ) :
    Feasible x ∧ (∀ i, x i + x (i + 1) = 1) ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, x = alternatingSquare s := by
  constructor
  · rintro ⟨hx, ht⟩
    have h0 := ht 0
    have h1 := ht 1
    have h2 := ht 2
    change x 0 + x 1 = 1 at h0
    change x 1 + x 2 = 1 at h1
    change x 2 + x 3 = 1 at h2
    refine ⟨x 0, ⟨hx.1 0, by linarith [hx.1 1]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [alternatingSquare] <;> linarith
  · rintro ⟨s, hs, rfl⟩
    have ht (i : Fin 4) : alternatingSquare s i + alternatingSquare s (i + 1) = 1 := by
      fin_cases i
      · change s + (1 - s) = 1
        ring
      · change 1 - s + s = 1
        ring
      · change s + (1 - s) = 1
        ring
      · change 1 - s + s = 1
        ring
    refine ⟨⟨fun i => ?_, fun i => (ht i).le⟩, ht⟩
    fin_cases i <;> simp [alternatingSquare, hs.1, sub_nonneg.mpr hs.2]

/-- Exercise 14.2, the two alternating matchings average to the half-cycle vector.

Math Workspace anchor: h-d3b9fe2bec7d3457 -/
theorem square_half_is_average :
    IsMatching (alternatingSquare 1) ∧ IsMatching (alternatingSquare 0) ∧
      half (n := 4) = (1 / 2 : ℝ) • alternatingSquare 1 + (1 / 2 : ℝ) • alternatingSquare 0 := by
  refine ⟨⟨((square_tight_iff _).mpr ⟨1, by norm_num, rfl⟩).1, fun i => ?_⟩,
    ⟨((square_tight_iff _).mpr ⟨0, by norm_num, rfl⟩).1, fun i => ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [alternatingSquare]
  · fin_cases i <;> norm_num [alternatingSquare]
  · funext i
    fin_cases i <;> norm_num [half, alternatingSquare, Pi.add_apply, Pi.smul_apply]

end Square

end MathLibrary.NetworkFlow.FractionalCycles
