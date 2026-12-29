import MathLibrary.GeometricMeasureTheory.SteinerFermatRule.SteinerFermatExistence
import MathLibrary.GeometricMeasureTheory.SteinerNetworkCut.SteinerNetworkCut
import MathLibrary.GeometricMeasureTheory.SteinerObtuseThree.SteinerObtuseThreeNetwork

open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

open SteinerObtuseThree (originStar originStar_length three_balanced_cut_bound)

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Place the hub at `x` and the three leaves at the simplex vertices. -/
noncomputable def steiner_three_star_placement (s : Affine.Simplex ℝ E 2) (x : E) : Fin 4 → E :=
  Fin.cases x s.points

theorem steiner_three_star_network_length (s : Affine.Simplex ℝ E 2) (x : E) :
    steiner_network_length (originStar 3) (steiner_three_star_placement s x) = steiner_three_star_cost s x :=
  originStar_length (steiner_three_star_placement s x)

private theorem steiner_normalize_inner_self (x : E) : ⟪NormedSpace.normalize x, x⟫_ℝ = ‖x‖ := by
  by_cases h : x = 0
  · subst x
    simp
  · rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]

private theorem steiner_three_cut_certificate [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (s : Affine.Simplex ℝ E 2) (x : E) (f : Fin 3 → E) (hBalance : (∑ i, f i) = 0)
    (hNorm : ∀ i, ‖f i‖ ≤ 1) (hAlignment : ∀ i, ⟪f i, s.points i - x⟫_ℝ = dist x (s.points i))
    (placement : V → E) (terminal : Fin 3 → V) (hTerminal : ∀ i, placement (terminal i) = s.points i) :
    steiner_three_star_cost s x ≤ steiner_network_length G placement := by
  have hPayoff : (∑ i, ⟪f i, s.points i⟫_ℝ) = steiner_three_star_cost s x := by
    have hRoot : (∑ i, ⟪f i, x⟫_ℝ) = 0 := by rw [← sum_inner, hBalance, inner_zero_left]
    calc
      _ = ∑ i, ⟪f i, s.points i - x⟫_ℝ := by simp [inner_sub_right, Finset.sum_sub_distrib, hRoot]
      _ = _ := Finset.sum_congr rfl (fun i _ => hAlignment i)
  have h := steiner_network_cut_lower hG placement terminal f hBalance
    (three_balanced_cut_bound f hNorm hBalance)
  simpa only [hTerminal, hPayoff] using h

/-- Balanced unit edge directions certify the actual star length against any finite connected graph. -/
theorem steiner_three_balanced_star_network_lower [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (s : Affine.Simplex ℝ E 2) (x : E) (hAvoid : ∀ i, x ≠ s.points i)
    (hBalance : (∑ i, NormedSpace.normalize (s.points i - x)) = 0)
    (placement : V → E) (terminal : Fin 3 → V) (hTerminal : ∀ i, placement (terminal i) = s.points i) :
    steiner_three_star_cost s x ≤ steiner_network_length G placement := by
  exact steiner_three_cut_certificate hG s x (fun i => NormedSpace.normalize (s.points i - x)) hBalance
    (fun i => (NormedSpace.norm_normalize (sub_ne_zero.mpr (hAvoid i).symm)).le)
    (fun i => (steiner_normalize_inner_self (s.points i - x)).trans (dist_eq_norm' _ _).symm)
    placement terminal hTerminal

/-- The terminal at the hub can carry the negative sum of the other outward forces. -/
theorem steiner_three_terminal_star_network_lower [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (s : Affine.Simplex ℝ E 2) (j : Fin 3)
    (hNormSum : ‖∑ i, NormedSpace.normalize (s.points i - s.points j)‖ ≤ 1)
    (placement : V → E) (terminal : Fin 3 → V) (hTerminal : ∀ i, placement (terminal i) = s.points i) :
    steiner_three_star_cost s (s.points j) ≤ steiner_network_length G placement := by
  let u (i : Fin 3) := NormedSpace.normalize (s.points i - s.points j)
  let total : E := ∑ i, u i
  let f (i : Fin 3) := u i - if i = j then total else 0
  have hZero : u j = 0 := by simp [u]
  have hBalance : (∑ i, f i) = 0 := by simp [f, Finset.sum_sub_distrib, total]
  have hNorm (i : Fin 3) : ‖f i‖ ≤ 1 := by
    by_cases h : i = j
    · subst i
      simpa [f, hZero] using hNormSum
    · simp only [f, if_neg h, sub_zero, u]
      exact (NormedSpace.norm_normalize (sub_ne_zero.mpr (s.independent.injective.ne h))).le
  have hAlignment (i : Fin 3) : ⟪f i, s.points i - s.points j⟫_ℝ = dist (s.points j) (s.points i) := by
    by_cases h : i = j
    · subst i
      simp
    · simp only [f, if_neg h, sub_zero, u]
      exact (steiner_normalize_inner_self _).trans (dist_eq_norm' _ _).symm
  exact steiner_three_cut_certificate hG s (s.points j) f hBalance hNorm hAlignment placement terminal hTerminal

end MathLibrary.GeometricMeasureTheory
