import MathLibrary.StochasticControl.BeliefVariation

/-! Finite-grid Bellman iteration and the uniform error of the resulting value tables. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open StochasticProcesses (tvDistance tvDistance_nonneg)

noncomputable section

variable {S A O : Type*} [Fintype S]

/-- A finite set of beliefs with a fixed-point-preserving projection. -/
structure BeliefGrid (S : Type*) [Fintype S] where
  points : Finset (Distribution S)
  project : Distribution S → Distribution S
  project_mem : ∀ b, project b ∈ points
  fixed : ∀ b ∈ points, project b = b

theorem BeliefGrid.idempotent (G : BeliefGrid S) (b : Distribution S) : G.project (G.project b) = G.project b :=
  G.fixed _ (G.project_mem b)

def uniformError (U W : Distribution S → ℝ) : ℝ := sSup (Set.range fun b => |U b - W b|)

theorem pointwise_le_uniformError {U W : Distribution S → ℝ}
    (h : BddAbove (Set.range fun b => |U b - W b|)) (b : Distribution S) : |U b - W b| ≤ uniformError U W :=
  le_csSup h ⟨b, rfl⟩

theorem uniformError_le [Nonempty S] {U W : Distribution S → ℝ} {D : ℝ}
    (h : ∀ b, |U b - W b| ≤ D) : uniformError U W ≤ D := by
  have hne : (Set.range fun b => |U b - W b|).Nonempty :=
    ⟨_, ⟨Distribution.dirac (Classical.choice ‹Nonempty S›), rfl⟩⟩
  exact csSup_le hne fun _ ⟨b, hb⟩ => hb ▸ h b

variable [Fintype A] [Nonempty A] [Fintype O]

def beliefBellman (K : Kernel S A O) (c : S → A → ℝ) (γ : ℝ) (d : Distribution S)
    (U : Distribution S → ℝ) (b : Distribution S) : ℝ := finiteMin (actionCost K c γ d U b)

theorem beliefValue_succ_eq_bellman (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (d b : Distribution S) (n : ℕ) : beliefValue K c terminal γ d (n + 1) b =
    beliefBellman K c γ d (beliefValue K c terminal γ d n) b := rfl

private theorem beliefBellman_le_add (K : Kernel S A O) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (d : Distribution S) (U W : Distribution S → ℝ) {D : ℝ} (h : ∀ b, U b - W b ≤ D) (b : Distribution S) :
    beliefBellman K c γ d U b ≤ beliefBellman K c γ d W b + γ * D := by
  obtain ⟨a, ha⟩ := finiteMin_attained (actionCost K c γ d W b)
  change finiteMin (actionCost K c γ d U b) ≤ finiteMin (actionCost K c γ d W b) + γ * D
  rw [← ha]
  refine (finiteMin_le _ a).trans ?_
  let w := observationLaw K b a
  let B := posterior K d b a
  have hmean := Discounted.mean_mono w (f := fun o => U (B o) - W (B o)) (g := fun _ => D) fun o => h (B o)
  rw [Distribution.mean_sub, Distribution.mean_const] at hmean
  have hweighted := mul_le_mul_of_nonneg_left hmean hγ
  change b.mean (fun x => c x a) + γ * (w.mean fun o => U (B o)) ≤
    b.mean (fun x => c x a) + γ * (w.mean fun o => W (B o)) + γ * D
  rw [mul_sub] at hweighted
  linarith only [hweighted]

theorem beliefBellman_abs_difference_le (K : Kernel S A O) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (d : Distribution S) (U W : Distribution S → ℝ) {D : ℝ} (h : ∀ b, |U b - W b| ≤ D) (b : Distribution S) :
    |beliefBellman K c γ d U b - beliefBellman K c γ d W b| ≤ γ * D := by
  have h₁ := beliefBellman_le_add K c hγ d U W (fun q => (le_abs_self _).trans (h q)) b
  have h₂ := beliefBellman_le_add K c hγ d W U (fun q => (le_abs_self _).trans ((abs_sub_comm (W q) (U q)).symm ▸ h q)) b
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem beliefBellman_uniformError_le [Nonempty S] (K : Kernel S A O) (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (d : Distribution S) (U W : Distribution S → ℝ) (h : BddAbove (Set.range fun b => |U b - W b|)) :
    uniformError (beliefBellman K c γ d U) (beliefBellman K c γ d W) ≤ γ * uniformError U W :=
  uniformError_le (beliefBellman_abs_difference_le K c hγ d U W (pointwise_le_uniformError h))

def gridValue (G : BeliefGrid S) (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (d : Distribution S) : ℕ → Distribution S → ℝ
  | 0, b => b.mean terminal
  | n + 1, b => beliefBellman K c γ d (gridValue G K c terminal γ d n) (G.project b)

theorem gridValue_zero (G : BeliefGrid S) (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ)
    (γ : ℝ) (d b : Distribution S) : gridValue G K c terminal γ d 0 b = beliefValue K c terminal γ d 0 b := rfl

theorem gridValue_succ_projection (G : BeliefGrid S) (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ)
    (γ : ℝ) (d b : Distribution S) (n : ℕ) :
    gridValue G K c terminal γ d (n + 1) (G.project b) = gridValue G K c terminal γ d (n + 1) b := by
  simp only [gridValue, G.idempotent]

def gridErrorBound {c : S → A → ℝ} {terminal : S → ℝ} (B : CostBounds c terminal) (γ δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => δ * B.width γ (n + 1) + γ * gridErrorBound B γ δ n

omit [Fintype S] [Fintype A] [Nonempty A] in
theorem gridErrorBound_sum {c : S → A → ℝ} {terminal : S → ℝ} (B : CostBounds c terminal) (γ δ : ℝ) (n : ℕ) :
    gridErrorBound B γ δ n = δ * ∑ j ∈ Finset.range n, γ ^ (n - (j + 1)) * B.width γ (j + 1) := by
  induction n with
  | zero => simp [gridErrorBound]
  | succ n ih =>
      rw [gridErrorBound, ih, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      have hs : (∑ j ∈ Finset.range n, γ ^ (n + 1 - (j + 1)) * B.width γ (j + 1)) =
          γ * ∑ j ∈ Finset.range n, γ ^ (n - (j + 1)) * B.width γ (j + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show n + 1 - (j + 1) = (n - (j + 1)) + 1 by omega, pow_succ]
        ring
      rw [hs]
      ring

private theorem sum_shift_to_Icc (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, f (j + 1)) = ∑ j ∈ Finset.Icc 1 n, f j := by
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    have ht := Finset.mem_range.mp hj
    apply Finset.mem_Icc.mpr
    change 1 ≤ j + 1 ∧ j + 1 ≤ n
    omega
  · intro i _ j _ h
    change i + 1 = j + 1 at h
    omega
  · intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
    change j - 1 + 1 = j
    omega
  · intro j _
    rfl

omit [Fintype S] [Fintype A] [Nonempty A] in
theorem gridErrorBound_Icc {c : S → A → ℝ} {terminal : S → ℝ} (B : CostBounds c terminal) (γ δ : ℝ) (n : ℕ) :
    gridErrorBound B γ δ n = δ * ∑ j ∈ Finset.Icc 1 n, γ ^ (n - j) * B.width γ j := by
  rw [gridErrorBound_sum, sum_shift_to_Icc (fun j => γ ^ (n - j) * B.width γ j)]

variable (G : BeliefGrid S) (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (B : CostBounds c terminal)
  {γ δ : ℝ} (hγ : 0 ≤ γ) (d : Distribution S)
  (hproj : ∀ b, tvDistance b.weight (G.project b).weight ≤ δ)

include B hγ hproj

theorem grid_error_step (n : ℕ) {D : ℝ}
    (h : ∀ b, |beliefValue K c terminal γ d n b - gridValue G K c terminal γ d n b| ≤ D) (b : Distribution S) :
    |beliefValue K c terminal γ d (n + 1) b - gridValue G K c terminal γ d (n + 1) b| ≤
      δ * B.width γ (n + 1) + γ * D := by
  let q := G.project b
  have h₁ := Alpha.beliefValue_tv_bound K c terminal B hγ d b q (n + 1)
  have h₁' : |beliefValue K c terminal γ d (n + 1) b - beliefValue K c terminal γ d (n + 1) q| ≤
      δ * B.width γ (n + 1) :=
    h₁.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hproj b) (B.width_nonneg hγ (n + 1)))
  have h₂ : |beliefValue K c terminal γ d (n + 1) q - gridValue G K c terminal γ d (n + 1) b| ≤ γ * D :=
    beliefBellman_abs_difference_le K c hγ d _ _ h q
  exact (abs_sub_le _ (beliefValue K c terminal γ d (n + 1) q) _).trans (add_le_add h₁' h₂)

theorem grid_pointwise_error (n : ℕ) (b : Distribution S) :
    |beliefValue K c terminal γ d n b - gridValue G K c terminal γ d n b| ≤ gridErrorBound B γ δ n := by
  induction n generalizing b with
  | zero => simp [gridValue_zero, gridErrorBound]
  | succ n ih => exact grid_error_step G K c terminal B hγ d hproj n ih b

theorem grid_error_bddAbove (n : ℕ) :
    BddAbove (Set.range fun b => |beliefValue K c terminal γ d n b - gridValue G K c terminal γ d n b|) := by
  refine ⟨gridErrorBound B γ δ n, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact grid_pointwise_error G K c terminal B hγ d hproj n b

theorem grid_uniform_error_step [Nonempty S] (n : ℕ) :
    uniformError (beliefValue K c terminal γ d (n + 1)) (gridValue G K c terminal γ d (n + 1)) ≤
      δ * B.width γ (n + 1) + γ * uniformError (beliefValue K c terminal γ d n) (gridValue G K c terminal γ d n) :=
  uniformError_le (grid_error_step G K c terminal B hγ d hproj n
    (pointwise_le_uniformError (grid_error_bddAbove G K c terminal B hγ d hproj n)))

/-- Math Workspace anchor: h-6d5f76ffa7622d56

Equation (6.6), with the supremum taken over the entire belief simplex. -/
theorem grid_uniform_error [Nonempty S] (n : ℕ) :
    uniformError (beliefValue K c terminal γ d n) (gridValue G K c terminal γ d n) ≤
      δ * ∑ j ∈ Finset.Icc 1 n, γ ^ (n - j) * B.width γ j := by
  rw [← gridErrorBound_Icc B γ δ n]
  exact uniformError_le (grid_pointwise_error G K c terminal B hγ d hproj n)

end

end MathLibrary.StochasticControl.PartialObservation
