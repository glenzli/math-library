import MathLibrary.StochasticControl.DiscountedCostShift
import MathLibrary.StochasticControl.ExponentialRiskBellman

/-! Deterministic charges shift the finite-horizon risk value without changing its minimizing actions. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ExponentialRisk

noncomputable section

open Discounted

universe u v
variable {S : Type u} [Fintype S]

/-- Math Workspace anchor: h-04dcfc89a1c1d023

The deterministic additive charge is allowed to vary by stage. -/
def chargeStages : List (Stage.{u, v} S) → (ℕ → ℝ) → List (Stage.{u, v} S)
  | [], _ => []
  | m :: ms, b => add_charge m (b 0) :: chargeStages ms (fun n => b (n + 1))

private def totalCharge (ms : List (Stage.{u, v} S)) (b : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (ms.length + 1), b n

private theorem totalCharge_cons (m : Stage.{u, v} S) (ms : List (Stage.{u, v} S)) (b : ℕ → ℝ) :
    totalCharge (m :: ms) b = b 0 + totalCharge ms (fun n => b (n + 1)) := by
  simp only [totalCharge, List.length_cons, Finset.sum_range_succ']
  ring

private theorem charged_risk_candidate {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (x : S) (a : m.Action x) (b c : ℝ) (w : S → ℝ) :
    (add_charge m b).cost x a +
        certaintyEquivalent ((add_charge m b).transition x a) θ (fun y => w y + c) =
      m.cost x a + certaintyEquivalent (m.transition x a) θ w + (b + c) := by
  rw [certaintyEquivalent_shift _ hθ]
  change m.cost x a + b + (certaintyEquivalent (m.transition x a) θ w + c) = _
  ring

/-- Math Workspace anchor: h-04dcfc89a1c1d023

The optimal certainty equivalent increases by the remaining deterministic charges including the terminal charge. -/
theorem riskValue_add_charges {θ : ℝ} (hθ : 0 < θ) (g : S → ℝ)
    (ms : List (Stage.{u, v} S)) (b : ℕ → ℝ) (x : S) :
    riskValue θ (fun y => g y + b ms.length) (chargeStages ms b) x =
      riskValue θ g ms x + totalCharge ms b := by
  induction ms generalizing b x with
  | nil => simp [chargeStages, totalCharge, riskValue_terminal hθ]
  | cons m ms ih =>
    let br (n : ℕ) := b (n + 1)
    let δ := b 0 + totalCharge ms br
    let w := riskValue θ g ms
    let w' := riskValue θ (fun y => g y + b (m :: ms).length) (chargeStages ms br)
    have ht : w' = fun y => w y + totalCharge ms br := funext (ih br)
    let c (a : m.Action x) := m.cost x a + certaintyEquivalent (m.transition x a) θ w
    let c' (a : (add_charge m (b 0)).Action x) :=
      (add_charge m (b 0)).cost x a + certaintyEquivalent ((add_charge m (b 0)).transition x a) θ w'
    have hc (a : m.Action x) : c' a = c a + δ := by
      unfold c' c δ
      rw [ht]
      exact charged_risk_candidate hθ m x a (b 0) (totalCharge ms br) w
    have hmin : IsLeast (Set.range c') (riskValue θ g (m :: ms) x + δ) := by
      have h := riskValue_Bellman hθ g m ms x
      obtain ⟨a, ha⟩ := h.1
      exact ⟨⟨a, (hc a).trans (congrArg (· + δ) ha)⟩, by
        rintro _ ⟨a, rfl⟩
        rw [hc a]
        exact add_le_add (h.2 ⟨a, rfl⟩) le_rfl⟩
    have hnew : IsLeast (Set.range c')
        (riskValue θ (fun y => g y + b (m :: ms).length) (chargeStages (m :: ms) b) x) :=
      riskValue_Bellman hθ _ (add_charge m (b 0)) (chargeStages ms br) x
    rw [totalCharge_cons]
    exact hnew.unique hmin

/-- Math Workspace anchor: h-04dcfc89a1c1d023

Every minimizing action and every tie is preserved. -/
theorem risk_minimizing_actions_add_charges {θ : ℝ} (hθ : 0 < θ) (g : S → ℝ)
    (m : Stage.{u, v} S) (ms : List (Stage.{u, v} S)) (b : ℕ → ℝ) (x : S) (a : m.Action x) :
    let m' := add_charge m (b 0)
    let h : S → ℝ := fun y => g y + b (m :: ms).length
    let br : ℕ → ℝ := fun n => b (n + 1)
    (m'.cost x a + certaintyEquivalent (m'.transition x a) θ (riskValue θ h (chargeStages ms br)) =
       riskValue θ h (chargeStages (m :: ms) b) x) ↔
    (m.cost x a + certaintyEquivalent (m.transition x a) θ (riskValue θ g ms) =
       riskValue θ g (m :: ms) x) := by
  dsimp only
  have ht : riskValue θ (fun y => g y + b (m :: ms).length) (chargeStages ms (fun n => b (n + 1))) =
      fun y => riskValue θ g ms y + totalCharge ms (fun n => b (n + 1)) :=
    funext (riskValue_add_charges hθ g ms (fun n => b (n + 1)))
  rw [ht, charged_risk_candidate hθ m x a, riskValue_add_charges hθ, totalCharge_cons, add_right_cancel_iff]

end

end MathLibrary.StochasticControl.ExponentialRisk
