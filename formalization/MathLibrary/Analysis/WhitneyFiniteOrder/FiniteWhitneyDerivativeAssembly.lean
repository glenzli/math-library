import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapPolynomialComparison
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Asymptotics Filter Set
open scoped ContDiff ENat Topology

private theorem continuous_jetTaylor (m j : ℕ) (f : ℕ → ℝ → ℝ) (p : ℝ) :
    Continuous (jetTaylor m j f p) := by
  unfold jetTaylor
  exact continuous_finset_sum _ (fun k _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).pow k))

private theorem hasDerivAt_jetTaylor_at_center {m j : ℕ} (hj : j < m)
    (f : ℕ → ℝ → ℝ) (p : ℝ) :
    HasDerivAt (jetTaylor m j f p) (f (j + 1) p) p := by
  let P : ℝ → ℝ := (jetPolynomial m f p).eval
  have hSmooth : ContDiff ℝ (j + 1) P := by
    simpa only [P, Polynomial.coe_aeval_eq_eval] using
      (jetPolynomial m f p).contDiff_aeval (𝕜 := ℝ) (j + 1)
  have hDiff : DifferentiableAt ℝ (iteratedDeriv j P) p :=
    (hSmooth.differentiable_iteratedDeriv' j) p
  have hTaylor : iteratedDeriv j P = jetTaylor m j f p :=
    funext (iteratedDeriv_jetPolynomial_eq_jetTaylor hj.le f p)
  have hSlope : deriv (iteratedDeriv j P) p = f (j + 1) p := by
    rw [← iteratedDeriv_succ]
    exact iteratedDeriv_jetPolynomial_center (Nat.succ_le_of_lt hj) f p
  rw [← hTaylor, ← hSlope]
  exact hDiff.hasDerivAt

/-- A jet remainder of the specified order at its base point implies continuity
of the matching candidate derivative, even at the top order. -/
theorem continuousAt_of_jetTaylor_remainder {m j : ℕ} (hj : j ≤ m)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {p : ℝ} (hValue : g p = f j p)
    (hRemainder : (fun x => g x - jetTaylor m j f p x)
      =o[𝓝 p] (fun x => (x - p) ^ (m - j))) : ContinuousAt g p := by
  have hPower : Continuous (fun x : ℝ => (x - p) ^ (m - j)) :=
    (continuous_id.sub continuous_const).pow _
  have hZero := hRemainder.tendsto_zero_of_tendsto (hPower.continuousAt (x := p))
  have hTaylor := (continuous_jetTaylor m j f p).continuousAt (x := p)
  have hSum := hZero.add hTaylor
  simpa only [sub_add_cancel, zero_add, jetTaylor_self hj, ← hValue] using hSum

/-- Below the top order, the true derivative of the candidate at its base point
is the next jet value. -/
theorem hasDerivAt_of_jetTaylor_remainder {m j : ℕ} (hj : j < m)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {p : ℝ} (hValue : g p = f j p)
    (hRemainder : (fun x => g x - jetTaylor m j f p x)
      =o[𝓝 p] (fun x => (x - p) ^ (m - j))) : HasDerivAt g (f (j + 1) p) p := by
  let n := m - j - 1
  have hn : m - j = n + 1 := by dsimp [n]; omega
  have hPower : Continuous (fun x : ℝ => (x - p) ^ n) :=
    (continuous_id.sub continuous_const).pow n
  have hBounded : (fun x : ℝ => (x - p) ^ n) =O[𝓝 p] (fun _ : ℝ => (1 : ℝ)) :=
    (hPower.continuousAt (x := p)).isBigO_one ℝ
  have hLinearPower : (fun x : ℝ => (x - p) ^ (m - j)) =O[𝓝 p] (fun x : ℝ => x - p) := by
    simpa only [hn, pow_succ, one_mul] using hBounded.mul (isBigO_refl (fun x : ℝ => x - p) (𝓝 p))
  have hLinear := hRemainder.trans_isBigO hLinearPower
  have hZero : HasDerivAt (fun x => g x - jetTaylor m j f p x) 0 p := by
    apply HasDerivAt.of_isLittleO
    have hAt : g p - jetTaylor m j f p p = 0 := by
      rw [hValue, jetTaylor_self hj.le, sub_self]
    simpa only [hAt, sub_zero, smul_zero] using hLinear
  simpa only [sub_add_cancel, zero_add] using hZero.fun_add (hasDerivAt_jetTaylor_at_center hj f p)

/-- Successive, genuine first derivatives assemble into the actual iterated
derivatives of the continuous base function. -/
theorem contDiff_and_iteratedDeriv_eq_of_tower {m : ℕ} {G : ℕ → ℝ → ℝ}
    (hContinuous : ∀ j ≤ m, Continuous (G j))
    (hDerivative : ∀ j < m, ∀ x : ℝ, HasDerivAt (G j) (G (j + 1) x) x) :
    ContDiff ℝ (m : ℕ) (G 0) ∧ ∀ j ≤ m, iteratedDeriv j (G 0) = G j := by
  induction m generalizing G with
  | zero =>
    refine ⟨contDiff_zero.mpr (hContinuous 0 le_rfl), ?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact iteratedDeriv_zero
  | succ m ih =>
    let tail : ℕ → ℝ → ℝ := fun j => G (j + 1)
    have hTailContinuous : ∀ j ≤ m, Continuous (tail j) :=
      fun j hj => hContinuous (j + 1) (Nat.succ_le_succ hj)
    have hTailDerivative : ∀ j < m, ∀ x : ℝ, HasDerivAt (tail j) (tail (j + 1) x) x :=
      fun j hj => hDerivative (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨hTailSmooth, hTailOrders⟩ := ih hTailContinuous hTailDerivative
    have hAtZero (x : ℝ) : HasDerivAt (G 0) (tail 0 x) x :=
      hDerivative 0 (Nat.succ_pos m) x
    have hFirst : deriv (G 0) = tail 0 := funext (fun x => (hAtZero x).deriv)
    have hSmooth : ContDiff ℝ ((m : WithTop ℕ∞) + 1) (G 0) := by
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun x => (hAtZero x).differentiableAt, by simp, ?_⟩
      rw [hFirst]
      exact hTailSmooth
    refine ⟨by simpa only [Nat.cast_succ] using hSmooth, ?_⟩
    intro j hj
    cases j with
    | zero => exact iteratedDeriv_zero
    | succ j =>
      rw [iteratedDeriv_succ', hFirst, hTailOrders j (Nat.le_of_succ_le_succ hj)]

/-- Once the neighborhood remainders on the closed set and the genuine exterior
derivatives are proved, the candidate tower extends the prescribed jet. -/
theorem contDiff_and_eqOn_iteratedDeriv_of_jet_tower {m : ℕ} {E : Set ℝ}
    {f G : ℕ → ℝ → ℝ} (hValue : ∀ j ≤ m, EqOn (G j) (f j) E)
    (hRemainder : ∀ p ∈ E, ∀ j ≤ m, (fun x => G j x - jetTaylor m j f p x)
      =o[𝓝 p] (fun x => (x - p) ^ (m - j)))
    (hExteriorContinuous : ∀ p ∉ E, ∀ j ≤ m, ContinuousAt (G j) p)
    (hExteriorDerivative : ∀ p ∉ E, ∀ j < m, HasDerivAt (G j) (G (j + 1) p) p) :
    ContDiff ℝ (m : ℕ) (G 0) ∧ ∀ j ≤ m, EqOn (iteratedDeriv j (G 0)) (f j) E := by
  have hContinuous (j : ℕ) (hj : j ≤ m) : Continuous (G j) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ E
    · exact continuousAt_of_jetTaylor_remainder hj (hValue j hj hp) (hRemainder p hp j hj)
    · exact hExteriorContinuous p hp j hj
  have hDerivative (j : ℕ) (hj : j < m) (p : ℝ) : HasDerivAt (G j) (G (j + 1) p) p := by
    by_cases hp : p ∈ E
    · rw [hValue (j + 1) (Nat.succ_le_of_lt hj) hp]
      exact hasDerivAt_of_jetTaylor_remainder hj (hValue j hj.le hp) (hRemainder p hp j hj.le)
    · exact hExteriorDerivative p hp j hj
  obtain ⟨hSmooth, hTower⟩ := contDiff_and_iteratedDeriv_eq_of_tower hContinuous hDerivative
  refine ⟨hSmooth, ?_⟩
  intro j hj
  rw [hTower j hj]
  exact hValue j hj

end MathLibrary.Analysis.WhitneyFiniteOrder
