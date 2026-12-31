import MathLibrary.MathematicalControl.DiscreteSchurStability
import MathLibrary.MathematicalControl.StationaryRiccatiConvergence
import MathLibrary.MathematicalControl.StationaryRiccatiOptimality
import Mathlib.Data.List.OfFn

/-!
# Infinite-horizon Riccati existence and optimality

A stabilizing feedback supplies a uniform finite-horizon competitor. The monotone
Riccati iterates then converge to the unique nonnegative algebraic solution, whose
feedback minimizes the original extended infinite-horizon cost.
-/

namespace MathLibrary.MathematicalControl

open InnerProductSpace Matrix Filter WithLp
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)

private theorem infiniteStateAt_from_next (x : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (j : ℕ) :
    infiniteStateAt A B (discreteStep A B x (u 0)) (fun k => u (k + 1)) j =
      infiniteStateAt A B x u (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [infiniteStateAt_succ A B (discreteStep A B x (u 0)) (fun k => u (k + 1)) j, ih,
      infiniteStateAt_succ A B x u (j + 1)]

private theorem finiteQuadraticCost_const_prefix (N k : ℕ) (x : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    finiteQuadraticCost A B (fun _ => Q) (fun _ => R) 0 (List.ofFn fun j : Fin N => u j.val) k x =
      ∑ j ∈ Finset.range N, (controlQuadratic Q (infiniteStateAt A B x u j) + controlQuadratic R (u j)) := by
  induction N generalizing k x u with
  | zero => simp [finiteQuadraticCost, controlQuadratic]
  | succ N ih =>
    rw [List.ofFn_succ, finiteQuadraticCost]
    change controlQuadratic Q x + controlQuadratic R (u 0) +
      finiteQuadraticCost A B (fun _ => Q) (fun _ => R) 0 (List.ofFn fun j : Fin N => u (j.val + 1))
        (k + 1) (discreteStep A B x (u 0)) = _
    rw [ih (k + 1) (discreteStep A B x (u 0)) (fun j => u (j + 1)), Finset.sum_range_succ']
    simp only [infiniteStateAt_from_next]
    change _ = _ + (controlQuadratic Q x + controlQuadratic R (u 0))
    exact add_comm _ _

private theorem euclidean_mulVec_norm_le {d e : ℕ} (M : Matrix (Fin d) (Fin e) ℝ) (x : Fin e → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 x)

private theorem controlQuadratic_le_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    controlQuadratic M x ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
  have he : ⟪WithLp.toLp 2 x, WithLp.toLp 2 (M *ᵥ x)⟫_ℝ = controlQuadratic M x := by
    simpa only [WithLp.ofLp_toLp, star_trivial, dotProduct_comm, controlQuadratic] using
      EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x))
  rw [← he]
  calc
    _ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (M *ᵥ x)‖ := real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖M‖ * ‖WithLp.toLp 2 x‖) :=
      mul_le_mul_of_nonneg_left (euclidean_mulVec_norm_le M x) (norm_nonneg _)
    _ = _ := by ring

/-- A fixed Schur-stable feedback bounds every horizon prefix by one Euclidean quadratic form.
Math Workspace anchor: h-c4d4530875f1f0b6. -/
theorem schurFeedback_prefix_bound (L : Matrix (Fin m) (Fin n) ℝ) (hL : IsSchurStable (A - B * L)) :
    ∃ C ≥ 0, ∀ (x : Fin n → ℝ) (N : ℕ),
      (∑ j ∈ Finset.range N,
        (controlQuadratic Q (infiniteStateAt A B x (infiniteFeedbackInputs A B L x) j) +
          controlQuadratic R (infiniteFeedbackInputs A B L x j))) ≤ C * ‖WithLp.toLp 2 x‖ ^ 2 := by
  let F := A - B * L
  obtain ⟨r, hr, K, hK, hpow⟩ := hL.powers_geometric
  have hr₀ : 0 < r := hr.1
  have hr₁ : r < 1 := hr.2
  have hr₂ : r ^ 2 < 1 := by nlinarith
  let D := (‖Q‖ + ‖R‖ * ‖L‖ ^ 2) * K ^ 2
  let C := D * (1 - r ^ 2)⁻¹
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 ≤ C := mul_nonneg hD (inv_nonneg.mpr (sub_nonneg.mpr hr₂.le))
  refine ⟨C, hC, fun x N => ?_⟩
  let e := ‖WithLp.toLp 2 x‖ ^ 2
  let u := infiniteFeedbackInputs A B L x
  have he : 0 ≤ e := sq_nonneg _
  have hj (j : ℕ) : controlQuadratic Q (infiniteStateAt A B x u j) + controlQuadratic R (u j) ≤
      D * (r ^ 2) ^ j * e := by
    let y := F ^ j *ᵥ x
    have hy : ‖WithLp.toLp 2 y‖ ≤ K * r ^ j * ‖WithLp.toLp 2 x‖ :=
      (euclidean_mulVec_norm_le (F ^ j) x).trans (mul_le_mul_of_nonneg_right (hpow j) (norm_nonneg _))
    have hy₂ : ‖WithLp.toLp 2 y‖ ^ 2 ≤ K ^ 2 * (r ^ 2) ^ j * e := by
      calc
        _ ≤ (K * r ^ j * ‖WithLp.toLp 2 x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
        _ = _ := by rw [mul_pow, mul_pow, ← pow_mul r j 2, Nat.mul_comm j 2, pow_mul]
    have hu₂ : ‖WithLp.toLp 2 (u j)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
      change ‖WithLp.toLp 2 (-(L *ᵥ y))‖ ^ 2 ≤ _
      rw [WithLp.toLp_neg, norm_neg, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (euclidean_mulVec_norm_le L y) 2
    rw [infiniteStateAt_feedback]
    change controlQuadratic Q y + controlQuadratic R (u j) ≤ _
    calc
      _ ≤ ‖Q‖ * ‖WithLp.toLp 2 y‖ ^ 2 + ‖R‖ * ‖WithLp.toLp 2 (u j)‖ ^ 2 :=
        add_le_add (controlQuadratic_le_opNorm Q y) (controlQuadratic_le_opNorm R (u j))
      _ ≤ ‖Q‖ * ‖WithLp.toLp 2 y‖ ^ 2 + ‖R‖ * (‖L‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hu₂ (norm_nonneg _))
      _ = (‖Q‖ + ‖R‖ * ‖L‖ ^ 2) * ‖WithLp.toLp 2 y‖ ^ 2 := by ring
      _ ≤ (‖Q‖ + ‖R‖ * ‖L‖ ^ 2) * (K ^ 2 * (r ^ 2) ^ j * e) :=
        mul_le_mul_of_nonneg_left hy₂ (by positivity)
      _ = _ := by unfold D; ring
  have hgeom := summable_geometric_of_lt_one (sq_nonneg r) hr₂
  have hsum : (∑ j ∈ Finset.range N, (r ^ 2) ^ j) ≤ (1 - r ^ 2)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (sq_nonneg r) hr₂]
    exact hgeom.sum_le_tsum _ (fun j _ => pow_nonneg (sq_nonneg r) j)
  change (∑ j ∈ Finset.range N, (controlQuadratic Q (infiniteStateAt A B x u j) + controlQuadratic R (u j))) ≤ C * e
  calc
    _ ≤ ∑ j ∈ Finset.range N, (D * (r ^ 2) ^ j * e) := Finset.sum_le_sum (fun j _ => hj j)
    _ = D * (∑ j ∈ Finset.range N, (r ^ 2) ^ j) * e := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hD) he

/-- A stabilizable system has uniformly bounded finite-horizon Riccati quadratic forms.
Math Workspace anchor: h-c4d4530875f1f0b6. -/
theorem stationaryRiccatiIterate_bounded (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : IsDiscreteStabilizable A B) :
    ∃ C ≥ 0, ∀ (x : Fin n → ℝ) (N : ℕ),
      controlQuadratic (stationaryRiccatiIterate A B Q R N) x ≤ C * ‖WithLp.toLp 2 x‖ ^ 2 := by
  obtain ⟨L, hL⟩ := hstab
  obtain ⟨C, hC, hprefix⟩ := schurFeedback_prefix_bound A B Q R L hL
  refine ⟨C, hC, fun x N => ?_⟩
  let u := infiniteFeedbackInputs A B L x
  let inputs := List.ofFn (fun j : Fin N => u j.val)
  have hlen : inputs.length = N := List.length_ofFn
  have hfinite := (finiteQuadraticCost_optimal A B (fun _ => Q) (fun _ => R) 0 N 0 x
    Matrix.PosSemidef.zero (fun _ _ _ => hQ) (fun _ _ _ => hR) inputs hlen).1
  rw [← stationaryRiccatiIterate_eq_finite A B Q R N 0] at hfinite
  change controlQuadratic (stationaryRiccatiIterate A B Q R N) x ≤
    finiteQuadraticCost A B (fun _ => Q) (fun _ => R) 0 (List.ofFn fun j : Fin N => u j.val) 0 x at hfinite
  rw [finiteQuadraticCost_const_prefix] at hfinite
  exact hfinite.trans (hprefix x N)

/-- The finite-horizon limit is the unique nonnegative DARE solution, and its feedback is uniquely optimal.
Math Workspace anchor: h-0b6ca78b1c2bb353. -/
theorem stationaryRiccati_exists_unique_optimal (hQ : Q.PosDef) (hR : R.PosDef)
    (hstab : IsDiscreteStabilizable A B) (hn : 0 < n) :
    ∃ P, Tendsto (stationaryRiccatiIterate A B Q R) atTop (𝓝 P) ∧ P.PosDef ∧ IsStationaryRiccati A B Q P R ∧
      (∀ P' : Matrix (Fin n) (Fin n) ℝ, P'.PosSemidef → IsStationaryRiccati A B Q P' R → P' = P) ∧
      IsSchurStable (A - B * riccatiFeedback A B R P) ∧
      (∀ x, IsLeast (Set.range (infiniteQuadraticCost A B Q R x)) (ENNReal.ofReal (controlQuadratic P x)) ∧
        (∀ inputs, infiniteQuadraticCost A B Q R x inputs = ENNReal.ofReal (controlQuadratic P x) ↔
          inputs = infiniteFeedbackInputs A B (riccatiFeedback A B R P) x)) := by
  obtain ⟨C, _, hb⟩ := stationaryRiccatiIterate_bounded A B Q R hQ.posSemidef hR hstab
  have hbounded (x : Fin n → ℝ) : BddAbove (Set.range fun k => controlQuadratic (stationaryRiccatiIterate A B Q R k) x) :=
    ⟨C * ‖WithLp.toLp 2 x‖ ^ 2, Set.forall_mem_range.mpr (hb x)⟩
  obtain ⟨P, hlim, _, hP, h⟩ := stationaryRiccatiIterate_converges_of_bounded A B Q R hQ.posSemidef hR hbounded
  refine ⟨P, hlim, stationaryRiccati_posDef A B Q P R hQ hR hP h, h, ?_, ?_, ?_⟩
  · intro P' hP' h'
    exact (stationaryRiccati_solution_unique A B Q P R hQ hP hR h hn P' hP' h').symm
  · intro eig heig
    exact stationaryRiccati_spectrum_lt_one A B Q P R hQ hR hP h hn heig
  · intro x
    exact ⟨stationaryRiccati_value_isLeast A B Q P R hQ hP hR h hn x,
      stationaryRiccati_value_eq_iff_feedback A B Q P R hQ hP hR h hn x⟩

end

end MathLibrary.MathematicalControl
