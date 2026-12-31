import MathLibrary.MathematicalControl.InfiniteQuadraticCost
import MathLibrary.MathematicalControl.StationaryRiccatiBalance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimality of a stationary Riccati solution

For nonnegative fixed points and positive state and input weights, the exact one-step
identity telescopes along arbitrary trajectories. Finite-cost paths have a vanishing
terminal form, and the Riccati feedback achieves the lower bound uniquely.
-/

namespace MathLibrary.MathematicalControl

open Matrix Filter WithLp
open scoped BigOperators Matrix ENNReal NNReal Topology

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)

private def riccatiStageCost (x : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) (j : ℕ) : ℝ :=
  controlQuadratic Q (infiniteStateAt A B x inputs j) + controlQuadratic R (inputs j)

/-- The stationary square residual associated to one input and its actual state.
Math Workspace anchor: h-068d52a1f2fac265. -/
def stationaryRiccatiResidual (x : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) (j : ℕ) : ℝ :=
  controlQuadratic (riccatiInputWeight B R P)
    (inputs j + riccatiFeedback A B R P *ᵥ infiniteStateAt A B x inputs j)

private theorem nonneg_controlQuadratic {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) (u : Fin d → ℝ) :
    0 ≤ controlQuadratic M u := by
  simpa only [controlQuadratic, star_trivial] using hM.dotProduct_mulVec_nonneg u

private theorem riccatiStageCost_nonneg (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) (j : ℕ) : 0 ≤ riccatiStageCost A B Q R x inputs j :=
  add_nonneg (nonneg_controlQuadratic Q hQ _) (nonneg_controlQuadratic R hR _)

/-- The stationary exact excess identity telescopes along every finite prefix.
Math Workspace anchor: h-068d52a1f2fac265. -/
theorem stationaryRiccati_prefix_balance (hP : P.PosSemidef) (hR : R.PosDef)
    (h : IsStationaryRiccati A B Q P R) (x : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, riccatiStageCost A B Q R x inputs j) +
      controlQuadratic P (infiniteStateAt A B x inputs N) =
    controlQuadratic P x + ∑ j ∈ Finset.range N, stationaryRiccatiResidual A B P R x inputs j := by
  induction N with
  | zero => simp [infiniteStateAt, stateAt]
  | succ N ih =>
    have hPstep : P = riccatiStep A B Q R P := h
    have hs := riccati_completion (Q := Q) A B hR hP (infiniteStateAt A B x inputs N) (inputs N)
    rw [← hPstep] at hs
    change riccatiStageCost A B Q R x inputs N + controlQuadratic P (infiniteStateAt A B x inputs (N + 1)) =
      controlQuadratic P (infiniteStateAt A B x inputs N) + stationaryRiccatiResidual A B P R x inputs N at hs
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

private theorem stationaryRiccati_feedback_form_tendsto (hQ : Q.PosDef) (hP : P.PosSemidef) (hR : R.PosDef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) (x : Fin n → ℝ) :
    Tendsto (fun j => controlQuadratic P (infiniteStateAt A B x
      (infiniteFeedbackInputs A B (riccatiFeedback A B R P) x) j)) atTop (𝓝 0) := by
  let hPd := stationaryRiccati_posDef A B Q P R hQ hR hP h
  let θ := leastLyapunovEigenvalue Q hQ hn / greatestLyapunovEigenvalue P hPd hn
  obtain ⟨hθ₀, hθ₁, _⟩ := stationaryRiccati_contraction A B Q P R hQ hR hP h hn
  have hr₀ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hr₁ : 1 - θ < 1 := by change 0 < θ at hθ₀; linarith
  have hpow : Tendsto (fun j : ℕ => (1 - θ) ^ j * controlQuadratic P x) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const (controlQuadratic P x)
  refine squeeze_zero (fun _ => nonneg_controlQuadratic P hP _) (fun j => ?_) hpow
  rw [infiniteStateAt_feedback]
  exact stationaryRiccati_quadratic_decay A B Q P R hQ hR hP h hn j x

/-- The stationary feedback achieves exactly the value form as an infinite extended cost.
Math Workspace anchor: h-068d52a1f2fac265. -/
theorem stationaryRiccati_feedback_cost (hQ : Q.PosDef) (hP : P.PosSemidef) (hR : R.PosDef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) (x : Fin n → ℝ) :
    infiniteQuadraticCost A B Q R x (infiniteFeedbackInputs A B (riccatiFeedback A B R P) x) =
      ENNReal.ofReal (controlQuadratic P x) := by
  let K := riccatiFeedback A B R P
  let u := infiniteFeedbackInputs A B K x
  have hz (j : ℕ) : stationaryRiccatiResidual A B P R x u j = 0 := by
    change controlQuadratic (riccatiInputWeight B R P) (u j + K *ᵥ infiniteStateAt A B x u j) = 0
    simp [u, infiniteStateAt_feedback, infiniteFeedbackInputs, controlQuadratic]
  have hp (N : ℕ) : (∑ j ∈ Finset.range N, riccatiStageCost A B Q R x u j) =
      controlQuadratic P x - controlQuadratic P (infiniteStateAt A B x u N) := by
    have he := stationaryRiccati_prefix_balance A B Q P R hP hR h x u N
    simpa only [hz, Finset.sum_const_zero, add_zero] using eq_sub_of_add_eq he
  have hnonneg := riccatiStageCost_nonneg A B Q R hQ.posSemidef hR.posSemidef x u
  have hsum : HasSum (riccatiStageCost A B Q R x u) (controlQuadratic P x) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2
    simp only [hp]
    simpa only [sub_zero] using (stationaryRiccati_feedback_form_tendsto A B Q P R hQ hP hR h hn x).const_sub
      (controlQuadratic P x)
  change (∑' j, ENNReal.ofReal (riccatiStageCost A B Q R x u j)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq]

/-- Every finite-cost input path has the exact summed residual above the stationary value.
Math Workspace anchor: h-068d52a1f2fac265. -/
theorem stationaryRiccati_finite_cost_residual (hQ : Q.PosDef) (hP : P.PosSemidef) (hR : R.PosDef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) (x : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ)
    (hfinite : infiniteQuadraticCost A B Q R x inputs ≠ ∞) :
    infiniteQuadraticCost A B Q R x inputs = ENNReal.ofReal (∑' j, riccatiStageCost A B Q R x inputs j) ∧
      HasSum (stationaryRiccatiResidual A B P R x inputs)
        ((∑' j, riccatiStageCost A B Q R x inputs j) - controlQuadratic P x) := by
  let f := riccatiStageCost A B Q R x inputs
  let g (j : ℕ) : ℝ≥0 := ⟨f j, riccatiStageCost_nonneg A B Q R hQ.posSemidef hR.posSemidef x inputs j⟩
  have hgn (j : ℕ) : (g j : ℝ≥0∞) = ENNReal.ofReal (f j) := by
    exact ENNReal.ofReal_coe_nnreal.symm
  have hg : Summable f := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := g)).1
    simpa only [hgn, f, riccatiStageCost, infiniteQuadraticCost] using hfinite
  have hnonn := riccatiStageCost_nonneg A B Q R hQ.posSemidef hR.posSemidef x inputs
  constructor
  · exact (ENNReal.ofReal_tsum_of_nonneg hnonn hg).symm
  · let hPd := stationaryRiccati_posDef A B Q P R hQ hR hP h
    let a := leastLyapunovEigenvalue Q hQ hn
    let b := greatestLyapunovEigenvalue P hPd hn
    have ha : 0 < a := leastLyapunovEigenvalue_pos Q hQ hn
    have hb : 0 < b := (hPd.eigenvalues_pos ⟨0, hn⟩).trans_le (lyapunovEigenvalue_bounds P hPd hn ⟨0, hn⟩).2
    have hbound (j : ℕ) : controlQuadratic P (infiniteStateAt A B x inputs j) ≤ (b / a) * f j := by
      let y := infiniteStateAt A B x inputs j
      have hcost : controlQuadratic Q y ≤ f j := le_add_of_nonneg_right (nonneg_controlQuadratic R hR.posSemidef _)
      calc
        _ ≤ b * ‖WithLp.toLp 2 y‖ ^ 2 := (lyapunov_quadratic_bounds P hPd hn y).2
        _ = (b / a) * (a * ‖WithLp.toLp 2 y‖ ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ b ha.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left ((lyapunov_quadratic_bounds Q hQ hn y).1.trans hcost) (div_nonneg hb.le ha.le)
    have huv : Tendsto (fun j => (b / a) * f j) atTop (𝓝 0) := by
      simpa only [mul_zero] using hg.tendsto_atTop_zero.const_mul (b / a)
    have hV : Tendsto (fun j => controlQuadratic P (infiniteStateAt A B x inputs j)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => nonneg_controlQuadratic P hP _) hbound huv
    have hnonneg (j : ℕ) : 0 ≤ stationaryRiccatiResidual A B P R x inputs j :=
      nonneg_controlQuadratic _ (riccatiInputWeight_posDef B hR hP).posSemidef _
    apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2
    have hprefix (N : ℕ) : (∑ j ∈ Finset.range N, stationaryRiccatiResidual A B P R x inputs j) =
        (∑ j ∈ Finset.range N, f j) + controlQuadratic P (infiniteStateAt A B x inputs N) -
          controlQuadratic P x := by
      have hp := stationaryRiccati_prefix_balance A B Q P R hP hR h x inputs N
      change (∑ j ∈ Finset.range N, f j) + controlQuadratic P (infiniteStateAt A B x inputs N) =
        controlQuadratic P x + (∑ j ∈ Finset.range N, stationaryRiccatiResidual A B P R x inputs j) at hp
      linarith
    simp only [hprefix]
    have hlim := (hasSum_iff_tendsto_nat_of_nonneg hnonn _).1 hg.hasSum
    simpa only [add_zero] using (hlim.add hV).sub_const (controlQuadratic P x)

/-- The extended infinite-horizon cost has the Riccati value as its attained lower bound.
Math Workspace anchor: h-068d52a1f2fac265. -/
theorem stationaryRiccati_value_isLeast (hQ : Q.PosDef) (hP : P.PosSemidef) (hR : R.PosDef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) (x : Fin n → ℝ) :
    IsLeast (Set.range (infiniteQuadraticCost A B Q R x)) (ENNReal.ofReal (controlQuadratic P x)) := by
  refine ⟨⟨infiniteFeedbackInputs A B (riccatiFeedback A B R P) x,
    stationaryRiccati_feedback_cost A B Q P R hQ hP hR h hn x⟩, ?_⟩
  rintro c ⟨inputs, rfl⟩
  by_cases hf : infiniteQuadraticCost A B Q R x inputs = ∞
  · rw [hf]
    exact le_top
  · obtain ⟨hcost, hsum⟩ := stationaryRiccati_finite_cost_residual A B Q P R hQ hP hR h hn x inputs hf
    have hnonneg (j : ℕ) : 0 ≤ stationaryRiccatiResidual A B P R x inputs j :=
      nonneg_controlQuadratic _ (riccatiInputWeight_posDef B hR hP).posSemidef _
    have hdiff : 0 ≤ ∑' j, stationaryRiccatiResidual A B P R x inputs j := tsum_nonneg hnonneg
    rw [hsum.tsum_eq] at hdiff
    rw [hcost]
    exact ENNReal.ofReal_le_ofReal (sub_nonneg.mp hdiff)

/-- Only the stationary Riccati feedback sequence attains the extended minimum.
Math Workspace anchor: h-068d52a1f2fac265. -/
theorem stationaryRiccati_value_eq_iff_feedback (hQ : Q.PosDef) (hP : P.PosSemidef) (hR : R.PosDef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) (x : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) :
    infiniteQuadraticCost A B Q R x inputs = ENNReal.ofReal (controlQuadratic P x) ↔
      inputs = infiniteFeedbackInputs A B (riccatiFeedback A B R P) x := by
  constructor
  · intro hc
    have hf : infiniteQuadraticCost A B Q R x inputs ≠ ∞ := hc.symm ▸ ENNReal.ofReal_ne_top
    obtain ⟨hcost, hsum⟩ := stationaryRiccati_finite_cost_residual A B Q P R hQ hP hR h hn x inputs hf
    have hj₀ : 0 ≤ ∑' j, riccatiStageCost A B Q R x inputs j :=
      tsum_nonneg (riccatiStageCost_nonneg A B Q R hQ.posSemidef hR.posSemidef x inputs)
    have hv₀ := nonneg_controlQuadratic P hP x
    have hj : (∑' j, riccatiStageCost A B Q R x inputs j) = controlQuadratic P x :=
      (ENNReal.ofReal_eq_ofReal_iff hj₀ hv₀).1 (hcost.symm.trans hc)
    rw [hj, sub_self] at hsum
    let S := riccatiInputWeight B R P
    let K := riccatiFeedback A B R P
    let F := A - B * K
    have hS : S.PosDef := riccatiInputWeight_posDef B hR hP
    have hnonneg (j : ℕ) : 0 ≤ stationaryRiccatiResidual A B P R x inputs j :=
      nonneg_controlQuadratic S hS.posSemidef _
    have hzero := (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable).symm
    rw [hsum.tsum_eq, ENNReal.ofReal_zero] at hzero
    have hu (j : ℕ) : inputs j = -(K *ᵥ infiniteStateAt A B x inputs j) := by
      have hres := ENNReal.ofReal_eq_zero.1 (ENNReal.tsum_eq_zero.1 hzero j)
      have he : inputs j + K *ᵥ infiniteStateAt A B x inputs j = 0 := by
        by_contra hnz
        have hp : 0 < stationaryRiccatiResidual A B P R x inputs j := by
          simpa only [stationaryRiccatiResidual, controlQuadratic, star_trivial, S, K] using hS.dotProduct_mulVec_pos hnz
        exact hp.not_ge hres
      exact eq_neg_of_add_eq_zero_left he
    have hx (j : ℕ) : infiniteStateAt A B x inputs j = F ^ j *ᵥ x := by
      induction j with
      | zero => simp [infiniteStateAt, stateAt]
      | succ j ih =>
        rw [infiniteStateAt_succ, hu j, ih, discreteStep, Matrix.mulVec_neg,
          ← sub_eq_add_neg, Matrix.mulVec_mulVec _ B K, ← Matrix.sub_mulVec, Matrix.mulVec_mulVec]
        change (F * F ^ j) *ᵥ x = F ^ (j + 1) *ᵥ x
        rw [pow_succ']
    funext j
    rw [hu j, hx j]
    rfl
  · rintro rfl
    exact stationaryRiccati_feedback_cost A B Q P R hQ hP hR h hn x

/-- For positive state and input weights, the nonnegative algebraic solution is unique if it exists.
Math Workspace anchor: h-068d52a1f2fac265. -/
theorem stationaryRiccati_solution_unique (hQ : Q.PosDef) (hP : P.PosSemidef) (hR : R.PosDef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) (P' : Matrix (Fin n) (Fin n) ℝ)
    (hP' : P'.PosSemidef) (h' : IsStationaryRiccati A B Q P' R) : P = P' := by
  have hvalue (x : Fin n → ℝ) : controlQuadratic P x = controlQuadratic P' x := by
    have h₁ := stationaryRiccati_value_isLeast A B Q P R hQ hP hR h hn x
    have h₂ := stationaryRiccati_value_isLeast A B Q P' R hQ hP' hR h' hn x
    exact (ENNReal.ofReal_eq_ofReal_iff (nonneg_controlQuadratic P hP x) (nonneg_controlQuadratic P' hP' x)).1
      (h₁.unique h₂)
  let D := P - P'
  have hsym : Dᵀ = D := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1.sub hP'.1
  have hzero (x : Fin n → ℝ) : controlQuadratic D x = 0 := by
    change x ⬝ᵥ ((P - P') *ᵥ x) = 0
    rw [Matrix.sub_mulVec, dotProduct_sub]
    exact sub_eq_zero.mpr (hvalue x)
  have hdiag (i : Fin n) : D i i = 0 := by
    have hi := hzero (Pi.single i 1)
    simpa only [controlQuadratic, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using hi
  ext i j
  apply sub_eq_zero.mp
  change D i j = 0
  have hij : D j i = D i j := congrFun (congrFun hsym i) j
  have hsum := hzero (Pi.single i 1 + Pi.single j 1)
  simp only [controlQuadratic, Matrix.mulVec_add, Matrix.mulVec_single_one, dotProduct_add, add_dotProduct,
    single_dotProduct, one_mul, Matrix.col_apply, hdiag, hij, zero_add, add_zero] at hsum
  linarith

end

end MathLibrary.MathematicalControl
