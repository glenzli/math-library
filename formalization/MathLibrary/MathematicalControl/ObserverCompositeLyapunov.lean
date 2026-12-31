import MathLibrary.MathematicalControl.LuenbergerGramObserver
import MathLibrary.MathematicalControl.ObserverFeedbackSeparation

/-!
# A composite Lyapunov function for observer feedback

The upper triangular state and error dynamics have a quadratic energy with a
weighted error term. The Euclidean norm of the actual coupling gives (8.3).
-/

namespace MathLibrary.MathematicalControl

open Matrix Set WithLp
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

private abbrev ObserverState (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- For Hurwitz state and error blocks, the chapter-four integral supplies the two positive solutions.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_lyapunov_equations (Fc Fo : Matrix (Fin n) (Fin n) ℝ)
    (hn : 0 < n) (hc : IsHurwitz Fc) (ho : IsHurwitz Fo) :
    let Pc := continuousLyapunovSolution Fc 1
    let Po := continuousLyapunovSolution Fo 1
    Pc.PosDef ∧ Po.PosDef ∧ Fcᵀ * Pc + Pc * Fc = -1 ∧ Foᵀ * Po + Po * Fo = -1 :=
  ⟨continuousLyapunovSolution_posDef Fc hn hc 1 Matrix.PosDef.one,
    continuousLyapunovSolution_posDef Fo hn ho 1 Matrix.PosDef.one,
    continuousLyapunovSolution_solves Fc hn hc 1, continuousLyapunovSolution_solves Fo hn ho 1⟩

/-- The sum of the state energy and the weighted observer error energy.
Math Workspace anchor: h-983e7e9954413733. -/
def observerCompositeEnergy (Pc Po : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x e : ObserverState n) : ℝ :=
  observerQuadraticEnergy Pc x + γ * observerQuadraticEnergy Po e

/-- The composite energy is the stated matrix quadratic form in state and error coordinates.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_energy_coordinates (Pc Po : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x e : ObserverState n) : observerCompositeEnergy Pc Po γ x e =
      WithLp.ofLp x ⬝ᵥ (Pc *ᵥ WithLp.ofLp x) + γ * (WithLp.ofLp e ⬝ᵥ (Po *ᵥ WithLp.ofLp e)) := by
  simp only [observerCompositeEnergy, observerQuadraticEnergy_eq]

private theorem observer_energy_eigenvalue_bounds (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hn : 0 < n) (x : ObserverState n) :
    leastLyapunovEigenvalue P hP hn * ‖x‖ ^ 2 ≤ observerQuadraticEnergy P x ∧
      observerQuadraticEnergy P x ≤ greatestLyapunovEigenvalue P hP hn * ‖x‖ ^ 2 := by
  simpa only [observerQuadraticEnergy_eq, WithLp.toLp_ofLp] using
    lyapunov_quadratic_bounds P hP hn (WithLp.ofLp x)

/-- The composite energy is bounded above and below by positive multiples of the squared joint norm.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_energy_bounds (Pc Po : Matrix (Fin n) (Fin n) ℝ) (hPc : Pc.PosDef)
    (hPo : Po.PosDef) (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) :
    ∃ a > 0, ∃ b > 0, ∀ x e : ObserverState n,
      a * (‖x‖ ^ 2 + ‖e‖ ^ 2) ≤ observerCompositeEnergy Pc Po γ x e ∧
        observerCompositeEnergy Pc Po γ x e ≤ b * (‖x‖ ^ 2 + ‖e‖ ^ 2) := by
  let ac := leastLyapunovEigenvalue Pc hPc hn
  let ao := leastLyapunovEigenvalue Po hPo hn
  let bc := greatestLyapunovEigenvalue Pc hPc hn
  let bo := greatestLyapunovEigenvalue Po hPo hn
  let a := min ac (γ * ao)
  let b := max bc (γ * bo)
  have hac : 0 < ac := leastLyapunovEigenvalue_pos Pc hPc hn
  have hao : 0 < ao := leastLyapunovEigenvalue_pos Po hPo hn
  have hbc : 0 < bc :=
    (hPc.eigenvalues_pos ⟨0, hn⟩).trans_le (lyapunovEigenvalue_bounds Pc hPc hn ⟨0, hn⟩).2
  refine ⟨a, lt_min hac (mul_pos hγ hao), b, hbc.trans_le (le_max_left _ _), fun x e => ?_⟩
  obtain ⟨hcl, hcu⟩ := observer_energy_eigenvalue_bounds Pc hPc hn x
  obtain ⟨hol, hou⟩ := observer_energy_eigenvalue_bounds Po hPo hn e
  unfold observerCompositeEnergy
  constructor
  · calc
      a * (‖x‖ ^ 2 + ‖e‖ ^ 2) = a * ‖x‖ ^ 2 + a * ‖e‖ ^ 2 := mul_add _ _ _
      _ ≤ ac * ‖x‖ ^ 2 + (γ * ao) * ‖e‖ ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      _ = ac * ‖x‖ ^ 2 + γ * (ao * ‖e‖ ^ 2) := by rw [mul_assoc]
      _ ≤ _ := add_le_add hcl (mul_le_mul_of_nonneg_left hol hγ.le)
  · calc
      _ ≤ bc * ‖x‖ ^ 2 + γ * (bo * ‖e‖ ^ 2) := add_le_add hcu (mul_le_mul_of_nonneg_left hou hγ.le)
      _ = bc * ‖x‖ ^ 2 + (γ * bo) * ‖e‖ ^ 2 := by rw [mul_assoc]
      _ ≤ b * ‖x‖ ^ 2 + b * ‖e‖ ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      _ = _ := (mul_add _ _ _).symm

/-- The energy is strictly positive for any nonzero state and error pair.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_energy_pos (Pc Po : Matrix (Fin n) (Fin n) ℝ) (hPc : Pc.PosDef)
    (hPo : Po.PosDef) (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (x e : ObserverState n)
    (hne : x ≠ 0 ∨ e ≠ 0) : 0 < observerCompositeEnergy Pc Po γ x e := by
  obtain ⟨a, ha, b, _, hb⟩ := observer_composite_energy_bounds Pc Po hPc hPo hn γ hγ
  have hs : 0 < ‖x‖ ^ 2 + ‖e‖ ^ 2 := by
    rcases hne with hx | he
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) _) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr he) _)
  exact (mul_pos ha hs).trans_le (hb x e).1

private theorem observer_energy_action_mul (P F : Matrix (Fin n) (Fin n) ℝ) (x : ObserverState n) :
    P.toEuclideanLin (F.toEuclideanLin x) = (P * F).toEuclideanLin x := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem observer_energy_nominal_identity (F P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Fᵀ * P + P * F = -1) (x : ObserverState n) :
    ⟪x, P.toEuclideanLin (F.toEuclideanLin x)⟫_ℝ +
      ⟪F.toEuclideanLin x, P.toEuclideanLin x⟫_ℝ = -‖x‖ ^ 2 := by
  have had : F.toEuclideanLin.adjoint = Fᵀ.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) F).symm.trans
      (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.toEuclideanLin)
        (Matrix.conjTranspose_eq_transpose_of_trivial F))
  rw [← LinearMap.adjoint_inner_right (𝕜 := ℝ) F.toEuclideanLin x (P.toEuclideanLin x), had,
    ← inner_add_right, observer_energy_action_mul, observer_energy_action_mul, ← LinearMap.add_apply,
    ← map_add, add_comm (P * F), hP, map_neg, LinearMap.neg_apply, inner_neg_right]
  simp

/-- The composite derivative has exactly the two dissipations and the state-error cross term.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_energy_hasDerivAt (Fc Fo D Pc Po : Matrix (Fin n) (Fin n) ℝ)
    (hc : Fcᵀ * Pc + Pc * Fc = -1) (ho : Foᵀ * Po + Po * Fo = -1) (hPc : Pc.PosDef)
    (γ : ℝ) (x e : ℝ → ObserverState n) (t : ℝ)
    (hx : HasDerivAt x (Fc.toEuclideanLin (x t) + D.toEuclideanLin (e t)) t)
    (he : HasDerivAt e (Fo.toEuclideanLin (e t)) t) :
    HasDerivAt (fun s => observerCompositeEnergy Pc Po γ (x s) (e s))
      (-‖x t‖ ^ 2 - γ * ‖e t‖ ^ 2 + 2 * ⟪x t, (Pc * D).toEuclideanLin (e t)⟫_ℝ) t := by
  let z := x t
  let w := e t
  let a := Fc.toEuclideanLin z
  let d := D.toEuclideanLin w
  let c := Fo.toEuclideanLin w
  have hPcAdj : Pc.toEuclideanLin.adjoint = Pc.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) Pc).symm.trans
      (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.toEuclideanLin) hPc.1)
  have hsym : ⟪z, Pc.toEuclideanLin d⟫_ℝ = ⟪Pc.toEuclideanLin z, d⟫_ℝ :=
    (LinearMap.adjoint_inner_left (𝕜 := ℝ) Pc.toEuclideanLin d z).symm.trans
      (congrArg (fun F : ObserverState n →ₗ[ℝ] ObserverState n => ⟪F z, d⟫_ℝ) hPcAdj)
  have hcx : ⟪z, Pc.toEuclideanLin (a + d)⟫_ℝ + ⟪a + d, Pc.toEuclideanLin z⟫_ℝ =
      -‖z‖ ^ 2 + 2 * ⟪z, (Pc * D).toEuclideanLin w⟫_ℝ := by
    have hnom : ⟪z, Pc.toEuclideanLin a⟫_ℝ + ⟪a, Pc.toEuclideanLin z⟫_ℝ = -‖z‖ ^ 2 :=
      observer_energy_nominal_identity Fc Pc hc z
    have hmix : ⟪d, Pc.toEuclideanLin z⟫_ℝ = ⟪z, Pc.toEuclideanLin d⟫_ℝ :=
      (real_inner_comm _ _).trans hsym.symm
    have haction : Pc.toEuclideanLin d = (Pc * D).toEuclideanLin w := observer_energy_action_mul Pc D w
    rw [map_add, inner_add_right, inner_add_left, hmix, ← haction]
    linarith
  have hco : ⟪w, Po.toEuclideanLin c⟫_ℝ + ⟪c, Po.toEuclideanLin w⟫_ℝ = -‖w‖ ^ 2 :=
    observer_energy_nominal_identity Fo Po ho w
  have hpx := Pc.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx
  have hpe := Po.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t he
  have hx' : HasDerivAt (fun s => observerQuadraticEnergy Pc (x s))
      (-‖z‖ ^ 2 + 2 * ⟪z, (Pc * D).toEuclideanLin w⟫_ℝ) t := by
    rw [← hcx]
    exact HasDerivAt.inner ℝ hx hpx
  have he' : HasDerivAt (fun s => observerQuadraticEnergy Po (e s)) (-‖w‖ ^ 2) t := by
    rw [← hco]
    exact HasDerivAt.inner ℝ he hpe
  convert hx'.add (he'.const_mul γ) using 1
  dsimp [z, w]
  ring

/-- Cauchy–Schwarz and the scalar square estimate bound the mixed term by the source constants.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_cross_bound (M : Matrix (Fin n) (Fin n) ℝ) (x e : ObserverState n) :
    2 * ⟪x, M.toEuclideanLin e⟫_ℝ ≤ ‖x‖ ^ 2 / 2 + 2 * ‖M‖ ^ 2 * ‖e‖ ^ 2 := by
  have hM : ‖M.toEuclideanLin e‖ ≤ ‖M‖ * ‖e‖ := Matrix.l2_opNorm_mulVec M e
  have hab := (real_inner_le_norm x (M.toEuclideanLin e)).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
  nlinarith [sq_nonneg (‖x‖ - 2 * (‖M‖ * ‖e‖))]

/-- The composite energy satisfies the dissipation estimate (8.3).
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_energy_derivative_bound (Fc Fo D Pc Po : Matrix (Fin n) (Fin n) ℝ)
    (hc : Fcᵀ * Pc + Pc * Fc = -1) (ho : Foᵀ * Po + Po * Fo = -1) (hPc : Pc.PosDef)
    (γ : ℝ) (x e : ℝ → ObserverState n) (t : ℝ)
    (hx : HasDerivAt x (Fc.toEuclideanLin (x t) + D.toEuclideanLin (e t)) t)
    (he : HasDerivAt e (Fo.toEuclideanLin (e t)) t) :
    deriv (fun s => observerCompositeEnergy Pc Po γ (x s) (e s)) t ≤
      -‖x t‖ ^ 2 / 2 - (γ - 2 * ‖Pc * D‖ ^ 2) * ‖e t‖ ^ 2 := by
  rw [(observer_composite_energy_hasDerivAt Fc Fo D Pc Po hc ho hPc γ x e t hx he).deriv]
  linarith [observer_composite_cross_bound (Pc * D) (x t) (e t)]

/-- With coupling D = BK, the estimate applies to the actual no-noise state and error dynamics.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_feedback_composite_derivative {m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (Pc Po : Matrix (Fin n) (Fin n) ℝ)
    (hc : (A - B * K)ᵀ * Pc + Pc * (A - B * K) = -1)
    (ho : (A - L * C)ᵀ * Po + Po * (A - L * C) = -1) (hPc : Pc.PosDef)
    (γ : ℝ) (x e : ℝ → ObserverState n) (t : ℝ)
    (hx : HasDerivAt x ((A - B * K).toEuclideanLin (x t) + (B * K).toEuclideanLin (e t)) t)
    (he : HasDerivAt e ((A - L * C).toEuclideanLin (e t)) t) :
    deriv (fun s => observerCompositeEnergy Pc Po γ (x s) (e s)) t ≤
      -‖x t‖ ^ 2 / 2 - (γ - 2 * ‖Pc * (B * K)‖ ^ 2) * ‖e t‖ ^ 2 :=
  observer_composite_energy_derivative_bound (A - B * K) (A - L * C) (B * K) Pc Po hc ho hPc γ x e t hx he

/-- The composite certificate directly gives exponential decay of the squared joint norm.
Math Workspace anchor: h-983e7e9954413733. -/
theorem observer_composite_energy_exponential_decay (Fc Fo D Pc Po : Matrix (Fin n) (Fin n) ℝ)
    (hc : Fcᵀ * Pc + Pc * Fc = -1) (ho : Foᵀ * Po + Po * Fo = -1) (hPc : Pc.PosDef) (hPo : Po.PosDef)
    (hn : 0 < n) (γ : ℝ) (hγ : 2 * ‖Pc * D‖ ^ 2 < γ) (x e : ℝ → ObserverState n)
    (hx : ∀ t ≥ 0, HasDerivAt x (Fc.toEuclideanLin (x t) + D.toEuclideanLin (e t)) t)
    (he : ∀ t ≥ 0, HasDerivAt e (Fo.toEuclideanLin (e t)) t) :
    ∃ M > 0, ∃ κ > 0, ∀ (t : ℝ), 0 ≤ t →
      ‖x t‖ ^ 2 + ‖e t‖ ^ 2 ≤ M * Real.exp (-κ * t) * (‖x 0‖ ^ 2 + ‖e 0‖ ^ 2) := by
  have hγpos : 0 < γ := (show 0 ≤ 2 * ‖Pc * D‖ ^ 2 by positivity).trans_lt hγ
  obtain ⟨a, ha, b, hb, hbounds⟩ := observer_composite_energy_bounds Pc Po hPc hPo hn γ hγpos
  let c := min (1 / 2 : ℝ) (γ - 2 * ‖Pc * D‖ ^ 2)
  let κ := c / b
  let V (s : ℝ) := observerCompositeEnergy Pc Po γ (x s) (e s)
  let G (s : ℝ) := Real.exp (κ * s) * V s
  have hcp : 0 < c := lt_min (by norm_num) (sub_pos.mpr hγ)
  have hκ : 0 < κ := div_pos hcp hb
  have hκb : κ * b = c := div_mul_cancel₀ _ hb.ne'
  have hV (s : ℝ) (hs : 0 ≤ s) : HasDerivAt V (deriv V s) s ∧ deriv V s ≤ -κ * V s := by
    have hD := observer_composite_energy_hasDerivAt Fc Fo D Pc Po hc ho hPc γ x e s (hx s hs) (he s hs)
    refine ⟨?_, ?_⟩
    · simpa only [V, hD.deriv] using hD
    · have hdec := observer_composite_energy_derivative_bound Fc Fo D Pc Po hc ho hPc γ x e s
        (hx s hs) (he s hs)
      have hxterm : c * ‖x s‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have heterm : c * ‖e s‖ ^ 2 ≤ (γ - 2 * ‖Pc * D‖ ^ 2) * ‖e s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have hweighted : κ * V s ≤ κ * (b * (‖x s‖ ^ 2 + ‖e s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbounds (x s) (e s)).2 hκ.le
      rw [← mul_assoc, hκb, mul_add] at hweighted
      change deriv V s ≤ -‖x s‖ ^ 2 / 2 - (γ - 2 * ‖Pc * D‖ ^ 2) * ‖e s‖ ^ 2 at hdec
      linarith
  have hG (s : ℝ) (hs : 0 ≤ s) : HasDerivAt G
      (Real.exp (κ * s) * κ * V s + Real.exp (κ * s) * deriv V s) s := by
    simpa only [G, id_eq, mul_one] using (((hasDerivAt_id s).const_mul κ).exp.mul (hV s hs).1)
  have hanti : AntitoneOn G (Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun s hs => (hG s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hG s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have h0 := interior_subset hs
      rw [(hG s h0).deriv]
      calc
        _ = Real.exp (κ * s) * (κ * V s + deriv V s) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hV s h0).2])
  refine ⟨b / a, div_pos hb ha, κ, hκ, fun t ht => ?_⟩
  have hGt : Real.exp (κ * t) * V t ≤ V 0 := by
    simpa only [G, mul_zero, Real.exp_zero, one_mul] using hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
  have hVt : V t ≤ Real.exp (-κ * t) * V 0 := by
    rw [neg_mul, Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 hGt
  have hs : a * (‖x t‖ ^ 2 + ‖e t‖ ^ 2) ≤ Real.exp (-κ * t) * (b * (‖x 0‖ ^ 2 + ‖e 0‖ ^ 2)) :=
    (hbounds (x t) (e t)).1.trans (hVt.trans (mul_le_mul_of_nonneg_left (hbounds (x 0) (e 0)).2 (Real.exp_pos _).le))
  calc
    _ ≤ (Real.exp (-κ * t) * (b * (‖x 0‖ ^ 2 + ‖e 0‖ ^ 2))) / a :=
      (le_div_iff₀ ha).2 (by simpa only [mul_comm (‖x t‖ ^ 2 + ‖e t‖ ^ 2) a] using hs)
    _ = _ := by ring

end

end MathLibrary.MathematicalControl
