import MathLibrary.MathematicalControl.LyapunovPerturbations
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MathLibrary.MathematicalControl

open Matrix NormedSpace Set Unitary WithLp
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

private abbrev StateSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def lyapunovForm (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n) : ℝ :=
  ⟪x, P.toEuclideanLin x⟫_ℝ

private theorem lyapunovForm_bounds (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hn : 0 < n) (x : StateSpace n) :
    leastLyapunovEigenvalue P hP hn * ‖x‖ ^ 2 ≤ lyapunovForm P x ∧
      lyapunovForm P x ≤ greatestLyapunovEigenvalue P hP hn * ‖x‖ ^ 2 := by
  have hx : lyapunovForm P x = WithLp.ofLp x ⬝ᵥ (P *ᵥ WithLp.ofLp x) := by
    simpa only [lyapunovForm, Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
      using EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) x (P.toEuclideanLin x)
  simpa only [WithLp.toLp_ofLp, hx] using lyapunov_quadratic_bounds P hP hn (WithLp.ofLp x)

private theorem greatestLyapunovEigenvalue_pos (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hn : 0 < n) : 0 < greatestLyapunovEigenvalue P hP hn :=
  (hP.eigenvalues_pos ⟨0, hn⟩).trans_le (lyapunovEigenvalue_bounds P hP hn ⟨0, hn⟩).2

private theorem lyapunov_opNorm_le (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hn : 0 < n) : ‖P‖ ≤ greatestLyapunovEigenvalue P hP hn := by
  let U := hP.1.eigenvectorUnitary
  let d := hP.1.eigenvalues
  have hspec : P = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) := hP.1.spectral_theorem
  have hnorm : ‖P‖ = ‖d‖ := by
    calc
      _ = ‖(U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * (star U : unitary _)‖ := congrArg norm hspec
      _ = ‖Matrix.diagonal d‖ := by rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      _ = _ := Matrix.l2_opNorm_diagonal d
  rw [hnorm]
  refine (pi_norm_le_iff_of_nonneg (greatestLyapunovEigenvalue_pos P hP hn).le).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_of_pos (hP.eigenvalues_pos i)]
  exact (lyapunovEigenvalue_bounds P hP hn i).2

private theorem matrix_action_norm_le (M : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact (M.toEuclideanLin.toContinuousLinearMap).le_opNorm x

private theorem nominalLyapunov_derivative (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (x : StateSpace n) :
    ⟪x, P.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ + ⟪A.toEuclideanLin x, P.toEuclideanLin x⟫_ℝ =
      -lyapunovForm Q x := by
  have hm (M N : Matrix (Fin n) (Fin n) ℝ) :
      M.toEuclideanLin (N.toEuclideanLin x) = (M * N).toEuclideanLin x := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have had : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) A).symm.trans
      (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.toEuclideanLin)
        (Matrix.conjTranspose_eq_transpose_of_trivial A))
  rw [← LinearMap.adjoint_inner_right (𝕜 := ℝ) A.toEuclideanLin x (P.toEuclideanLin x), had,
    ← inner_add_right, hm, hm, ← LinearMap.add_apply, ← map_add, add_comm (P * A),
    hPQ, map_neg, LinearMap.neg_apply, inner_neg_right]
  rfl

private theorem perturbationLyapunov_terms_le (D P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hn : 0 < n) (δ : ℝ) (hD : ‖D‖ ≤ δ) (x : StateSpace n) :
    ⟪x, P.toEuclideanLin (D.toEuclideanLin x)⟫_ℝ + ⟪D.toEuclideanLin x, P.toEuclideanLin x⟫_ℝ ≤
      2 * greatestLyapunovEigenvalue P hP hn * δ * ‖x‖ ^ 2 := by
  let b := greatestLyapunovEigenvalue P hP hn
  let y := D.toEuclideanLin x
  have hy : ‖y‖ ≤ δ * ‖x‖ :=
    (matrix_action_norm_le D x).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hp : ‖P.toEuclideanLin x‖ ≤ b * ‖x‖ :=
    (matrix_action_norm_le P x).trans (mul_le_mul_of_nonneg_right (lyapunov_opNorm_le P hP hn) (norm_nonneg _))
  have had : P.toEuclideanLin.adjoint = P.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) P).symm.trans
      (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.toEuclideanLin) hP.1)
  have hsym : ⟪x, P.toEuclideanLin y⟫_ℝ = ⟪P.toEuclideanLin x, y⟫_ℝ :=
    (LinearMap.adjoint_inner_left (𝕜 := ℝ) P.toEuclideanLin y x).symm.trans
      (congrArg (fun L : StateSpace n →ₗ[ℝ] StateSpace n => ⟪L x, y⟫_ℝ) had)
  have hbound : ‖y‖ * ‖P.toEuclideanLin x‖ ≤ (δ * ‖x‖) * (b * ‖x‖) :=
    mul_le_mul hy hp (norm_nonneg _) ((norm_nonneg _).trans hy)
  have h₁ := (real_inner_le_norm y (P.toEuclideanLin x)).trans hbound
  have h₂ := (real_inner_le_norm (P.toEuclideanLin x) y).trans
    (by simpa only [mul_comm] using hbound)
  rw [show ⟪x, P.toEuclideanLin (D.toEuclideanLin x)⟫_ℝ = ⟪P.toEuclideanLin x, y⟫_ℝ from hsym]
  calc
    _ ≤ (δ * ‖x‖) * (b * ‖x‖) + (δ * ‖x‖) * (b * ‖x‖) := add_le_add h₂ h₁
    _ = _ := by ring

private theorem robustLyapunov_differential (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (hP : P.PosDef) (hQ : Q.PosDef) (hn : 0 < n)
    (D : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ t : ℝ) (hD : ‖D t‖ ≤ δ)
    (x : ℝ → StateSpace n) (hx : HasDerivAt x ((A + D t).toEuclideanLin (x t)) t) :
    HasDerivAt (fun u => lyapunovForm P (x u)) (deriv (fun u => lyapunovForm P (x u)) t) t ∧
      deriv (fun u => lyapunovForm P (x u)) t ≤
      -(leastLyapunovEigenvalue Q hQ hn - 2 * greatestLyapunovEigenvalue P hP hn * δ) * ‖x t‖ ^ 2 := by
  let v := x t
  let a := A.toEuclideanLin v
  let d := (D t).toEuclideanLin v
  have hx' : HasDerivAt x (a + d) t := by
    simpa only [a, d, v, map_add, LinearMap.add_apply] using hx
  let L := P.toEuclideanLin.toContinuousLinearMap
  have hpx := L.hasFDerivAt.comp_hasDerivAt t hx'
  have hf : HasDerivAt (fun u => lyapunovForm P (x u))
      (⟪v, L (a + d)⟫_ℝ + ⟪a + d, L v⟫_ℝ) t := HasDerivAt.inner ℝ hx' hpx
  rw [hf.deriv]
  refine ⟨hf, ?_⟩
  have h₁ := nominalLyapunov_derivative A P Q hPQ v
  have h₂ := perturbationLyapunov_terms_le (D t) P hP hn δ hD v
  have h₃ := (lyapunovForm_bounds Q hQ hn v).1
  change ⟪v, P.toEuclideanLin (a + d)⟫_ℝ + ⟪a + d, P.toEuclideanLin v⟫_ℝ ≤ _
  simp only [map_add, inner_add_right, inner_add_left]
  change ⟪v, P.toEuclideanLin a⟫_ℝ + ⟪v, P.toEuclideanLin d⟫_ℝ +
    (⟪a, P.toEuclideanLin v⟫_ℝ + ⟪d, P.toEuclideanLin v⟫_ℝ) ≤ _
  change ⟪v, P.toEuclideanLin a⟫_ℝ + ⟪a, P.toEuclideanLin v⟫_ℝ = -lyapunovForm Q v at h₁
  change ⟪v, P.toEuclideanLin d⟫_ℝ + ⟪d, P.toEuclideanLin v⟫_ℝ ≤ _ at h₂
  change _ ≤ -(leastLyapunovEigenvalue Q hQ hn - 2 * greatestLyapunovEigenvalue P hP hn * δ) * ‖v‖ ^ 2
  linarith

/-- The same Lyapunov certificate yields the stated decay rate for every sufficiently small
time-varying perturbation and every trajectory of the perturbed equation.
Math Workspace anchor: h-520522a8d2793e9e -/
theorem perturbedLyapunov_exponential_bound (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (hP : P.PosDef) (hQ : Q.PosDef) (hn : 0 < n)
    (D : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ s t : ℝ) (hst : s ≤ t)
    (hD : ∀ u ≥ s, ‖D u‖ ≤ δ)
    (hδ : δ < leastLyapunovEigenvalue Q hQ hn / (2 * greatestLyapunovEigenvalue P hP hn))
    (x : ℝ → StateSpace n) (hx : ∀ u ≥ s, HasDerivAt x ((A + D u).toEuclideanLin (x u)) u) :
    ‖x t‖ ≤ Real.sqrt (greatestLyapunovEigenvalue P hP hn / leastLyapunovEigenvalue P hP hn) *
      Real.exp (-(leastLyapunovEigenvalue Q hQ hn - 2 * greatestLyapunovEigenvalue P hP hn * δ) /
        (2 * greatestLyapunovEigenvalue P hP hn) * (t - s)) * ‖x s‖ := by
  let a := leastLyapunovEigenvalue P hP hn
  let b := greatestLyapunovEigenvalue P hP hn
  let c := leastLyapunovEigenvalue Q hQ hn - 2 * b * δ
  let κ := c / b
  let V (u : ℝ) := lyapunovForm P (x u)
  let G (u : ℝ) := Real.exp (κ * (u - s)) * V u
  have ha : 0 < a := leastLyapunovEigenvalue_pos P hP hn
  have hb : 0 < b := greatestLyapunovEigenvalue_pos P hP hn
  have hc : 0 < c := by
    have h := (lt_div_iff₀ (show 0 < 2 * b by positivity)).mp hδ
    dsimp only [c]
    linarith [show δ * (2 * b) = 2 * b * δ by ring]
  have hk : 0 ≤ κ := (div_pos hc hb).le
  have hkb : κ * b = c := div_mul_cancel₀ _ hb.ne'
  have hV (u : ℝ) (hu : s ≤ u) : HasDerivAt V (deriv V u) u ∧ deriv V u ≤ -κ * V u := by
    obtain ⟨hderiv, hbound⟩ := robustLyapunov_differential A P Q hPQ hP hQ hn D δ u (hD u hu) x (hx u hu)
    refine ⟨hderiv, hbound.trans ?_⟩
    have hform := (lyapunovForm_bounds P hP hn (x u)).2
    have hweighted := mul_le_mul_of_nonneg_left hform hk
    change κ * V u ≤ κ * (b * ‖x u‖ ^ 2) at hweighted
    rw [← mul_assoc, hkb] at hweighted
    linarith
  have hG (u : ℝ) (hu : s ≤ u) :
      HasDerivAt G (Real.exp (κ * (u - s)) * κ * V u + Real.exp (κ * (u - s)) * deriv V u) u := by
    have hlin : HasDerivAt (fun r : ℝ => κ * (r - s)) κ u := by
      simpa using ((hasDerivAt_id u).sub_const s).const_mul κ
    have he := (Real.hasDerivAt_exp (κ * (u - s))).comp u hlin
    exact he.mul (hV u hu).1
  have hanti : AntitoneOn G (Ici s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici s)
    · exact fun u hu => (hG u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hG u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have ht' := interior_subset hu
      rw [(hG u ht').deriv]
      calc
        _ = Real.exp (κ * (u - s)) * (κ * V u + deriv V u) := by ring
        _ ≤ Real.exp (κ * (u - s)) * 0 :=
          mul_le_mul_of_nonneg_left (by linarith [(hV u ht').2]) (Real.exp_pos _).le
        _ = 0 := mul_zero _
  have hg : Real.exp (κ * (t - s)) * V t ≤ V s := by
    simpa only [G, sub_self, mul_zero, Real.exp_zero, one_mul] using
      hanti (mem_Ici.mpr (le_refl s)) (mem_Ici.mpr hst) hst
  have hv : V t ≤ Real.exp (-(κ * (t - s))) * V s := by
    rw [Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 hg
  have hweight : a * ‖x t‖ ^ 2 ≤ Real.exp (-(κ * (t - s))) * (b * ‖x s‖ ^ 2) :=
    (lyapunovForm_bounds P hP hn (x t)).1.trans (hv.trans
      (mul_le_mul_of_nonneg_left (lyapunovForm_bounds P hP hn (x s)).2 (Real.exp_pos _).le))
  have hnorm : ‖x t‖ ^ 2 ≤ (b / a) * Real.exp (-(κ * (t - s))) * ‖x s‖ ^ 2 := by
    calc
      _ ≤ (Real.exp (-(κ * (t - s))) * (b * ‖x s‖ ^ 2)) / a :=
        (le_div_iff₀ ha).2 (by simpa only [mul_comm (‖x t‖ ^ 2) a] using hweight)
      _ = _ := by ring
  have hhalf : -c / (2 * b) = -(κ / 2) := by
    dsimp only [κ]
    field_simp
  change ‖x t‖ ≤ Real.sqrt (b / a) * Real.exp (-c / (2 * b) * (t - s)) * ‖x s‖
  rw [hhalf]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hb.le ha.le), ← Real.exp_nat_mul]
  have he : ((2 : ℕ) : ℝ) * (-(κ / 2) * (t - s)) = -(κ * (t - s)) := by push_cast; ring
  rwa [he]

/-- The unperturbed Lyapunov decay estimate with the exact extremal eigenvalues.
Math Workspace anchor: h-d7c1e942d31333c7 -/
theorem lyapunov_exponential_bound (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (hP : P.PosDef) (hQ : Q.PosDef) (hn : 0 < n)
    (t : ℝ) (ht : 0 ≤ t) (x₀ : StateSpace n) :
    ‖(exp (t • A)).toEuclideanLin x₀‖ ≤
      Real.sqrt (greatestLyapunovEigenvalue P hP hn / leastLyapunovEigenvalue P hP hn) *
        Real.exp (-(leastLyapunovEigenvalue Q hQ hn * t) / (2 * greatestLyapunovEigenvalue P hP hn)) * ‖x₀‖ := by
  let x (u : ℝ) := (exp (u • A)).toEuclideanLin x₀
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] StateSpace n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M.toEuclideanLin x₀
        map_add' := by intro M N; simp
        map_smul' := by intro c M; simp }
  have hflow (u : ℝ) : HasDerivAt x (A.toEuclideanLin (x u)) u := by
    have hd := L.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' A u)
    change HasDerivAt x ((A * exp (u • A)).toEuclideanLin x₀) u at hd
    simpa only [x, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hd
  have hx₀ : x 0 = x₀ := by
    simp only [x, zero_smul, NormedSpace.exp_zero, Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hzero : 0 < leastLyapunovEigenvalue Q hQ hn / (2 * greatestLyapunovEigenvalue P hP hn) :=
    div_pos (leastLyapunovEigenvalue_pos Q hQ hn) (by
      linarith [greatestLyapunovEigenvalue_pos P hP hn])
  have h := perturbedLyapunov_exponential_bound A P Q hPQ hP hQ hn (fun _ => 0) 0 0 t ht
    (fun _ _ => by simp) hzero x (fun u _ => by simpa only [add_zero] using hflow u)
  simpa only [mul_zero, sub_zero, div_mul_eq_mul_div, neg_mul, hx₀, x] using h

end

end MathLibrary.MathematicalControl
