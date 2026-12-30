import MathLibrary.FunctionalAnalysis.RieszRepresentationExamples

/-!
# Coercive variational equations

The text's inner product is linear in the first argument. A form represented by
an operator `A` is therefore `fun u v => ⟪v, A u⟫_𝕜` in Mathlib's convention.
-/

open Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace MathLibrary.FunctionalAnalysis

section VariationalEquations

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private noncomputable def scalarConjugation : 𝕜 →ₗᵢ⋆[𝕜] 𝕜 where
  toFun := starRingEnd 𝕜
  map_add' := map_add _
  map_smul' := map_mul _
  norm_map' := RCLike.norm_conj

/-- Conjugate the values of a continuous conjugate-linear functional. -/
noncomputable def conjugateFunctional : (H →L⋆[𝕜] 𝕜) →ₗᵢ⋆[𝕜] StrongDual 𝕜 H :=
  (scalarConjugation (𝕜 := 𝕜)).postcomp

@[simp]
theorem conjugateFunctional_apply (g : H →L⋆[𝕜] 𝕜) (v : H) :
    conjugateFunctional g v = conj (g v) := rfl

/-- The real-part lower bound gives a lower bound on the norm of the operator. -/
theorem coercive_norm_lower (A : H →L[𝕜] H) {α : ℝ}
    (hcoercive : ∀ u, α * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A u⟫_𝕜) (u : H) :
    α * ‖u‖ ≤ ‖A u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
    _ ≤ RCLike.re ⟪u, A u⟫_𝕜 := hcoercive u
    _ ≤ ‖⟪u, A u⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖A u‖ * ‖u‖ := by simpa only [mul_comm] using norm_inner_le_norm u (A u)

variable [CompleteSpace H]

theorem coercive_operator_bijective (A : H →L[𝕜] H) {α : ℝ} (hα : 0 < α)
    (hcoercive : ∀ u, α * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A u⟫_𝕜) :
    Function.Bijective A := by
  have hal : AntilipschitzWith α⁻¹.toNNReal A := by
    apply ContinuousLinearMap.antilipschitz_of_bound A
    intro u
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hα.le), ← div_eq_inv_mul, le_div_iff₀ hα, mul_comm]
    exact coercive_norm_lower A hcoercive u
  have hclosed : IsClosed (A.range : Set H) := hal.isClosed_range A.uniformContinuous
  letI : CompleteSpace A.range := hclosed.completeSpace_coe
  refine ⟨hal.injective, ?_⟩
  have horth : A.rangeᗮ = ⊥ := by
    refine le_antisymm (fun w hw => ?_) bot_le
    have hzero := (A.range.mem_orthogonal' w).mp hw (A w) ⟨w, rfl⟩
    have hle := hcoercive w
    rw [hzero, map_zero] at hle
    by_contra hne
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr (by simpa using hne)
    exact (not_lt_of_ge hle) (mul_pos hα (sq_pos_of_pos hn))
  exact LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp horth)

/-- The vector representing a conjugate-linear readout, with the text's order of pairing. -/
noncomputable def conjugateRieszVector (g : H →L⋆[𝕜] 𝕜) : H :=
  (InnerProductSpace.toDual 𝕜 H).symm (conjugateFunctional g)

theorem conjugateRieszVector_apply (g : H →L⋆[𝕜] 𝕜) (v : H) :
    ⟪v, conjugateRieszVector g⟫_𝕜 = g v := by
  rw [← inner_conj_symm (𝕜 := 𝕜), conjugateRieszVector,
    InnerProductSpace.toDual_symm_apply, conjugateFunctional_apply]
  simp

@[simp]
theorem conjugateRieszVector_norm (g : H →L⋆[𝕜] 𝕜) : ‖conjugateRieszVector g‖ = ‖g‖ := by
  exact ((InnerProductSpace.toDual 𝕜 H).symm.norm_map _).trans (conjugateFunctional.norm_map g)

theorem conjugateFunctional_norm_eq_sSup (g : H →L⋆[𝕜] 𝕜) :
    ‖g‖ = sSup {r : ℝ | ∃ v : H, ‖v‖ ≤ 1 ∧ r = ‖g v‖} := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · let y := conjugateRieszVector g
    by_cases hy : y = 0
    · refine ⟨0, by simp, ?_⟩
      change ‖g‖ = ‖g 0‖
      rw [← conjugateRieszVector_norm g, show conjugateRieszVector g = 0 from hy, map_zero]
      simp only [norm_zero]
    · obtain ⟨hn, he⟩ := innerSL_normalized_apply (𝕜 := 𝕜) hy
      refine ⟨(‖y‖⁻¹ : 𝕜) • y, hn.le, ?_⟩
      rw [← conjugateRieszVector_apply g, ← inner_conj_symm (𝕜 := 𝕜), RCLike.norm_conj]
      change ‖g‖ = ‖innerSL 𝕜 y ((‖y‖⁻¹ : 𝕜) • y)‖
      rw [he, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y), conjugateRieszVector_norm]
  · rintro r ⟨v, hv, rfl⟩
    exact (g.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg g))

/-- The continuous linear operator representing a bounded sesquilinear form. -/
noncomputable def variationalOperator (a : H →L[𝕜] H →L⋆[𝕜] 𝕜) : H →L[𝕜] H :=
  InnerProductSpace.continuousLinearMapOfBilin
    (conjugateFunctional.toContinuousLinearMap.comp a)

theorem variationalOperator_apply (a : H →L[𝕜] H →L⋆[𝕜] 𝕜) (u v : H) :
    ⟪v, variationalOperator a u⟫_𝕜 = a u v :=
  conjugateRieszVector_apply (a u) v

theorem variationalOperator_norm_le (a : H →L[𝕜] H →L⋆[𝕜] 𝕜) {M : ℝ} (hM : 0 ≤ M)
    (hbounded : ∀ u v, ‖a u v‖ ≤ M * ‖u‖ * ‖v‖) (u : H) : ‖variationalOperator a u‖ ≤ M * ‖u‖ := by
  change ‖conjugateRieszVector (a u)‖ ≤ _
  rw [conjugateRieszVector_norm]
  exact (a u).opNorm_le_bound (mul_nonneg hM (norm_nonneg u)) (hbounded u)

theorem variationalOperator_solve_iff (a : H →L[𝕜] H →L⋆[𝕜] 𝕜) (g : H →L⋆[𝕜] 𝕜) (u : H) :
    (∀ v, a u v = g v) ↔ variationalOperator a u = conjugateRieszVector g := by
  simp only [← variationalOperator_apply a u, ← conjugateRieszVector_apply g]
  exact ⟨ext_inner_left 𝕜, fun h v => congrArg (fun w => ⟪v, w⟫_𝕜) h⟩

/-- Lax–Milgram over a real or complex Hilbert space.

Math Workspace anchor: h-bee9ae6698c76048
-/
theorem laxMilgram_variational (a : H →L[𝕜] H →L⋆[𝕜] 𝕜) {α : ℝ} (hα : 0 < α)
    (hcoercive : ∀ u, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u)) (g : H →L⋆[𝕜] 𝕜) :
    ∃ u : H, (∀ v, a u v = g v) ∧ (∀ w : H, (∀ v, a w v = g v) → w = u) ∧
      ‖u‖ ≤ α⁻¹ * ‖g‖ := by
  have hcoercive' (u : H) : α * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, variationalOperator a u⟫_𝕜 := by
    rw [variationalOperator_apply]
    exact hcoercive u
  obtain ⟨hinj, hsurj⟩ := coercive_operator_bijective (variationalOperator a) hα hcoercive'
  obtain ⟨u, hu⟩ := hsurj (conjugateRieszVector g)
  refine ⟨u, (variationalOperator_solve_iff a g u).mpr hu, fun w hw =>
    hinj (((variationalOperator_solve_iff a g w).mp hw).trans hu.symm), ?_⟩
  rw [← div_eq_inv_mul, le_div_iff₀ hα, mul_comm, ← conjugateRieszVector_norm (H := H) g, ← hu]
  exact coercive_norm_lower _ hcoercive' u

omit [CompleteSpace H] in
theorem perturbation_form_bounded (a c : H →L[𝕜] H →L⋆[𝕜] 𝕜) {M δ : ℝ}
    (ha : ∀ u v, ‖a u v‖ ≤ M * ‖u‖ * ‖v‖) (hc : ∀ u v, ‖c u v‖ ≤ δ * ‖u‖ * ‖v‖)
    (u v : H) : ‖(a + c) u v‖ ≤ (M + δ) * ‖u‖ * ‖v‖ := by
  change ‖a u v + c u v‖ ≤ _
  calc
    ‖a u v + c u v‖ ≤ ‖a u v‖ + ‖c u v‖ := norm_add_le _ _
    _ ≤ M * ‖u‖ * ‖v‖ + δ * ‖u‖ * ‖v‖ := add_le_add (ha u v) (hc u v)
    _ = _ := by ring

omit [CompleteSpace H] in
theorem perturbation_form_coercive (a c : H →L[𝕜] H →L⋆[𝕜] 𝕜) {α δ : ℝ}
    (ha : ∀ u, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u))
    (hc : ∀ u v, ‖c u v‖ ≤ δ * ‖u‖ * ‖v‖) (u : H) :
    (α - δ) * ‖u‖ ^ 2 ≤ RCLike.re ((a + c) u u) := by
  change _ ≤ RCLike.reCLM (a u u + c u u)
  rw [map_add]
  change _ ≤ RCLike.re (a u u) + RCLike.re (c u u)
  have hre := (abs_le.mp (RCLike.abs_re_le_norm (c u u))).1
  have hδ := hc u u
  rw [mul_assoc, ← pow_two] at hδ
  linarith [ha u]

/-- The two variational equations have unique solutions, with the stated perturbation bound.

Math Workspace anchor: h-13746a0590f53fe8
-/
theorem perturbation_laxMilgram (a c : H →L[𝕜] H →L⋆[𝕜] 𝕜) {α δ : ℝ}
    (hδ : 0 ≤ δ) (hδα : δ < α) (ha : ∀ u, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u))
    (hc : ∀ u v, ‖c u v‖ ≤ δ * ‖u‖ * ‖v‖) (g : H →L⋆[𝕜] 𝕜) :
    ∃ u₀ u : H, (∀ v, a u₀ v = g v) ∧ (∀ v, (a + c) u v = g v) ∧
      (∀ w : H, (∀ v, a w v = g v) → w = u₀) ∧
      (∀ w : H, (∀ v, (a + c) w v = g v) → w = u) ∧
      (∀ v, (a + c) (u - u₀) v = -c u₀ v) ∧ ‖u - u₀‖ ≤ δ * ‖u₀‖ / (α - δ) := by
  have hpos : 0 < α - δ := sub_pos.mpr hδα
  have hnew := perturbation_form_coercive a c ha hc
  obtain ⟨u₀, hu₀, huniq₀, _⟩ := laxMilgram_variational a (hδ.trans_lt hδα) ha g
  obtain ⟨u, hu, huniq, _⟩ := laxMilgram_variational (a + c) hpos hnew g
  have hr (v : H) : (a + c) (u - u₀) v = -c u₀ v := by
    rw [map_sub, ContinuousLinearMap.sub_apply, hu]
    change g v - (a u₀ v + c u₀ v) = _
    rw [hu₀]
    abel
  obtain ⟨w, _, hwuniq, hwnorm⟩ := laxMilgram_variational (a + c) hpos hnew (-c u₀)
  have hcnorm : ‖-c u₀‖ ≤ δ * ‖u₀‖ := by
    rw [norm_neg]
    exact (c u₀).opNorm_le_bound (mul_nonneg hδ (norm_nonneg u₀)) (hc u₀)
  refine ⟨u₀, u, hu₀, hu, huniq₀, huniq, hr, ?_⟩
  rw [hwuniq _ hr, div_eq_inv_mul]
  exact hwnorm.trans (mul_le_mul_of_nonneg_left hcnorm (inv_nonneg.mpr hpos.le))

end VariationalEquations

section OperatorForms

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The form associated to a continuous linear operator, in the text's convention. -/
noncomputable def operatorVariationalForm (A : H →L[𝕜] H) : H →L[𝕜] H →L⋆[𝕜] 𝕜 :=
  (innerSLFlip 𝕜).comp A

@[simp]
theorem operatorVariationalForm_apply (A : H →L[𝕜] H) (u v : H) :
    operatorVariationalForm A u v = ⟪v, A u⟫_𝕜 := rfl

theorem operatorVariationalForm_solve_iff (A : H →L[𝕜] H) (u f : H) :
    (∀ v, operatorVariationalForm A u v = innerSLFlip 𝕜 f v) ↔ A u = f :=
  ⟨ext_inner_left 𝕜, fun h v => congrArg (fun w => ⟪v, w⟫_𝕜) h⟩

end OperatorForms

noncomputable def criticalScalarForm (α : ℝ) : ℂ →L[ℂ] ℂ →L⋆[ℂ] ℂ :=
  operatorVariationalForm ((α : ℂ) • ContinuousLinearMap.id ℂ ℂ)

theorem criticalScalarForm_apply (α : ℝ) (u v : ℂ) :
    criticalScalarForm α u v = (α : ℂ) * u * conj v := by
  rw [criticalScalarForm, operatorVariationalForm_apply, RCLike.inner_apply']
  change conj v * ((α : ℂ) * u) = _
  ring

/-- At the critical perturbation size, the new equation on the complex scalars has no solution.

Math Workspace anchor: h-8b5f9773799be333
-/
theorem perturbation_at_critical_size (α : ℝ) (hα : 0 < α) :
    (∀ u : ℂ, (criticalScalarForm α u u).re = α * ‖u‖ ^ 2) ∧
      (∀ u v : ℂ, ‖(-criticalScalarForm α) u v‖ = α * ‖u‖ * ‖v‖) ∧
      ¬ ∃ u : ℂ, ∀ v : ℂ, (criticalScalarForm α + -criticalScalarForm α) u v =
        innerSLFlip ℂ (1 : ℂ) v := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [criticalScalarForm_apply, mul_assoc, Complex.mul_conj, Complex.sq_norm,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro u v
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, criticalScalarForm_apply,
      norm_neg, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα]
  · rintro ⟨u, hu⟩
    simpa using hu 1

section DiagonalOperators

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem diagonal_term_bound (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j, ‖d j‖ ≤ C)
    (u : ScalarL2 𝕜) (j : ℕ) : ‖d j * u j‖ ^ 2 ≤ C ^ 2 * ‖u j‖ ^ 2 := by
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hd j)) (sq_nonneg _)

private theorem diagonal_summable (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j, ‖d j‖ ≤ C)
    (u : ScalarL2 𝕜) : Summable fun j => ‖d j * u j‖ ^ 2 :=
  ((scalarL2_mem_iff_sq u).mp u.property).mul_left (C ^ 2) |>.of_nonneg_of_le
    (fun _ => sq_nonneg _) (diagonal_term_bound d hC hd u)

private def scalarL2DiagonalLinear (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j, ‖d j‖ ≤ C) :
    ScalarL2 𝕜 →ₗ[𝕜] ScalarL2 𝕜 where
  toFun u := ⟨fun j => d j * u j, (scalarL2_mem_iff_sq _).mpr (diagonal_summable d hC hd u)⟩
  map_add' u v := lp.ext (funext fun j => by
    change d j * (u j + v j) = d j * u j + d j * v j
    exact mul_add _ _ _)
  map_smul' c u := lp.ext (funext fun j => by
    change d j * (c * u j) = c * (d j * u j)
    ring)

/-- Multiplication by a bounded sequence of coefficients on scalar ℓ². -/
noncomputable def scalarL2Diagonal (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j, ‖d j‖ ≤ C) :
    ScalarL2 𝕜 →L[𝕜] ScalarL2 𝕜 :=
  (scalarL2DiagonalLinear d hC hd).mkContinuous C fun u => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [scalarL2_norm_sq, mul_pow, scalarL2_norm_sq]
    change ∑' j, ‖d j * u j‖ ^ 2 ≤ C ^ 2 * ∑' j, ‖u j‖ ^ 2
    rw [← tsum_mul_left]
    exact (diagonal_summable d hC hd u).tsum_le_tsum (diagonal_term_bound d hC hd u)
      (((scalarL2_mem_iff_sq u).mp u.property).mul_left (C ^ 2))

@[simp]
theorem scalarL2Diagonal_apply (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ j, ‖d j‖ ≤ C) (u : ScalarL2 𝕜) (j : ℕ) :
    scalarL2Diagonal d hC hd u j = d j * u j := rfl

theorem scalarL2Diagonal_opNorm (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j, ‖d j‖ ≤ C) :
    ‖scalarL2Diagonal d hC hd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem scalarL2Diagonal_single (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ j, ‖d j‖ ≤ C) (j : ℕ) (t : 𝕜) :
    scalarL2Diagonal d hC hd (lp.single 2 j t) = lp.single 2 j (d j * t) := by
  apply lp.ext
  funext k
  change scalarL2Diagonal d hC hd (lp.single 2 j t) k =
    lp.single (E := fun _ : ℕ => 𝕜) 2 j (d j * t) k
  by_cases h : k = j
  · subst k
    simp
  · simp [h]

theorem scalarL2Diagonal_form (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ j, ‖d j‖ ≤ C) (u v : ScalarL2 𝕜) :
    operatorVariationalForm (scalarL2Diagonal d hC hd) u v = (∑' j, d j * u j * conj (v j)) ∧
      (Summable fun j => ‖d j * u j * conj (v j)‖) ∧
      (∑' j, ‖d j * u j * conj (v j)‖) ≤ C * ‖u‖ * ‖v‖ := by
  let A := scalarL2Diagonal d hC hd
  have hnorm := (scalarL2_innerSL_absolute_bound v (A u))
  have hp (j) : conj (v j) * A u j = d j * u j * conj (v j) := by
    rw [scalarL2Diagonal_apply, mul_comm]
  simp_rw [hp] at hnorm
  refine ⟨?_, hnorm.1, ?_⟩
  · change innerSL 𝕜 v (A u) = _
    simp_rw [scalarL2_innerSL_apply, hp]
  · exact hnorm.2.trans (by
      rw [mul_comm ‖v‖ ‖A u‖]
      exact mul_le_mul_of_nonneg_right
        ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_right (scalarL2Diagonal_opNorm d hC hd)
          (norm_nonneg u))) (norm_nonneg v))

end DiagonalOperators

section ImaginaryDiagonal

/-- Coordinate zero in Lean corresponds to coordinate one in the text. -/
noncomputable def imaginaryDiagonalCoefficient (j : ℕ) : ℂ :=
  1 + Complex.I / ((j : ℝ) + 1 : ℝ)

theorem imaginaryDiagonalCoefficient_parts (j : ℕ) :
    (imaginaryDiagonalCoefficient j).re = 1 ∧
      (imaginaryDiagonalCoefficient j).im = 1 / ((j : ℝ) + 1) := by
  rw [imaginaryDiagonalCoefficient, Complex.add_re, Complex.add_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp

theorem imaginaryDiagonalCoefficient_norm_sq (j : ℕ) :
    ‖imaginaryDiagonalCoefficient j‖ ^ 2 = 1 + (1 / ((j : ℝ) + 1)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, (imaginaryDiagonalCoefficient_parts j).1,
    (imaginaryDiagonalCoefficient_parts j).2]
  ring

theorem imaginaryDiagonalCoefficient_one_le (j : ℕ) : 1 ≤ ‖imaginaryDiagonalCoefficient j‖ := by
  rw [← (imaginaryDiagonalCoefficient_parts j).1]
  exact Complex.re_le_norm _

theorem imaginaryDiagonalCoefficient_norm_le (j : ℕ) : ‖imaginaryDiagonalCoefficient j‖ ≤ √2 := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hquot : 1 / ((j : ℝ) + 1) ≤ 1 :=
    (div_le_one₀ hj).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [imaginaryDiagonalCoefficient_norm_sq, Real.sq_sqrt (by norm_num)]
  have hsq := (sq_le_sq₀ (by positivity) zero_le_one).mpr hquot
  linarith

noncomputable def imaginaryDiagonalOperator : ScalarL2 ℂ →L[ℂ] ScalarL2 ℂ :=
  scalarL2Diagonal imaginaryDiagonalCoefficient (Real.sqrt_nonneg _) imaginaryDiagonalCoefficient_norm_le

noncomputable def imaginaryDiagonalSolution : ScalarL2 ℂ →L[ℂ] ScalarL2 ℂ :=
  scalarL2Diagonal (fun j => (imaginaryDiagonalCoefficient j)⁻¹) zero_le_one fun j => by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (imaginaryDiagonalCoefficient_one_le j)

theorem imaginaryDiagonalSolution_apply (f : ScalarL2 ℂ) (j : ℕ) :
    imaginaryDiagonalSolution f j = f j / imaginaryDiagonalCoefficient j := by
  change (imaginaryDiagonalCoefficient j)⁻¹ * f j = _
  rw [div_eq_mul_inv, mul_comm]

theorem imaginaryDiagonal_form (u v : ScalarL2 ℂ) :
    operatorVariationalForm imaginaryDiagonalOperator u v =
      (∑' j, imaginaryDiagonalCoefficient j * u j * conj (v j)) ∧
      (Summable fun j => ‖imaginaryDiagonalCoefficient j * u j * conj (v j)‖) ∧
      ‖operatorVariationalForm imaginaryDiagonalOperator u v‖ ≤ √2 * ‖u‖ * ‖v‖ := by
  have h := scalarL2Diagonal_form imaginaryDiagonalCoefficient (Real.sqrt_nonneg _)
    imaginaryDiagonalCoefficient_norm_le u v
  exact ⟨h.1, h.2.1, h.1 ▸ (norm_tsum_le_tsum_norm h.2.1).trans h.2.2⟩

theorem imaginaryDiagonal_coercivity (u : ScalarL2 ℂ) :
    (operatorVariationalForm imaginaryDiagonalOperator u u).re = ‖u‖ ^ 2 := by
  have h := imaginaryDiagonal_form u u
  rw [h.1, scalarL2_norm_sq]
  change Complex.reCLM (∑' j, imaginaryDiagonalCoefficient j * u j * conj (u j)) = _
  rw [Complex.reCLM.map_tsum h.2.1.of_norm]
  apply tsum_congr
  intro j
  rw [Complex.reCLM_apply, mul_assoc, Complex.mul_conj, Complex.mul_re,
    (imaginaryDiagonalCoefficient_parts j).1, Complex.ofReal_re, Complex.ofReal_im,
    one_mul, mul_zero, sub_zero, Complex.sq_norm]

theorem imaginaryDiagonalOperator_solution (f : ScalarL2 ℂ) :
    imaginaryDiagonalOperator (imaginaryDiagonalSolution f) = f := by
  apply lp.ext
  funext j
  change imaginaryDiagonalCoefficient j * imaginaryDiagonalSolution f j = f j
  rw [imaginaryDiagonalSolution_apply, div_eq_mul_inv, mul_comm (f j), ← mul_assoc,
    mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le (imaginaryDiagonalCoefficient_one_le j))),
    one_mul]

theorem imaginaryDiagonalSolution_bound (f : ScalarL2 ℂ) : ‖imaginaryDiagonalSolution f‖ ≤ ‖f‖ :=
  (imaginaryDiagonalSolution.le_opNorm f).trans (by
    simpa using mul_le_mul_of_nonneg_right (scalarL2Diagonal_opNorm _ zero_le_one _) (norm_nonneg f))

theorem imaginaryDiagonalSolution_unique (f : ScalarL2 ℂ) :
    (∀ v, operatorVariationalForm imaginaryDiagonalOperator (imaginaryDiagonalSolution f) v =
      innerSLFlip ℂ f v) ∧
      ∀ u, (∀ v, operatorVariationalForm imaginaryDiagonalOperator u v = innerSLFlip ℂ f v) →
        u = imaginaryDiagonalSolution f := by
  refine ⟨(operatorVariationalForm_solve_iff _ _ _).mpr (imaginaryDiagonalOperator_solution f),
    fun u hu => ?_⟩
  have hcoercive (v : ScalarL2 ℂ) : 1 * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, imaginaryDiagonalOperator v⟫_ℂ := by
    simpa only [one_mul] using (imaginaryDiagonal_coercivity v).symm.le
  exact (coercive_operator_bijective imaginaryDiagonalOperator zero_lt_one hcoercive).1
    (((operatorVariationalForm_solve_iff _ _ _).mp hu).trans (imaginaryDiagonalOperator_solution f).symm)

noncomputable def complexL2Unit (j : ℕ) : ScalarL2 ℂ := lp.single 2 j 1

theorem complexL2Unit_norm (j : ℕ) : ‖complexL2Unit j‖ = 1 := by
  rw [complexL2Unit, lp.norm_single (by norm_num), norm_one]

theorem imaginaryDiagonalSolution_unit_ratio (j : ℕ) :
    ‖imaginaryDiagonalSolution (complexL2Unit j)‖ / ‖complexL2Unit j‖ =
      1 / √(1 + (1 / ((j : ℝ) + 1)) ^ 2) := by
  rw [complexL2Unit_norm, div_one, imaginaryDiagonalSolution, complexL2Unit, scalarL2Diagonal_single,
    mul_one, lp.norm_single (by norm_num), norm_inv, one_div, ← imaginaryDiagonalCoefficient_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem imaginaryDiagonalSolution_unit_tendsto :
    Tendsto (fun j => ‖imaginaryDiagonalSolution (complexL2Unit j)‖ / ‖complexL2Unit j‖) atTop (𝓝 1) := by
  simp_rw [imaginaryDiagonalSolution_unit_ratio]
  have h : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have hshift := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) at hshift
    simpa only [Nat.cast_add, Nat.cast_one] using hshift
  have hs : Tendsto (fun j : ℕ => √(1 + (1 / ((j : ℝ) + 1)) ^ 2)) atTop (𝓝 1) := by
    simpa using (Real.continuous_sqrt.tendsto _).comp ((h.pow 2).const_add 1)
  simpa [one_div] using hs.inv₀ (show (1 : ℝ) ≠ 0 by norm_num)

/-- The constant one is optimal for all right hand sides in Example 6.8.

Math Workspace anchor: h-51f8498826b5707c
-/
theorem imaginaryDiagonalSolution_best_stability :
    IsLeast {C : ℝ | ∀ f, ‖imaginaryDiagonalSolution f‖ ≤ C * ‖f‖} 1 := by
  refine ⟨fun f => by simpa using imaginaryDiagonalSolution_bound f, ?_⟩
  intro C hC
  apply le_of_tendsto imaginaryDiagonalSolution_unit_tendsto
  exact Eventually.of_forall fun j => by
    have h := hC (complexL2Unit j)
    simpa only [complexL2Unit_norm, mul_one, div_one] using h

end ImaginaryDiagonal

section PositiveDiagonal

noncomputable def positiveDiagonalWeight (j : ℕ) : ℝ := (1 / 4) ^ (j + 1)

theorem positiveDiagonalWeight_pos (j : ℕ) : 0 < positiveDiagonalWeight j := by
  unfold positiveDiagonalWeight
  positivity

theorem positiveDiagonalWeight_le_one (j : ℕ) : positiveDiagonalWeight j ≤ 1 := by
  unfold positiveDiagonalWeight
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem positiveDiagonalWeight_norm_le_one (j : ℕ) : ‖(positiveDiagonalWeight j : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (positiveDiagonalWeight_pos j)]
  exact positiveDiagonalWeight_le_one j

noncomputable def positiveDiagonalOperator : ScalarL2 ℂ →L[ℂ] ScalarL2 ℂ :=
  scalarL2Diagonal (fun j => (positiveDiagonalWeight j : ℂ)) zero_le_one positiveDiagonalWeight_norm_le_one

theorem positiveDiagonal_form_self (u : ScalarL2 ℂ) :
    operatorVariationalForm positiveDiagonalOperator u u =
      ((∑' j, positiveDiagonalWeight j * ‖u j‖ ^ 2 : ℝ) : ℂ) := by
  have h := (scalarL2Diagonal_form (fun j => (positiveDiagonalWeight j : ℂ)) zero_le_one
    positiveDiagonalWeight_norm_le_one u u).1
  change operatorVariationalForm positiveDiagonalOperator u u = _ at h
  rw [h, Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  rw [mul_assoc, Complex.mul_conj, Complex.ofReal_mul, Complex.sq_norm]

theorem positiveDiagonal_form_pos {u : ScalarL2 ℂ} (hu : u ≠ 0) :
    0 < (operatorVariationalForm positiveDiagonalOperator u u).re := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, u i ≠ 0 := by
    by_contra! h
    exact hu (lp.ext (funext h))
  have hnonneg (j) : 0 ≤ positiveDiagonalWeight j * ‖u j‖ ^ 2 :=
    mul_nonneg (positiveDiagonalWeight_pos j).le (sq_nonneg _)
  have hle (j : ℕ) : positiveDiagonalWeight j * ‖u j‖ ^ 2 ≤ ‖u j‖ ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (positiveDiagonalWeight_le_one j) (sq_nonneg ‖u j‖)
  have hs := ((scalarL2_mem_iff_sq u).mp u.property).of_nonneg_of_le hnonneg hle
  rw [positiveDiagonal_form_self, Complex.ofReal_re]
  exact hs.tsum_pos hnonneg i (mul_pos (positiveDiagonalWeight_pos i)
    (sq_pos_of_pos (norm_pos_iff.mpr hi)))

theorem positiveDiagonal_form_unit (j : ℕ) :
    operatorVariationalForm positiveDiagonalOperator (complexL2Unit j) (complexL2Unit j) =
      (positiveDiagonalWeight j : ℂ) := by
  rw [operatorVariationalForm_apply, complexL2Unit, positiveDiagonalOperator, scalarL2Diagonal_single,
    lp.inner_single_left, lp.single_apply_self, RCLike.inner_apply']
  simp

theorem positiveDiagonal_not_coercive :
    ¬ ∃ α : ℝ, 0 < α ∧ ∀ u : ScalarL2 ℂ,
      α * ‖u‖ ^ 2 ≤ (operatorVariationalForm positiveDiagonalOperator u u).re := by
  rintro ⟨α, hα, h⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  change Tendsto positiveDiagonalWeight atTop (𝓝 0) at ht
  have hle := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := α)) ht fun j => by
    simpa only [positiveDiagonal_form_unit, Complex.ofReal_re, complexL2Unit_norm, one_pow, mul_one]
      using h (complexL2Unit j)
  exact hα.not_ge hle

noncomputable def positiveDiagonalRhs : ScalarL2 ℂ :=
  ⟨fun j => (geometricL2Sequence j : ℂ), (scalarL2_mem_iff_sq _).mpr (by
    simpa only [Complex.norm_real] using
      (scalarL2_mem_iff_sq geometricL2Sequence).mp geometricL2Sequence.property)⟩

theorem positiveDiagonalRhs_apply (j : ℕ) : positiveDiagonalRhs j = (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : ℂ) :=
  congrArg Complex.ofReal (geometricL2Sequence_apply j)

theorem positiveDiagonal_solution_coordinates (u : ScalarL2 ℂ)
    (h : positiveDiagonalOperator u = positiveDiagonalRhs) (j : ℕ) : u j = (2 : ℂ) ^ (j + 1) := by
  have hj := congrArg (fun f : ScalarL2 ℂ => f j) h
  change (positiveDiagonalWeight j : ℂ) * u j = positiveDiagonalRhs j at hj
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (positiveDiagonalWeight_pos j).ne')
  rw [hj, positiveDiagonalRhs_apply, positiveDiagonalWeight, Complex.ofReal_pow, Complex.ofReal_pow,
    ← mul_pow]
  congr 1
  push_cast
  norm_num

/-- Strict pointwise positivity gives neither uniform coercivity nor solvability for every right side.

Math Workspace anchor: h-311c2ee856aaf192
-/
theorem positiveDiagonal_no_solution :
    ¬ ∃ u : ScalarL2 ℂ, ∀ v : ScalarL2 ℂ,
      operatorVariationalForm positiveDiagonalOperator u v = innerSLFlip ℂ positiveDiagonalRhs v := by
  rintro ⟨u, hu⟩
  have hcoords := positiveDiagonal_solution_coordinates u ((operatorVariationalForm_solve_iff _ _ _).mp hu)
  have ht := ((scalarL2_mem_iff_sq u).mp u.property).tendsto_atTop_zero
  have hone (j : ℕ) : 1 ≤ ‖u j‖ ^ 2 := by
    rw [hcoords, norm_pow]
    norm_num only [Complex.norm_ofNat]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  exact (not_le_of_gt zero_lt_one) (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hone)

end PositiveDiagonal

section TriangularSystem

noncomputable def triangularCoerciveOperator : ComplexEuclideanPair →L[ℂ] ComplexEuclideanPair :=
  (Matrix.toLpLin 2 2 (!![2, 1 + Complex.I; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap

theorem triangularCoerciveOperator_apply (u : ComplexEuclideanPair) :
    triangularCoerciveOperator u = WithLp.toLp 2 ![2 * u 0 + (1 + Complex.I) * u 1, 2 * u 1] := by
  change Matrix.toLpLin 2 2 (!![2, 1 + Complex.I; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) u = _
  rw [Matrix.toLpLin_apply]
  apply congrArg (WithLp.toLp 2)
  funext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

noncomputable def triangularCoerciveConstant : ℝ := 2 - 1 / √2

private theorem sqrt_two_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem triangularCoerciveConstant_pos : 0 < triangularCoerciveConstant := by
  have hs : 1 ≤ √(2 : ℝ) := (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp (by norm_num)
  have hi : 1 / √(2 : ℝ) ≤ 1 := (div_le_one₀ sqrt_two_pos).mpr hs
  unfold triangularCoerciveConstant
  linarith

private theorem norm_one_add_I : ‖1 + Complex.I‖ = √2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
  norm_num [Complex.add_re, Complex.add_im]

private theorem complexEuclideanPair_norm_sq (u : ComplexEuclideanPair) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem triangularCoerciveOperator_re (u : ComplexEuclideanPair) :
    (operatorVariationalForm triangularCoerciveOperator u u).re =
      2 * ‖u‖ ^ 2 + ((1 + Complex.I) * u 1 * conj (u 0)).re := by
  rw [operatorVariationalForm_apply, PiLp.inner_apply, Fin.sum_univ_two,
    triangularCoerciveOperator_apply, complexEuclideanPair_norm_sq]
  simp only [RCLike.inner_apply']
  change (conj (u 0) * (2 * u 0 + (1 + Complex.I) * u 1) + conj (u 1) * (2 * u 1)).re = _
  rw [show conj (u 0) * (2 * u 0 + (1 + Complex.I) * u 1) + conj (u 1) * (2 * u 1) =
    2 * (u 0 * conj (u 0)) + 2 * (u 1 * conj (u 1)) + (1 + Complex.I) * u 1 * conj (u 0) by ring]
  rw [Complex.mul_conj, Complex.mul_conj, Complex.sq_norm, Complex.sq_norm]
  norm_num [Complex.add_re, Complex.mul_re]
  ring

theorem triangularCoerciveOperator_coercive (u : ComplexEuclideanPair) :
    triangularCoerciveConstant * ‖u‖ ^ 2 ≤ (operatorVariationalForm triangularCoerciveOperator u u).re := by
  have hre := (abs_le.mp (Complex.abs_re_le_norm ((1 + Complex.I) * u 1 * conj (u 0)))).1
  rw [norm_mul, norm_mul, norm_one_add_I, RCLike.norm_conj] at hre
  have hadd : 2 * (‖u 1‖ * ‖u 0‖) ≤ ‖u‖ ^ 2 := by
    rw [complexEuclideanPair_norm_sq]
    nlinarith only [sq_nonneg (‖u 1‖ - ‖u 0‖)]
  have hcross : √2 * ‖u 1‖ * ‖u 0‖ ≤ (1 / √2) * ‖u‖ ^ 2 := by
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ sqrt_two_pos).mpr
    calc
      (√2 * ‖u 1‖ * ‖u 0‖) * √2 = (√2) ^ 2 * (‖u 1‖ * ‖u 0‖) := by ring
      _ = 2 * (‖u 1‖ * ‖u 0‖) := by rw [Real.sq_sqrt (by norm_num)]
      _ ≤ ‖u‖ ^ 2 := hadd
  rw [triangularCoerciveOperator_re, triangularCoerciveConstant, sub_mul]
  linarith

noncomputable def triangularCoercivityWitness : ComplexEuclideanPair :=
  WithLp.toLp 2 ![1, -(1 - Complex.I) / ((√(2 : ℝ) : ℝ) : ℂ)]

theorem triangularCoercivityWitness_values :
    ‖triangularCoercivityWitness‖ ^ 2 = 2 ∧
      (1 + Complex.I) * triangularCoercivityWitness 1 * conj (triangularCoercivityWitness 0) =
        -((√(2 : ℝ) : ℝ) : ℂ) := by
  have hnorm : ‖(1 : ℂ) - Complex.I‖ = √2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
    norm_num [Complex.sub_re, Complex.sub_im]
  have hprod : (1 + Complex.I) * (1 - Complex.I) = 2 := by
    linear_combination -Complex.I_sq
  have hdiv : (2 : ℝ) / √2 = √2 := (div_eq_iff sqrt_two_pos.ne').mpr (by
    rw [← pow_two, Real.sq_sqrt (by norm_num)])
  constructor
  · rw [complexEuclideanPair_norm_sq]
    change ‖(1 : ℂ)‖ ^ 2 + ‖-(1 - Complex.I) / ((√(2 : ℝ) : ℝ) : ℂ)‖ ^ 2 = 2
    rw [norm_div, norm_neg, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos sqrt_two_pos,
      div_self sqrt_two_pos.ne', norm_one]
    norm_num
  · change (1 + Complex.I) * (-(1 - Complex.I) / ((√(2 : ℝ) : ℝ) : ℂ)) * conj (1 : ℂ) = _
    rw [map_one, mul_one, ← mul_div_assoc, mul_neg, hprod, neg_div, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, hdiv]

/-- The upper triangular complex operator has exactly the stated coercivity constant.

Math Workspace anchor: h-f8fa09d6be1356be
-/
theorem triangularCoerciveOperator_best_constant :
    IsGreatest {c : ℝ | ∀ u : ComplexEuclideanPair,
      c * ‖u‖ ^ 2 ≤ (operatorVariationalForm triangularCoerciveOperator u u).re}
      triangularCoerciveConstant := by
  refine ⟨triangularCoerciveOperator_coercive, ?_⟩
  have hden : (1 / √(2 : ℝ)) * 2 = √2 := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_eq_iff sqrt_two_pos.ne').mpr (by rw [← pow_two, Real.sq_sqrt (by norm_num)])
  intro c hc
  have h := hc triangularCoercivityWitness
  rw [triangularCoerciveOperator_re, triangularCoercivityWitness_values.1,
    triangularCoercivityWitness_values.2, Complex.neg_re, Complex.ofReal_re] at h
  rw [triangularCoerciveConstant]
  linarith

noncomputable def triangularCoerciveRhs : ComplexEuclideanPair := WithLp.toLp 2 ![3 + Complex.I, 2]

noncomputable def triangularCoerciveSolution : ComplexEuclideanPair := WithLp.toLp 2 ![1, 1]

theorem triangularCoerciveRhs_readout (v : ComplexEuclideanPair) :
    innerSLFlip ℂ triangularCoerciveRhs v = (3 + Complex.I) * conj (v 0) + 2 * conj (v 1) := by
  rw [innerSLFlip_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply']
  change conj (v 0) * (3 + Complex.I) + conj (v 1) * 2 = _
  ring

theorem triangularCoerciveSolution_norm : ‖triangularCoerciveSolution‖ = √2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = _
  norm_num

theorem triangularCoerciveRhs_norm : ‖triangularCoerciveRhs‖ = √14 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖(3 : ℂ) + Complex.I‖ ^ 2 + ‖(2 : ℂ)‖ ^ 2) = _
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.add_im]

/-- The specified right hand side gives the unique solution `(1,1)` and the textbook norm estimate.

Math Workspace anchor: h-70248df7739bd380
-/
theorem triangularCoerciveSolution_unique :
    (∀ v, operatorVariationalForm triangularCoerciveOperator triangularCoerciveSolution v =
      innerSLFlip ℂ triangularCoerciveRhs v) ∧
      (∀ u, (∀ v, operatorVariationalForm triangularCoerciveOperator u v =
        innerSLFlip ℂ triangularCoerciveRhs v) → u = triangularCoerciveSolution) ∧
      √2 ≤ √14 / triangularCoerciveConstant := by
  have hA : triangularCoerciveOperator triangularCoerciveSolution = triangularCoerciveRhs := by
    rw [triangularCoerciveOperator_apply]
    change WithLp.toLp 2 ![2 * (1 : ℂ) + (1 + Complex.I) * 1, 2 * 1] =
      WithLp.toLp 2 ![3 + Complex.I, 2]
    rw [mul_one, mul_one, show (2 : ℂ) + (1 + Complex.I) = 3 + Complex.I by ring]
  have hcoercive (u : ComplexEuclideanPair) :
      triangularCoerciveConstant * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, triangularCoerciveOperator u⟫_ℂ :=
    triangularCoerciveOperator_coercive u
  refine ⟨(operatorVariationalForm_solve_iff _ _ _).mpr hA, fun u hu => ?_, ?_⟩
  · exact (coercive_operator_bijective _ triangularCoerciveConstant_pos hcoercive).1
      (((operatorVariationalForm_solve_iff _ _ _).mp hu).trans hA.symm)
  · have h := coercive_norm_lower _ hcoercive triangularCoerciveSolution
    rw [hA, triangularCoerciveSolution_norm, triangularCoerciveRhs_norm] at h
    exact (le_div_iff₀ triangularCoerciveConstant_pos).mpr (by simpa only [mul_comm] using h)

end TriangularSystem

end MathLibrary.FunctionalAnalysis
