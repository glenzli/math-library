import MathLibrary.FunctionalAnalysis.HilbertProjectionExamples
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Riesz representation examples and counterexamples

The text uses the inner product that is linear in its first argument. In Lean
the paired reading with representing vector `y` is `innerSL 𝕜 y`, taking `x`
to `⟪y, x⟫_𝕜` in Mathlib's second-argument-linear convention.
-/

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace MathLibrary.FunctionalAnalysis

section Kernels

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem zeroDual_kernel_and_orthogonal :
    (0 : StrongDual 𝕜 H).ker = ⊤ ∧ (0 : StrongDual 𝕜 H).kerᗮ = ⊥ := by
  simp

theorem dualKernel_orthogonal_readout_ne_zero (f : StrongDual 𝕜 H) {e : H}
    (he : e ∈ f.kerᗮ) (he₀ : e ≠ 0) : f e ≠ 0 := by
  intro hf
  have heK : e ∈ f.ker := hf
  exact he₀ (inner_self_eq_zero.mp ((f.ker.mem_orthogonal' e).mp he e heK))

theorem dualKernel_orthogonal_span_singleton (f : StrongDual 𝕜 H) {e : H}
    (he : e ∈ f.kerᗮ) (he₀ : e ≠ 0) : f.kerᗮ = 𝕜 ∙ e := by
  have hfe := dualKernel_orthogonal_readout_ne_zero f he he₀
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem e _).mpr he)
  intro w hw
  let r := f w / f e
  have hm : w - r • e ∈ f.ker := by
    change f (w - r • e) = 0
    rw [map_sub, map_smul, smul_eq_mul, show r * f e = f w from div_mul_cancel₀ _ hfe, sub_self]
  have ho : w - r • e ∈ f.kerᗮ := f.kerᗮ.sub_mem hw (f.kerᗮ.smul_mem r he)
  have hzero : w - r • e = 0 := inner_self_eq_zero.mp ((f.ker.mem_orthogonal' _).mp ho _ hm)
  exact Submodule.mem_span_singleton.mpr ⟨r, (sub_eq_zero.mp hzero).symm⟩

/-- The unit direction of the kernel complement determines the unique coefficient.

Math Workspace anchor: h-bc797a4e844ee9a7
-/
theorem dualKernel_unit_decomposition (f : StrongDual 𝕜 H) {e : H} (he : e ∈ f.kerᗮ)
    (hnorm : ‖e‖ = 1) (x : H) :
    x - ⟪e, x⟫_𝕜 • e ∈ f.ker ∧
      ∀ (m : H), m ∈ f.ker → ∀ r : 𝕜, x = m + r • e → r = ⟪e, x⟫_𝕜 ∧ m = x - ⟪e, x⟫_𝕜 • e := by
  have he₀ : e ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hfe := dualKernel_orthogonal_readout_ne_zero f he he₀
  have hm : x - (f x / f e) • e ∈ f.ker := by
    change f (x - (f x / f e) • e) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfe, sub_self]
  have hself : ⟪e, e⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow]
  have hcoeff := (f.ker.mem_orthogonal' e).mp he _ hm
  rw [inner_sub_right, inner_smul_right, hself, mul_one, sub_eq_zero] at hcoeff
  refine ⟨by simpa only [hcoeff] using hm, fun m hm r hx => ?_⟩
  have hr : ⟪e, x⟫_𝕜 = r := by
    rw [hx, inner_add_right, (f.ker.mem_orthogonal' e).mp he m hm, inner_smul_right, hself, mul_one, zero_add]
  exact ⟨hr.symm, by rw [hr, hx, add_sub_cancel_right]⟩

variable [CompleteSpace H]

set_option backward.isDefEq.respectTransparency false in
theorem dualKernel_orthogonal_exists_unit (f : StrongDual 𝕜 H) (hf : f ≠ 0) :
    ∃ e ∈ f.kerᗮ, ‖e‖ = 1 ∧ f e ≠ 0 := by
  have hx : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext fun x => by simpa using h x)
  obtain ⟨x, hx⟩ := hx
  letI : CompleteSpace f.ker := f.isClosed_ker.completeSpace_coe
  let z := x - f.ker.starProjection x
  have hz : z ∈ f.kerᗮ := f.ker.sub_starProjection_mem_orthogonal x
  have hp : f (f.ker.starProjection x) = 0 := f.ker.starProjection_apply_mem x
  have hzvalue : f z = f x := by
    change f (x - f.ker.starProjection x) = _
    rw [map_sub, hp, sub_zero]
  have hz₀ : z ≠ 0 := fun h => hx (by simpa [h] using hzvalue.symm)
  let e := (‖z‖⁻¹ : 𝕜) • z
  have he := f.kerᗮ.smul_mem (‖z‖⁻¹ : 𝕜) hz
  have henorm : ‖e‖ = 1 := norm_smul_inv_norm hz₀
  have he₀ : e ≠ 0 := by
    intro h
    simp [h] at henorm
  exact ⟨e, he, henorm, dualKernel_orthogonal_readout_ne_zero f he he₀⟩

theorem dualKernel_orthogonal_finrank_one (f : StrongDual 𝕜 H) (hf : f ≠ 0) :
    Module.finrank 𝕜 f.kerᗮ = 1 := by
  obtain ⟨e, he, hn, _⟩ := dualKernel_orthogonal_exists_unit f hf
  have he₀ : e ≠ 0 := by
    intro h
    simp [h] at hn
  rw [dualKernel_orthogonal_span_singleton f he he₀, finrank_span_singleton he₀]

end Kernels

section Normalization

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The normalized representing vector is an actual norming input. -/
theorem innerSL_normalized_apply {y : H} (hy : y ≠ 0) :
    ‖(‖y‖⁻¹ : 𝕜) • y‖ = 1 ∧ innerSL 𝕜 y ((‖y‖⁻¹ : 𝕜) • y) = (‖y‖ : 𝕜) := by
  refine ⟨norm_smul_inv_norm hy, ?_⟩
  have hn : (‖y‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  rw [innerSL_apply_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
    pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem innerSL_norming_unit_iff {y : H} (hy : y ≠ 0) (x : H) :
    (‖x‖ = 1 ∧ ‖innerSL 𝕜 y x‖ = ‖innerSL 𝕜 y‖) ↔
      ∃ phase : 𝕜, ‖phase‖ = 1 ∧ x = phase • ((‖y‖⁻¹ : 𝕜) • y) := by
  have hny : (‖y‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  constructor
  · rintro ⟨hx, h⟩
    have hx₀ : x ≠ 0 := by
      intro hz
      simp [hz] at hx
    have heq : ‖⟪y, x⟫_𝕜‖ = ‖y‖ * ‖x‖ := by
      simpa only [innerSL_apply_apply, innerSL_apply_norm, hx, mul_one] using h
    obtain ⟨r, _, hr⟩ := (norm_inner_eq_norm_iff hy hx₀).mp heq
    have hrnorm : ‖r‖ * ‖y‖ = 1 := by simpa only [hr, norm_smul] using hx
    refine ⟨r * (‖y‖ : 𝕜), ?_, ?_⟩
    · simpa only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)] using hrnorm
    · rw [smul_smul, mul_assoc, mul_inv_cancel₀ hny, mul_one]
      exact hr
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨hu, hv⟩ := innerSL_normalized_apply (𝕜 := 𝕜) hy
    constructor
    · rw [norm_smul, hr, hu, mul_one]
    · rw [map_smul, smul_eq_mul, norm_mul, hr, hv, one_mul, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg y), innerSL_apply_norm]

end Normalization

section KernelGeometry

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {f : StrongDual 𝕜 H} {y : H}

theorem dualRepresenter_mem_kernel_orthogonal (hrep : ∀ x, f x = ⟪y, x⟫_𝕜) : y ∈ f.kerᗮ := by
  refine (f.ker.mem_orthogonal' y).mpr fun m hm => ?_
  rw [← hrep]
  exact hm

/-- The projection onto a dual functional's kernel removes its representing direction.

Math Workspace anchor: h-e884662ad1466e2f
-/
theorem dualKernel_starProjection (hrep : ∀ x, f x = ⟪y, x⟫_𝕜) (hy : y ≠ 0)
    [f.ker.HasOrthogonalProjection] (x : H) :
    f.ker.starProjection x = x - (f x / (‖y‖ : 𝕜) ^ 2) • y := by
  have hny : (‖y‖ : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))
  have hfy : f y = (‖y‖ : 𝕜) ^ 2 := (hrep y).trans (inner_self_eq_norm_sq_to_K y)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · change f (x - (f x / (‖y‖ : 𝕜) ^ 2) • y) = 0
    rw [map_sub, map_smul, smul_eq_mul, hfy, div_mul_cancel₀ _ hny, sub_self]
  · rw [sub_sub_cancel]
    exact f.kerᗮ.smul_mem _ (dualRepresenter_mem_kernel_orthogonal hrep)

theorem dualKernel_distance (hrep : ∀ x, f x = ⟪y, x⟫_𝕜) (hy : y ≠ 0)
    [f.ker.HasOrthogonalProjection] (x : H) : Metric.infDist x (f.ker : Set H) = ‖f x‖ / ‖y‖ := by
  have hd : ‖x - f.ker.starProjection x‖ = Metric.infDist x (f.ker : Set H) := by
    rw [Metric.infDist_eq_iInf]
    simpa only [dist_eq_norm] using Submodule.starProjection_minimal (U := f.ker) x
  rw [← hd, dualKernel_starProjection hrep hy,
    sub_sub_cancel, norm_smul, norm_div, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)]
  field_simp [norm_ne_zero_iff.mpr hy]

/-- The representing direction contains the unique least-norm input of reading one.

Math Workspace anchor: h-a5e2346d44a9486d
-/
theorem dual_readout_one_minimal (hrep : ∀ x, f x = ⟪y, x⟫_𝕜) (hy : y ≠ 0) :
    let z := ((‖y‖ : 𝕜) ^ 2)⁻¹ • y
    f z = 1 ∧ ‖z‖ = 1 / ‖f‖ ∧ ∀ x, f x = 1 → ‖z‖ ≤ ‖x‖ ∧ (‖x‖ = ‖z‖ → x = z) := by
  let z := ((‖y‖ : 𝕜) ^ 2)⁻¹ • y
  have hny : (‖y‖ : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))
  have hfy : f y = (‖y‖ : 𝕜) ^ 2 := (hrep y).trans (inner_self_eq_norm_sq_to_K y)
  have hzf : f z = 1 := by
    change f (((‖y‖ : 𝕜) ^ 2)⁻¹ • y) = 1
    rw [map_smul, smul_eq_mul, hfy, inv_mul_cancel₀ hny]
  have hfnorm : ‖f‖ = ‖y‖ := by
    have hf : f = innerSL 𝕜 y := ContinuousLinearMap.ext hrep
    rw [hf, innerSL_apply_norm]
  refine ⟨hzf, ?_, fun x hx => ?_⟩
  · change ‖((‖y‖ : 𝕜) ^ 2)⁻¹ • y‖ = _
    rw [norm_smul, norm_inv, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y), hfnorm]
    field_simp [norm_ne_zero_iff.mpr hy]
  · have hr : f (x - z) = 0 := by rw [map_sub, hx, hzf, sub_self]
    have hinner : ⟪z, x - z⟫_𝕜 = 0 := by
      change ⟪((‖y‖ : 𝕜) ^ 2)⁻¹ • y, x - z⟫_𝕜 = 0
      rw [inner_smul_left, ← hrep, hr, mul_zero]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z (x - z) hinner
    rw [show z + (x - z) = x by abel] at hpy
    refine ⟨?_, fun h => ?_⟩
    · nlinarith [sq_nonneg ‖x - z‖, norm_nonneg x, norm_nonneg z]
    · change ‖x‖ = ‖z‖ at h
      rw [h] at hpy
      have hz : ‖x - z‖ * ‖x - z‖ = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hz))

end KernelGeometry

section SubmoduleExtension

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {M : Submodule 𝕜 H} [CompleteSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- An extension's representing vector differs from the subspace representer by a perpendicular vector.

Math Workspace anchor: h-a0e30f9953249bfa
-/
theorem submodule_rieszExtension_iff (g : StrongDual 𝕜 M) (y : H) :
    (∀ m : M, innerSL 𝕜 y (m : H) = g m) ↔
      y - ((InnerProductSpace.toDual 𝕜 M).symm g : H) ∈ Mᗮ := by
  let v := (InnerProductSpace.toDual 𝕜 M).symm g
  change (∀ m : M, ⟪y, (m : H)⟫_𝕜 = g m) ↔ y - (v : H) ∈ Mᗮ
  rw [M.mem_orthogonal']
  constructor
  · intro hg m hm
    rw [inner_sub_left, sub_eq_zero]
    exact (hg ⟨m, hm⟩).trans (InnerProductSpace.toDual_symm_apply (x := ⟨m, hm⟩) (y := g)).symm
  · intro hg m
    have h := hg m m.property
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.trans (InnerProductSpace.toDual_symm_apply (x := m) (y := g))

set_option backward.isDefEq.respectTransparency false in
theorem submodule_rieszExtension_norm_sq (g : StrongDual 𝕜 M) (y : H)
    (hg : ∀ m : M, innerSL 𝕜 y (m : H) = g m) :
    ‖innerSL 𝕜 y‖ ^ 2 = ‖g‖ ^ 2 + ‖y - ((InnerProductSpace.toDual 𝕜 M).symm g : H)‖ ^ 2 := by
  let v := (InnerProductSpace.toDual 𝕜 M).symm g
  change ‖innerSL 𝕜 y‖ ^ 2 = ‖g‖ ^ 2 + ‖y - (v : H)‖ ^ 2
  have ho : y - (v : H) ∈ Mᗮ := (submodule_rieszExtension_iff g y).mp hg
  have hi := (M.mem_orthogonal _).mp ho (v : H) v.property
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v : H) (y - (v : H)) hi
  have hnorm : ‖(v : H)‖ = ‖g‖ := (InnerProductSpace.toDual 𝕜 M).symm.norm_map g
  rw [show (v : H) + (y - (v : H)) = y by abel, hnorm] at hp
  rw [innerSL_apply_norm]
  simpa only [pow_two] using hp

set_option backward.isDefEq.respectTransparency false in
theorem submodule_projectionExtension_eq_innerSL (g : StrongDual 𝕜 M) :
    g.comp M.orthogonalProjection = innerSL 𝕜 ((InnerProductSpace.toDual 𝕜 M).symm g : H) := by
  apply ContinuousLinearMap.ext
  intro x
  let v := (InnerProductSpace.toDual 𝕜 M).symm g
  change g (M.orthogonalProjection x) = ⟪(v : H), x⟫_𝕜
  exact (InnerProductSpace.toDual_symm_apply (x := M.orthogonalProjection x) (y := g)).symm.trans
    (M.inner_orthogonalProjection_eq_of_mem_left v x)

set_option backward.isDefEq.respectTransparency false in
/-- Composing with the subspace projection is the unique norm-preserving extension.

Math Workspace anchor: h-bf066360ce61921f
-/
theorem submodule_projectionExtension_unique [CompleteSpace H] (g : StrongDual 𝕜 M) :
    let G := g.comp M.orthogonalProjection
    ((∀ m : M, G (m : H) = g m) ∧ ‖G‖ = ‖g‖) ∧
      ∀ F : StrongDual 𝕜 H, (∀ m : M, F (m : H) = g m) ∧ ‖F‖ = ‖g‖ → F = G := by
  let v := (InnerProductSpace.toDual 𝕜 M).symm g
  let G := g.comp M.orthogonalProjection
  have hG : G = innerSL 𝕜 (v : H) := submodule_projectionExtension_eq_innerSL g
  refine ⟨⟨fun m => ?_, ?_⟩, fun F hF => ?_⟩
  · change g (M.orthogonalProjection (m : H)) = g m
    rw [M.orthogonalProjection_mem_subspace_eq_self m]
  · change ‖G‖ = ‖g‖
    rw [hG, innerSL_apply_norm]
    exact (InnerProductSpace.toDual 𝕜 M).symm.norm_map g
  · let y := (InnerProductSpace.toDual 𝕜 H).symm F
    have hy : innerSL 𝕜 y = F := ContinuousLinearMap.ext fun x => InnerProductSpace.toDual_symm_apply
    have hn := submodule_rieszExtension_norm_sq g y (by rw [hy]; exact hF.1)
    rw [hy, hF.2] at hn
    have hsq : ‖y - (v : H)‖ ^ 2 = 0 := by linarith
    rw [pow_two, mul_self_eq_zero] at hsq
    have hzero := norm_eq_zero.mp hsq
    change F = G
    rw [← hy, sub_eq_zero.mp hzero, hG]

end SubmoduleExtension

section ComplexPair

abbrev ComplexEuclideanPair := EuclideanSpace ℂ (Fin 2)

private theorem complexPair_inner_left (a b : ℂ) (x : ComplexEuclideanPair) :
    ⟪WithLp.toLp 2 (![a, b] : Fin 2 → ℂ), x⟫_ℂ =
      starRingEnd ℂ a * x 0 + starRingEnd ℂ b * x 1 := by
  change (∑ i, x i * (star (![a, b] : Fin 2 → ℂ)) i) = _
  rw [Fin.sum_univ_two]
  simp [mul_comm]

private theorem complexPair_norm (a b : ℂ) :
    ‖WithLp.toLp 2 (![a, b] : Fin 2 → ℂ)‖ = √(Complex.normSq a + Complex.normSq b) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖a‖ ^ 2 + ‖b‖ ^ 2) = _
  rw [Complex.sq_norm, Complex.sq_norm]

/-- The representing vector of the two-coordinate functional in Example 6.3. -/
noncomputable def complexCoordinateRieszVector : ComplexEuclideanPair :=
  WithLp.toLp 2 ![1 - Complex.I, 2 * Complex.I]

noncomputable def complexCoordinateRieszFunctional : StrongDual ℂ ComplexEuclideanPair :=
  innerSL ℂ complexCoordinateRieszVector

theorem complexCoordinateRieszFunctional_apply (x : ComplexEuclideanPair) :
    complexCoordinateRieszFunctional x = (1 + Complex.I) * x 0 - 2 * Complex.I * x 1 := by
  rw [complexCoordinateRieszFunctional, innerSL_apply_apply, complexCoordinateRieszVector, complexPair_inner_left]
  rw [map_sub, map_one, map_mul, map_ofNat, Complex.conj_I]
  ring

theorem complexCoordinateRieszVector_norm : ‖complexCoordinateRieszVector‖ = √6 := by
  rw [complexCoordinateRieszVector, complexPair_norm]
  congr 1
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

theorem complexCoordinateRieszFunctional_representer :
    (InnerProductSpace.toDual ℂ ComplexEuclideanPair).symm complexCoordinateRieszFunctional =
      complexCoordinateRieszVector :=
  (InnerProductSpace.toDual ℂ ComplexEuclideanPair).symm_apply_apply _

/-- The coordinate functional attains the exact norm at its normalized representing vector.

Math Workspace anchor: h-2a851b537f38feb0
-/
theorem complexCoordinateRieszFunctional_norm_and_attains :
    ‖complexCoordinateRieszFunctional‖ = √6 ∧
      ‖((√6 : ℝ)⁻¹ : ℂ) • complexCoordinateRieszVector‖ = 1 ∧
      complexCoordinateRieszFunctional (((√6 : ℝ)⁻¹ : ℂ) • complexCoordinateRieszVector) = (√6 : ℝ) := by
  have hy : complexCoordinateRieszVector ≠ 0 := by
    intro h
    have hn := complexCoordinateRieszVector_norm
    rw [h, norm_zero] at hn
    exact (Real.sqrt_pos.2 (by norm_num)).ne' hn.symm
  obtain ⟨hunit, hvalue⟩ := innerSL_normalized_apply (𝕜 := ℂ) hy
  rw [complexCoordinateRieszVector_norm] at hunit hvalue
  exact ⟨(innerSL_apply_norm ℂ complexCoordinateRieszVector).trans complexCoordinateRieszVector_norm, hunit, hvalue⟩

/-- The vector `(1,i)` from Exercise 6.1. -/
noncomputable def unitPairRieszVector : ComplexEuclideanPair := WithLp.toLp 2 ![1, Complex.I]

noncomputable def unitPairRieszFunctional : StrongDual ℂ ComplexEuclideanPair := innerSL ℂ unitPairRieszVector

noncomputable def unitPairReversedReading (x : ComplexEuclideanPair) : ℂ := ⟪x, unitPairRieszVector⟫_ℂ

theorem unitPairRieszVector_norm : ‖unitPairRieszVector‖ = √2 := by
  rw [unitPairRieszVector, complexPair_norm]
  congr 1
  norm_num [Complex.normSq_apply]

theorem unitPairRieszFunctional_norm : ‖unitPairRieszFunctional‖ = √2 :=
  (innerSL_apply_norm ℂ unitPairRieszVector).trans unitPairRieszVector_norm

theorem unitPairRieszFunctional_representer :
    (InnerProductSpace.toDual ℂ ComplexEuclideanPair).symm unitPairRieszFunctional = unitPairRieszVector :=
  (InnerProductSpace.toDual ℂ ComplexEuclideanPair).symm_apply_apply _

/-- Interchanging the two arguments makes this particular reading fail complex linearity.

Math Workspace anchor: h-2948cc7c85e21626
-/
theorem unitPairReversedReading_not_linear :
    ¬ ∃ G : ComplexEuclideanPair →ₗ[ℂ] ℂ, ∀ x, G x = unitPairReversedReading x := by
  rintro ⟨G, hG⟩
  have hn : ‖unitPairRieszVector‖ ^ 2 = 2 := by
    rw [unitPairRieszVector_norm, Real.sq_sqrt (by norm_num)]
  have hself : ⟪unitPairRieszVector, unitPairRieszVector⟫_ℂ = 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hn]
    norm_num
  have h := G.map_smul Complex.I unitPairRieszVector
  rw [hG, hG, unitPairReversedReading, unitPairReversedReading, inner_smul_left, hself, smul_eq_mul] at h
  have hi := congrArg Complex.im h
  norm_num [Complex.conj_I, Complex.mul_im] at hi

/-- All unit inputs attaining the norm in Exercise 6.1 differ by a unit complex phase.

Math Workspace anchor: h-cbeaf47d71f7628e
-/
theorem unitPairRieszFunctional_norming_units (x : ComplexEuclideanPair) :
    (‖x‖ = 1 ∧ ‖unitPairRieszFunctional x‖ = √2) ↔
      ∃ phase : ℂ, ‖phase‖ = 1 ∧ x = phase • (((√2 : ℝ)⁻¹ : ℂ) • unitPairRieszVector) := by
  have hy : unitPairRieszVector ≠ 0 := by
    intro h
    have hn := unitPairRieszVector_norm
    rw [h, norm_zero] at hn
    exact (Real.sqrt_pos.2 (by norm_num)).ne' hn.symm
  simpa only [unitPairRieszFunctional, innerSL_apply_norm, unitPairRieszVector_norm] using
    innerSL_norming_unit_iff (𝕜 := ℂ) hy x

end ComplexPair

section SquareSummableReadouts

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The scalar square-summable space, with index zero for the first term. -/
abbrev ScalarL2 := lp (fun _ : ℕ => 𝕜) 2

/-- The finite-support subspace carries the norm inherited from the square-summable space. -/
noncomputable def finiteL2Support : Submodule 𝕜 (ScalarL2 𝕜) where
  carrier := {x | Memℓp (E := fun _ : ℕ => 𝕜) (fun j => x j) 0}
  zero_mem' := zero_memℓp
  add_mem' := fun hx hy => hx.add hy
  smul_mem' := fun c _ hx => hx.const_smul c

variable {𝕜}

theorem mem_finiteL2Support_iff (x : ScalarL2 𝕜) :
    x ∈ finiteL2Support 𝕜 ↔ (Function.support fun j => x j).Finite :=
  memℓp_zero_iff

theorem single_mem_finiteL2Support (j : ℕ) (t : 𝕜) : lp.single 2 j t ∈ finiteL2Support 𝕜 := by
  change Memℓp (E := fun _ : ℕ => 𝕜) (fun i => (lp.single 2 j t : ScalarL2 𝕜) i) 0
  simpa only [lp.coeFn_single] using lp.memℓp (lp.single (E := fun _ : ℕ => 𝕜) 0 j t)

theorem scalarL2_mem_iff_sq (x : ℕ → 𝕜) :
    Memℓp (E := fun _ : ℕ => 𝕜) x 2 ↔ Summable fun j => ‖x j‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

theorem scalarL2_norm_sq (x : ScalarL2 𝕜) : ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) x

theorem scalarL2_innerSL_apply (y x : ScalarL2 𝕜) :
    innerSL 𝕜 y x = ∑' j, starRingEnd 𝕜 (y j) * x j := by
  rw [innerSL_apply_apply, lp.inner_eq_tsum]
  exact tsum_congr fun j => RCLike.inner_apply' (y j) (x j)

theorem scalarL2_innerSL_absolute_bound (y x : ScalarL2 𝕜) :
    (Summable fun j => ‖starRingEnd 𝕜 (y j) * x j‖) ∧
      ∑' j, ‖starRingEnd 𝕜 (y j) * x j‖ ≤ ‖y‖ * ‖x‖ := by
  have h : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
    norm_num [Real.holderConjugate_iff]
  simpa only [norm_mul, RCLike.norm_conj] using lp.tsum_mul_le_mul_norm h y x

private theorem finiteL2_weighted_summable (a : ℕ → 𝕜) (x : finiteL2Support 𝕜) :
    Summable fun j => a j * (x : ScalarL2 𝕜) j :=
  summable_of_hasFiniteSupport (((mem_finiteL2Support_iff x.val).mp x.property).subset
    (Function.support_mul_subset_right a fun j => (x : ScalarL2 𝕜) j))

/-- An arbitrary sequence of coefficients gives a linear reading on finitely supported inputs. -/
noncomputable def finiteL2Readout (a : ℕ → 𝕜) : finiteL2Support 𝕜 →ₗ[𝕜] 𝕜 where
  toFun x := ∑' j, a j * (x : ScalarL2 𝕜) j
  map_add' x y := by
    change (∑' j, a j * ((x : ScalarL2 𝕜) j + (y : ScalarL2 𝕜) j)) = _
    simp_rw [mul_add]
    exact (finiteL2_weighted_summable a x).tsum_add (finiteL2_weighted_summable a y)
  map_smul' c x := by
    change (∑' j, a j * (c * (x : ScalarL2 𝕜) j)) = c * ∑' j, a j * (x : ScalarL2 𝕜) j
    calc
      (∑' j, a j * (c * (x : ScalarL2 𝕜) j)) = ∑' j, c * (a j * (x : ScalarL2 𝕜) j) := by
        apply tsum_congr
        intro j
        ring
      _ = _ := tsum_mul_left

theorem finiteL2Readout_single (a : ℕ → 𝕜) (j : ℕ) :
    finiteL2Readout a ⟨lp.single 2 j 1, single_mem_finiteL2Support j 1⟩ = a j := by
  change (∑' i, a i * (lp.single 2 j (1 : 𝕜) : ScalarL2 𝕜) i) = _
  rw [tsum_eq_single j]
  · rw [lp.single_apply_self, mul_one]
  · exact fun i hi => by rw [lp.single_apply_ne _ _ _ hi, mul_zero]

theorem l2_extension_coeff (a : ℕ → 𝕜) (L : StrongDual 𝕜 (ScalarL2 𝕜))
    (hL : ∀ x : finiteL2Support 𝕜, L (x : ScalarL2 𝕜) = finiteL2Readout a x) (j : ℕ) :
    starRingEnd 𝕜 (((InnerProductSpace.toDual 𝕜 (ScalarL2 𝕜)).symm L) j) = a j := by
  have hj := hL ⟨lp.single 2 j 1, single_mem_finiteL2Support j 1⟩
  rw [finiteL2Readout_single, ← InnerProductSpace.toDual_symm_apply, lp.inner_single_right,
    RCLike.inner_apply, one_mul] at hj
  exact hj

/-- The representing sequence of a square-summable sequence of coefficients. -/
noncomputable def scalarL2Representer (a : ℕ → 𝕜) (ha : Summable fun j => ‖a j‖ ^ 2) : ScalarL2 𝕜 :=
  ⟨fun j => starRingEnd 𝕜 (a j), (scalarL2_mem_iff_sq _).mpr (by simpa only [RCLike.norm_conj] using ha)⟩

/-- The continuous readout with the given square-summable coefficients. -/
noncomputable def scalarL2Readout (a : ℕ → 𝕜) (ha : Summable fun j => ‖a j‖ ^ 2) :
    StrongDual 𝕜 (ScalarL2 𝕜) := innerSL 𝕜 (scalarL2Representer a ha)

theorem scalarL2Readout_apply (a : ℕ → 𝕜) (ha : Summable fun j => ‖a j‖ ^ 2) (x : ScalarL2 𝕜) :
    scalarL2Readout a ha x = ∑' j, a j * x j := by
  rw [scalarL2Readout, scalarL2_innerSL_apply]
  apply tsum_congr
  intro j
  change starRingEnd 𝕜 (starRingEnd 𝕜 (a j)) * x j = a j * x j
  rw [RCLike.conj_conj]

theorem scalarL2Readout_norm (a : ℕ → 𝕜) (ha : Summable fun j => ‖a j‖ ^ 2) :
    ‖scalarL2Readout a ha‖ = √(∑' j, ‖a j‖ ^ 2) := by
  rw [scalarL2Readout, innerSL_apply_norm]
  let y := scalarL2Representer a ha
  calc
    ‖y‖ = √(‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by
      rw [scalarL2_norm_sq]
      change √(∑' j, ‖starRingEnd 𝕜 (a j)‖ ^ 2) = _
      simp only [RCLike.norm_conj]

theorem scalarL2Readout_absolutelySummable (a : ℕ → 𝕜) (ha : Summable fun j => ‖a j‖ ^ 2)
    (x : ScalarL2 𝕜) : (Summable fun j => ‖a j * x j‖) ∧
      ∑' j, ‖a j * x j‖ ≤ ‖scalarL2Representer a ha‖ * ‖x‖ := by
  have h := scalarL2_innerSL_absolute_bound (scalarL2Representer a ha) x
  change (Summable fun j => ‖starRingEnd 𝕜 (starRingEnd 𝕜 (a j)) * x j‖) ∧
    ∑' j, ‖starRingEnd 𝕜 (starRingEnd 𝕜 (a j)) * x j‖ ≤ ‖scalarL2Representer a ha‖ * ‖x‖ at h
  simpa only [RCLike.conj_conj] using h

theorem l2_extension_partial_square_bound (a : ℕ → 𝕜) (L : StrongDual 𝕜 (ScalarL2 𝕜))
    (hL : ∀ x : finiteL2Support 𝕜, L (x : ScalarL2 𝕜) = finiteL2Readout a x) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖a j‖ ^ 2 ≤ ‖L‖ ^ 2 := by
  let y := (InnerProductSpace.toDual 𝕜 (ScalarL2 𝕜)).symm L
  have hcoeff (j : ℕ) : ‖a j‖ ^ 2 = ‖y j‖ ^ 2 := by
    rw [← l2_extension_coeff a L hL j, RCLike.norm_conj]
  simp_rw [hcoeff]
  have hs := (scalarL2_mem_iff_sq y).mp (lp.memℓp y)
  have hb := hs.sum_le_tsum (Finset.range n) fun j _ => sq_nonneg ‖y j‖
  rw [← scalarL2_norm_sq] at hb
  simpa only [y, LinearIsometryEquiv.norm_map] using hb

/-- Any continuous extension must be the readout represented by the conjugated coefficients.

Math Workspace anchor: h-3ea5155f3a6ec7f8
-/
theorem l2_extension_eq_readout (a : ℕ → 𝕜) (ha : Summable fun j => ‖a j‖ ^ 2)
    (L : StrongDual 𝕜 (ScalarL2 𝕜))
    (hL : ∀ x : finiteL2Support 𝕜, L (x : ScalarL2 𝕜) = finiteL2Readout a x) : L = scalarL2Readout a ha := by
  let y := (InnerProductSpace.toDual 𝕜 (ScalarL2 𝕜)).symm L
  have hy : y = scalarL2Representer a ha := by
    apply lp.ext
    funext j
    change y j = starRingEnd 𝕜 (a j)
    simpa only [RCLike.conj_conj] using congrArg (starRingEnd 𝕜) (l2_extension_coeff a L hL j)
  have hF : innerSL 𝕜 y = L := ContinuousLinearMap.ext fun x => by
    change ⟪y, x⟫_𝕜 = L x
    exact InnerProductSpace.toDual_symm_apply (x := x) (y := L)
  rw [← hF, hy, scalarL2Readout]

/-- The original finite-support readout extends precisely for square-summable coefficients.

Math Workspace anchor: h-2d115ecc395f1749
-/
theorem finiteL2Readout_extends_iff (a : ℕ → 𝕜) :
    (∃ L : StrongDual 𝕜 (ScalarL2 𝕜), ∀ x : finiteL2Support 𝕜, L (x : ScalarL2 𝕜) = finiteL2Readout a x) ↔
      Summable fun j => ‖a j‖ ^ 2 := by
  constructor
  · rintro ⟨L, hL⟩
    let y := (InnerProductSpace.toDual 𝕜 (ScalarL2 𝕜)).symm L
    have hcoeff (j : ℕ) : ‖a j‖ ^ 2 = ‖y j‖ ^ 2 := by
      rw [← l2_extension_coeff a L hL j, RCLike.norm_conj]
    simpa only [hcoeff] using (scalarL2_mem_iff_sq y).mp (lp.memℓp y)
  · intro ha
    exact ⟨scalarL2Readout a ha, fun x => scalarL2Readout_apply a ha (x : ScalarL2 𝕜)⟩

end SquareSummableReadouts

section GeometricExample

/-- The coefficient `(i/2)^(j+1)`, with zero representing the first index. -/
noncomputable def geometricComplexCoefficient (j : ℕ) : ℂ := (Complex.I / 2) ^ (j + 1)

theorem geometricComplexCoefficient_norm (j : ℕ) :
    ‖geometricComplexCoefficient j‖ = (1 / 2 : ℝ) ^ (j + 1) := by
  norm_num [geometricComplexCoefficient, norm_pow, norm_div]

theorem geometricComplexCoefficient_norm_sq (j : ℕ) :
    ‖geometricComplexCoefficient j‖ ^ 2 = (1 / 4 : ℝ) ^ (j + 1) := by
  rw [geometricComplexCoefficient_norm, ← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul]
  norm_num

theorem geometricComplexCoefficient_summable : Summable fun j => ‖geometricComplexCoefficient j‖ ^ 2 := by
  simp only [geometricComplexCoefficient_norm_sq]
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

noncomputable def geometricComplexRieszVector : ScalarL2 ℂ :=
  scalarL2Representer geometricComplexCoefficient geometricComplexCoefficient_summable

noncomputable def geometricComplexRieszFunctional : StrongDual ℂ (ScalarL2 ℂ) :=
  scalarL2Readout geometricComplexCoefficient geometricComplexCoefficient_summable

theorem geometricComplexRieszVector_apply (j : ℕ) : geometricComplexRieszVector j = (-Complex.I / 2) ^ (j + 1) := by
  change starRingEnd ℂ (geometricComplexCoefficient j) = _
  rw [geometricComplexCoefficient, map_pow, map_div₀, Complex.conj_I, map_ofNat]

theorem geometricComplexRieszVector_norm_sq_apply (j : ℕ) :
    ‖geometricComplexRieszVector j‖ ^ 2 = (1 / 4 : ℝ) ^ (j + 1) := by
  change ‖starRingEnd ℂ (geometricComplexCoefficient j)‖ ^ 2 = _
  rw [RCLike.norm_conj, geometricComplexCoefficient_norm_sq]

theorem geometricComplexRieszVector_norm : ‖geometricComplexRieszVector‖ = 1 / √3 := by
  have hsq : ‖geometricComplexRieszVector‖ ^ 2 = 1 / 3 := by
    rw [scalarL2_norm_sq]
    calc
      (∑' j, ‖geometricComplexRieszVector j‖ ^ 2) = ∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1) :=
        tsum_congr geometricComplexRieszVector_norm_sq_apply
      _ = ∑' j : ℕ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := tsum_congr fun j => pow_succ' _ j
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  rw [← Real.sqrt_sq (norm_nonneg geometricComplexRieszVector), hsq, Real.sqrt_div (by norm_num), Real.sqrt_one]

theorem geometricComplexRieszFunctional_apply (x : ScalarL2 ℂ) :
    geometricComplexRieszFunctional x = ∑' j, geometricComplexCoefficient j * x j :=
  scalarL2Readout_apply _ _ x

theorem geometricComplexRieszFunctional_absolute_bound (x : ScalarL2 ℂ) :
    (Summable fun j => ‖geometricComplexCoefficient j * x j‖) ∧
      ∑' j, ‖geometricComplexCoefficient j * x j‖ ≤ ‖x‖ / √3 := by
  have h := scalarL2Readout_absolutelySummable geometricComplexCoefficient geometricComplexCoefficient_summable x
  change (Summable fun j => ‖geometricComplexCoefficient j * x j‖) ∧
    ∑' j, ‖geometricComplexCoefficient j * x j‖ ≤ ‖geometricComplexRieszVector‖ * ‖x‖ at h
  simpa only [geometricComplexRieszVector_norm, one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using h

/-- The geometrically weighted readout attains norm `1/√3` at the stated unit vector.

Math Workspace anchor: h-de10264690566a29
-/
theorem geometricComplexRieszFunctional_norm_and_attains :
    ‖geometricComplexRieszFunctional‖ = 1 / √3 ∧
      ‖((√3 : ℝ) : ℂ) • geometricComplexRieszVector‖ = 1 ∧
      geometricComplexRieszFunctional (((√3 : ℝ) : ℂ) • geometricComplexRieszVector) = (1 / √3 : ℝ) := by
  have hy : geometricComplexRieszVector ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [geometricComplexRieszVector_norm]
    exact (one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num))).ne'
  have h := innerSL_normalized_apply (𝕜 := ℂ) hy
  have hscale : ((‖geometricComplexRieszVector‖ : ℂ)⁻¹) = (√3 : ℝ) := by
    calc
      ((‖geometricComplexRieszVector‖ : ℂ)⁻¹) = (↑(‖geometricComplexRieszVector‖⁻¹) : ℂ) :=
        (Complex.ofReal_inv _).symm
      _ = (√3 : ℝ) := by rw [geometricComplexRieszVector_norm, one_div, inv_inv]
  refine ⟨(innerSL_apply_norm ℂ geometricComplexRieszVector).trans geometricComplexRieszVector_norm, ?_, ?_⟩
  · rw [← hscale]
    exact h.1
  · change (innerSL ℂ geometricComplexRieszVector) _ = _
    rw [← hscale, ← geometricComplexRieszVector_norm]
    exact h.2

/-- The same functional restricted to the finite-support subspace. -/
noncomputable def finiteComplexGeometricReadout : StrongDual ℂ (finiteL2Support ℂ) :=
  geometricComplexRieszFunctional.comp (finiteL2Support ℂ).subtypeL

theorem finiteComplexGeometricReadout_apply (x : finiteL2Support ℂ) :
    finiteComplexGeometricReadout x = finiteL2Readout geometricComplexCoefficient x :=
  geometricComplexRieszFunctional_apply x.val

theorem finiteComplexGeometricReadout_bound (x : finiteL2Support ℂ) :
    ‖finiteComplexGeometricReadout x‖ ≤ ‖x‖ / √3 := by
  have h := geometricComplexRieszFunctional.le_opNorm x.val
  rw [geometricComplexRieszFunctional_norm_and_attains.1] at h
  change ‖geometricComplexRieszFunctional x.val‖ ≤ ‖x.val‖ / √3
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using h

noncomputable def finiteComplexGeometricTruncation (n : ℕ) : finiteL2Support ℂ :=
  ⟨∑ j ∈ Finset.range n, lp.single 2 j (geometricComplexRieszVector j),
    Submodule.sum_mem _ fun j _ => single_mem_finiteL2Support j _⟩

theorem finiteComplexGeometricTruncation_error_sq (n : ℕ) :
    ‖geometricComplexRieszVector - (finiteComplexGeometricTruncation n : ScalarL2 ℂ)‖ ^ 2 =
      ∑' j, ‖geometricComplexRieszVector (j + n)‖ ^ 2 := by
  let y := geometricComplexRieszVector
  have hcompl := lp.norm_compl_sum_single (p := 2) (by norm_num) y (Finset.range n)
  have htail := ((scalarL2_mem_iff_sq y).mp (lp.memℓp y)).sum_add_tsum_nat_add n
  change ‖y - ∑ j ∈ Finset.range n, lp.single 2 j (y j)‖ ^ 2 = _
  calc
    ‖y - ∑ j ∈ Finset.range n, lp.single 2 j (y j)‖ ^ 2 = (∑' j, ‖y j‖ ^ 2) -
        ∑ j ∈ Finset.range n, ‖y j‖ ^ 2 := by simpa [scalarL2_norm_sq] using hcompl
    _ = _ := by linarith

theorem finiteComplexGeometricTruncation_tendsto :
    Tendsto (fun n => (finiteComplexGeometricTruncation n : ScalarL2 ℂ)) atTop (𝓝 geometricComplexRieszVector) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (lp.hasSum_single (p := 2) (by norm_num) geometricComplexRieszVector).tendsto_sum_nat

theorem finiteComplexGeometricTruncation_cauchy : CauchySeq finiteComplexGeometricTruncation := by
  have h := Metric.cauchySeq_iff.mp finiteComplexGeometricTruncation_tendsto.cauchySeq
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn m hm => hN n hn m hm⟩

theorem geometricComplexRieszVector_not_mem : geometricComplexRieszVector ∉ finiteL2Support ℂ := by
  intro hy
  have hs := (mem_finiteL2Support_iff geometricComplexRieszVector).mp hy
  have hall : (Function.support fun j => geometricComplexRieszVector j) = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    change geometricComplexRieszVector j ≠ 0
    rw [geometricComplexRieszVector_apply]
    exact pow_ne_zero _ (by simp)
  rw [hall] at hs
  exact Set.infinite_univ.not_finite hs

theorem finiteComplexL2_not_complete : ¬ CompleteSpace (finiteL2Support ℂ) := by
  intro h
  letI := h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete finiteComplexGeometricTruncation_cauchy
  have hambient := (continuous_subtype_val.tendsto v).comp hv
  have heq : (v : ScalarL2 ℂ) = geometricComplexRieszVector :=
    tendsto_nhds_unique hambient finiteComplexGeometricTruncation_tendsto
  exact geometricComplexRieszVector_not_mem (heq ▸ v.property)

/-- On the finite-support space the restricted reading has no representing vector.

Math Workspace anchor: h-0c811b18276a70a9
-/
theorem finiteComplexGeometricReadout_no_representer :
    ¬ ∃ v : finiteL2Support ℂ, ∀ x : finiteL2Support ℂ, finiteComplexGeometricReadout x = ⟪v, x⟫_ℂ := by
  rintro ⟨v, hv⟩
  let L := innerSL ℂ (v : ScalarL2 ℂ)
  have hext (x : finiteL2Support ℂ) : L (x : ScalarL2 ℂ) = finiteL2Readout geometricComplexCoefficient x :=
    (hv x).symm.trans (finiteComplexGeometricReadout_apply x)
  have heq := l2_extension_eq_readout geometricComplexCoefficient geometricComplexCoefficient_summable L hext
  change innerSL ℂ (v : ScalarL2 ℂ) = innerSL ℂ geometricComplexRieszVector at heq
  exact geometricComplexRieszVector_not_mem (innerSL_inj.mp heq ▸ v.property)

noncomputable def finiteComplexGeometricKernel : Submodule ℂ (finiteL2Support ℂ) := finiteComplexGeometricReadout.ker

theorem finiteComplexGeometricKernel_closed_proper :
    IsClosed (finiteComplexGeometricKernel : Set (finiteL2Support ℂ)) ∧ finiteComplexGeometricKernel ≠ ⊤ := by
  refine ⟨finiteComplexGeometricReadout.isClosed_ker, fun h => ?_⟩
  have hm : (⟨lp.single 2 0 1, single_mem_finiteL2Support 0 1⟩ : finiteL2Support ℂ) ∈ finiteComplexGeometricKernel := by
    rw [h]
    trivial
  change finiteComplexGeometricReadout ⟨lp.single 2 0 1, single_mem_finiteL2Support 0 1⟩ = 0 at hm
  rw [finiteComplexGeometricReadout_apply, finiteL2Readout_single] at hm
  have hn := geometricComplexCoefficient_norm 0
  rw [hm, norm_zero] at hn
  norm_num at hn

/-- A nonzero perpendicular vector would represent the geometric reading inside finite support.

Math Workspace anchor: h-540703ec8d66c5b4
-/
theorem finiteComplexGeometricKernel_orthogonal_eq_bot : finiteComplexGeometricKernelᗮ = ⊥ := by
  refine le_antisymm (fun z hz => ?_) bot_le
  by_contra hn
  have hz₀ : z ≠ 0 := by simpa using hn
  let e := (‖z‖⁻¹ : ℂ) • z
  have he : e ∈ finiteComplexGeometricKernelᗮ := finiteComplexGeometricKernelᗮ.smul_mem _ hz
  have hnorm : ‖e‖ = 1 := norm_smul_inv_norm hz₀
  apply finiteComplexGeometricReadout_no_representer
  refine ⟨starRingEnd ℂ (finiteComplexGeometricReadout e) • e, fun x => ?_⟩
  have h := (dualKernel_unit_decomposition finiteComplexGeometricReadout he hnorm x).1
  change finiteComplexGeometricReadout (x - ⟪e, x⟫_ℂ • e) = 0 at h
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  change finiteComplexGeometricReadout x =
    ⟪starRingEnd ℂ (finiteComplexGeometricReadout e) • (e : ScalarL2 ℂ), (x : ScalarL2 ℂ)⟫_ℂ
  rw [inner_smul_left, RCLike.conj_conj, mul_comm]
  exact h

/-- Every point outside this closed kernel lacks a nearest point in it.

Math Workspace anchor: h-215130252f747896
-/
theorem finiteComplexGeometricKernel_no_nearest {x : finiteL2Support ℂ}
    (hx : x ∉ finiteComplexGeometricKernel) :
    ¬ ∃ m, NormNearestPoint x (finiteComplexGeometricKernel : Set _) m := by
  rintro ⟨m, hm, hd⟩
  rw [Metric.infDist_eq_iInf] at hd
  simp only [dist_eq_norm] at hd
  have horth : x - m ∈ finiteComplexGeometricKernelᗮ :=
    (finiteComplexGeometricKernel.mem_orthogonal' _).mpr
      ((finiteComplexGeometricKernel.norm_eq_iInf_iff_inner_eq_zero hm).mp hd)
  rw [finiteComplexGeometricKernel_orthogonal_eq_bot] at horth
  have hzero : x - m = 0 := by simpa using horth
  exact hx ((sub_eq_zero.mp hzero).symm ▸ hm)

end GeometricExample

section Nonattainment

/-- Real absolutely summable sequences with their sum norm. -/
abbrev RealL1Sequences := lp (fun _ : ℕ => ℝ) 1

/-- The coefficient `n/(n+1)` with the source's first coordinate at Lean index zero. -/
noncomputable def realL1Weight (j : ℕ) : ℝ := ((j : ℝ) + 1) / ((j : ℝ) + 2)

theorem realL1Weight_nonneg (j : ℕ) : 0 ≤ realL1Weight j := by
  unfold realL1Weight
  positivity

theorem realL1Weight_lt_one (j : ℕ) : realL1Weight j < 1 := by
  unfold realL1Weight
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem realL1Weight_tendsto : Tendsto realL1Weight atTop (𝓝 1) := by
  have hsmall := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hformula : realL1Weight = fun j : ℕ => 1 - 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
    funext j
    unfold realL1Weight
    push_cast
    rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
    field_simp
    ring
  rw [hformula]
  simpa only [Function.comp_apply, sub_zero] using tendsto_const_nhds.sub hsmall

theorem realL1_norm_tsum (x : RealL1Sequences) : ‖x‖ = ∑' j, |x j| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by norm_num) x

private theorem realL1_abs_summable (x : RealL1Sequences) : Summable fun j => |x j| := by
  simpa [Real.norm_eq_abs] using (lp.memℓp x).summable (by norm_num)

private theorem realL1Weight_norm_le (x : RealL1Sequences) (j : ℕ) :
    ‖realL1Weight j * x j‖ ≤ |x j| := by
  rw [norm_mul, Real.norm_of_nonneg (realL1Weight_nonneg j), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (realL1Weight_lt_one j).le

theorem realL1WeightedReadout_absolute_summable (x : RealL1Sequences) :
    Summable fun j => ‖realL1Weight j * x j‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (realL1Weight_norm_le x) (realL1_abs_summable x)

private noncomputable def realL1WeightedLinearReadout : RealL1Sequences →ₗ[ℝ] ℝ where
  toFun x := ∑' j, realL1Weight j * x j
  map_add' x y := by
    change (∑' j, realL1Weight j * (x j + y j)) = _
    simp_rw [mul_add]
    exact (realL1WeightedReadout_absolute_summable x).of_norm.tsum_add
      (realL1WeightedReadout_absolute_summable y).of_norm
  map_smul' c x := by
    change (∑' j, realL1Weight j * (c * x j)) = c * ∑' j, realL1Weight j * x j
    calc
      (∑' j, realL1Weight j * (c * x j)) = ∑' j, c * (realL1Weight j * x j) := by
        apply tsum_congr
        intro j
        ring
      _ = _ := tsum_mul_left

/-- The readout from Counterexample 6.6. -/
noncomputable def realL1WeightedReadout : StrongDual ℝ RealL1Sequences :=
  realL1WeightedLinearReadout.mkContinuous 1 fun x => by
    change ‖∑' j, realL1Weight j * x j‖ ≤ 1 * ‖x‖
    rw [one_mul, realL1_norm_tsum]
    exact (norm_tsum_le_tsum_norm (realL1WeightedReadout_absolute_summable x)).trans
      ((realL1WeightedReadout_absolute_summable x).tsum_le_tsum (realL1Weight_norm_le x) (realL1_abs_summable x))

theorem realL1WeightedReadout_apply (x : RealL1Sequences) :
    realL1WeightedReadout x = ∑' j, realL1Weight j * x j := rfl

theorem realL1WeightedReadout_single (j : ℕ) :
    realL1WeightedReadout (lp.single 1 j 1) = realL1Weight j := by
  rw [realL1WeightedReadout_apply, tsum_eq_single j]
  · rw [lp.single_apply_self, mul_one]
  · exact fun i hi => by rw [lp.single_apply_ne _ _ _ hi, mul_zero]

theorem realL1WeightedReadout_absolute_gap (x : RealL1Sequences) :
    ‖x‖ - (∑' j, ‖realL1Weight j * x j‖) = ∑' j, |x j| / ((j : ℝ) + 2) := by
  rw [realL1_norm_tsum, ← (realL1_abs_summable x).tsum_sub (realL1WeightedReadout_absolute_summable x)]
  apply tsum_congr
  intro j
  rw [norm_mul, Real.norm_of_nonneg (realL1Weight_nonneg j), Real.norm_eq_abs, realL1Weight]
  field_simp
  ring

/-- The coordinate inputs force the operator norm to be exactly one.

Math Workspace anchor: h-c0459acb41a8ed06
-/
theorem realL1WeightedReadout_norm : ‖realL1WeightedReadout‖ = 1 := by
  apply le_antisymm
  · exact realL1WeightedLinearReadout.mkContinuous_norm_le zero_le_one _
  · apply le_of_tendsto realL1Weight_tendsto
    refine Eventually.of_forall fun j => ?_
    have h := realL1WeightedReadout.le_opNorm (lp.single 1 j 1)
    rw [realL1WeightedReadout_single, lp.norm_single (by norm_num), norm_one, mul_one,
      Real.norm_of_nonneg (realL1Weight_nonneg j)] at h
    exact h

/-- The norm-one readout is strictly below its norm on the entire closed unit ball.

Math Workspace anchor: h-c0459acb41a8ed06
-/
theorem realL1WeightedReadout_abs_lt_one {x : RealL1Sequences} (hx : ‖x‖ ≤ 1) :
    |realL1WeightedReadout x| < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  · have he : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact h0 (lp.ext (funext fun j => by simpa using h j))
    obtain ⟨j, hj⟩ := he
    have hstrict : ‖realL1Weight j * x j‖ < |x j| := by
      rw [norm_mul, Real.norm_of_nonneg (realL1Weight_nonneg j), Real.norm_eq_abs]
      exact mul_lt_of_lt_one_left (abs_pos.mpr hj) (realL1Weight_lt_one j)
    have hsum := Summable.tsum_lt_tsum (realL1Weight_norm_le x) hstrict
      (realL1WeightedReadout_absolute_summable x) (realL1_abs_summable x)
    rw [← realL1_norm_tsum] at hsum
    rw [realL1WeightedReadout_apply, ← Real.norm_eq_abs]
    exact lt_of_le_of_lt (norm_tsum_le_tsum_norm (realL1WeightedReadout_absolute_summable x))
      (lt_of_lt_of_le hsum hx)

end Nonattainment

end MathLibrary.FunctionalAnalysis
