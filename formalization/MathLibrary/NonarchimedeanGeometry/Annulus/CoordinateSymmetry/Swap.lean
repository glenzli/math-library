import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.RadialPoint

/-!
# Coordinate exchange on the closed annulus

Swapping the two indices preserves restricted coefficients and the Cauchy
product. The resulting bidisc automorphism fixes the quotient relation.
On the axis representatives, exchanging the indices exchanges the weights
of the two coordinates at complementary radii.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- Transpose a restricted double coefficient family. -/
def swapCoefficients (f : Coefficients K) : Coefficients K :=
  ofCoefficients (fun p => f p.swap) (fun _ hε =>
    (finite_bad_coefficients f hε).preimage (Equiv.prodComm ℕ ℕ).injective.injOn)

@[simp] theorem swapCoefficients_apply (f : Coefficients K) (p : Index) :
    swapCoefficients f p = f p.swap := rfl

@[simp] theorem swapCoefficients_swapCoefficients (f : Coefficients K) :
    swapCoefficients (swapCoefficients f) = f := by
  ext p
  simp only [swapCoefficients_apply, Prod.swap_swap]

theorem norm_swapCoefficients (f : Coefficients K) : ‖swapCoefficients f‖ = ‖f‖ := by
  have bound (g : Coefficients K) : ‖swapCoefficients g‖ ≤ ‖g‖ :=
    (norm_le_iff _ (norm_nonneg g)).mpr (fun p => coeff_norm_le g p.swap)
  refine le_antisymm (bound f) ?_
  simpa only [swapCoefficients_swapCoefficients] using bound (swapCoefficients f)

private theorem swapCoefficients_add (f g : Coefficients K) :
    swapCoefficients (f + g) = swapCoefficients f + swapCoefficients g := by
  ext p
  rfl

private theorem swapCoefficients_single (p : Index) (c : K) :
    swapCoefficients (ofFiniteSupport (Finsupp.single p c)) =
      ofFiniteSupport (Finsupp.single p.swap c) := by
  ext q
  simp only [swapCoefficients_apply, ofFiniteSupport_apply, Finsupp.single_apply]
  have indices : p = q.swap ↔ p.swap = q := by
    constructor <;> intro h <;> simpa only [Prod.swap_swap] using congrArg Prod.swap h
  simp only [indices]

section Algebra

variable [IsUltrametricDist K]

private theorem bidiscProduct_coeff (f g : Coefficients K) (i j : ℕ) :
    bidiscProduct f g (i, j) =
      ∑ v ∈ Finset.antidiagonal j, ∑ u ∈ Finset.antidiagonal i,
        f (u.1, v.1) * g (u.2, v.2) := by
  change PowerSeries.coeff i (PowerSeries.coeff j (toFormalSeries f * toFormalSeries g)) = _
  rw [PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [PowerSeries.coeff_mul, coeff_coeff_toFormalSeries]

/-- The coefficient transpose preserves the actual double Cauchy product. -/
theorem swapCoefficients_product (f g : Coefficients K) :
    swapCoefficients (bidiscProduct f g) =
      bidiscProduct (swapCoefficients f) (swapCoefficients g) := by
  ext ⟨i, j⟩
  simp only [swapCoefficients_apply, Prod.swap_prod_mk, bidiscProduct_coeff]
  exact Finset.sum_comm

private noncomputable def bidiscSwapFun (x : Bidisc K) : Bidisc K :=
  toBidisc (swapCoefficients (toBidiscLinear.symm x))

@[simp] private theorem bidiscSwapFun_toBidisc (f : Coefficients K) :
    bidiscSwapFun (toBidisc f) = toBidisc (swapCoefficients f) := by
  simp only [bidiscSwapFun, toBidiscLinear_symm_apply]

private theorem bidiscSwapFun_involutive :
    Function.Involutive (bidiscSwapFun (K := K)) := by
  intro x
  obtain ⟨f, rfl⟩ := toBidisc_bijective.surjective x
  simp only [bidiscSwapFun_toBidisc, swapCoefficients_swapCoefficients]

/-- The coordinate exchange as a K-algebra equivalence of the bidisc. -/
noncomputable def bidiscSwap : Bidisc K ≃ₐ[K] Bidisc K where
  toFun := bidiscSwapFun
  invFun := bidiscSwapFun
  left_inv := bidiscSwapFun_involutive
  right_inv := bidiscSwapFun_involutive
  map_mul' x y := by
    obtain ⟨f, rfl⟩ := toBidisc_bijective.surjective x
    obtain ⟨g, rfl⟩ := toBidisc_bijective.surjective y
    rw [← toBidisc_product, bidiscSwapFun_toBidisc, swapCoefficients_product, toBidisc_product]
    simp only [bidiscSwapFun_toBidisc]
  map_add' x y := by
    change toBidiscLinear (swapCoefficients (toBidiscLinear.symm (x + y))) =
      toBidiscLinear (swapCoefficients (toBidiscLinear.symm x)) +
        toBidiscLinear (swapCoefficients (toBidiscLinear.symm y))
    rw [map_add, swapCoefficients_add, map_add]
  commutes' c := by
    rw [← toBidisc_constant, bidiscSwapFun_toBidisc]
    exact congrArg toBidisc (swapCoefficients_single (0, 0) c)

@[simp] theorem bidiscSwap_toBidisc (f : Coefficients K) :
    bidiscSwap (toBidisc f) = toBidisc (swapCoefficients f) :=
  bidiscSwapFun_toBidisc f

@[simp] theorem bidiscSwap_bidiscSwap (x : Bidisc K) : bidiscSwap (bidiscSwap x) = x :=
  bidiscSwapFun_involutive x

theorem norm_bidiscSwap (x : Bidisc K) : ‖bidiscSwap x‖ = ‖x‖ := by
  obtain ⟨f, rfl⟩ := toBidisc_bijective.surjective x
  simp only [bidiscSwap_toBidisc, norm_toBidisc, norm_swapCoefficients]

theorem bidiscSwap_monomial (p : Index) (c : K) :
    bidiscSwap (bidiscMonomial p c) = bidiscMonomial p.swap c := by
  simp only [bidiscMonomial, bidiscSwap_toBidisc, swapCoefficients_single]

@[simp] theorem bidiscSwap_T : bidiscSwap (bidiscT : Bidisc K) = bidiscU :=
  bidiscSwap_monomial (1, 0) 1

@[simp] theorem bidiscSwap_U : bidiscSwap (bidiscU : Bidisc K) = bidiscT :=
  bidiscSwap_monomial (0, 1) 1

@[simp] theorem bidiscSwap_generator (a : K) :
    bidiscSwap (annulusGenerator a) = annulusGenerator a := by
  rw [annulusGenerator_eq]
  simp only [map_sub, map_mul, bidiscSwap_T, bidiscSwap_U, AlgEquiv.commutes,
    mul_comm (bidiscU : Bidisc K) bidiscT]

theorem bidiscSwap_mem_annulusIdeal_iff (a : K) (x : Bidisc K) :
    bidiscSwap x ∈ annulusIdeal a ↔ x ∈ annulusIdeal a := by
  have preserve (y : Bidisc K) (hy : y ∈ annulusIdeal a) : bidiscSwap y ∈ annulusIdeal a := by
    rw [annulusIdeal, Ideal.mem_span_singleton] at hy ⊢
    obtain ⟨g, rfl⟩ := hy
    exact ⟨bidiscSwap g, by rw [map_mul, bidiscSwap_generator]⟩
  exact ⟨fun h => by simpa only [bidiscSwap_bidiscSwap] using preserve _ h, preserve x⟩

private noncomputable def annulusSwapHom (a : K) : AnnulusAlgebra a →ₐ[K] AnnulusAlgebra a :=
  Ideal.Quotient.liftₐ (annulusIdeal a)
    ((Ideal.Quotient.mkₐ K (annulusIdeal a)).comp bidiscSwap.toAlgHom)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((bidiscSwap_mem_annulusIdeal_iff a x).mpr hx))

private theorem annulusSwapHom_apply_mk (a : K) (x : Bidisc K) :
    annulusSwapHom a (Ideal.Quotient.mk (annulusIdeal a) x) =
      Ideal.Quotient.mk (annulusIdeal a) (bidiscSwap x) := rfl

private theorem annulusSwapHom_involutive (a : K) : Function.Involutive (annulusSwapHom a) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [annulusSwapHom_apply_mk, bidiscSwap_bidiscSwap]

/-- The automorphism of the actual annulus quotient induced by exchanging T and U. -/
noncomputable def annulusSwap (a : K) : AnnulusAlgebra a ≃ₐ[K] AnnulusAlgebra a :=
  AlgEquiv.ofBijective (annulusSwapHom a) (annulusSwapHom_involutive a).bijective

@[simp] theorem annulusSwap_apply_mk (a : K) (x : Bidisc K) :
    annulusSwap a (Ideal.Quotient.mk (annulusIdeal a) x) =
      Ideal.Quotient.mk (annulusIdeal a) (bidiscSwap x) :=
  annulusSwapHom_apply_mk a x

/-- Math Workspace anchor: #h-9b5d0d8c4ee42766 -/
theorem annulusSwap_involutive (a : K) : Function.Involutive (annulusSwap a) :=
  annulusSwapHom_involutive a

theorem annulusSwap_trans_self (a : K) :
    (annulusSwap a).trans (annulusSwap a) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  exact annulusSwap_involutive a

/-- Math Workspace anchor: #h-9b5d0d8c4ee42766 -/
@[simp] theorem annulusSwap_T (a : K) : annulusSwap a (annulusT a) = annulusU a := by
  simp only [annulusT, annulusU, annulusSwap_apply_mk, bidiscSwap_T]

/-- Math Workspace anchor: #h-9b5d0d8c4ee42766 -/
@[simp] theorem annulusSwap_U (a : K) : annulusSwap a (annulusU a) = annulusT a := by
  simp only [annulusT, annulusU, annulusSwap_apply_mk, bidiscSwap_U]

theorem annulusSwap_classOf (a : K) (f : Coefficients K) :
    annulusSwap a (classOf a f) = classOf a (swapCoefficients f) := by
  simp only [classOf_apply, annulusSwap_apply_mk, bidiscSwap_toBidisc]

end Algebra

section Radii

variable {a : K}

/-- The radius exchanged with r by the annulus coordinate symmetry. -/
noncomputable def swappedRadius (h0 : a ≠ 0) (r : Radius a) : Radius a := by
  have positive := radialRadius_pos h0 r
  refine ⟨‖a‖ / (r : ℝ), (le_div_iff₀ positive).mpr ?_, (div_le_one positive).mpr r.property.1⟩
  exact mul_le_of_le_one_right (norm_nonneg a) r.property.2

@[simp] theorem coe_swappedRadius (h0 : a ≠ 0) (r : Radius a) :
    (swappedRadius h0 r : ℝ) = ‖a‖ / (r : ℝ) := rfl

private theorem div_swappedRadius (h0 : a ≠ 0) (r : Radius a) :
    ‖a‖ / (swappedRadius h0 r : ℝ) = (r : ℝ) := by
  rw [coe_swappedRadius, div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr h0)

theorem swappedRadius_involutive (h0 : a ≠ 0) : Function.Involutive (swappedRadius h0) :=
  fun r => Subtype.ext (div_swappedRadius h0 r)

private theorem radialWeight_swap (h0 : a ≠ 0) (r : Radius a) (p : Index) :
    radialWeight r p = radialWeight (swappedRadius h0 r) p.swap := by
  change (r : ℝ) ^ p.1 * (‖a‖ / (r : ℝ)) ^ p.2 =
    (‖a‖ / (r : ℝ)) ^ p.2 * (‖a‖ / (swappedRadius h0 r : ℝ)) ^ p.1
  rw [div_swappedRadius, mul_comm]

end Radii

section Norm

variable [IsUltrametricDist K] [CompleteSpace K] {a : K} [small : Fact (‖a‖ < 1)]

/-- The unique axis representative is transposed under the quotient automorphism. -/
theorem normalCoefficients_annulusSwap (x : AnnulusAlgebra a) :
    normalCoefficients (annulusSwap a x) = swapCoefficients (normalCoefficients x) := by
  let f := swapCoefficients (normalCoefficients x)
  have axis : backwardShift f = 0 := by
    apply (backward_eq_zero_iff f).mpr
    intro p hi hj
    exact normalCoefficients_vanish_mixed x p.swap hj hi
  have representative : classOf a f = annulusSwap a x := by
    change classOf a (swapCoefficients (normalCoefficients x)) = annulusSwap a x
    rw [← annulusSwap_classOf]
    exact congrArg (annulusSwap a) (classOf_axisEquiv small.out x)
  rw [← representative]
  change (axisEquiv small.out (classOf a f) : Coefficients K) = f
  rw [axisEquiv_classOf, projection_fixed_on_axes _ _ _ axis]

/-- Math Workspace anchor: #h-9b5d0d8c4ee42766 -/
theorem norm_annulusSwap (x : AnnulusAlgebra a) : ‖annulusSwap a x‖ = ‖x‖ := by
  rw [← norm_normalCoefficients (annulusSwap a x), normalCoefficients_annulusSwap,
    norm_swapCoefficients, norm_normalCoefficients]

/-- The exchange preserves the quotient metric, since it is additive and preserves the quotient norm. -/
theorem isometry_annulusSwap : Isometry (annulusSwap a) := by
  -- Use the metric supplied by the axis representative norm.
  let quotientNorm := instNormedCommRingAnnulusAlgebra (a := a)
  letI : PseudoMetricSpace (AnnulusAlgebra a) := quotientNorm.toPseudoMetricSpace
  refine Isometry.of_dist_eq (fun x y => ?_)
  rw [quotientNorm.dist_eq, quotientNorm.dist_eq, ← map_neg (annulusSwap a),
    ← map_add (annulusSwap a), norm_annulusSwap]

/-- The radial Gauss value of any exchanged annulus function is its original value at the complementary radius.

Math Workspace anchor: #h-9b5d0d8c4ee42766
-/
theorem radialGauss_annulusSwap (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    radialGauss r (annulusSwap a x) = radialGauss (swappedRadius h0 r) x := by
  calc
    radialGauss r (annulusSwap a x) =
        ⨆ p : Index, ‖normalCoefficients x p.swap‖ *
          radialWeight (swappedRadius h0 r) p.swap := by
      simp only [radialGauss, normalCoefficients_annulusSwap, swapCoefficients_apply,
        radialWeight_swap h0 r]
    _ = radialGauss (swappedRadius h0 r) x :=
      (Equiv.prodComm ℕ ℕ).iSup_comp (g := fun p =>
        ‖normalCoefficients x p‖ * radialWeight (swappedRadius h0 r) p)

theorem radialBerkovichPoint_annulusSwap (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    radialBerkovichPoint h0 r (annulusSwap a x) =
      radialBerkovichPoint h0 (swappedRadius h0 r) x :=
  radialGauss_annulusSwap h0 r x

end Norm

end MathLibrary.NonarchimedeanGeometry.Annulus
