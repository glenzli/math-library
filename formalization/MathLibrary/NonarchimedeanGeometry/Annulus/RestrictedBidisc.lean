import MathLibrary.NonarchimedeanGeometry.Annulus.CoefficientReduction
import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# Restricted power series in two variables

The norm is the supremum of the double coefficient family. The product is
computed in the iterated formal power series ring, and preserves the null
coefficient condition.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K]

private theorem coeff_product (f g : Coefficients K) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (toFormalSeries f * toFormalSeries g)) =
      ∑ v ∈ Finset.antidiagonal j, ∑ u ∈ Finset.antidiagonal i,
        f (u.1,v.1) * g (u.2,v.2) := by
  rw [PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [PowerSeries.coeff_mul]
  simp only [coeff_coeff_toFormalSeries]

private theorem toFormalSeries_add (f g : Coefficients K) :
    toFormalSeries (f + g) = toFormalSeries f + toFormalSeries g := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  simp

/-- A finitely supported coefficient family is a polynomial in the two coordinates. -/
noncomputable def ofFiniteSupport (p : Index →₀ K) : Coefficients K :=
  ofCoefficients p (by
    intro ε hε
    refine p.support.finite_toSet.subset ?_
    intro ij hij
    apply Finsupp.mem_support_iff.mpr
    intro zero
    apply hij
    simpa [zero] using hε)

@[simp] theorem ofFiniteSupport_apply (p : Index →₀ K) (i : Index) :
    ofFiniteSupport p i = p i := rfl

theorem dense_finite_coefficients : DenseRange (ofFiniteSupport : (Index →₀ K) → _) := by
  classical
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let hfinite := finite_bad_coefficients f (half_pos hε)
  let s := hfinite.toFinset
  let val : Index → K := fun ij => if ij ∈ s then f ij else 0
  let truncated : Index →₀ K := Finsupp.onFinset s val (by
    intro i h
    by_contra hi
    simp [val, hi] at h)
  refine ⟨ofFiniteSupport truncated, ⟨truncated,rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((norm_le_iff _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  intro i
  change ‖ofFiniteSupport truncated i - f i‖ ≤ ε / 2
  rw [ofFiniteSupport_apply]
  change ‖Finsupp.onFinset s val _ i - f i‖ ≤ ε / 2
  rw [Finsupp.onFinset_apply]
  by_cases hi : i ∈ s
  · simp [val, hi, (half_pos hε).le]
  · have small : ‖f i‖ < ε / 2 := by
      by_contra h
      apply hi
      exact hfinite.mem_toFinset.mpr h
    simpa [val, hi] using small.le

variable [IsUltrametricDist K]

private theorem norm_sum_antidiagonal_le {C : ℝ} (i : ℕ) (f : Index → K)
    (h : ∀ p ∈ Finset.antidiagonal i, ‖f p‖ ≤ C) :
    ‖∑ p ∈ Finset.antidiagonal i, f p‖ ≤ C := by
  have nonempty : (Finset.antidiagonal i).Nonempty :=
    ⟨(0,i), Finset.mem_antidiagonal.mpr (Nat.zero_add i)⟩
  have hna : IsNonarchimedean (norm : K → ℝ) := IsUltrametricDist.isNonarchimedean_norm
  exact (hna.apply_sum_le_sup_of_isNonarchimedean nonempty).trans (Finset.sup'_le nonempty _ h)

private theorem coeff_product_le (f g : Coefficients K) (i j : ℕ) {C : ℝ}
    (h : ∀ v ∈ Finset.antidiagonal j, ∀ u ∈ Finset.antidiagonal i,
      ‖f (u.1,v.1) * g (u.2,v.2)‖ ≤ C) :
    ‖PowerSeries.coeff i (PowerSeries.coeff j (toFormalSeries f * toFormalSeries g))‖ ≤ C := by
  rw [coeff_product]
  exact norm_sum_antidiagonal_le j _ (fun v hv => norm_sum_antidiagonal_le i _ (h v hv))

private theorem finite_bad_product_coefficients (f g : Coefficients K) {ε : ℝ} (hε : 0 < ε) :
    {p : Index | ¬ ‖PowerSeries.coeff p.1
      (PowerSeries.coeff p.2 (toFormalSeries f * toFormalSeries g))‖ < ε}.Finite := by
  let M := max 1 (max ‖f‖ ‖g‖)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hfM (p : Index) : ‖f p‖ ≤ M :=
    (coeff_norm_le f p).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hgM (p : Index) : ‖g p‖ ≤ M :=
    (coeff_norm_le g p).trans ((le_max_right _ _).trans (le_max_right _ _))
  let δ := (ε / 2) / M
  have hδ : 0 < δ := div_pos (half_pos hε) hM
  have finite := (finite_bad_coefficients f hδ).image2 (· + ·) (finite_bad_coefficients g hδ)
  apply finite.subset
  intro ij hij
  by_contra outside
  apply hij
  refine lt_of_le_of_lt (coeff_product_le f g ij.1 ij.2 ?_) (half_lt_self hε)
  intro v hv u hu
  have hi := Finset.mem_antidiagonal.mp hu
  have hj := Finset.mem_antidiagonal.mp hv
  rw [norm_mul]
  by_cases small_f : ‖f (u.1,v.1)‖ < δ
  · calc
      ‖f (u.1,v.1)‖ * ‖g (u.2,v.2)‖ ≤ δ * M :=
        mul_le_mul small_f.le (hgM _) (norm_nonneg _) hδ.le
      _ = ε / 2 := div_mul_cancel₀ _ hM.ne'
  · have small_g : ‖g (u.2,v.2)‖ < δ := by
      by_contra failure
      exact outside ⟨(u.1,v.1), small_f, (u.2,v.2), failure, Prod.ext hi hj⟩
    calc
      ‖f (u.1,v.1)‖ * ‖g (u.2,v.2)‖ ≤ M * δ :=
        mul_le_mul (hfM _) small_g.le (norm_nonneg _) hM.le
      _ = ε / 2 := mul_div_cancel₀ _ hM.ne'

/-- The Cauchy product on restricted double series. -/
noncomputable def bidiscProduct (f g : Coefficients K) : Coefficients K :=
  ofCoefficients
    (fun p => PowerSeries.coeff p.1 (PowerSeries.coeff p.2 (toFormalSeries f * toFormalSeries g)))
    (fun _ h => finite_bad_product_coefficients f g h)

@[simp] theorem toFormalSeries_bidiscProduct (f g : Coefficients K) :
    toFormalSeries (bidiscProduct f g) = toFormalSeries f * toFormalSeries g := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  rw [coeff_coeff_toFormalSeries]
  rfl

theorem norm_bidiscProduct_le (f g : Coefficients K) :
    ‖bidiscProduct f g‖ ≤ ‖f‖ * ‖g‖ := by
  apply (norm_le_iff _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro ij
  change ‖PowerSeries.coeff ij.1 (PowerSeries.coeff ij.2
    (toFormalSeries f * toFormalSeries g))‖ ≤ _
  apply coeff_product_le
  intro v _ u _
  rw [norm_mul]
  exact mul_le_mul (coeff_norm_le f _) (coeff_norm_le g _) (norm_nonneg _) (norm_nonneg _)

/-- A constant coefficient family, supported at the origin. -/
noncomputable def constantCoefficients (a : K) : Coefficients K :=
  ofFiniteSupport (Finsupp.single (0,0) a)

omit [IsUltrametricDist K] in
@[simp] theorem toFormalSeries_constantCoefficients (a : K) :
    toFormalSeries (constantCoefficients a) = PowerSeries.C (PowerSeries.C a) := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  rw [coeff_coeff_toFormalSeries, PowerSeries.coeff_C]
  change Finsupp.single (0,0) a (i,j) = _
  by_cases hj : j = 0
  · subst j
    rw [if_pos rfl, PowerSeries.coeff_C, Finsupp.single_apply]
    by_cases hi : i = 0 <;> simp [hi, eq_comm]
  · rw [if_neg hj, map_zero, Finsupp.single_apply]
    have hneq : (0,0) ≠ (i,j) := fun h => hj (congrArg Prod.snd h).symm
    rw [if_neg hneq]

/-- The restricted series as a subalgebra of the iterated formal series ring. -/
noncomputable def restrictedBidisc :
    Subalgebra K (PowerSeries (PowerSeries K)) where
  carrier := Set.range toFormalSeries
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨bidiscProduct f g,toFormalSeries_bidiscProduct f g⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,toFormalSeries_add f g⟩
  algebraMap_mem' := by
    intro a
    exact ⟨constantCoefficients a, by
      rw [toFormalSeries_constantCoefficients, PowerSeries.algebraMap_apply,
        PowerSeries.algebraMap_apply]
      rfl⟩

omit [IsUltrametricDist K] in
theorem norm_eq_coefficient_sup (f : Coefficients K) : ‖f‖ = ⨆ i, ‖f i‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
  rfl

omit [IsUltrametricDist K] in
theorem norm_constantCoefficients (a : K) : ‖constantCoefficients a‖ = ‖a‖ := by
  apply le_antisymm
  · apply (norm_le_iff _ (norm_nonneg a)).mpr
    intro i
    change ‖Finsupp.single (0,0) a i‖ ≤ ‖a‖
    rw [Finsupp.single_apply]
    split_ifs <;> simp [norm_nonneg a]
  · simpa [constantCoefficients, ofFiniteSupport_apply] using
      coeff_norm_le (constantCoefficients a) (0,0)


/-- Completeness, polynomial density and continuity of the actual Cauchy product
for the bivariate Tate algebra in its coefficient model. -/
theorem bidisc_complete_dense_and_submultiplicative [CompleteSpace K] :
    CompleteSpace (Coefficients K) ∧
      DenseRange (ofFiniteSupport : (Index →₀ K) → Coefficients K) ∧
      ∀ f g : Coefficients K, ‖bidiscProduct f g‖ ≤ ‖f‖ * ‖g‖ :=
  ⟨inferInstance,dense_finite_coefficients,norm_bidiscProduct_le⟩

/-- The actual coefficientwise subalgebra, with the Gauss norm supplied below. -/
abbrev Bidisc (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  ↥(restrictedBidisc (K := K))

/-- A null coefficient family, viewed as an element of the restricted subalgebra. -/
noncomputable def toBidisc (f : Coefficients K) : Bidisc K :=
  ⟨toFormalSeries f, ⟨f, rfl⟩⟩

theorem toBidisc_bijective : Function.Bijective (toBidisc : Coefficients K → Bidisc K) := by
  constructor
  · intro f g h
    exact toFormalSeries_injective (congrArg Subtype.val h)
  · rintro ⟨x, f, rfl⟩
    exact ⟨f, rfl⟩

@[simp] theorem toBidisc_product (f g : Coefficients K) :
    toBidisc (bidiscProduct f g) = toBidisc f * toBidisc g :=
  Subtype.ext (toFormalSeries_bidiscProduct f g)

@[simp] theorem toBidisc_constant (c : K) :
    toBidisc (constantCoefficients c) = algebraMap K (Bidisc K) c := by
  apply Subtype.ext
  change toFormalSeries (constantCoefficients c) = algebraMap K (PowerSeries (PowerSeries K)) c
  rw [toFormalSeries_constantCoefficients, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
  rfl

/-- Passage between coefficient families and the analytic subalgebra is linear. -/
noncomputable def toBidiscLinear : Coefficients K ≃ₗ[K] Bidisc K :=
  LinearEquiv.ofBijective
    { toFun := toBidisc
      map_add' := fun f g => by
        apply Subtype.ext
        change toFormalSeries (f + g) = toFormalSeries f + toFormalSeries g
        exact toFormalSeries_add f g
      map_smul' := fun c f => by
        apply Subtype.ext
        rw [Algebra.smul_def]
        change toFormalSeries (c • f) =
          algebraMap K (PowerSeries (PowerSeries K)) c * toFormalSeries f
        rw [toFormalSeries_smul, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
        rfl }
    toBidisc_bijective

@[simp] theorem toBidiscLinear_apply (f : Coefficients K) : toBidiscLinear f = toBidisc f :=
  rfl

@[simp] theorem toBidiscLinear_symm_apply (f : Coefficients K) :
    toBidiscLinear.symm (toBidisc f) = f :=
  toBidiscLinear.symm_apply_apply f

noncomputable instance : NormedCommRing (Bidisc K) where
  toCommRing := inferInstance
  toMetricSpace := MetricSpace.induced toBidiscLinear.symm toBidiscLinear.symm.injective inferInstance
  norm f := ‖toBidiscLinear.symm f‖
  dist_eq f g := by
    change dist (toBidiscLinear.symm f) (toBidiscLinear.symm g) = ‖toBidiscLinear.symm (-f + g)‖
    rw [map_add, map_neg, dist_eq_norm_neg_add]
  norm_mul_le f g := by
    obtain ⟨f, rfl⟩ := toBidisc_bijective.surjective f
    obtain ⟨g, rfl⟩ := toBidisc_bijective.surjective g
    change ‖toBidiscLinear.symm (toBidisc f * toBidisc g)‖ ≤
      ‖toBidiscLinear.symm (toBidisc f)‖ * ‖toBidiscLinear.symm (toBidisc g)‖
    rw [← toBidisc_product, toBidiscLinear_symm_apply, toBidiscLinear_symm_apply,
      toBidiscLinear_symm_apply]
    exact norm_bidiscProduct_le f g

noncomputable instance : NormedAlgebra K (Bidisc K) where
  toAlgebra := inferInstance
  norm_smul_le c f := by
    change ‖toBidiscLinear.symm (c • f)‖ ≤ ‖c‖ * ‖toBidiscLinear.symm f‖
    rw [map_smul, norm_smul]

@[simp] theorem norm_toBidisc (f : Coefficients K) : ‖toBidisc f‖ = ‖f‖ := by
  change ‖toBidiscLinear.symm (toBidisc f)‖ = ‖f‖
  rw [toBidiscLinear_symm_apply]

instance : NormOneClass (Bidisc K) where
  norm_one := by
    rw [← map_one (algebraMap K (Bidisc K)), ← toBidisc_constant, norm_toBidisc,
      norm_constantCoefficients, norm_one]

theorem isometry_toBidiscLinear_symm : Isometry (toBidiscLinear (K := K)).symm :=
  Isometry.of_dist_eq (fun _ _ => rfl)

instance [CompleteSpace K] : CompleteSpace (Bidisc K) :=
  ((IsometryEquiv.mk (toBidiscLinear (K := K)).symm.toEquiv
    isometry_toBidiscLinear_symm).completeSpace_iff).mpr inferInstance

/--
Math Workspace anchor: #h-e9523f83d7520b40

The bivariate Tate algebra has precisely the coefficient sup norm, including
the ultrametric triangle law, and the bivariate polynomials are dense.
-/
theorem bidisc_gauss_norm_and_density [CompleteSpace K] :
    CompleteSpace (Bidisc K) ∧
      (∀ f : Coefficients K, ‖toBidisc f‖ = ⨆ i, ‖f i‖) ∧
      (∀ f g : Bidisc K, ‖f + g‖ ≤ max ‖f‖ ‖g‖) ∧
      (∀ f g : Bidisc K, ‖f * g‖ ≤ ‖f‖ * ‖g‖) ∧
      DenseRange (fun p : Index →₀ K => toBidisc (ofFiniteSupport p)) := by
  refine ⟨inferInstance, fun f => (norm_toBidisc f).trans (norm_eq_coefficient_sup f),
    ?_, norm_mul_le, ?_⟩
  · intro f g
    change ‖toBidiscLinear.symm (f + g)‖ ≤ max ‖toBidiscLinear.symm f‖ ‖toBidiscLinear.symm g‖
    rw [map_add]
    exact norm_add_bound _ _
  · intro x
    obtain ⟨f, rfl⟩ := toBidisc_bijective.surjective x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
      Metric.mem_closure_iff.mp (dense_finite_coefficients f) ε hε
    refine ⟨toBidisc (ofFiniteSupport p), ⟨p, rfl⟩, ?_⟩
    rw [← (isometry_toBidiscLinear_symm (K := K)).dist_eq,
      toBidiscLinear_symm_apply, toBidiscLinear_symm_apply]
    exact hp

end MathLibrary.NonarchimedeanGeometry.Annulus
