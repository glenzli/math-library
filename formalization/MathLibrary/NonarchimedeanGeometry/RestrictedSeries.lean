import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Abel

/-!
# Restricted power series as null coefficient families

We use the sup-norm space of null sequences for the analytic structure and
formal power series for the coefficient algebra.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry

universe u

variable {K : Type u} [NormedField K]

/-- The coefficient space of restricted series, with the supremum norm. -/
abbrev RestrictedCoefficients (K : Type u) [TopologicalSpace K] [Zero K] :=
  ZeroAtInftyContinuousMap ℕ K

namespace RestrictedCoefficients

private theorem cocompact_nat : cocompact ℕ = atTop :=
  (Filter.cocompact_eq_cofinite ℕ).trans Nat.cofinite_eq_atTop

theorem tendsto_zero (f : RestrictedCoefficients K) :
    Tendsto (fun n => f n) atTop (𝓝 0) := by
  have h := f.zero_at_infty'
  change Tendsto (fun n => f n) (cocompact ℕ) (𝓝 0) at h
  rwa [cocompact_nat] at h

/-- Regard a restricted coefficient family as a formal power series. -/
def toPowerSeries (f : RestrictedCoefficients K) : PowerSeries K :=
  PowerSeries.mk (fun n => f n)

@[simp] theorem coeff_toPowerSeries (f : RestrictedCoefficients K) (n : ℕ) :
    PowerSeries.coeff n (f.toPowerSeries) = f n :=
  PowerSeries.coeff_mk n _

/-- A power series whose coefficients tend to zero gives a point in the sup-norm space. -/
noncomputable def ofPowerSeries (f : PowerSeries K)
    (h : Tendsto (fun n => PowerSeries.coeff n f) atTop (𝓝 0)) : RestrictedCoefficients K :=
  ⟨⟨fun n => PowerSeries.coeff n f, continuous_of_discreteTopology⟩, by
    change Tendsto (fun n => PowerSeries.coeff n f) (cocompact ℕ) (𝓝 0)
    rwa [cocompact_nat]⟩

@[simp] theorem ofPowerSeries_apply (f : PowerSeries K)
    (h : Tendsto (fun n => PowerSeries.coeff n f) atTop (𝓝 0)) (n : ℕ) :
    ofPowerSeries f h n = PowerSeries.coeff n f := rfl

@[simp] theorem toPowerSeries_ofPowerSeries (f : PowerSeries K)
    (h : Tendsto (fun n => PowerSeries.coeff n f) atTop (𝓝 0)) :
    (ofPowerSeries f h).toPowerSeries = f := by
  ext n
  simp

theorem toPowerSeries_injective : Function.Injective (toPowerSeries : RestrictedCoefficients K → _) := by
  intro f g h
  ext n
  simpa using congrArg (PowerSeries.coeff n) h

theorem mem_range_toPowerSeries_iff (f : PowerSeries K) :
    f ∈ Set.range (toPowerSeries : RestrictedCoefficients K → _) ↔
      Tendsto (fun n => PowerSeries.coeff n f) atTop (𝓝 0) := by
  constructor
  · rintro ⟨g, rfl⟩
    simpa using g.tendsto_zero
  · intro h
    exact ⟨ofPowerSeries f h, toPowerSeries_ofPowerSeries f h⟩

/-- View the finite coefficient support of a polynomial in the sup-norm space. -/
noncomputable def ofPolynomial (p : Polynomial K) : RestrictedCoefficients K :=
  ofPowerSeries (p : PowerSeries K) (by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    refine ⟨p.natDegree + 1, fun n hn => ?_⟩
    have hdegree : p.natDegree < n := lt_of_lt_of_le (Nat.lt_succ_self _) hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hdegree, dist_self]
    exact hε)

@[simp] theorem ofPolynomial_apply (p : Polynomial K) (n : ℕ) :
    ofPolynomial p n = p.coeff n :=
  Polynomial.coeff_coe p n

theorem norm_le_iff (f : RestrictedCoefficients K) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ n, ‖f n‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_le hC

/-- The sup norm on the coefficient model is the radius-one Gauss norm. -/
theorem norm_eq_gauss_norm (f : RestrictedCoefficients K) :
    ‖f‖ =
      PowerSeries.gaussNorm (IsAbsoluteValue.toAbsoluteValue (fun z : K => ‖z‖))
        1 f.toPowerSeries := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
  simp [PowerSeries.gaussNorm, IsAbsoluteValue.toAbsoluteValue]

/-- A polynomial truncation at degree at most n. -/
noncomputable def truncPolynomial (f : RestrictedCoefficients K) (n : ℕ) : Polynomial K :=
  f.toPowerSeries.trunc (n + 1)

/-- Math Workspace anchor: h-c809a400078fe61f — convergence of polynomial truncations. -/
theorem tendsto_polynomial_truncations (f : RestrictedCoefficients K) :
    Tendsto (fun n => ofPolynomial (truncPolynomial f n)) atTop (𝓝 f) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((norm_le_iff _ (half_pos hε).le).2 ?_) (half_lt_self hε)
  intro n
  change ‖ofPolynomial (truncPolynomial f m) n - f n‖ ≤ ε / 2
  rw [ofPolynomial_apply, truncPolynomial, PowerSeries.coeff_trunc]
  split_ifs with hn
  · simp [norm_zero, (half_pos hε).le]
  · have hn' : N ≤ n := by omega
    simp only [zero_sub, norm_neg]
    exact (by simpa [dist_zero_right] using (hN n hn').le)

theorem dense_polynomial_coefficients : DenseRange (ofPolynomial : Polynomial K → _) := by
  intro f
  exact mem_closure_of_tendsto (tendsto_polynomial_truncations f)
    (Filter.Eventually.of_forall (fun n => ⟨truncPolynomial f n, rfl⟩))


/-- Math Workspace anchor: h-c809a400078fe61f — completeness and polynomial density
in the supremum metric on null coefficient families. -/
theorem complete_and_dense [CompleteSpace K] :
    CompleteSpace (RestrictedCoefficients K) ∧
      DenseRange (ofPolynomial : Polynomial K → RestrictedCoefficients K) :=
  ⟨inferInstance, dense_polynomial_coefficients⟩

@[simp] theorem toPowerSeries_ofPolynomial (p : Polynomial K) :
    (ofPolynomial p).toPowerSeries = (p : PowerSeries K) :=
  toPowerSeries_ofPowerSeries _ _

@[simp] theorem toPowerSeries_add (f g : RestrictedCoefficients K) :
    (f + g).toPowerSeries = f.toPowerSeries + g.toPowerSeries := by
  ext n
  simp

@[simp] theorem toPowerSeries_sub (f g : RestrictedCoefficients K) :
    (f - g).toPowerSeries = f.toPowerSeries - g.toPowerSeries := by
  ext n
  simp

theorem norm_apply_le_norm (f : RestrictedCoefficients K) (n : ℕ) :
    ‖f n‖ ≤ ‖f‖ :=
  (norm_le_iff f (norm_nonneg f)).mp le_rfl n

private theorem norm_ofPolynomial_gauss (p : Polynomial K) :
    ‖ofPolynomial p‖ =
      Polynomial.gaussNorm (IsAbsoluteValue.toAbsoluteValue (fun z : K => ‖z‖)) 1 p := by
  rw [norm_eq_gauss_norm, toPowerSeries_ofPolynomial]
  exact Polynomial.gaussNorm_coe_powerSeries _ p zero_le_one

variable [IsUltrametricDist K]

private theorem coeff_mul_le_of_term_le (f g : PowerSeries K) (n : ℕ) {C : ℝ}
    (h : ∀ i ∈ Finset.antidiagonal n,
      ‖PowerSeries.coeff i.1 f * PowerSeries.coeff i.2 g‖ ≤ C) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ C := by
  rw [PowerSeries.coeff_mul]
  have hn : (Finset.antidiagonal n).Nonempty :=
    ⟨(0, n), Finset.mem_antidiagonal.mpr (Nat.zero_add n)⟩
  exact (IsUltrametricDist.isNonarchimedean_norm.apply_sum_le_sup_of_isNonarchimedean hn).trans
    (Finset.sup'_le hn _ h)

private theorem null_coefficients_mul (f g : RestrictedCoefficients K) :
    Tendsto (fun n => PowerSeries.coeff n (f.toPowerSeries * g.toPowerSeries))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M := max 1 (max ‖f‖ ‖g‖)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hfM (n : ℕ) : ‖f n‖ ≤ M :=
    (norm_apply_le_norm f n).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hgM (n : ℕ) : ‖g n‖ ≤ M :=
    (norm_apply_le_norm g n).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hthreshold : 0 < (ε / 2) / M := div_pos (half_pos hε) hM
  obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp f.tendsto_zero _ hthreshold
  obtain ⟨Ng, hNg⟩ := Metric.tendsto_atTop.mp g.tendsto_zero _ hthreshold
  refine ⟨Nf + Ng, ?_⟩
  intro n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt (coeff_mul_le_of_term_le _ _ n ?_) (half_lt_self hε)
  intro ij hij
  rw [norm_mul, coeff_toPowerSeries, coeff_toPowerSeries]
  have hs : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  by_cases hi : Nf ≤ ij.1
  · have ht : ‖f ij.1‖ < (ε / 2) / M := by simpa using hNf _ hi
    calc
      ‖f ij.1‖ * ‖g ij.2‖ ≤ ((ε / 2) / M) * M :=
        mul_le_mul ht.le (hgM _) (norm_nonneg _) hthreshold.le
      _ = ε / 2 := div_mul_cancel₀ _ hM.ne'
  · have hj : Ng ≤ ij.2 := by omega
    have ht : ‖g ij.2‖ < (ε / 2) / M := by simpa using hNg _ hj
    calc
      ‖f ij.1‖ * ‖g ij.2‖ ≤ M * ((ε / 2) / M) :=
        mul_le_mul (hfM _) ht.le (norm_nonneg _) hM.le
      _ = ε / 2 := mul_div_cancel₀ _ hM.ne'

/-- The Cauchy product of two restricted power series. -/
noncomputable def cauchyProduct (f g : RestrictedCoefficients K) : RestrictedCoefficients K :=
  ofPowerSeries (f.toPowerSeries * g.toPowerSeries) (null_coefficients_mul f g)

@[simp] theorem toPowerSeries_cauchyProduct (f g : RestrictedCoefficients K) :
    (cauchyProduct f g).toPowerSeries = f.toPowerSeries * g.toPowerSeries :=
  toPowerSeries_ofPowerSeries _ _

theorem norm_cauchyProduct_le (f g : RestrictedCoefficients K) :
    ‖cauchyProduct f g‖ ≤ ‖f‖ * ‖g‖ := by
  apply (norm_le_iff _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro n
  change ‖PowerSeries.coeff n (f.toPowerSeries * g.toPowerSeries)‖ ≤ _
  apply coeff_mul_le_of_term_le
  intro ij _
  rw [norm_mul, coeff_toPowerSeries, coeff_toPowerSeries]
  exact mul_le_mul (norm_apply_le_norm f _) (norm_apply_le_norm g _) (norm_nonneg _) (norm_nonneg _)

theorem cauchyProduct_ofPolynomial (p q : Polynomial K) :
    cauchyProduct (ofPolynomial p) (ofPolynomial q) = ofPolynomial (p * q) := by
  apply toPowerSeries_injective
  simp

private theorem cauchyProduct_sub (f g u v : RestrictedCoefficients K) :
    cauchyProduct f g - cauchyProduct u v =
      cauchyProduct (f - u) g + cauchyProduct u (g - v) := by
  apply toPowerSeries_injective
  simp only [toPowerSeries_add, toPowerSeries_sub, toPowerSeries_cauchyProduct, sub_mul, mul_sub]
  abel

theorem tendsto_cauchyProduct {ι : Type*} {l : Filter ι} {u v : ι → RestrictedCoefficients K}
    {f g : RestrictedCoefficients K} (hu : Tendsto u l (𝓝 f)) (hv : Tendsto v l (𝓝 g)) :
    Tendsto (fun i => cauchyProduct (u i) (v i)) l (𝓝 (cauchyProduct f g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu0 := tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hv0 := tendsto_iff_norm_sub_tendsto_zero.mp hv
  refine squeeze_zero
    (g := fun i => ‖u i - f‖ * ‖v i‖ + ‖f‖ * ‖v i - g‖)
    (fun _ => norm_nonneg _) ?_ ?_
  · intro i
    rw [cauchyProduct_sub]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_cauchyProduct_le _ _) (norm_cauchyProduct_le _ _))
  · simpa only [zero_mul, mul_zero, add_zero] using
      (hu0.mul hv.norm).add ((tendsto_const_nhds : Tendsto (fun _ : ι => ‖f‖) l (𝓝 ‖f‖)).mul hv0)

private theorem norm_cauchyProduct_polynomial (p q : Polynomial K) :
    ‖cauchyProduct (ofPolynomial p) (ofPolynomial q)‖ =
      ‖ofPolynomial p‖ * ‖ofPolynomial q‖ := by
  rw [cauchyProduct_ofPolynomial, norm_ofPolynomial_gauss, norm_ofPolynomial_gauss,
    norm_ofPolynomial_gauss]
  exact Polynomial.gaussNorm_mul IsUltrametricDist.isNonarchimedean_norm zero_lt_one p q

/-- Math Workspace anchor: h-b91fa390002c382b — multiplicativity of the Gauss
norm for the Cauchy product, extending the Mathlib polynomial Gauss lemma. -/
theorem norm_cauchyProduct (f g : RestrictedCoefficients K) :
    ‖cauchyProduct f g‖ = ‖f‖ * ‖g‖ := by
  have hf := tendsto_polynomial_truncations f
  have hg := tendsto_polynomial_truncations g
  have h1 := (tendsto_cauchyProduct hf hg).norm
  have h2 := hf.norm.mul hg.norm
  have agree : (fun n => ‖cauchyProduct (ofPolynomial (truncPolynomial f n))
      (ofPolynomial (truncPolynomial g n))‖) =
      (fun n => ‖ofPolynomial (truncPolynomial f n)‖ * ‖ofPolynomial (truncPolynomial g n)‖) :=
    funext (fun n => norm_cauchyProduct_polynomial (truncPolynomial f n) (truncPolynomial g n))
  rw [agree] at h1
  exact tendsto_nhds_unique h1 h2


end RestrictedCoefficients

end MathLibrary.NonarchimedeanGeometry

