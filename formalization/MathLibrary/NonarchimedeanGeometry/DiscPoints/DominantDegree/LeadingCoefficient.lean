import MathLibrary.NonarchimedeanGeometry.DiscPoints.RadialDisc
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The last Gauss-maximal coefficient of a restricted series

The last index attaining the Gauss norm is additive under the Cauchy product.
At the sum of the two indices there is exactly one term of maximal norm.
-/

open Filter
open scoped Topology
open MathLibrary.NonarchimedeanGeometry.Annulus

namespace MathLibrary.NonarchimedeanGeometry.DiscPoints

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- The coefficient at this index attains the Gauss norm, with strict inequality afterwards. -/
def IsLastMaximum (f : RestrictedCoefficients K) (n : ℕ) : Prop :=
  ‖f n‖ = ‖f‖ ∧ ∀ m > n, ‖f m‖ < ‖f‖

private theorem eventually_norm_lt (f : RestrictedCoefficients K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖f n‖ < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero ε hε
  exact ⟨N, fun n hn => by simpa only [dist_zero_right] using hN n hn⟩

private theorem exists_lastMaximum {f : RestrictedCoefficients K} (hf : f ≠ 0) :
    ∃ n : ℕ, IsLastMaximum f n := by
  classical
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨N, hN⟩ := eventually_norm_lt f (half_pos hpos)
  let terms := Finset.range (N + 1)
  have hn : terms.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  obtain ⟨i, hi, hmax⟩ := terms.exists_max_image (fun k => ‖f k‖) hn
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hieq : ‖f i‖ = ‖f‖ := by
    apply le_antisymm (f.norm_apply_le_norm i)
    by_contra hnle
    have hi_lt := lt_of_not_ge hnle
    let bound := max ‖f i‖ (‖f‖ / 2)
    have hbound : bound < ‖f‖ := max_lt hi_lt (half_lt_self hpos)
    have hall (m : ℕ) : ‖f m‖ ≤ bound := by
      by_cases hm : m ≤ N
      · exact (hmax m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)
      · exact (hN m (Nat.le_of_lt (Nat.lt_of_not_ge hm))).le.trans (le_max_right _ _)
    exact (not_le_of_gt hbound) ((f.norm_le_iff ((norm_nonneg _).trans (le_max_left _ _))).2 hall)
  let P : ℕ → Prop := fun k => ‖f k‖ = ‖f‖
  let n := Nat.findGreatest P N
  have hn_max : P n := Nat.findGreatest_spec (P := P) hiN hieq
  refine ⟨n, hn_max, fun m hm => ?_⟩
  by_cases hmn : m ≤ N
  · refine lt_of_le_of_ne (f.norm_apply_le_norm m) ?_
    intro heq
    exact (not_le_of_gt hm) (Nat.le_findGreatest (P := P) hmn heq)
  · exact (hN m (Nat.le_of_lt (Nat.lt_of_not_ge hmn))).trans (half_lt_self hpos)

private theorem IsLastMaximum.unique {f : RestrictedCoefficients K} {m n : ℕ}
    (hm : IsLastMaximum f m) (hn : IsLastMaximum f n) : m = n := by
  apply le_antisymm
  · by_contra h
    exact (ne_of_lt (hn.2 m (Nat.lt_of_not_ge h))) hm.1
  · by_contra h
    exact (ne_of_lt (hm.2 n (Nat.lt_of_not_ge h))) hn.1

/-- The largest index of a coefficient attaining the Gauss norm of a nonzero series. -/
noncomputable def lastMaximum (f : RestrictedCoefficients K) (hf : f ≠ 0) : ℕ :=
  Classical.choose (exists_lastMaximum hf)

theorem lastMaximum_spec (f : RestrictedCoefficients K) (hf : f ≠ 0) :
    IsLastMaximum f (lastMaximum f hf) :=
  Classical.choose_spec (exists_lastMaximum hf)

variable [IsUltrametricDist K]

private theorem cauchyProduct_apply (f g : RestrictedCoefficients K) (n : ℕ) :
    f.cauchyProduct g n = ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 := by
  rw [← RestrictedCoefficients.coeff_toPowerSeries, RestrictedCoefficients.toPowerSeries_cauchyProduct,
    PowerSeries.coeff_mul]
  simp only [RestrictedCoefficients.coeff_toPowerSeries]

omit [IsUltrametricDist K] in
private theorem norm_term_lt {f g : RestrictedCoefficients K} (hf : f ≠ 0) (hg : g ≠ 0)
    {i j : ℕ} (hi : IsLastMaximum f i) (hj : IsLastMaximum g j) (ij : ℕ × ℕ)
    (hij : i < ij.1 ∨ j < ij.2) : ‖f ij.1 * g ij.2‖ < ‖f‖ * ‖g‖ := by
  rw [norm_mul]
  rcases hij with h | h
  · exact ((mul_le_mul_of_nonneg_left (g.norm_apply_le_norm ij.2) (norm_nonneg _))).trans_lt
      (mul_lt_mul_of_pos_right (hi.2 _ h) (norm_pos_iff.mpr hg))
  · exact ((mul_le_mul_of_nonneg_right (f.norm_apply_le_norm ij.1) (norm_nonneg _))).trans_lt
      (mul_lt_mul_of_pos_left (hj.2 _ h) (norm_pos_iff.mpr hf))

private theorem isLastMaximum_cauchyProduct {f g : RestrictedCoefficients K} (hf : f ≠ 0) (hg : g ≠ 0)
    {i j : ℕ} (hi : IsLastMaximum f i) (hj : IsLastMaximum g j) :
    IsLastMaximum (f.cauchyProduct g) (i + j) := by
  have pair_gt (p : ℕ × ℕ) (hp : p.1 + p.2 = i + j) (hne : p ≠ (i, j)) :
      i < p.1 ∨ j < p.2 := by
    rcases p with ⟨k, l⟩
    change k + l = i + j at hp
    change i < k ∨ j < l
    by_contra h
    have hki : k = i := by omega
    have hlj : l = j := by omega
    exact hne (Prod.ext hki hlj)
  have hmax : ‖f i * g j‖ = ‖f‖ * ‖g‖ := by rw [norm_mul, hi.1, hj.1]
  constructor
  · rw [RestrictedCoefficients.norm_cauchyProduct, cauchyProduct_apply, ← hmax]
    let normK : AddGroupSeminorm K := normAddGroupSeminorm K
    have hnonarch : IsNonarchimedean (normK : K → ℝ) := IsUltrametricDist.isNonarchimedean_norm
    exact hnonarch.apply_sum_eq_of_lt (k := (i, j)) (Finset.mem_antidiagonal.mpr rfl)
      (fun p hp hne => by
        change ‖f p.1 * g p.2‖ < ‖f i * g j‖
        rw [hmax]
        exact norm_term_lt hf hg hi hj p (pair_gt p (Finset.mem_antidiagonal.mp hp) hne))
  · intro n hn
    rw [RestrictedCoefficients.norm_cauchyProduct, cauchyProduct_apply]
    have hnonempty : (Finset.antidiagonal n).Nonempty := ⟨(0, n), Finset.mem_antidiagonal.mpr (zero_add n)⟩
    refine (IsUltrametricDist.isNonarchimedean_norm.apply_sum_le_sup_of_isNonarchimedean hnonempty).trans_lt ?_
    apply (Finset.sup'_lt_iff hnonempty).2
    intro p hp
    have hsum := Finset.mem_antidiagonal.mp hp
    exact norm_term_lt hf hg hi hj p (by omega)

/--
Math Workspace anchor: #h-827b533fc5601a43

The last maximal degree of the Cauchy product is the sum of the last maximal
degrees of its two nonzero factors.
-/
theorem lastMaximum_cauchyProduct {f g : RestrictedCoefficients K} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ hfg : f.cauchyProduct g ≠ 0, lastMaximum (f.cauchyProduct g) hfg = lastMaximum f hf + lastMaximum g hg := by
  have hpos : 0 < ‖f.cauchyProduct g‖ := by
    rw [RestrictedCoefficients.norm_cauchyProduct]
    exact mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hg)
  refine ⟨norm_pos_iff.mp hpos, ?_⟩
  exact (lastMaximum_spec _ _).unique
    (isLastMaximum_cauchyProduct hf hg (lastMaximum_spec f hf) (lastMaximum_spec g hg))

/-- The supremum of the absolute values of the positive-degree coefficients. -/
noncomputable def positiveTailNorm (f : RestrictedCoefficients K) : ℝ :=
  ⨆ n : ℕ, ‖f (n + 1)‖

omit [IsUltrametricDist K] in
private theorem coeff_succ_le_tailNorm (f : RestrictedCoefficients K) (n : ℕ) :
    ‖f (n + 1)‖ ≤ positiveTailNorm f :=
  le_ciSup ⟨‖f‖, Set.forall_mem_range.mpr (fun k => f.norm_apply_le_norm (k + 1))⟩ n

omit [IsUltrametricDist K] in
private theorem positiveTailNorm_nonneg (f : RestrictedCoefficients K) : 0 ≤ positiveTailNorm f :=
  (norm_nonneg _).trans (coeff_succ_le_tailNorm f 0)

omit [IsUltrametricDist K] in
private theorem positiveTailNorm_lt_constant {f : RestrictedCoefficients K} (hf : f ≠ 0)
    (hmax : IsLastMaximum f 0) : positiveTailNorm f < ‖f 0‖ := by
  have hpos : 0 < ‖f 0‖ := hmax.1.symm ▸ norm_pos_iff.mpr hf
  obtain ⟨N, hN⟩ := eventually_norm_lt f (half_pos hpos)
  let s := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let headNorm := s.sup' hs (fun n => ‖f (n + 1)‖)
  have hhead : headNorm < ‖f 0‖ :=
    (Finset.sup'_lt_iff hs).2 (fun n _ => (hmax.2 (n + 1) (Nat.zero_lt_succ n)).trans_eq hmax.1.symm)
  have hbound : positiveTailNorm f ≤ max headNorm (‖f 0‖ / 2) := by
    apply ciSup_le
    intro n
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun n => ‖f (n + 1)‖) (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
    · exact ((hN (n + 1) (by omega)).le).trans (le_max_right _ _)
  exact hbound.trans_lt (max_lt hhead (half_lt_self hpos))

private theorem discOfCoefficients_product (f g : RestrictedCoefficients K) :
    discOfCoefficients (f.cauchyProduct g) = discOfCoefficients f * discOfCoefficients g := by
  apply Subtype.ext
  apply Subtype.ext
  change toFormalSeries (firstAxisCoefficients (f.cauchyProduct g)) =
    toFormalSeries (firstAxisCoefficients f) * toFormalSeries (firstAxisCoefficients g)
  simp only [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_cauchyProduct, map_mul]

private theorem norm_ofPolynomial_one :
    ‖RestrictedCoefficients.ofPolynomial (1 : Polynomial K)‖ = 1 := by
  rw [← norm_discOfCoefficients]
  change ‖(discPolynomial (1 : Polynomial K))‖ = 1
  rw [map_one, norm_one]

private theorem isLastMaximum_one :
    IsLastMaximum (RestrictedCoefficients.ofPolynomial (1 : Polynomial K)) 0 := by
  constructor
  · rw [norm_ofPolynomial_one, RestrictedCoefficients.ofPolynomial_apply, Polynomial.coeff_one_zero, norm_one]
  · intro n hn
    simp [norm_ofPolynomial_one, Polynomial.coeff_one, Nat.ne_of_gt hn]

private theorem unit_positiveTailNorm_lt (f : RestrictedCoefficients K)
    (hunit : IsUnit (discOfCoefficients f)) : positiveTailNorm f < ‖f 0‖ := by
  obtain ⟨z, hz⟩ := hunit.exists_right_inv
  obtain ⟨g, rfl⟩ := discOfCoefficients_surjective z
  have hnonzero (p : RestrictedCoefficients K) (he : p = 0) : discOfCoefficients p = 0 := by
    apply norm_eq_zero.mp
    rw [norm_discOfCoefficients, he, norm_zero]
  have hf : f ≠ 0 := by
    intro h
    rw [hnonzero f h, zero_mul] at hz
    exact zero_ne_one hz
  have hg : g ≠ 0 := by
    intro h
    rw [hnonzero g h, mul_zero] at hz
    exact zero_ne_one hz
  have hfg : f.cauchyProduct g = RestrictedCoefficients.ofPolynomial (1 : Polynomial K) := by
    apply isometry_discOfCoefficients.injective
    rw [discOfCoefficients_product, hz]
    exact (map_one (discPolynomial (K := K))).symm
  have hp := isLastMaximum_cauchyProduct hf hg (lastMaximum_spec f hf) (lastMaximum_spec g hg)
  rw [hfg] at hp
  have hsum := hp.unique isLastMaximum_one
  have hf0 : lastMaximum f hf = 0 := Nat.eq_zero_of_add_eq_zero_right hsum
  have spec := lastMaximum_spec f hf
  rw [hf0] at spec
  exact positiveTailNorm_lt_constant hf spec

variable [CompleteSpace K]

private noncomputable def normalizedPerturbation (f : RestrictedCoefficients K) : RestrictedCoefficients K :=
  RestrictedCoefficients.ofPolynomial (1 : Polynomial K) -
    (RestrictedCoefficients.ofPolynomial (Polynomial.C ((f 0)⁻¹))).cauchyProduct f

omit [CompleteSpace K] in
private theorem normalizedPerturbation_apply (f : RestrictedCoefficients K) (n : ℕ) :
    normalizedPerturbation f n = (if n = 0 then 1 else 0) - (f 0)⁻¹ * f n := by
  change (RestrictedCoefficients.ofPolynomial (1 : Polynomial K)) n -
    (RestrictedCoefficients.cauchyProduct (RestrictedCoefficients.ofPolynomial (Polynomial.C ((f 0)⁻¹))) f) n = _
  have hmul := RestrictedCoefficients.coeff_toPowerSeries
    ((RestrictedCoefficients.ofPolynomial (Polynomial.C ((f 0)⁻¹))).cauchyProduct f) n
  rw [RestrictedCoefficients.toPowerSeries_cauchyProduct, RestrictedCoefficients.toPowerSeries_ofPolynomial,
    Polynomial.coe_C, PowerSeries.coeff_C_mul, RestrictedCoefficients.coeff_toPowerSeries] at hmul
  rw [← hmul, RestrictedCoefficients.ofPolynomial_apply, Polynomial.coeff_one]

omit [CompleteSpace K] in
private theorem discOfCoefficients_normalizedPerturbation (f : RestrictedCoefficients K) :
    discOfCoefficients (normalizedPerturbation f) =
      1 - algebraMap K (DiscAlgebra K) ((f 0)⁻¹) * discOfCoefficients f := by
  rw [normalizedPerturbation, sub_eq_add_neg, discOfCoefficients_add, discOfCoefficients_neg,
    discOfCoefficients_product, ← sub_eq_add_neg]
  change discPolynomial (1 : Polynomial K) - discPolynomial (Polynomial.C ((f 0)⁻¹)) * discOfCoefficients f = _
  rw [map_one, show discPolynomial (Polynomial.C ((f 0)⁻¹)) = algebraMap K (DiscAlgebra K) ((f 0)⁻¹) from
    by simpa using AlgHom.commutes (discPolynomial (K := K)) ((f 0)⁻¹)]

private theorem unit_of_positiveTailNorm_lt (f : RestrictedCoefficients K)
    (h : positiveTailNorm f < ‖f 0‖) : IsUnit (discOfCoefficients f) := by
  have hc : 0 < ‖f 0‖ := (positiveTailNorm_nonneg f).trans_lt h
  have hc0 : f 0 ≠ 0 := norm_pos_iff.mp hc
  let q := normalizedPerturbation f
  have hnorm : ‖q‖ ≤ ‖f 0‖⁻¹ * positiveTailNorm f := by
    refine (q.norm_le_iff (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (positiveTailNorm_nonneg f))).2 ?_
    intro n
    rw [normalizedPerturbation_apply]
    cases n with
    | zero =>
      simp [inv_mul_cancel₀ hc0, mul_nonneg (inv_nonneg.mpr hc.le) (positiveTailNorm_nonneg f)]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n), zero_sub, norm_neg, norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_left (coeff_succ_le_tailNorm f n) (inv_nonneg.mpr hc.le)
  have hq : ‖discOfCoefficients q‖ < 1 := by
    rw [norm_discOfCoefficients]
    exact hnorm.trans_lt ((inv_mul_lt_one₀ hc).2 h)
  letI : HasSummableGeomSeries (DiscAlgebra K) :=
    ⟨fun z hz =>
      @Summable.of_norm_bounded ℕ (DiscAlgebra K) inferInstance instCompleteSpaceDiscAlgebra
        (fun n : ℕ => z ^ n) (fun n : ℕ => ‖z‖ ^ n)
        (summable_geometric_of_lt_one (norm_nonneg z) hz) (norm_pow_le z)⟩
  have hscaled := isUnit_one_sub_of_norm_lt_one hq
  change IsUnit (1 - discOfCoefficients (normalizedPerturbation f)) at hscaled
  rw [discOfCoefficients_normalizedPerturbation, sub_sub_cancel] at hscaled
  have hconstant : IsUnit (algebraMap K (DiscAlgebra K) (f 0)) :=
    ((isUnit_iff_ne_zero).2 hc0).map (algebraMap K (DiscAlgebra K))
  have hp := hconstant.mul hscaled
  rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul] at hp

/--
Math Workspace anchor: #h-827b533fc5601a43

A disc function is a unit exactly when its constant coefficient strictly
dominates the supremum of its positive-degree coefficients.
-/
theorem discOfCoefficients_isUnit_iff (f : RestrictedCoefficients K) :
    IsUnit (discOfCoefficients f) ↔ positiveTailNorm f < ‖f 0‖ :=
  ⟨unit_positiveTailNorm_lt f, unit_of_positiveTailNorm_lt f⟩

/--
Math Workspace anchor: #h-827b533fc5601a43

The linear polynomial T − a is invertible precisely when the root a is
outside the closed unit disc.
-/
theorem isUnit_discT_sub_C_iff (a : K) :
    IsUnit (discT - algebraMap K (DiscAlgebra K) a) ↔ 1 < ‖a‖ := by
  let f := RestrictedCoefficients.ofPolynomial (Polynomial.X - Polynomial.C a)
  have eq : discOfCoefficients f = discT - algebraMap K (DiscAlgebra K) a := by
    change discPolynomial (Polynomial.X - Polynomial.C a) = discT - algebraMap K (DiscAlgebra K) a
    rw [map_sub]
    congr 1
    simpa using AlgHom.commutes (discPolynomial (K := K)) a
  have h0 : ‖f 0‖ = ‖a‖ := by
    simp [f, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hs (n : ℕ) : f (n + 1) = if n = 0 then 1 else 0 := by
    simp [f, Polynomial.coeff_sub, Polynomial.coeff_X]
  have ht : positiveTailNorm f = 1 := by
    apply le_antisymm
    · apply ciSup_le
      intro n
      rw [hs]
      split <;> simp
    · have hle := coeff_succ_le_tailNorm f 0
      simpa [hs] using hle
  rw [← eq, discOfCoefficients_isUnit_iff, h0, ht]

end MathLibrary.NonarchimedeanGeometry.DiscPoints
