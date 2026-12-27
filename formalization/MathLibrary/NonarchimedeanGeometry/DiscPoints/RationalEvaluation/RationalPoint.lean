import MathLibrary.NonarchimedeanGeometry.DiscPoints.RadialDisc
import Mathlib.Algebra.Polynomial.Div

/-!
# Ground-field points of the closed disc

Evaluation on an ordinary closed disc gives a spectral point. Its zero at
the linear polynomial determines that point, and the evaluation coordinates
recover the ground-field topology.
-/

open Filter
open scoped Topology
open MathLibrary.NonarchimedeanGeometry.Annulus

namespace MathLibrary.NonarchimedeanGeometry.DiscPoints

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The closed unit ball of the ground field. -/
abbrev ClosedUnitDisc (K : Type u) [NormedField K] := {t : K // ‖t‖ ≤ 1}

private theorem norm_disc_evaluate_le {t : K} (ht : ‖t‖ ≤ 1) (f : DiscAlgebra K) :
    ‖disc_evaluate ht f‖ ≤ ‖f‖ := by
  change ‖bidiscEvaluation ht _ f.val‖ ≤ ‖f.val‖
  exact norm_bidiscEvaluation_le _ _ _

/-- Bounded multiplicative seminorm given by evaluation in the ground field. -/
noncomputable def rational_disc_point (t : ClosedUnitDisc K) : BerkovichPoint K (DiscAlgebra K) where
  seminorm :=
    { toFun := fun f => ‖disc_evaluate t.property f‖
      map_zero' := by rw [map_zero, norm_zero]
      map_one' := by rw [map_one, norm_one]
      add_le' := fun f g => by rw [map_add]; exact norm_add_le _ _
      neg' := fun f => by rw [map_neg, norm_neg]
      map_mul' := fun f g => by rw [map_mul, norm_mul] }
  isNonarchimedean := fun f g => by
    change ‖disc_evaluate t.property (f + g)‖ ≤ max ‖disc_evaluate t.property f‖ ‖disc_evaluate t.property g‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  extends_norm := fun c => by
    change ‖disc_evaluate t.property (algebraMap K (DiscAlgebra K) c)‖ = ‖c‖
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply]
  bounded := ⟨1, zero_lt_one, fun f => by simpa only [one_mul] using norm_disc_evaluate_le t.property f⟩

@[simp] theorem rational_disc_point_apply (t : ClosedUnitDisc K) (f : DiscAlgebra K) :
    rational_disc_point t f = ‖disc_evaluate t.property f‖ :=
  rfl

/-- The linear polynomial measures exactly the distance to its ground-field root. -/
theorem rational_disc_point_T_sub_C (t : ClosedUnitDisc K) (a : K) :
    rational_disc_point t (discT - algebraMap K (DiscAlgebra K) a) = ‖(t : K) - a‖ := by
  rw [rational_disc_point_apply, map_sub, disc_evaluate_T, AlgHom.commutes, Algebra.algebraMap_self_apply]

omit [CompleteSpace K] in
private theorem norm_discT_eq_one : ‖(discT (K := K))‖ = 1 := by
  have coord : (discT (K := K)).val = bidiscT := by
    apply Subtype.ext
    change toFormalSeries (firstAxisCoefficients (RestrictedCoefficients.ofPolynomial Polynomial.X)) = _
    rw [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_ofPolynomial,
      Polynomial.coe_X, coe_bidiscT]
  change ‖(discT (K := K)).val‖ = 1
  rw [coord]
  change ‖bidiscMonomial (1, 0) (1 : K)‖ = 1
  rw [norm_bidiscMonomial, norm_one]

omit [CompleteSpace K] in
private theorem value_nonneg (x : BerkovichPoint K (DiscAlgebra K)) (f : DiscAlgebra K) :
    0 ≤ x f :=
  apply_nonneg x.seminorm f

omit [CompleteSpace K] in
private theorem value_eq_of_sub_zero (x : BerkovichPoint K (DiscAlgebra K)) {f g : DiscAlgebra K}
    (h : x (f - g) = 0) : x f = x g := by
  have hneg : x (g - f) = 0 := by
    change x.seminorm (g - f) = 0
    rw [← neg_sub f g, map_neg_eq_map]
    exact h
  exact le_antisymm
    (by simpa only [sub_add_cancel, h, max_eq_right (value_nonneg x g)]
          using x.isNonarchimedean (f - g) g)
    (by simpa only [sub_add_cancel, hneg, max_eq_right (value_nonneg x f)]
          using x.isNonarchimedean (g - f) f)

omit [CompleteSpace K] in
private theorem discPolynomial_C (a : K) :
    discPolynomial (Polynomial.C a) = algebraMap K (DiscAlgebra K) a := by
  simpa using AlgHom.commutes (discPolynomial (K := K)) a

private theorem disc_evaluate_polynomial {a : K} (ha : ‖a‖ ≤ 1) (p : Polynomial K) :
    disc_evaluate ha (discPolynomial p) = p.eval a := by
  have h : (disc_evaluate (K := K) ha).comp (discPolynomial (K := K)) = Polynomial.aeval (R := K) a := by
    apply Polynomial.algHom_ext
    change disc_evaluate (K := K) ha (discT (K := K)) = (Polynomial.aeval (R := K) a) Polynomial.X
    rw [disc_evaluate_T, Polynomial.aeval_X]
  have hp : disc_evaluate ha (discPolynomial p) = (Polynomial.aeval (R := K) a) p :=
    DFunLike.congr_fun h p
  simpa only [Polynomial.aeval_def, Polynomial.eval, Algebra.algebraMap_self] using hp

omit [CompleteSpace K] in
private theorem continuous_disc_point_value (x : BerkovichPoint K (DiscAlgebra K)) :
    Continuous (fun f : DiscAlgebra K => x f) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := fun f : DiscAlgebra K => x f) (fun f g => by
    change dist (x f) (x g) ≤ 1 * dist f.val g.val
    rw [Real.dist_eq, dist_eq_norm, one_mul]
    exact x.abs_sub_apply_le_norm_sub f g)).continuous

/--
Math Workspace anchor: #h-5160c700cfc3394d

A spectral point vanishing at T − a is the evaluation point at a; in
particular, a is in the closed unit disc.
-/
theorem rational_disc_point_of_T_sub_C_zero (x : BerkovichPoint K (DiscAlgebra K)) (a : K)
    (h : x (discT - algebraMap K (DiscAlgebra K) a) = 0) :
    ∃ ha : ‖a‖ ≤ 1, x = rational_disc_point ⟨a, ha⟩ := by
  have ht := value_eq_of_sub_zero x h
  have ha : ‖a‖ ≤ 1 := by
    change x discT = x.seminorm (algebraMap K (DiscAlgebra K) a) at ht
    rw [x.extends_norm] at ht
    rw [← ht, ← norm_discT_eq_one (K := K)]
    exact x.apply_le_norm _
  refine ⟨ha, ?_⟩
  have hpoly (p : Polynomial K) : x (discPolynomial p) = rational_disc_point ⟨a, ha⟩ (discPolynomial p) := by
    have dvd := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
    obtain ⟨q, hq⟩ := dvd
    have hzero : x (discPolynomial p - algebraMap K (DiscAlgebra K) (p.eval a)) = 0 := by
      have hfactor := congrArg (discPolynomial (K := K)) hq
      simp only [map_sub, map_mul, discPolynomial_C] at hfactor
      change discPolynomial p - algebraMap K (DiscAlgebra K) (p.eval a) =
        (discT - algebraMap K (DiscAlgebra K) a) * discPolynomial q at hfactor
      rw [hfactor]
      change x.seminorm ((discT - algebraMap K (DiscAlgebra K) a) * discPolynomial q) = 0
      rw [map_mul, show x.seminorm (discT - algebraMap K (DiscAlgebra K) a) = 0 from h, zero_mul]
    have heq := value_eq_of_sub_zero x hzero
    change x (discPolynomial p) = x.seminorm (algebraMap K (DiscAlgebra K) (p.eval a)) at heq
    rw [x.extends_norm] at heq
    rwa [rational_disc_point_apply, disc_evaluate_polynomial]
  have hvalues := dense_discPolynomial.equalizer (continuous_disc_point_value x)
    (continuous_disc_point_value (rational_disc_point ⟨a, ha⟩)) (funext hpoly)
  generalize rational_disc_point (K := K) ⟨a, ha⟩ = y at hvalues ⊢
  cases x
  cases y
  rw [BerkovichPoint.mk.injEq]
  exact MulRingSeminorm.ext (congrFun hvalues)

omit [CompleteSpace K] in
private theorem norm_pow_sub_pow_le_of_unit {t s : K} (ht : ‖t‖ ≤ 1) (hs : ‖s‖ ≤ 1) (n : ℕ) :
    ‖t ^ n - s ^ n‖ ≤ ‖t - s‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : t ^ (n + 1) - s ^ (n + 1) = (t ^ n - s ^ n) * t + s ^ n * (t - s) := by
      rw [pow_succ, pow_succ]
      ring
    rw [hstep]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul, norm_mul, norm_pow]
    exact max_le
      ((mul_le_of_le_one_right (norm_nonneg _) ht).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg s) hs))

private theorem summable_disc_terms (t : ClosedUnitDisc K) (f : RestrictedCoefficients K) :
    Summable (fun n : ℕ => f n * (t : K) ^ n) := by
  let j : ℕ → Index := fun n => (n, 0)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have h := (summable_evaluationTerm t.property (by simp : ‖(0 : K)‖ ≤ 1)
    (firstAxisCoefficients f)).comp_injective hj
  simpa [j, Function.comp_def, evaluationTerm] using h

/--
Math Workspace anchor: #h-5160c700cfc3394d

The difference of evaluations is controlled by the Gauss norm and the
distance of the two ground-field coordinates.
-/
theorem norm_disc_evaluate_sub_le (t s : ClosedUnitDisc K) (f : DiscAlgebra K) :
    ‖disc_evaluate t.property f - disc_evaluate s.property f‖ ≤ ‖f‖ * ‖(t : K) - s‖ := by
  obtain ⟨g, rfl⟩ := discOfCoefficients_surjective f
  let terms (a : ClosedUnitDisc K) (n : ℕ) := g n * (a : K) ^ n
  let differences (n : ℕ) := terms t n - terms s n
  have hs (a : ClosedUnitDisc K) : Summable (terms a) := summable_disc_terms a g
  have bound (n : ℕ) : ‖differences n‖ ≤ ‖g‖ * ‖(t : K) - s‖ := by
    change ‖g n * (t : K) ^ n - g n * (s : K) ^ n‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (g.norm_apply_le_norm n)
      (norm_pow_sub_pow_le_of_unit t.property s.property n) (norm_nonneg _) (norm_nonneg _)
  rw [disc_evaluate_coefficients, disc_evaluate_coefficients, norm_discOfCoefficients]
  simp only [Algebra.algebraMap_self_apply]
  change ‖(∑' n, terms t n) - ∑' n, terms s n‖ ≤ _
  rw [← (hs t).tsum_sub (hs s)]
  have htend : Tendsto (fun I : Finset ℕ => ∑ n ∈ I, differences n) atTop
      (𝓝 (∑' n, differences n)) := ((hs t).sub (hs s)).hasSum
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp htend) (Eventually.of_forall ?_)
  intro I
  change ‖∑ n ∈ I, differences n‖ ≤ _
  by_cases hi : I.Nonempty
  · exact (IsUltrametricDist.isNonarchimedean_norm.apply_sum_le_sup_of_isNonarchimedean hi).trans
      (Finset.sup'_le hi _ (fun n _ => bound n))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hi, Finset.sum_empty, norm_zero]
    positivity

theorem continuous_rational_disc_point : Continuous (rational_disc_point (K := K)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  let F : ClosedUnitDisc K → K := fun t => disc_evaluate t.property f
  have h : LipschitzWith ⟨‖f‖, norm_nonneg _⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm]
    change ‖disc_evaluate t.property f - disc_evaluate s.property f‖ ≤ ‖f‖ * dist (t : K) (s : K)
    rw [dist_eq_norm]
    exact norm_disc_evaluate_sub_le t s f
  exact h.continuous.norm

theorem rational_disc_point_injective : Function.Injective (rational_disc_point (K := K)) := by
  intro t s h
  apply Subtype.ext
  have heq := congrArg
    (fun p : BerkovichPoint K (DiscAlgebra K) => p (discT - algebraMap K (DiscAlgebra K) (s : K))) h
  rw [rational_disc_point_T_sub_C, rational_disc_point_T_sub_C, sub_self, norm_zero, norm_eq_zero] at heq
  exact sub_eq_zero.mp heq

private noncomputable def rationalDiscEquiv : ClosedUnitDisc K ≃ Set.range (rational_disc_point (K := K)) :=
  Equiv.ofInjective (rational_disc_point (K := K)) (rational_disc_point_injective (K := K))

private theorem rationalDiscEquiv_symm_apply (x : Set.range (rational_disc_point (K := K))) :
    rational_disc_point ((rationalDiscEquiv (K := K)).symm x) = x.val :=
  congrArg (fun y : Set.range (rational_disc_point (K := K)) => y.val)
    ((rationalDiscEquiv (K := K)).apply_symm_apply x)

/--
Math Workspace anchor: #h-5160c700cfc3394d

The ground-field points form an embedded copy of the closed unit disc. For
each center, the inverse carries its metric-ball condition to evaluation
of the corresponding linear polynomial.
-/
noncomputable def rational_disc_homeomorph :
    ClosedUnitDisc K ≃ₜ Set.range (rational_disc_point (K := K)) where
  toEquiv := rationalDiscEquiv (K := K)
  continuous_toFun := (continuous_rational_disc_point (K := K)).subtype_mk (fun t => Set.mem_range_self t)
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    let a : K := (rationalDiscEquiv (K := K)).symm x
    let p : DiscAlgebra K := discT - algebraMap K (DiscAlgebra K) a
    have value (y : Set.range (rational_disc_point (K := K))) :
        y.val p = dist ((rationalDiscEquiv (K := K)).symm y) ((rationalDiscEquiv (K := K)).symm x) := by
      rw [← rationalDiscEquiv_symm_apply y]
      change rational_disc_point ((rationalDiscEquiv (K := K)).symm y) (discT - algebraMap K (DiscAlgebra K) a) =
        dist (((rationalDiscEquiv (K := K)).symm y : ClosedUnitDisc K) : K) a
      rw [rational_disc_point_T_sub_C, dist_eq_norm]
    have hc : Continuous (fun y : Set.range (rational_disc_point (K := K)) => y.val p) :=
      (BerkovichPoint.continuous_apply p).comp continuous_subtype_val
    have hx : x.val p < ε := by rw [value, dist_self]; exact hε
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with y hy
    change y.val p < ε at hy
    rw [value] at hy
    exact hy

theorem rational_disc_point_isEmbedding : Topology.IsEmbedding (rational_disc_point (K := K)) := by
  exact Topology.IsEmbedding.subtypeVal.comp (rational_disc_homeomorph (K := K)).isEmbedding

end MathLibrary.NonarchimedeanGeometry.DiscPoints
