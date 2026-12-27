import MathLibrary.NonarchimedeanGeometry.Annulus.AnnulusQuotient

/-!
# Polynomial subalgebras of the bidisc and annulus

The two coordinates are explicit monomials. Finite coefficient families are
finite sums of their powers, and their images are dense in the annulus.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The restricted monomial with coefficient c at the double index p. -/
noncomputable def bidiscMonomial (p : Index) (c : K) : Bidisc K :=
  toBidisc (ofFiniteSupport (Finsupp.single p c))

theorem coe_bidiscMonomial (p : Index) (c : K) :
    (bidiscMonomial p c).val = PowerSeries.monomial p.2 (PowerSeries.monomial p.1 c) := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  change PowerSeries.coeff i (PowerSeries.coeff j (toFormalSeries _)) = _
  rw [coeff_coeff_toFormalSeries, ofFiniteSupport_apply, Finsupp.single_apply, PowerSeries.coeff_monomial]
  by_cases hj : j = p.2
  · rw [if_pos hj, PowerSeries.coeff_monomial]
    by_cases hi : i = p.1
    · have hp : p = (i, j) := Prod.ext hi.symm hj.symm
      rw [if_pos hp, if_pos hi]
    · have hp : p ≠ (i, j) := fun h => hi (congrArg Prod.fst h).symm
      rw [if_neg hp, if_neg hi]
  · have hp : p ≠ (i, j) := fun h => hj (congrArg Prod.snd h).symm
    rw [if_neg hp, if_neg hj, map_zero]

theorem bidiscMonomial_mul (p q : Index) (c d : K) :
    bidiscMonomial p c * bidiscMonomial q d = bidiscMonomial (p + q) (c * d) := by
  apply Subtype.ext
  change (bidiscMonomial p c).val * (bidiscMonomial q d).val = (bidiscMonomial (p + q) (c * d)).val
  rw [coe_bidiscMonomial, coe_bidiscMonomial, coe_bidiscMonomial]
  simp only [PowerSeries.monomial_mul_monomial, Prod.fst_add, Prod.snd_add]

@[simp] theorem bidiscMonomial_origin (c : K) :
    bidiscMonomial (0, 0) c = algebraMap K (Bidisc K) c :=
  toBidisc_constant c

/-- The first coordinate of the bidisc. -/
noncomputable def bidiscT : Bidisc K := bidiscMonomial (1, 0) 1

/-- The second coordinate of the bidisc. -/
noncomputable def bidiscU : Bidisc K := bidiscMonomial (0, 1) 1

theorem coe_bidiscT : (bidiscT (K := K)).val = PowerSeries.C (PowerSeries.X : PowerSeries K) := by
  rw [bidiscT, coe_bidiscMonomial, PowerSeries.monomial_zero_eq_C]
  simp only [← PowerSeries.X_pow_eq, pow_one]

theorem coe_bidiscU : (bidiscU (K := K)).val = PowerSeries.X := by
  rw [bidiscU, coe_bidiscMonomial, PowerSeries.monomial_zero_eq_C, map_one]
  simp only [← PowerSeries.X_pow_eq, pow_one]

theorem annulusGenerator_eq (a : K) :
    annulusGenerator a = bidiscT * bidiscU - algebraMap K (Bidisc K) a := by
  apply Subtype.ext
  change (annulusGenerator a).val =
    (bidiscT (K := K)).val * (bidiscU (K := K)).val - algebraMap K (PowerSeries (PowerSeries K)) a
  rw [coe_annulusGenerator, coe_bidiscT, coe_bidiscU, PowerSeries.algebraMap_apply,
    PowerSeries.algebraMap_apply]
  rfl

theorem bidiscMonomial_eq_powers (p : Index) (c : K) :
    bidiscMonomial p c = algebraMap K (Bidisc K) c * bidiscT ^ p.1 * bidiscU ^ p.2 := by
  have tpow (n : ℕ) : bidiscT ^ n = bidiscMonomial (n, 0) (1 : K) := by
    induction n with
    | zero => rw [pow_zero, bidiscMonomial_origin, map_one]
    | succ n hn =>
      rw [pow_succ, hn, bidiscT, bidiscMonomial_mul, mul_one]
      rfl
  have upow (n : ℕ) : bidiscU ^ n = bidiscMonomial (0, n) (1 : K) := by
    induction n with
    | zero => rw [pow_zero, bidiscMonomial_origin, map_one]
    | succ n hn =>
      rw [pow_succ, hn, bidiscU, bidiscMonomial_mul, mul_one]
      rfl
  rw [tpow, upow, ← bidiscMonomial_origin, bidiscMonomial_mul, bidiscMonomial_mul, mul_one, mul_one]
  simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.eta]

theorem norm_bidiscMonomial (p : Index) (c : K) : ‖bidiscMonomial p c‖ = ‖c‖ := by
  rw [bidiscMonomial, norm_toBidisc]
  apply le_antisymm
  · apply (norm_le_iff _ (norm_nonneg c)).mpr
    intro i
    rw [ofFiniteSupport_apply, Finsupp.single_apply]
    split_ifs <;> simp [norm_nonneg c]
  · simpa only [ofFiniteSupport_apply, Finsupp.single_eq_same] using
      coeff_norm_le (ofFiniteSupport (Finsupp.single p c)) p

private noncomputable def finiteToBidisc : (Index →₀ K) →+ Bidisc K :=
  toBidiscLinear.toLinearMap.toAddMonoidHom.comp
    { toFun := ofFiniteSupport
      map_zero' := by ext i; rfl
      map_add' := fun p q => by ext i; rfl }

theorem finite_bidisc_expansion (p : Index →₀ K) :
    toBidisc (ofFiniteSupport p) = ∑ i ∈ p.support, bidiscMonomial i (p i) := by
  change finiteToBidisc p = ∑ i ∈ p.support, finiteToBidisc (Finsupp.single i (p i))
  rw [← map_sum, ← Finsupp.sum]
  exact congrArg finiteToBidisc (Finsupp.sum_single p).symm

/-- The first annulus coordinate, the class of the first bidisc coordinate. -/
noncomputable def annulusT (a : K) : AnnulusAlgebra a :=
  Ideal.Quotient.mk (annulusIdeal a) bidiscT

/-- The second annulus coordinate, the class of the second bidisc coordinate. -/
noncomputable def annulusU (a : K) : AnnulusAlgebra a :=
  Ideal.Quotient.mk (annulusIdeal a) bidiscU

theorem annulusT_mul_annulusU (a : K) :
    annulusT a * annulusU a = algebraMap K (AnnulusAlgebra a) a := by
  have h : annulusGenerator a ∈ annulusIdeal a := Ideal.subset_span (Set.mem_singleton _)
  rw [annulusGenerator_eq] at h
  have heq := (Ideal.Quotient.eq (I := annulusIdeal a)).mpr h
  exact (map_mul (Ideal.Quotient.mk (annulusIdeal a)) bidiscT bidiscU).symm.trans
    (heq.trans ((Ideal.Quotient.mkₐ K (annulusIdeal a)).commutes a))

theorem finite_annulus_expansion (a : K) (p : Index →₀ K) :
    classOf a (ofFiniteSupport p) = ∑ i ∈ p.support,
      algebraMap K (AnnulusAlgebra a) (p i) * annulusT a ^ i.1 * annulusU a ^ i.2 := by
  rw [classOf_apply, finite_bidisc_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bidiscMonomial_eq_powers, map_mul, map_mul, map_pow, map_pow]
  exact congrArg (fun v => v * annulusT a ^ i.1 * annulusU a ^ i.2)
    ((Ideal.Quotient.mkₐ K (annulusIdeal a)).commutes (p i))

section Metric
variable [CompleteSpace K] {a : K} [small : Fact (‖a‖ < 1)]

theorem norm_classOf_le (f : Coefficients K) : ‖classOf a f‖ ≤ ‖f‖ := by
  rw [norm_classOf]
  exact norm_projection_le a small.out f

theorem norm_annulusT_le : ‖annulusT a‖ ≤ 1 := by
  change ‖classOf a (ofFiniteSupport (Finsupp.single (1, 0) 1))‖ ≤ 1
  refine (norm_classOf_le _).trans ?_
  rw [← norm_toBidisc]
  exact (norm_bidiscMonomial (K := K) (1, 0) 1).le.trans (norm_one.le)

theorem norm_annulusU_le : ‖annulusU a‖ ≤ 1 := by
  change ‖classOf a (ofFiniteSupport (Finsupp.single (0, 1) 1))‖ ≤ 1
  refine (norm_classOf_le _).trans ?_
  rw [← norm_toBidisc]
  exact (norm_bidiscMonomial (K := K) (0, 1) 1).le.trans (norm_one.le)

/-- Finite series are dense in the quotient norm. -/
theorem exists_finite_annulus_approximation (x : AnnulusAlgebra a) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Index →₀ K, ‖x - classOf a (ofFiniteSupport p)‖ < ε := by
  obtain ⟨f, rfl⟩ := classOf_surjective a x
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp (dense_finite_coefficients f) ε hε
  refine ⟨p, ?_⟩
  rw [← map_sub]
  rw [dist_eq_norm] at hp
  exact (norm_classOf_le _).trans_lt hp

end Metric

end MathLibrary.NonarchimedeanGeometry.Annulus
