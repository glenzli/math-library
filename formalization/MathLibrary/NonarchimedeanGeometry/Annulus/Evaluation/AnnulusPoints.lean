import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.BidiscEvaluation

/-!
# Bounded points on the closed annulus

The exact coordinate inequalities characterize bounded homomorphisms into a
complete valued extension. Every such homomorphism is contractive.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u v

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {L : Type v} [NormedField L] [NormedAlgebra K L]
variable {a : K} [small : Fact (‖a‖ < 1)]

/-- A bounded algebra homomorphism with respect to the annulus quotient norm. -/
def BoundedAnnulusHom (φ : AnnulusAlgebra a →ₐ[K] L) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f, ‖φ f‖ ≤ C * ‖f‖

theorem boundedAnnulusHom_norm_le (φ : AnnulusAlgebra a →ₐ[K] L)
    (hφ : BoundedAnnulusHom φ) (f : AnnulusAlgebra a) : ‖φ f‖ ≤ ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := hφ
  by_cases hf : f = 0
  · simp [hf]
  · have positive : 0 < ‖f‖ := norm_pos_iff.mpr hf
    by_contra! lt
    have hratio : 1 < ‖φ f‖ / ‖f‖ := (lt_div_iff₀ positive).mpr (by simpa using lt)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hratio
    have hpow : ‖φ f‖ ^ n ≤ C * ‖f‖ ^ n := by
      calc
        ‖φ f‖ ^ n = ‖φ (f ^ n)‖ := by rw [map_pow, norm_pow]
        _ ≤ C * ‖f ^ n‖ := hC _
        _ ≤ C * ‖f‖ ^ n := mul_le_mul_of_nonneg_left (norm_pow_le f n) hC0.le
    apply (not_lt_of_ge _ hn)
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos positive _)).mpr hpow

theorem annulusHom_coordinates (φ : AnnulusAlgebra a →ₐ[K] L) :
    φ (annulusT a) * φ (annulusU a) = algebraMap K L a := by
  rw [← map_mul, annulusT_mul_annulusU, AlgHom.commutes]

theorem boundedAnnulusHom_radius (φ : AnnulusAlgebra a →ₐ[K] L) (hφ : BoundedAnnulusHom φ) :
    ‖a‖ ≤ ‖φ (annulusT a)‖ ∧ ‖φ (annulusT a)‖ ≤ 1 := by
  have Tle := (boundedAnnulusHom_norm_le φ hφ (annulusT a)).trans (norm_annulusT_le (a := a))
  have Ule := (boundedAnnulusHom_norm_le φ hφ (annulusU a)).trans (norm_annulusU_le (a := a))
  refine ⟨?_, Tle⟩
  have h := congrArg norm (annulusHom_coordinates φ)
  rw [norm_mul, norm_algebraMap, norm_one, mul_one] at h
  exact h.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) Ule)

theorem boundedAnnulusHom_ext (h0 : a ≠ 0) {φ ψ : AnnulusAlgebra a →ₐ[K] L}
    (hφ : BoundedAnnulusHom φ) (hψ : BoundedAnnulusHom ψ)
    (hT : φ (annulusT a) = ψ (annulusT a)) : φ = ψ := by
  have hT0 : φ (annulusT a) ≠ 0 := by
    intro hz
    have h := annulusHom_coordinates φ
    rw [hz, zero_mul] at h
    exact ((map_ne_zero (algebraMap K L)).mpr h0) h.symm
  have hU : φ (annulusU a) = ψ (annulusU a) := by
    apply mul_left_cancel₀ hT0
    rw [annulusHom_coordinates φ, hT, annulusHom_coordinates ψ]
  apply AlgHom.ext
  intro x
  by_contra neq
  have positive : 0 < ‖φ x - ψ x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr neq)
  obtain ⟨p, hp⟩ := exists_finite_annulus_approximation x (half_pos positive)
  let y := classOf a (ofFiniteSupport p)
  have hy : φ y = ψ y := by
    simp only [y, finite_annulus_expansion, map_sum, map_mul, map_pow, AlgHom.commutes, hT, hU]
  have hdiff : φ x - ψ x = φ (x - y) - ψ (x - y) := by
    rw [map_sub, map_sub, hy, sub_sub_sub_cancel_right]
  have hbound : ‖φ x - ψ x‖ ≤ ‖φ (x - y)‖ + ‖ψ (x - y)‖ :=
    by rw [hdiff]; exact norm_sub_le _ _
  have hd := add_lt_add ((boundedAnnulusHom_norm_le φ hφ (x - y)).trans_lt hp)
    ((boundedAnnulusHom_norm_le ψ hψ (x - y)).trans_lt hp)
  rw [add_halves] at hd
  exact not_lt_of_ge hbound hd

section Evaluation
variable [IsUltrametricDist L] [CompleteSpace L] {t : L}
  (h0 : a ≠ 0) (htLower : ‖a‖ ≤ ‖t‖) (htUpper : ‖t‖ ≤ 1)

omit [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra K L] small [IsUltrametricDist L] [CompleteSpace L] in
private theorem point_ne_zero (h0 : a ≠ 0) (htLower : ‖a‖ ≤ ‖t‖) : t ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt ((norm_pos_iff.mpr h0).trans_le htLower))

omit [IsUltrametricDist K] [CompleteSpace K] small [IsUltrametricDist L] [CompleteSpace L] in
private theorem norm_second_coordinate (h0 : a ≠ 0) (htLower : ‖a‖ ≤ ‖t‖) :
    ‖algebraMap K L a / t‖ ≤ 1 := by
  rw [norm_div, norm_algebraMap, norm_one, mul_one]
  exact (div_le_one (norm_pos_iff.mpr (point_ne_zero h0 htLower))).mpr htLower

omit small in
private theorem point_relation_vanishes :
    bidiscEvaluation htUpper (norm_second_coordinate h0 htLower) (annulusGenerator a) = 0 := by
  rw [annulusGenerator_eq, map_sub, map_mul, bidiscEvaluation_T, bidiscEvaluation_U, AlgHom.commutes]
  rw [mul_comm t, div_mul_cancel₀ _ (point_ne_zero h0 htLower), sub_self]

/-- Evaluation at a point of the closed annulus, obtained from bidisc evaluation. -/
noncomputable def annulusEvaluation : AnnulusAlgebra a →ₐ[K] L :=
  Ideal.Quotient.liftₐ (annulusIdeal a) (bidiscEvaluation htUpper (norm_second_coordinate h0 htLower))
    (by
      intro x hx
      rw [annulusIdeal, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [map_mul, point_relation_vanishes h0 htLower htUpper, zero_mul])

omit small in
theorem annulusEvaluation_classOf (f : Coefficients K) :
    annulusEvaluation h0 htLower htUpper (classOf a f) =
      bidiscEvaluation htUpper (norm_second_coordinate h0 htLower) (toBidisc f) :=
  Ideal.Quotient.lift_mk _ _ _

omit small in
theorem annulusEvaluation_series (f : Coefficients K) :
    annulusEvaluation h0 htLower htUpper (classOf a f) =
      ∑' p, evaluationTerm t (algebraMap K L a / t) f p := by
  rw [annulusEvaluation_classOf, bidiscEvaluation_apply]

omit small in
omit small in
theorem annulusEvaluation_T : annulusEvaluation h0 htLower htUpper (annulusT a) = t := by
  change (Ideal.Quotient.liftₐ (annulusIdeal a)
    (bidiscEvaluation htUpper (norm_second_coordinate h0 htLower)) _) (Ideal.Quotient.mk _ bidiscT) = t
  rw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  exact bidiscEvaluation_T (K := K) htUpper (norm_second_coordinate h0 htLower)

theorem norm_annulusEvaluation_le (x : AnnulusAlgebra a) :
    ‖annulusEvaluation h0 htLower htUpper x‖ ≤ ‖x‖ := by
  let f : Coefficients K := axisEquiv (a := a) small.out x
  have hx : classOf a f = x := classOf_axisEquiv small.out x
  calc
    ‖annulusEvaluation h0 htLower htUpper x‖ =
        ‖bidiscEvaluation htUpper (norm_second_coordinate h0 htLower) (toBidisc f)‖ := by
          rw [← hx, annulusEvaluation_classOf]
    _ ≤ ‖toBidisc f‖ := norm_bidiscEvaluation_le _ _ _
    _ = ‖x‖ := norm_toBidisc f

end Evaluation

/--
Math Workspace anchor: #h-b46da24e6e582db6

A point of a complete nonarchimedean extension is the first coordinate of a
bounded annulus homomorphism exactly when its norm lies in the closed radial
interval. The bounded homomorphism is unique.
-/
theorem bounded_annulus_point_iff [IsUltrametricDist L] [CompleteSpace L]
    (h0 : a ≠ 0) (t : L) :
    (∃! φ : AnnulusAlgebra a →ₐ[K] L, BoundedAnnulusHom φ ∧ φ (annulusT a) = t) ↔
      ‖a‖ ≤ ‖t‖ ∧ ‖t‖ ≤ 1 := by
  constructor
  · rintro ⟨φ, ⟨hφ, coord⟩, _⟩
    simpa only [coord] using boundedAnnulusHom_radius φ hφ
  · rintro ⟨htLower, htUpper⟩
    let ev := annulusEvaluation h0 htLower htUpper
    have hev : BoundedAnnulusHom ev := by
      refine ⟨1, zero_lt_one, ?_⟩
      intro x
      simpa only [one_mul, ev] using norm_annulusEvaluation_le h0 htLower htUpper x
    refine ⟨ev, ⟨hev, annulusEvaluation_T h0 htLower htUpper⟩, ?_⟩
    intro φ hφ
    exact boundedAnnulusHom_ext h0 hφ.1 hev (hφ.2.trans (annulusEvaluation_T h0 htLower htUpper).symm)

end MathLibrary.NonarchimedeanGeometry.Annulus
