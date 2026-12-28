import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Valued.NormedValued

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open scoped LaurentSeries NNReal

/-!
# The normalized ultrametric norm on formal Laurent series
-/

noncomputable section

namespace MathLibrary.NonarchimedeanGeometry.LaurentSeriesNormalization

variable (K : Type*) [Field K]

private abbrev v : Valuation K⸨X⸩ (WithZero (Multiplicative ℤ)) := Valued.v

@[implicit_reducible]
private def normalizedRank (e : ℝ≥0) (he : 1 < e) : (v K).RankOne where
  hom' := (WithZeroMulInt.toNNReal (ne_of_gt (zero_lt_one.trans he))).comp embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono he).comp embedding_strictMono
  exists_val_nontrivial := by
    obtain ⟨f, hf⟩ := LaurentSeries.valuation_surjective K (WithZero.exp (-1 : ℤ))
    refine ⟨f, ?_, ?_⟩
    · change Valued.v f ≠ 0
      rw [hf]
      simp
    · change Valued.v f ≠ 1
      rw [hf]
      simp

private theorem valuation_of_order {f : K⸨X⸩} (hf : f ≠ 0) :
    v K f = WithZero.exp (-f.order) := by
  change Valued.v f = _
  have hz : Valued.v f ≠ 0 := by simpa using hf
  have hu : Valued.v f ≤ WithZero.exp (-f.order) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2
      (fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have ho : -WithZero.log (Valued.v f) ≤ f.order := by
    by_contra! h
    exact hf (HahnSeries.coeff_order_eq_zero.mp
      ((LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hz).1 le_rfl _ h))
  have hl : WithZero.log (Valued.v f) ≤ -f.order :=
    (WithZero.log_le_iff_le_exp hz).2 hu
  have heq : WithZero.log (Valued.v f) = -f.order := by omega
  rw [← WithZero.exp_log hz, heq]

private theorem normalized_norm (e : ℝ≥0) (he : 1 < e) {f : K⸨X⸩} (hf : f ≠ 0) :
    letI := normalizedRank K e he
    letI : NormedField K⸨X⸩ := Valued.toNormedField (K⸨X⸩) (WithZero (Multiplicative ℤ))
    ‖f‖ = (e : ℝ)^(-f.order) := by
  letI := normalizedRank K e he
  letI : NormedField K⸨X⸩ := Valued.toNormedField (K⸨X⸩) (WithZero (Multiplicative ℤ))
  rw [Valued.toNormedField.norm_def]
  change ((WithZeroMulInt.toNNReal (ne_of_gt (zero_lt_one.trans he))
    (embedding ((v K).restrict f)) : ℝ≥0) : ℝ) = (e : ℝ)^(-f.order)
  have hEmb : embedding ((v K).restrict f) = v K f := embedding_restrict₀ (f := v K) f
  rw [hEmb, valuation_of_order K hf,
      WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [NNReal.coe_zpow]
  change (e : ℝ) ^ WithZero.log (WithZero.exp (-f.order) : WithZero (Multiplicative ℤ)) = _
  rw [WithZero.log_exp]

private theorem base_gt_one (ρ : ℝ≥0) (h₀ : 0 < ρ) (h₁ : ρ < 1) : 1 < ρ⁻¹ :=
  (one_lt_inv₀ h₀).2 h₁

/-- Choose the real norm in which the Laurent monomial of degree one has norm `ρ`.
Its uniform structure is Mathlib's complete X-adic uniform structure. -/
@[implicit_reducible]
def normedLaurentSeries (ρ : ℝ≥0) (h₀ : 0 < ρ) (h₁ : ρ < 1) : NontriviallyNormedField K⸨X⸩ :=
  letI := normalizedRank K ρ⁻¹ (base_gt_one ρ h₀ h₁)
  Valued.toNontriviallyNormedField (K⸨X⸩) (WithZero (Multiplicative ℤ))

/--
Math Workspace anchor: #h-08ef56fa0e3fbcac

The chosen real norm gives a complete ultrametric field.
-/
theorem complete_and_ultrametric (ρ : ℝ≥0) (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    letI := normedLaurentSeries K ρ h₀ h₁
    CompleteSpace K⸨X⸩ ∧ IsUltrametricDist K⸨X⸩ := by
  letI := normedLaurentSeries K ρ h₀ h₁
  exact ⟨inferInstance, inferInstance⟩

/--
Math Workspace anchor: #h-08ef56fa0e3fbcac

The first nonzero Laurent coefficient gives the exact norm exponent.
-/
theorem norm_eq_rho_zpow_order (ρ : ℝ≥0) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    {f : K⸨X⸩} (hf : f ≠ 0) :
    letI := normedLaurentSeries K ρ h₀ h₁
    ‖f‖ = (ρ : ℝ)^f.order := by
  simpa only [normedLaurentSeries, NNReal.coe_inv, inv_zpow, zpow_neg, inv_inv] using
    (normalized_norm K ρ⁻¹ (base_gt_one ρ h₀ h₁) hf)

/--
Math Workspace anchor: #h-08ef56fa0e3fbcac

The Laurent variable has norm exactly the prescribed radius.
-/
theorem norm_degree_one_monomial (ρ : ℝ≥0) (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    letI := normedLaurentSeries K ρ h₀ h₁
    ‖(HahnSeries.single (1 : ℤ) (1 : K) : K⸨X⸩)‖ = (ρ : ℝ) := by
  letI := normedLaurentSeries K ρ h₀ h₁
  rw [norm_eq_rho_zpow_order K ρ h₀ h₁ (HahnSeries.single_ne_zero one_ne_zero),
      HahnSeries.order_single (one_ne_zero : (1 : K) ≠ 0), zpow_one]

end MathLibrary.NonarchimedeanGeometry.LaurentSeriesNormalization
