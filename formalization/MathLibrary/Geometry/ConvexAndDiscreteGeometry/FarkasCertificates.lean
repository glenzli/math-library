import MathLibrary.Geometry.ConvexAndDiscreteGeometry.FiniteCones
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.NearestPoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem finiteCone_projection_separation [FiniteDimensional ℝ E] (u : ι → E) {y : E} (hy : y ∉ finiteCone u) :
    ∃ w : E, (∀ i, 0 ≤ ⟪w, u i⟫) ∧ ⟪w, y⟫ < 0 := by
  obtain ⟨hzero, hgen, hconv, hscale⟩ := finiteCone_properties u
  have hclosed := isClosed_finiteCone u
  let hne : (finiteCone u).Nonempty := ⟨0, hzero⟩
  let p := convexProjection hne hclosed hconv y
  let w := p - y
  have hp := (isNearestPoint_iff_inner_nonpos hconv).mp
    (convexProjection_isNearest hne hclosed hconv y)
  have hproj (z : E) (hz : z ∈ finiteCone u) : 0 ≤ ⟪w, z - p⟫ := by
    change 0 ≤ ⟪p - y, z - p⟫
    rw [show p - y = -(y - p) by abel, inner_neg_left]
    exact neg_nonneg.mpr (hp.2 z hz)
  have horth : ⟪w, p⟫ = 0 := by
    refine le_antisymm ?_ ?_
    · simpa only [zero_sub, inner_neg_right, neg_nonneg] using hproj 0 hzero
    · simpa only [two_smul, add_sub_cancel_right] using
        hproj ((2 : ℝ) • p) (hscale 2 (by norm_num) p hp.1)
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr fun heq => hy (heq ▸ hp.1))
  refine ⟨w, ?_, ?_⟩
  · intro i
    simpa only [inner_sub_right, horth, sub_zero] using hproj (u i) (hgen i)
  · have hnorm : ⟪w, p⟫ - ⟪w, y⟫ = ‖w‖ ^ 2 := by
      rw [← inner_sub_right]
      exact real_inner_self_eq_norm_sq w
    linarith [sq_pos_of_pos hwp]

private def liftedRows (a : ι → E) (b : ι → ℝ) (i : ι) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (a i, b i)

private def liftedRowsWithSlack (a : ι → E) (b : ι → ℝ) : Option ι → WithLp 2 (E × ℝ)
  | none => WithLp.toLp 2 (0, 1)
  | some i => liftedRows a b i

private instance lifted_finiteDimensional [FiniteDimensional ℝ E] : FiniteDimensional ℝ (WithLp 2 (E × ℝ)) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (E × ℝ)).injective

private theorem liftedRows_sum (a : ι → E) (b : ι → ℝ) (coeff : ι → ℝ) :
    (∑ i, coeff i • liftedRows a b i) =
      WithLp.toLp 2 (∑ i, coeff i • a i, ∑ i, coeff i * b i) := by
  apply WithLp.ofLp_injective
  ext <;> simp [liftedRows, WithLp.ofLp_sum, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]

private theorem liftedRowsWithSlack_sum (a : ι → E) (b : ι → ℝ) (coeff : Option ι → ℝ) :
    (∑ i, coeff i • liftedRowsWithSlack a b i) =
      WithLp.toLp 2 (∑ i, coeff (some i) • a i, coeff none + ∑ i, coeff (some i) * b i) := by
  rw [Fintype.sum_option]
  change coeff none • WithLp.toLp 2 ((0 : E), (1 : ℝ)) + (∑ i, coeff (some i) • liftedRows a b i) = _
  rw [liftedRows_sum, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  simp

private theorem lifted_mem_iff (a : ι → E) (b : ι → ℝ) (c : E) (d : ℝ) :
    WithLp.toLp 2 (c, d) ∈ finiteCone (liftedRowsWithSlack a b) ↔
      ∃ coeff : ι → ℝ, (∀ i, 0 ≤ coeff i) ∧ (∑ i, coeff i • a i) = c ∧ (∑ i, coeff i * b i) ≤ d := by
  constructor
  · rintro ⟨w, hw, heq⟩
    rw [liftedRowsWithSlack_sum] at heq
    have hpair := (WithLp.toLp_injective (p := 2)) heq
    have hsecond := congrArg Prod.snd hpair
    change w none + ∑ i, w (some i) * b i = d at hsecond
    exact ⟨fun i => w (some i), fun i => hw (some i), congrArg Prod.fst hpair,
      by linarith [hw none]⟩
  · rintro ⟨coeff, hcoeff, hfirst, hsecond⟩
    let w : Option ι → ℝ
      | none => d - ∑ i, coeff i * b i
      | some i => coeff i
    refine ⟨w, ?_, ?_⟩
    · intro i
      cases i with
      | none => exact sub_nonneg.mpr hsecond
      | some i => exact hcoeff i
    · rw [liftedRowsWithSlack_sum]
      change WithLp.toLp 2 (∑ i, coeff i • a i, (d - ∑ i, coeff i * b i) + ∑ i, coeff i * b i) = _
      rw [hfirst, sub_add_cancel]

private theorem lifted_outside_separates [FiniteDimensional ℝ E] (a : ι → E) (b : ι → ℝ) (c : E) (d : ℝ)
    (h : WithLp.toLp 2 (c, d) ∉ finiteCone (liftedRowsWithSlack a b)) :
    ∃ (v : E) (t : ℝ), 0 ≤ t ∧ (∀ i, 0 ≤ ⟪a i, v⟫ + t * b i) ∧ ⟪c, v⟫ + t * d < 0 := by
  obtain ⟨w, hw, hstrict⟩ := finiteCone_projection_separation (liftedRowsWithSlack a b) h
  let v := (WithLp.ofLp w).1
  let t := (WithLp.ofLp w).2
  refine ⟨v, t, ?_, ?_, ?_⟩
  · have hzero := hw none
    rw [liftedRowsWithSlack, WithLp.prod_inner_apply] at hzero
    change 0 ≤ ⟪v, (0 : E)⟫ + 1 * t at hzero
    simpa only [inner_zero_right, zero_add, one_mul] using hzero
  · intro i
    have hi := hw (some i)
    rw [liftedRowsWithSlack, liftedRows, WithLp.prod_inner_apply] at hi
    change 0 ≤ ⟪v, a i⟫ + b i * t at hi
    simpa only [real_inner_comm (a i) v, mul_comm (b i) t] using hi
  · rw [WithLp.prod_inner_apply] at hstrict
    change ⟪v, c⟫ + d * t < 0 at hstrict
    simpa only [real_inner_comm c v, mul_comm d t] using hstrict

private theorem scaled_separator_value (a v : E) {t : ℝ} :
    ⟪a, (-t⁻¹) • v⟫ = -⟪a, v⟫ / t := by
  rw [real_inner_smul_right, div_eq_mul_inv]
  ring

omit [Fintype ι] in
private theorem feasible_of_positive_separator {a : ι → E} {b : ι → ℝ}
    {v : E} {t : ℝ} (ht : 0 < t) (h : ∀ i, 0 ≤ ⟪a i, v⟫ + t * b i) :
    ∀ i, ⟪a i, (-t⁻¹) • v⟫ ≤ b i := by
  intro i
  rw [scaled_separator_value]
  exact (div_le_iff₀ ht).mpr (by linarith [h i])

private theorem weighted_halfspaces {a : ι → E} {b coeff : ι → ℝ} {x : E}
    (hcoeff : ∀ i, 0 ≤ coeff i) (hx : ∀ i, ⟪a i, x⟫ ≤ b i) :
    ⟪∑ i, coeff i • a i, x⟫ ≤ ∑ i, coeff i * b i := by
  simp only [sum_inner, real_inner_smul_left]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hcoeff i)

variable [FiniteDimensional ℝ E]

/--
A finite halfspace system is infeasible exactly when it has a normalized
nonnegative certificate supported on at most dim E + 1 indices.
Math Workspace anchor: h-81436d63b0ada09f
-/
theorem farkas_sparse_certificate_iff (a : ι → E) (b : ι → ℝ) :
    (¬ ∃ x : E, ∀ i, ⟪a i, x⟫ ≤ b i) ↔
      ∃ coeff : ι → ℝ, (∀ i, 0 ≤ coeff i) ∧ (∑ i, coeff i • a i) = 0 ∧ (∑ i, coeff i * b i) = -1 ∧
        (Finset.univ.filter fun i => coeff i ≠ 0).card ≤ Module.finrank ℝ E + 1 := by
  constructor
  · intro hinfeasible
    have hmem : WithLp.toLp 2 ((0 : E), (-1 : ℝ)) ∈ finiteCone (liftedRowsWithSlack a b) := by
      by_contra hnot
      obtain ⟨v, t, _, hvalid, hneg⟩ := lifted_outside_separates a b 0 (-1) hnot
      have ht : 0 < t := by simpa only [inner_zero_left, zero_add, mul_neg_one, neg_lt_zero] using hneg
      exact hinfeasible ⟨(-t⁻¹) • v, feasible_of_positive_separator ht hvalid⟩
    obtain ⟨coeff, hcoeff, hnormal, hsum⟩ := (lifted_mem_iff a b 0 (-1)).mp hmem
    let δ := -(∑ i, coeff i * b i)
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hgen : WithLp.toLp 2 ((0 : E), -δ) ∈ finiteCone (liftedRows a b) := by
      refine ⟨coeff, hcoeff, ?_⟩
      rw [liftedRows_sum, hnormal]
      simp [δ]
    have hnormalized := (finiteCone_properties (liftedRows a b)).2.2.2
      δ⁻¹ (inv_nonneg.mpr hδ.le) _ hgen
    have hscale : δ⁻¹ • WithLp.toLp 2 ((0 : E), -δ) = WithLp.toLp 2 (0, (-1 : ℝ)) := by
      rw [← WithLp.toLp_smul]
      congr 1
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_neg, inv_mul_cancel₀ hδ.ne']
    rw [hscale] at hnormalized
    obtain ⟨w, hw, heq, hsparse⟩ := finiteCone_exists_sparse (liftedRows a b) hnormalized
    rw [liftedRows_sum] at heq
    have hpair := (WithLp.toLp_injective (p := 2)) heq
    have hdim : Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    exact ⟨w, hw, congrArg Prod.fst hpair, congrArg Prod.snd hpair, hdim ▸ hsparse⟩
  · rintro ⟨coeff, hcoeff, hnormal, hsum, _⟩ ⟨x, hx⟩
    have h := weighted_halfspaces hcoeff hx
    rw [hnormal, inner_zero_left, hsum] at h
    norm_num at h

/--
The negative-right-hand-side certificate is equivalent to the normalized certificate
and has the same support bound.
Math Workspace anchor: h-81436d63b0ada09f
-/
theorem farkas_negative_certificate_iff (a : ι → E) (b : ι → ℝ) :
    (¬ ∃ x : E, ∀ i, ⟪a i, x⟫ ≤ b i) ↔
      ∃ coeff : ι → ℝ, (∀ i, 0 ≤ coeff i) ∧ (∑ i, coeff i • a i) = 0 ∧ (∑ i, coeff i * b i) < 0 ∧
        (Finset.univ.filter fun i => coeff i ≠ 0).card ≤ Module.finrank ℝ E + 1 := by
  constructor
  · intro h
    obtain ⟨coeff, hcoeff, hnormal, hsum, hsparse⟩ := (farkas_sparse_certificate_iff a b).mp h
    exact ⟨coeff, hcoeff, hnormal, hsum ▸ (show (-1 : ℝ) < 0 by norm_num), hsparse⟩
  · rintro ⟨coeff, hcoeff, hnormal, hsum, _⟩ ⟨x, hx⟩
    have h := weighted_halfspaces hcoeff hx
    rw [hnormal, inner_zero_left] at h
    exact hsum.not_ge h

/--
On a nonempty feasible region, every valid inequality is implied by a
nonnegative combination of the original constraints.
Math Workspace anchor: h-71641796c64faf08
-/
theorem valid_halfspace_iff_multipliers (a : ι → E) (b : ι → ℝ) (c : E) (d : ℝ)
    (hne : ∃ x : E, ∀ i, ⟪a i, x⟫ ≤ b i) :
    (∀ x : E, (∀ i, ⟪a i, x⟫ ≤ b i) → ⟪c, x⟫ ≤ d) ↔
      ∃ coeff : ι → ℝ, (∀ i, 0 ≤ coeff i) ∧ (∑ i, coeff i • a i) = c ∧ (∑ i, coeff i * b i) ≤ d := by
  constructor
  · intro hvalid
    apply (lifted_mem_iff a b c d).mp
    by_contra hnot
    obtain ⟨v, t, ht, hA, hstrict⟩ := lifted_outside_separates a b c d hnot
    rcases eq_or_lt_of_le ht with hzero | hpos
    · have ht0 : t = 0 := hzero.symm
      have hv : ⟪c, v⟫ < 0 := by simpa [ht0] using hstrict
      obtain ⟨x₀, hx₀⟩ := hne
      let s := (max 0 (d - ⟪c, x₀⟫) + 1) / (-⟪c, v⟫)
      have hvpos : 0 < -⟪c, v⟫ := neg_pos.mpr hv
      have hs : 0 ≤ s := div_nonneg (by linarith [le_max_left 0 (d - ⟪c, x₀⟫)]) hvpos.le
      have hx (i : ι) : ⟪a i, x₀ - s • v⟫ ≤ b i := by
        rw [inner_sub_right, real_inner_smul_right]
        have hvi : 0 ≤ ⟪a i, v⟫ := by simpa [ht0] using hA i
        exact (sub_le_self _ (mul_nonneg hs hvi)).trans (hx₀ i)
      have hsprod : s * (-⟪c, v⟫) = max 0 (d - ⟪c, x₀⟫) + 1 := div_mul_cancel₀ _ hvpos.ne'
      have hout : d < ⟪c, x₀ - s • v⟫ := by
        rw [inner_sub_right, real_inner_smul_right]
        linarith [le_max_right 0 (d - ⟪c, x₀⟫)]
      exact hout.not_ge (hvalid _ hx)
    · have hx := feasible_of_positive_separator hpos hA
      have hout : d < ⟪c, (-t⁻¹) • v⟫ := by
        rw [scaled_separator_value]
        exact (lt_div_iff₀ hpos).mpr (by linarith)
      exact hout.not_ge (hvalid _ hx)
  · rintro ⟨coeff, hcoeff, hnormal, hbound⟩ x hx
    have h := weighted_halfspaces hcoeff hx
    rw [hnormal] at h
    exact h.trans hbound

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
