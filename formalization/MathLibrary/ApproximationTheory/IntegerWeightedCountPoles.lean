import MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement

namespace MathLibrary.ApproximationTheory.IntegerWeightedCountPoles
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
open Set Filter
open scoped BigOperators Classical Topology
noncomputable section

def iBNumPoly {d : ℕ} (w : Fin d → ℕ) : Polynomial ℝ :=
  ∏ i, (1 - Polynomial.C (1/2 : ℝ) * Polynomial.X ^ w i)

def iBDenPoly {d : ℕ} (w : Fin d → ℕ) : Polynomial ℝ :=
  ∏ i, (1 - Polynomial.X ^ w i)

def iBComplex {d : ℕ} (w : Fin d → ℕ) (z : ℂ) : ℂ :=
  ∏ i, (1 - (1/2 : ℂ) * z ^ w i) * (1 - z ^ w i)⁻¹

def iDualGeom (p : ℕ) (ζ z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range p, ζ ^ k * z ^ (p - 1 - k)

def iPoleDen (p : ℕ) (ζ z : ℂ) : ℂ :=
  if ζ ^ p = 1 then iDualGeom p ζ z else 1 - z ^ p

def iPoleCount {d : ℕ} (w : Fin d → ℕ) (ζ : ℂ) : ℕ :=
  ((Finset.univ : Finset (Fin d)).filter (fun i => ζ ^ w i = 1)).card

def iBPoleReduced {d : ℕ} (w : Fin d → ℕ) (ζ z : ℂ) : ℂ :=
  ∏ i, (1 - (1/2 : ℂ) * z ^ w i) * (iPoleDen (w i) ζ z)⁻¹

def iA {d : ℕ} (w : Fin d → ℕ) : ℝ :=
  (1/2 : ℝ) ^ d / ∏ i, (w i : ℝ)

theorem i_B_num_coe {d : ℕ} (w : Fin d → ℕ) :
    (iBNumPoly w : PowerSeries ℝ) = ∏ i, iDen (w i) := by
  change Polynomial.coeToPowerSeries.ringHom (iBNumPoly w) = _
  rw [iBNumPoly, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (((1 - Polynomial.C (1/2 : ℝ) * Polynomial.X ^ w i : Polynomial ℝ) : PowerSeries ℝ)) = iDen (w i)
  simp [iDen]

theorem i_B_den_coe {d : ℕ} (w : Fin d → ℕ) :
    (iBDenPoly w : PowerSeries ℝ) = ∏ i, (1 - PowerSeries.X ^ w i) := by
  change Polynomial.coeToPowerSeries.ringHom (iBDenPoly w) = _
  rw [iBDenPoly, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (((1 - Polynomial.X ^ w i : Polynomial ℝ) : PowerSeries ℝ)) = 1 - PowerSeries.X ^ w i
  simp

theorem i_B_den_c0 {p : ℕ} (hp : 0 < p) :
    PowerSeries.constantCoeff (1 - PowerSeries.X ^ p : PowerSeries ℝ) = 1 := by
  rw [← i_B_expand_xsub hp, PowerSeries.constantCoeff_expand]
  simp

theorem i_B_fraction_exact {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    (iBDenPoly w : PowerSeries ℝ) * iBSeries w = (iBNumPoly w : PowerSeries ℝ) := by
  rw [i_B_den_coe, i_B_num_coe, i_Bseries_fraction w hw]
  calc
    _ = (∏ i, iDen (w i)) * ((∏ i, (1 - PowerSeries.X ^ w i : PowerSeries ℝ)) *
      ∏ i, (1 - PowerSeries.X ^ w i : PowerSeries ℝ)⁻¹) := by ring
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      have H : ∏ i, (1 - PowerSeries.X ^ w i : PowerSeries ℝ) *
          (1 - PowerSeries.X ^ w i)⁻¹ = 1 := by
        apply Finset.prod_eq_one
        intro i _
        exact PowerSeries.mul_inv_cancel _ (by rw [i_B_den_c0 (hw i)]; norm_num)
      rw [H, mul_one]

theorem i_B_num_eval {d : ℕ} (w : Fin d → ℕ) (z : ℂ) :
    (Polynomial.eval₂RingHom Complex.ofRealHom z) (iBNumPoly w) =
      ∏ i, (1 - (1/2 : ℂ) * z ^ w i) := by
  rw [iBNumPoly, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change Polynomial.eval₂ Complex.ofRealHom z
    (1 - Polynomial.C (1/2 : ℝ) * Polynomial.X ^ w i) = _
  simp

theorem i_B_den_eval {d : ℕ} (w : Fin d → ℕ) (z : ℂ) :
    (Polynomial.eval₂RingHom Complex.ofRealHom z) (iBDenPoly w) =
      ∏ i, (1 - z ^ w i) := by
  rw [iBDenPoly, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change Polynomial.eval₂ Complex.ofRealHom z (1 - Polynomial.X ^ w i) = _
  simp

theorem i_B_complex_eval {d : ℕ} (w : Fin d → ℕ) (z : ℂ) :
    iBComplex w z =
      (Polynomial.eval₂RingHom Complex.ofRealHom z (iBNumPoly w)) *
        (Polynomial.eval₂RingHom Complex.ofRealHom z (iBDenPoly w))⁻¹ := by
  rw [i_B_num_eval, i_B_den_eval, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  rfl

theorem i_dual_geom_factor {p : ℕ} {ζ : ℂ} (hζ : ζ ^ p = 1) (z : ℂ) :
    (ζ - z) * iDualGeom p ζ z = 1 - z ^ p := by
  rw [mul_comm, iDualGeom, geom_sum₂_mul, hζ]

theorem i_dual_geom_self (p : ℕ) (ζ : ℂ) :
    iDualGeom p ζ ζ = (p : ℂ) * ζ ^ (p - 1) := by
  unfold iDualGeom
  calc
    _ = ∑ _ ∈ Finset.range p, ζ ^ (p - 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← pow_add]
      congr 1
      have H := Finset.mem_range.mp hk
      omega
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem i_den_factor (p : ℕ) (ζ z : ℂ) :
    1 - z ^ p = (if ζ ^ p = 1 then ζ - z else 1) * iPoleDen p ζ z := by
  by_cases h : ζ ^ p = 1
  · simp only [iPoleDen, if_pos h]
    exact (i_dual_geom_factor h z).symm
  · simp [iPoleDen, h]

theorem i_pole_den_nonzero {p : ℕ} (hp : 0 < p) {ζ : ℂ} (hζ : ζ ≠ 0) :
    iPoleDen p ζ ζ ≠ 0 := by
  by_cases h : ζ ^ p = 1
  · rw [iPoleDen, if_pos h, i_dual_geom_self]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (pow_ne_zero _ hζ)
  · rw [iPoleDen, if_neg h]
    exact sub_ne_zero.mpr (Ne.symm h)

theorem i_unit_num_nonzero (p : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    1 - (1/2 : ℂ) * ζ ^ p ≠ 0 := by
  intro h
  have H : (1/2 : ℂ) * ζ ^ p = 1 := (sub_eq_zero.mp h).symm
  have H' : ζ ^ p = 2 := by linear_combination 2 * H
  have hn := congrArg norm H'
  rw [norm_pow, hζ, one_pow] at hn
  norm_num at hn

theorem i_pole_count_product {d : ℕ} (w : Fin d → ℕ) (ζ z : ℂ) :
    (∏ i, if ζ ^ w i = 1 then ζ - z else 1) = (ζ - z) ^ iPoleCount w ζ := by
  have he : ∀ i : Fin d, (if ζ ^ w i = 1 then ζ - z else 1) =
      (ζ - z) ^ (if ζ ^ w i = 1 then 1 else 0 : ℕ) := by
    intro i
    split_ifs <;> simp
  simp only [he, Finset.prod_pow_eq_pow_sum, Finset.sum_boole, iPoleCount, Nat.cast_id]

theorem i_pole_cancelled {d : ℕ} (w : Fin d → ℕ) (ζ : ℂ) {z : ℂ} (hz : z ≠ ζ) :
    (ζ - z) ^ iPoleCount w ζ * iBComplex w z = iBPoleReduced w ζ z := by
  rw [← i_pole_count_product]
  unfold iBComplex iBPoleReduced
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let a : ℂ := if ζ ^ w i = 1 then ζ - z else 1
  have ha : a ≠ 0 := by
    unfold a
    split_ifs
    · exact sub_ne_zero.mpr (Ne.symm hz)
    · exact one_ne_zero
  change a * ((1 - (1/2 : ℂ) * z ^ w i) * (1 - z ^ w i)⁻¹) = _
  rw [i_den_factor, mul_inv_rev]
  change a * ((1 - (1/2 : ℂ) * z ^ w i) * ((iPoleDen (w i) ζ z)⁻¹ * a⁻¹)) = _
  calc
    _ = (a * a⁻¹) * ((1 - (1/2 : ℂ) * z ^ w i) * (iPoleDen (w i) ζ z)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]

theorem i_pole_den_analytic (p : ℕ) (ζ z : ℂ) :
    AnalyticAt ℂ (iPoleDen p ζ) z := by
  have hId : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
  by_cases h : ζ ^ p = 1
  · have he : iPoleDen p ζ = iDualGeom p ζ := funext (fun y => by simp [iPoleDen, h])
    rw [he]
    have H : ∀ s : Finset ℕ, AnalyticAt ℂ
        (fun y : ℂ => ∑ k ∈ s, ζ ^ k * y ^ (p - 1 - k)) z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact (analyticAt_const.mul (hId.pow _)).add ih
    exact H (Finset.range p)
  · have he : iPoleDen p ζ = fun y => 1 - y ^ p := funext (fun y => by simp [iPoleDen, h])
    rw [he]
    exact analyticAt_const.sub (hId.pow p)

theorem i_pole_reduced_analytic {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : AnalyticAt ℂ (iBPoleReduced w ζ) ζ := by
  have hζ0 : ζ ≠ 0 := by intro hz; rw [hz, norm_zero] at hζ; norm_num at hζ
  have hId : AnalyticAt ℂ (fun y : ℂ => y) ζ := analyticAt_id
  have H : ∀ s : Finset (Fin d), AnalyticAt ℂ
      (fun z : ℂ => ∏ i ∈ s, (1 - (1/2 : ℂ) * z ^ w i) * (iPoleDen (w i) ζ z)⁻¹) ζ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) ζ)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hn : AnalyticAt ℂ (fun z : ℂ => 1 - (1/2 : ℂ) * z ^ w i) ζ :=
        analyticAt_const.sub (analyticAt_const.mul (hId.pow _))
      have hd : AnalyticAt ℂ (fun z : ℂ => (iPoleDen (w i) ζ z)⁻¹) ζ :=
        (i_pole_den_analytic (w i) ζ ζ).inv (i_pole_den_nonzero (hw i) hζ0)
      exact (hn.mul hd).mul ih
  exact H Finset.univ

theorem i_pole_reduced_nonzero {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : iBPoleReduced w ζ ζ ≠ 0 := by
  have hζ0 : ζ ≠ 0 := by intro hz; rw [hz, norm_zero] at hζ; norm_num at hζ
  unfold iBPoleReduced
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero (i_unit_num_nonzero (w i) hζ)
    (inv_ne_zero (i_pole_den_nonzero (hw i) hζ0)))

theorem i_B_analytic_off_roots {d : ℕ} (w : Fin d → ℕ) {z : ℂ} (hz : ∀ i, z ^ w i ≠ 1) :
    AnalyticAt ℂ (iBComplex w) z := by
  have hId : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
  have H : ∀ s : Finset (Fin d), AnalyticAt ℂ
      (fun y : ℂ => ∏ i ∈ s, (1 - (1/2 : ℂ) * y ^ w i) * (1 - y ^ w i)⁻¹) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hn : AnalyticAt ℂ (fun y : ℂ => 1 - (1/2 : ℂ) * y ^ w i) z :=
        analyticAt_const.sub (analyticAt_const.mul (hId.pow _))
      have hd : AnalyticAt ℂ (fun y : ℂ => (1 - y ^ w i)⁻¹) z :=
        (analyticAt_const.sub (hId.pow _)).inv (sub_ne_zero.mpr (Ne.symm (hz i)))
      exact (hn.mul hd).mul ih
  exact H Finset.univ

theorem i_B_pole_limit {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto (fun z : ℂ => (ζ - z) ^ iPoleCount w ζ * iBComplex w z)
      (𝓝[≠] ζ) (𝓝 (iBPoleReduced w ζ ζ)) := by
  have H : ContinuousWithinAt (iBPoleReduced w ζ) ({ζ}ᶜ) ζ :=
    (i_pole_reduced_analytic hw hζ).continuousAt.continuousWithinAt
  apply H.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (i_pole_cancelled w ζ (by simpa using hz)).symm

theorem i_pole_count_one {d : ℕ} (w : Fin d → ℕ) : iPoleCount w 1 = d := by
  simp [iPoleCount]

theorem i_A_positive {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) : 0 < iA w := by
  unfold iA
  exact div_pos (by positivity) (Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hw i)))

theorem i_B_reduced_value_one {d : ℕ} (w : Fin d → ℕ) :
    iBPoleReduced w 1 1 = (iA w : ℂ) := by
  unfold iBPoleReduced
  have H : ∀ i : Fin d, (1 - (1/2 : ℂ) * (1 : ℂ) ^ w i) * (iPoleDen (w i) 1 1)⁻¹ =
      (1/2 : ℂ) * (w i : ℂ)⁻¹ := by
    intro i
    rw [one_pow, mul_one, iPoleDen, one_pow, if_pos rfl, i_dual_geom_self, one_pow, mul_one]
    norm_num
  simp_rw [H, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib]
  simp [iA, div_eq_mul_inv]

theorem i_B_single_den_limit (p : ℕ) :
    Tendsto (fun z : ℂ => (1 - z ^ p) / (1 - z)) (𝓝[≠] (1 : ℂ)) (𝓝 (p : ℂ)) := by
  have H : AnalyticAt ℂ (iDualGeom p 1) 1 := by
    have H' := i_pole_den_analytic p 1 1
    have he : iPoleDen p 1 = iDualGeom p 1 := funext (fun y => by simp [iPoleDen])
    rwa [he] at H'
  have h : ContinuousWithinAt (iDualGeom p 1) ({1}ᶜ) 1 := H.continuousAt.continuousWithinAt
  have hv : iDualGeom p 1 1 = (p : ℂ) := by rw [i_dual_geom_self, one_pow, mul_one]
  rw [← hv]
  apply h.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ (1 : ℂ) := by simpa using hz
  have f := i_dual_geom_factor (p := p) (ζ := (1 : ℂ)) (one_pow p) z
  exact (eq_div_iff (sub_ne_zero.mpr (Ne.symm hz'))).mpr (by rw [mul_comm]; exact f)

theorem i_B_num_limit {d : ℕ} (w : Fin d → ℕ) :
    Tendsto (fun z : ℂ => ∏ i, (1 - (1/2 : ℂ) * z ^ w i))
      (𝓝 (1 : ℂ)) (𝓝 ((1/2 : ℂ) ^ d)) := by
  have hId : AnalyticAt ℂ (fun y : ℂ => y) 1 := analyticAt_id
  have H : ∀ s : Finset (Fin d), AnalyticAt ℂ
      (fun z : ℂ => ∏ i ∈ s, (1 - (1/2 : ℂ) * z ^ w i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 1)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (analyticAt_const.sub (analyticAt_const.mul (hId.pow _))).mul ih
  have hv : (∏ i : Fin d, (1 - (1/2 : ℂ) * (1 : ℂ) ^ w i)) = (1/2 : ℂ) ^ d := by
    simp only [one_pow, mul_one]
    norm_num
    rw [one_div, inv_pow]
  rw [← hv]
  exact (H Finset.univ).continuousAt.tendsto

/-- Math Workspace anchor: h-265b4aba0dc1d108 -/
theorem i_B_limit_one {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    Tendsto (fun z : ℂ => (1 - z) ^ d * iBComplex w z) (𝓝[≠] (1 : ℂ)) (𝓝 (iA w : ℂ)) := by
  have H := i_B_pole_limit hw (ζ := 1) (by norm_num)
  simpa only [i_pole_count_one, i_B_reduced_value_one] using H

theorem i_common_roots_trivial {d : ℕ} {w : Fin d → ℕ} (hg : iGCD w = 1)
    {ζ : ℂ} (hζ : ∀ i, ζ ^ w i = 1) : ζ = 1 := by
  have H : orderOf ζ ∣ iGCD w := Finset.dvd_gcd_iff.mpr (fun i _ => orderOf_dvd_of_pow_eq_one (hζ i))
  rw [hg] at H
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp H)

theorem i_pole_count_lt {d : ℕ} {w : Fin d → ℕ} (hg : iGCD w = 1)
    {ζ : ℂ} (hζ : ζ ≠ 1) : iPoleCount w ζ < d := by
  have hle : iPoleCount w ζ ≤ d := by
    simpa [iPoleCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => ζ ^ w i = 1))
  by_contra! h
  have he : iPoleCount w ζ = d := le_antisymm hle h
  have H : ((Finset.univ : Finset (Fin d)).filter (fun i => ζ ^ w i = 1)).card =
      (Finset.univ : Finset (Fin d)).card := by simpa [iPoleCount] using he
  have H' := Finset.card_filter_eq_iff.mp H
  exact hζ (i_common_roots_trivial hg (fun i => H' i (Finset.mem_univ i)))

/-- Math Workspace anchor: h-265b4aba0dc1d108 -/
theorem i_other_pole_order {d : ℕ} {w : Fin d → ℕ} (hg : iGCD w = 1)
    {ζ : ℂ} (hζ : ζ ≠ 1) : iPoleCount w ζ ≤ d - 1 := by
  have H := i_pole_count_lt hg hζ
  omega

/-- Math Workspace anchor: h-265b4aba0dc1d108 -/
theorem integer_weighted_countpoles_complete {d : ℕ} (hd : 0 < d)
    (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    (iBDenPoly w : PowerSeries ℝ) * iBSeries w = (iBNumPoly w : PowerSeries ℝ) ∧
    (∀ z : ℂ, iBComplex w z = (Polynomial.eval₂RingHom Complex.ofRealHom z (iBNumPoly w)) *
      (Polynomial.eval₂RingHom Complex.ofRealHom z (iBDenPoly w))⁻¹) ∧
    (∀ i : Fin d, ∀ ζ : ℂ, ζ ^ w i = 1 → ‖ζ‖ = 1) ∧
    (∀ z : ℂ, (∀ i, z ^ w i ≠ 1) → AnalyticAt ℂ (iBComplex w) z) ∧
    (∀ p : ℕ, Tendsto (fun z : ℂ => (1 - z ^ p) / (1 - z)) (𝓝[≠] (1 : ℂ)) (𝓝 (p : ℂ))) ∧
    Tendsto (fun z : ℂ => ∏ i, (1 - (1/2 : ℂ) * z ^ w i)) (𝓝 (1 : ℂ)) (𝓝 ((1/2 : ℂ) ^ d)) ∧
    iPoleCount w 1 = d ∧ 0 < iA w ∧
    Tendsto (fun z : ℂ => (1 - z) ^ d * iBComplex w z) (𝓝[≠] (1 : ℂ)) (𝓝 (iA w : ℂ)) ∧
    (∀ ζ : ℂ, (∀ i, ζ ^ w i = 1) → ζ = 1) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 →
      AnalyticAt ℂ (iBPoleReduced w ζ) ζ ∧ iBPoleReduced w ζ ζ ≠ 0 ∧
      (∀ z : ℂ, z ≠ ζ → (ζ - z) ^ iPoleCount w ζ * iBComplex w z = iBPoleReduced w ζ z) ∧
      Tendsto (fun z : ℂ => (ζ - z) ^ iPoleCount w ζ * iBComplex w z)
        (𝓝[≠] ζ) (𝓝 (iBPoleReduced w ζ ζ))) ∧
    (∀ ζ : ℂ, ζ ≠ 1 → iPoleCount w ζ ≤ d - 1) ∧ 0 < iPoleCount w 1 := by
  exact ⟨i_B_fraction_exact w hw, i_B_complex_eval w,
    fun i _ hz => Complex.norm_eq_one_of_pow_eq_one hz (hw i).ne',
    fun _ hz => i_B_analytic_off_roots w hz, i_B_single_den_limit, i_B_num_limit w, i_pole_count_one w, i_A_positive hw,
    i_B_limit_one hw, fun _ hz => i_common_roots_trivial hg hz,
    fun ζ hz => ⟨i_pole_reduced_analytic hw hz, i_pole_reduced_nonzero hw hz,
      fun _ h => i_pole_cancelled w ζ h, i_B_pole_limit hw hz⟩,
    fun _ hz => i_other_pole_order hg hz, by rw [i_pole_count_one]; exact hd⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedCountPoles
