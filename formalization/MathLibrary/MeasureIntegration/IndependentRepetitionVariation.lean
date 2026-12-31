import MathLibrary.MeasureIntegration.MaximalCoupling
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Total variation after independent repetitions -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem measurable_fin_coordinate_product {n : ℕ} {g : α → ℝ≥0∞}
    (hg : Measurable g) : Measurable (fun x : Fin n → α ↦ ∏ i : Fin n, g (x i)) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i)

/-- Finite Tonelli for a product of measurable coordinate factors, including the empty product. -/
theorem lintegral_fin_pi_coordinate_product {n : ℕ} (μ : Fin n → Measure α)
    [∀ i, IsFiniteMeasure (μ i)] {g : α → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, (∏ i : Fin n, g (x i)) ∂(Measure.pi μ)) =
      ∏ i : Fin n, ∫⁻ a, g a ∂(μ i) := by
  revert μ
  induction n with
  | zero =>
    intro μ _
    simp only [Fin.prod_univ_zero, lintegral_one, Measure.pi_univ]
  | succ n ih =>
    intro μ _
    let i : Fin (n + 1) := 0
    let ν : Fin n → Measure α := fun j ↦ μ (i.succAbove j)
    letI : ∀ j, IsFiniteMeasure (ν j) := fun j ↦
      inferInstanceAs (IsFiniteMeasure (μ (i.succAbove j)))
    let e : (Fin (n + 1) → α) ≃ᵐ (α × (Fin n → α)) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) i
    let integrand : α × (Fin n → α) → ℝ≥0∞ := fun z ↦
      g z.1 * ∏ j : Fin n, g (z.2 j)
    have he : MeasurePreserving e (Measure.pi μ) ((μ i).prod (Measure.pi ν)) :=
      measurePreserving_piFinSuccAbove μ i
    have hsplit (x : Fin (n + 1) → α) : (∏ j : Fin (n + 1), g (x j)) = integrand (e x) := by
      change (∏ j : Fin (n + 1), g (x j)) = g (x i) * ∏ j : Fin n, g (x (i.succAbove j))
      exact Fin.prod_univ_succAbove (fun j ↦ g (x j)) i
    calc
      _ = ∫⁻ x, integrand (e x) ∂(Measure.pi μ) := lintegral_congr hsplit
      _ = ∫⁻ z, integrand z ∂((μ i).prod (Measure.pi ν)) :=
        (MeasurePreserving.lintegral_map_equiv integrand e he).symm
      _ = (∫⁻ a, g a ∂(μ i)) * ∫⁻ y, (∏ j : Fin n, g (y j)) ∂(Measure.pi ν) :=
        lintegral_prod_mul hg.aemeasurable (measurable_fin_coordinate_product hg).aemeasurable
      _ = _ := by
        rw [ih ν, Fin.prod_univ_succAbove (fun j ↦ ∫⁻ a, g a ∂(μ j)) i]

/-- Finite product measures formed from the same density have the coordinate-product density. -/
theorem measure_fin_pi_with_density (n : ℕ) (R : Measure α) [IsFiniteMeasure R]
    {g : α → ℝ≥0∞} [IsFiniteMeasure (R.withDensity g)] (hg : Measurable g) :
    Measure.pi (fun _ : Fin n ↦ R.withDensity g) =
      (Measure.pi (fun _ : Fin n ↦ R)).withDensity (fun x ↦ ∏ i : Fin n, g (x i)) := by
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ R.withDensity g) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_fin_pi_coordinate_product (fun i ↦ R.restrict (s i)) hg]
  exact Finset.prod_congr rfl fun i _ ↦ (withDensity_apply g (hs i)).symm

/-- The actual product law is the product reference weighted by the product of the derivatives. -/
theorem fin_pi_rn_deriv_density (n : ℕ) (P R : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure R]
    (hPR : P ≪ R) :
    Measure.pi (fun _ : Fin n ↦ P) = (Measure.pi (fun _ : Fin n ↦ R)).withDensity
      (fun x ↦ ∏ i : Fin n, P.rnDeriv R (x i)) := by
  have h := Measure.withDensity_rnDeriv_eq P R hPR
  letI : IsFiniteMeasure (R.withDensity (P.rnDeriv R)) := by
    rw [h]
    infer_instance
  calc
    Measure.pi (fun _ : Fin n ↦ P) = Measure.pi (fun _ : Fin n ↦ R.withDensity (P.rnDeriv R)) :=
      congrArg (fun μ : Measure α ↦ Measure.pi (fun _ : Fin n ↦ μ)) h.symm
    _ = _ := measure_fin_pi_with_density n R (Measure.measurable_rnDeriv P R)

theorem finite_pi_absolutely_continuous (n : ℕ) (P R : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure R] (hPR : P ≪ R) :
    Measure.pi (fun _ : Fin n ↦ P) ≪ Measure.pi (fun _ : Fin n ↦ R) := by
  rw [fin_pi_rn_deriv_density n P R hPR]
  exact withDensity_absolutelyContinuous _ _

theorem rn_deriv_fin_pi (n : ℕ) (P R : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure R]
    (hPR : P ≪ R) :
    (Measure.pi (fun _ : Fin n ↦ P)).rnDeriv (Measure.pi (fun _ : Fin n ↦ R))
      =ᵐ[Measure.pi (fun _ : Fin n ↦ R)] fun x ↦ ∏ i : Fin n, P.rnDeriv R (x i) := by
  rw [fin_pi_rn_deriv_density n P R hPR]
  exact Measure.rnDeriv_withDensity _
    (measurable_fin_coordinate_product (Measure.measurable_rnDeriv P R))

/-- Hellinger affinity calculated using a fixed common reference measure. -/
def affinity_with_reference (P Q R : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, (P.rnDeriv R x * Q.rnDeriv R x) ^ (1 / 2 : ℝ) ∂R

/-- Math Workspace anchor: h-d7179e6ec946e721
Affinity with respect to the product reference is the corresponding power. -/
theorem affinity_with_reference_fin_pi (n : ℕ) (P Q R : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] (hPR : P ≪ R) (hQR : Q ≪ R) :
    affinity_with_reference (Measure.pi (fun _ : Fin n ↦ P)) (Measure.pi (fun _ : Fin n ↦ Q))
      (Measure.pi (fun _ : Fin n ↦ R)) = (affinity_with_reference P Q R) ^ n := by
  let g : α → ℝ≥0∞ := fun x ↦ (P.rnDeriv R x * Q.rnDeriv R x) ^ (1 / 2 : ℝ)
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp
      ((Measure.measurable_rnDeriv P R).mul (Measure.measurable_rnDeriv Q R))
  unfold affinity_with_reference
  calc
    _ = ∫⁻ x, (∏ i : Fin n, g (x i)) ∂(Measure.pi (fun _ : Fin n ↦ R)) := by
      apply lintegral_congr_ae
      filter_upwards [rn_deriv_fin_pi n P R hPR, rn_deriv_fin_pi n Q R hQR] with x hp hq
      dsimp only [g]
      rw [hp, hq, ← Finset.prod_mul_distrib,
        ← ENNReal.prod_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ = ∏ _ : Fin n, ∫⁻ x, g x ∂R := lintegral_fin_pi_coordinate_product (fun _ : Fin n ↦ R) hg
    _ = _ := by simp only [g, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem probability_event_gap_le_one {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set α) :
    |P.real A - Q.real A| ≤ 1 := by
  have hP : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hQ : Q.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := P) (s := A)],
    by linarith [measureReal_nonneg (μ := Q) (s := A)]⟩

private theorem event_tv_probability_le_one {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : event_tv_distance P Q ≤ 1 := by
  unfold event_tv_distance
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro _ ⟨A, _, rfl⟩
  exact probability_event_gap_le_one P Q A

private theorem real_geometric_mean_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 ∧ (a ≠ b → Real.sqrt (a * b) < (a + b) / 2) := by
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  constructor
  · have h := NNReal.coe_le_coe.mpr (NNReal.sqrt_mul_le_half_add a' b')
    simpa only [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_add,
      NNReal.coe_div, NNReal.coe_ofNat, a', b'] using h
  · intro hne
    have hne' : a' ≠ b' := fun h => hne (congrArg (fun r : ℝ≥0 => (r : ℝ)) h)
    have h := NNReal.coe_lt_coe.mpr (NNReal.sqrt_mul_lt_half_add_of_ne hne')
    simpa only [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_add,
      NNReal.coe_div, NNReal.coe_ofNat, a', b'] using h

private theorem left_le_geometric_mean {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ Real.sqrt (a * b) := by
  apply (Real.le_sqrt ha (mul_nonneg ha (ha.trans hab))).2
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left hab ha

/-- Changing from the canonical control measure to any finite dominating reference
preserves the affinity. The two density factors each acquire the same RN factor. -/
theorem affinity_with_reference_eq_canonical {α : Type*} [MeasurableSpace α]
    (P Q R : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (hR : P + Q ≪ R) : affinity_with_reference P Q (P + Q) = affinity_with_reference P Q R := by
  let M := P + Q
  let g (x : α) := (P.rnDeriv M x * Q.rnDeriv M x) ^ (1 / 2 : ℝ)
  have hP : P ≪ M := (Measure.le_add_right le_rfl : P ≤ M).absolutelyContinuous
  have hQ : Q ≪ M := (Measure.le_add_left le_rfl : Q ≤ M).absolutelyContinuous
  have hMeas : Measurable g := (ENNReal.continuous_rpow_const (y := 1 / 2)).measurable.comp
    ((Measure.measurable_rnDeriv P M).mul (Measure.measurable_rnDeriv Q M))
  change (∫⁻ x, g x ∂M) = ∫⁻ x, (P.rnDeriv R x * Q.rnDeriv R x) ^ (1 / 2 : ℝ) ∂R
  rw [← lintegral_rnDeriv_mul hR hMeas.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := R) hP,
    Measure.rnDeriv_mul_rnDeriv (κ := R) hQ] with x hp hq
  change P.rnDeriv M x * M.rnDeriv R x = P.rnDeriv R x at hp
  change Q.rnDeriv M x * M.rnDeriv R x = Q.rnDeriv R x at hq
  rw [← hp, ← hq]
  let a := P.rnDeriv M x
  let b := Q.rnDeriv M x
  let r := M.rnDeriv R x
  change r * (a * b) ^ (1 / 2 : ℝ) = ((a * r) * (b * r)) ^ (1 / 2 : ℝ)
  have hroot : (r ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = r := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [ENNReal.rpow_one]
  rw [show (a * r) * (b * r) = (a * b) * r ^ (2 : ℕ) by ring,
    ENNReal.mul_rpow_of_nonneg (a * b) (r ^ (2 : ℕ)) (by norm_num), hroot, mul_comm r]

/-- Math Workspace anchor: h-d7179e6ec946e721
For probability laws, the Hellinger affinity lies in `[0,1]`, is strictly less
than one for distinct laws, and its complement is bounded by event total variation.
The dominating measure in this statement need not be a probability measure. -/
theorem reference_affinity_bounds {α : Type*} [MeasurableSpace α]
    (P Q R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsFiniteMeasure R]
    (hP : P ≪ R) (hQ : Q ≪ R) :
    let rho := (affinity_with_reference P Q R).toReal
    0 ≤ rho ∧ rho ≤ 1 ∧ (P ≠ Q → rho < 1) ∧ 1 - rho ≤ event_tv_distance P Q := by
  classical
  let p (x : α) := (P.rnDeriv R x).toReal
  let q (x : α) := (Q.rnDeriv R x).toReal
  let e (x : α) := (P.rnDeriv R x * Q.rnDeriv R x) ^ (1 / 2 : ℝ)
  let g (x : α) := Real.sqrt (p x * q x)
  let m (x : α) := (p x + q x) / 2
  have hp (x : α) : 0 ≤ p x := ENNReal.toReal_nonneg
  have hq (x : α) : 0 ≤ q x := ENNReal.toReal_nonneg
  have hE : Measurable e := (ENNReal.continuous_rpow_const (y := 1 / 2)).measurable.comp
    ((Measure.measurable_rnDeriv P R).mul (Measure.measurable_rnDeriv Q R))
  have hEfinite : ∀ᵐ x ∂R, e x < ∞ := by
    filter_upwards [Measure.rnDeriv_lt_top P R, Measure.rnDeriv_lt_top Q R] with x hpx hqx
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hpx.ne hqx.ne)
  have hToReal (x : α) : (e x).toReal = g x := by
    unfold e g p q
    rw [Real.sqrt_eq_rpow, ← ENNReal.toReal_mul, ENNReal.toReal_rpow]
  have hGmeas : Measurable g := by
    rw [← funext hToReal]
    exact hE.ennreal_toReal
  have hRho : (affinity_with_reference P Q R).toReal = ∫ x, g x ∂R := by
    change (∫⁻ x, e x ∂R).toReal = _
    exact (integral_toReal hE.aemeasurable hEfinite).symm.trans
      (integral_congr_ae (Eventually.of_forall hToReal))
  have hPint : Integrable p R := Measure.integrable_toReal_rnDeriv
  have hQint : Integrable q R := Measure.integrable_toReal_rnDeriv
  have hPone : (∫ x, p x ∂R) = 1 := by
    simpa only [p, setIntegral_univ, probReal_univ] using
      Measure.setIntegral_toReal_rnDeriv' hP MeasurableSet.univ
  have hQone : (∫ x, q x ∂R) = 1 := by
    simpa only [q, setIntegral_univ, probReal_univ] using
      Measure.setIntegral_toReal_rnDeriv' hQ MeasurableSet.univ
  have hAM (x : α) : g x ≤ m x ∧ (p x ≠ q x → g x < m x) :=
    real_geometric_mean_bounds (hp x) (hq x)
  have hMint : Integrable m R := (hPint.add hQint).div_const 2
  have hGint : Integrable g R := by
    apply hMint.mono' hGmeas.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (hAM x).1
  have hMean : (∫ x, m x ∂R) = 1 := by
    change (∫ x, (p x + q x) / 2 ∂R) = 1
    rw [integral_div, integral_add hPint hQint, hPone, hQone]
    norm_num
  have hUpper : (affinity_with_reference P Q R).toReal ≤ 1 := by
    rw [hRho, ← hMean]
    exact integral_mono_ae hGint hMint (Eventually.of_forall fun x => (hAM x).1)
  refine ⟨ENNReal.toReal_nonneg, hUpper, ?_, ?_⟩
  · intro hDistinct
    apply lt_of_le_of_ne hUpper
    intro hOne
    have hZero : (∫ x, m x - g x ∂R) = 0 := by
      rw [integral_sub hMint hGint, hMean, ← hRho, hOne, sub_self]
    have hGap := (integral_eq_zero_iff_of_nonneg
      (fun x => sub_nonneg.mpr (hAM x).1) (hMint.sub hGint)).1 hZero
    have hReal : p =ᵐ[R] q := by
      filter_upwards [hGap] with x hx
      change m x - g x = 0 at hx
      by_contra hne
      exact ((hAM x).2 hne).ne (sub_eq_zero.mp hx).symm
    have hDensities : P.rnDeriv R =ᵐ[R] Q.rnDeriv R := by
      filter_upwards [hReal, Measure.rnDeriv_lt_top P R, Measure.rnDeriv_lt_top Q R] with x hx hpx hqx
      exact (ENNReal.toReal_eq_toReal_iff' hpx.ne hqx.ne).1 hx
    apply hDistinct
    calc
      P = R.withDensity (P.rnDeriv R) := (Measure.withDensity_rnDeriv_eq P R hP).symm
      _ = R.withDensity (Q.rnDeriv R) := withDensity_congr_ae hDensities
      _ = Q := Measure.withDensity_rnDeriv_eq Q R hQ
  · have hPmeas : Measurable p := (Measure.measurable_rnDeriv P R).ennreal_toReal
    have hQmeas : Measurable q := (Measure.measurable_rnDeriv Q R).ennreal_toReal
    let A : Set α := {x | q x ≤ p x}
    have hA : MeasurableSet A := measurableSet_le hQmeas hPmeas
    have hPoint (x : α) : p x - g x ≤ A.indicator (fun y => p y - q y) x := by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        have hqg : q x ≤ g x := by
          change q x ≤ Real.sqrt (p x * q x)
          rw [mul_comm (p x) (q x)]
          exact left_le_geometric_mean (hq x) (show q x ≤ p x from hx)
        exact sub_le_sub_left hqg _
      · rw [Set.indicator_of_notMem hx]
        exact sub_nonpos.mpr (left_le_geometric_mean (hp x)
          (le_of_lt (lt_of_not_ge (show ¬ q x ≤ p x from hx))))
    have hShift : (∫ x, p x - g x ∂R) ≤ ∫ x, A.indicator (fun y => p y - q y) x ∂R :=
      integral_mono_ae (hPint.sub hGint) ((hPint.sub hQint).indicator hA) (Eventually.of_forall hPoint)
    have hAintegral : (∫ x in A, p x - q x ∂R) = P.real A - Q.real A := by
      rw [integral_sub hPint.integrableOn hQint.integrableOn]
      exact congrArg₂ (· - ·) (Measure.setIntegral_toReal_rnDeriv' hP hA)
        (Measure.setIntegral_toReal_rnDeriv' hQ hA)
    rw [integral_sub hPint hGint, hPone, ← hRho, integral_indicator hA, hAintegral] at hShift
    have hBdd : BddAbove {r : ℝ | ∃ s, MeasurableSet s ∧ r = |P.real s - Q.real s|} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      exact probability_event_gap_le_one P Q s
    have hEvent : |P.real A - Q.real A| ≤ event_tv_distance P Q :=
      le_csSup hBdd ⟨A, hA, rfl⟩
    exact hShift.trans ((le_abs_self _).trans hEvent)

/-- Two measurable observations under one finite law differ in event total
variation by at most the mass of their disagreement. -/
private theorem event_tv_le_observable_mismatch {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    event_tv_distance (μ.map X) (μ.map Y) ≤ μ.real {z | X z ≠ Y z} := by
  unfold event_tv_distance
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [map_measureReal_apply hX hA, map_measureReal_apply hY hA]
  refine (abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
    (hX hA).nullMeasurableSet (hY hA).nullMeasurableSet).trans ?_
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro z h_diff h_eq
  simp only [mem_symmDiff, mem_preimage, h_eq] at h_diff
  exact h_diff.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

/-- Math Workspace anchor: h-d7179e6ec946e721
Independent copies of the one-coordinate maximal coupling give the prescribed
product marginals and multiply the coordinate agreement probabilities. This
coupling gives an upper bound for the product total variation. -/
theorem independent_coordinate_maximal_coupling (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    let κ := maximal_coupling P Q
    let K := Measure.pi (fun _ : Fin n => κ)
    let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun z i => (z i).1
    let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun z i => (z i).2
    let E : Set (Fin n → ℝ × ℝ) := {z | ∀ i : Fin n, (z i).1 = (z i).2}
    IsProbabilityMeasure K ∧
      K.map X = Measure.pi (fun _ : Fin n => P) ∧
      K.map Y = Measure.pi (fun _ : Fin n => Q) ∧
      K.real E = (1 - event_tv_distance P Q) ^ n ∧
      event_tv_distance (Measure.pi (fun _ : Fin n => P)) (Measure.pi (fun _ : Fin n => Q)) ≤
        1 - (1 - event_tv_distance P Q) ^ n := by
  classical
  intro κ K X Y E
  obtain ⟨hκ_prob, hκ_fst, hκ_snd, _⟩ := maximal_coupling_marginals_and_mismatch P Q
  letI : IsProbabilityMeasure κ := hκ_prob
  have hK_prob : IsProbabilityMeasure K := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => κ))
    infer_instance
  letI : IsProbabilityMeasure K := hK_prob
  have hX : MeasurePreserving X K (Measure.pi (fun _ : Fin n => P)) :=
    measurePreserving_pi (fun _ : Fin n => κ) (fun _ : Fin n => P)
      (f := fun _ : Fin n => (Prod.fst : ℝ × ℝ → ℝ)) (fun _ => ⟨measurable_fst, hκ_fst⟩)
  have hY : MeasurePreserving Y K (Measure.pi (fun _ : Fin n => Q)) :=
    measurePreserving_pi (fun _ : Fin n => κ) (fun _ : Fin n => Q)
      (f := fun _ : Fin n => (Prod.snd : ℝ × ℝ → ℝ)) (fun _ => ⟨measurable_snd, hκ_snd⟩)

  have hκ_agree : κ.real (diagonal ℝ) = 1 - event_tv_distance P Q := by
    obtain ⟨h_tv, _, h_diag, _⟩ := maximal_coupling_optimal P Q
    simpa only [h_tv, sub_sub_cancel] using h_diag
  have h_rect : E = (univ : Set (Fin n)).pi (fun _ : Fin n => diagonal ℝ) := by
    ext z
    change (∀ i : Fin n, (z i).1 = (z i).2) ↔
      (∀ i : Fin n, i ∈ (univ : Set (Fin n)) → z i ∈ diagonal ℝ)
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  have hE_measurable : MeasurableSet E := by
    rw [h_rect]
    exact MeasurableSet.univ_pi fun _ : Fin n => isClosed_diagonal.measurableSet
  have h_agree : K.real E = (1 - event_tv_distance P Q) ^ n := by
    rw [h_rect]
    change (Measure.pi (fun _ : Fin n => κ)
      ((univ : Set (Fin n)).pi (fun _ : Fin n => diagonal ℝ))).toReal = _
    -- The product-law evaluation of this rectangle multiplies the agreement masses.
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
    change (κ.real (diagonal ℝ)) ^ n = _
    rw [hκ_agree]
  have h_disagree : {z | X z ≠ Y z} = Eᶜ := by
    ext z
    change ¬ (X z = Y z) ↔ ¬ (∀ i : Fin n, (z i).1 = (z i).2)
    exact not_congr ⟨fun h i => congrFun h i, fun h => funext h⟩
  have h_mismatch : K.real {z | X z ≠ Y z} = 1 - (1 - event_tv_distance P Q) ^ n := by
    rw [h_disagree, probReal_compl_eq_one_sub hE_measurable, h_agree]
  refine ⟨hK_prob, hX.map_eq, hY.map_eq, h_agree, ?_⟩
  calc
    event_tv_distance (Measure.pi (fun _ : Fin n => P)) (Measure.pi (fun _ : Fin n => Q)) =
        event_tv_distance (K.map X) (K.map Y) := by rw [hX.map_eq, hY.map_eq]
    _ ≤ K.real {z | X z ≠ Y z} :=
      event_tv_le_observable_mismatch K hX.measurable hY.measurable
    _ = 1 - (1 - event_tv_distance P Q) ^ n := h_mismatch

/-- Independent maximal coordinate couplings bound total variation after any
finite number of repetitions, including the empty sample. -/
theorem product_event_tv_upper_bound (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    event_tv_distance (Measure.pi (fun _ : Fin n => P)) (Measure.pi (fun _ : Fin n => Q)) ≤
      1 - (1 - event_tv_distance P Q) ^ n := by
  obtain ⟨_, _, _, _, h_upper⟩ := independent_coordinate_maximal_coupling P Q n
  exact h_upper

/-- The real Hellinger affinity with canonical control measure `P + Q`. -/
def hellinger_affinity {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  (affinity_with_reference P Q (P + Q)).toReal

private theorem hellinger_affinity_probability_bounds {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ hellinger_affinity P Q ∧ hellinger_affinity P Q ≤ 1 ∧
      (P ≠ Q → hellinger_affinity P Q < 1) ∧
      1 - hellinger_affinity P Q ≤ event_tv_distance P Q :=
  reference_affinity_bounds P Q (P + Q)
    (Measure.le_add_right le_rfl : P ≤ P + Q).absolutelyContinuous
    (Measure.le_add_left le_rfl : Q ≤ P + Q).absolutelyContinuous

/-- Math Workspace anchor: h-d7179e6ec946e721
For repeated independent observations, the affinity of the actual product laws
is a power of the one-coordinate affinity. The product of the control measures
justifies the Tonelli calculation, and the canonical definition gives the same value. -/
theorem hellinger_affinity_fin_pi {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hellinger_affinity (Measure.pi (fun _ : Fin n => P)) (Measure.pi (fun _ : Fin n => Q)) =
      (hellinger_affinity P Q) ^ n := by
  let Pn := Measure.pi (fun _ : Fin n => P)
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let R := P + Q
  let Rn := Measure.pi (fun _ : Fin n => R)
  letI : IsProbabilityMeasure Pn := by
    dsimp only [Pn]
    infer_instance
  letI : IsProbabilityMeasure Qn := by
    dsimp only [Qn]
    infer_instance
  letI : IsFiniteMeasure R := by
    dsimp only [R]
    infer_instance
  letI : IsFiniteMeasure Rn := by
    dsimp only [Rn]
    infer_instance
  have hP : P ≪ R := (Measure.le_add_right le_rfl : P ≤ R).absolutelyContinuous
  have hQ : Q ≪ R := (Measure.le_add_left le_rfl : Q ≤ R).absolutelyContinuous
  have hPn : Pn ≪ Rn := finite_pi_absolutely_continuous n P R hP
  have hQn : Qn ≪ Rn := finite_pi_absolutely_continuous n Q R hQ
  have hSum : Pn + Qn ≪ Rn := by
    intro s hs
    rw [Measure.add_apply, hPn hs, hQn hs, zero_add]
  have hPower : affinity_with_reference Pn Qn Rn = (affinity_with_reference P Q R) ^ n :=
    affinity_with_reference_fin_pi n P Q R hP hQ
  change (affinity_with_reference Pn Qn (Pn + Qn)).toReal = (affinity_with_reference P Q R).toReal ^ n
  rw [affinity_with_reference_eq_canonical Pn Qn Rn hSum, hPower, ENNReal.toReal_pow]

/-- Math Workspace anchor: h-d7179e6ec946e721
The affinity bound and the independent maximal-coupling bound give both endpoint
inequalities for total variation after a finite number of observations. -/
theorem independent_repetition_event_tv_bounds (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    let Pn := Measure.pi (fun _ : Fin n => P)
    let Qn := Measure.pi (fun _ : Fin n => Q)
    1 - (hellinger_affinity P Q) ^ n ≤ event_tv_distance Pn Qn ∧
      event_tv_distance Pn Qn ≤ 1 - (1 - event_tv_distance P Q) ^ n := by
  let Pn := Measure.pi (fun _ : Fin n => P)
  let Qn := Measure.pi (fun _ : Fin n => Q)
  letI : IsProbabilityMeasure Pn := by
    dsimp only [Pn]
    infer_instance
  letI : IsProbabilityMeasure Qn := by
    dsimp only [Qn]
    infer_instance
  refine ⟨?_, product_event_tv_upper_bound P Q n⟩
  have h := (hellinger_affinity_probability_bounds Pn Qn).2.2.2
  rw [show hellinger_affinity Pn Qn = (hellinger_affinity P Q) ^ n from hellinger_affinity_fin_pi n P Q] at h
  exact h

/-- Math Workspace anchor: h-d7179e6ec946e721
Distinct real probability laws become perfectly distinguishable in the limit
of independent repetitions, in the sense of normalized event total variation. -/
theorem independent_repetition_event_tv_tendsto_one (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hDistinct : P ≠ Q) :
    Tendsto (fun n : ℕ => event_tv_distance (Measure.pi (fun _ : Fin n => P))
      (Measure.pi (fun _ : Fin n => Q))) atTop (𝓝 1) := by
  have hAffinity := hellinger_affinity_probability_bounds P Q
  have hPower := tendsto_pow_atTop_nhds_zero_of_lt_one hAffinity.1 (hAffinity.2.2.1 hDistinct)
  have hLower : Tendsto (fun n : ℕ => 1 - (hellinger_affinity P Q) ^ n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hPower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds
    (fun n => (independent_repetition_event_tv_bounds P Q n).1)
    (fun n => event_tv_probability_le_one (Measure.pi (fun _ : Fin n => P))
      (Measure.pi (fun _ : Fin n => Q)))

end

end MathLibrary.MeasureIntegration
