import MathLibrary.KineticTheoryOfGases.InflowExtrapolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

namespace MathLibrary.KineticTheoryOfGases.InflowSteady

open Set
open InflowExtrapolation

noncomputable section

/-- The stationary equations (11.1), divided by the corresponding transport speeds.
The endpoint values use the continuous traces on the closed interval. -/
structure IsSteadyInflow (L v ν ε a b : ℝ) (fPlus fMinus : ℝ → ℝ) : Prop where
  plus_continuous : ContinuousOn fPlus (Icc 0 L)
  minus_continuous : ContinuousOn fMinus (Icc 0 L)
  plus_derivative : ∀ x ∈ Ioo 0 L, HasDerivAt fPlus (ν / (2 * ε * v) * (fMinus x - fPlus x)) x
  minus_derivative : ∀ x ∈ Ioo 0 L, HasDerivAt fMinus (ν / (2 * ε * v) * (fMinus x - fPlus x)) x
  left_inflow : fPlus 0 = a
  right_inflow : fMinus L = b

/-- The positive-velocity steady profile. -/
def plusProfile (L v ν ε a b x : ℝ) : ℝ := a + (slope L v ν ε a b / 2) * x

/-- The negative-velocity steady profile. -/
def minusProfile (L v ν ε a b x : ℝ) : ℝ :=
  a + (slope L v ν ε a b / 2) * (x + 2 * extrapolationLength v ν ε)

private theorem eq_affine_of_constant_derivative {L m : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f m x) :
    EqOn f (fun x => f 0 + m * x) (Icc 0 L) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simp
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hsub : Icc 0 x ⊆ Icc 0 L := fun _ hy => ⟨hy.1, hy.2.trans hx.2⟩
  obtain ⟨_, _, hm⟩ := exists_hasDerivAt_eq_slope f (fun _ => m) hxpos (hf.mono hsub)
    (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
  have heq : m * x = f x - f 0 :=
    (eq_div_iff hx0).mp (by simpa only [sub_zero] using hm)
  change f x = f 0 + m * x
  linarith only [heq]

/-- Math Workspace anchor: h-753fc4e63f68da2a
The two affine populations are the unique steady solution on the physical interval. -/
theorem isSteadyInflow_iff {L v ν ε a b : ℝ} {fPlus fMinus : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hν : 0 < ν) (hε : 0 < ε) :
    IsSteadyInflow L v ν ε a b fPlus fMinus ↔
      EqOn fPlus (plusProfile L v ν ε a b) (Icc 0 L) ∧
      EqOn fMinus (minusProfile L v ν ε a b) (Icc 0 L) := by
  let ℓ := extrapolationLength v ν ε
  let m := slope L v ν ε a b
  let q : ℝ := ν / (2 * ε * v)
  have hℓ : 0 < ℓ := div_pos (mul_pos hε hv) hν
  have hlen : 0 < L + 2 * ℓ := add_pos hL (mul_pos (by norm_num) hℓ)
  have hscale : q * (2 * ℓ) = 1 := by
    change ν / (2 * ε * v) * (2 * (ε * v / ν)) = 1
    field_simp [hv.ne', hν.ne', hε.ne']
  have hm : m * (L + 2 * ℓ) = 2 * (b - a) := div_mul_cancel₀ _ hlen.ne'
  constructor
  · intro h
    let k := q * (fMinus 0 - fPlus 0)
    have hdiff : ∀ x ∈ Icc 0 L, fMinus x - fPlus x = fMinus 0 - fPlus 0 := by
      have hp := eq_affine_of_constant_derivative (h.minus_continuous.sub h.plus_continuous)
        (m := 0) (fun x hx => by
          simpa only [sub_self] using (h.minus_derivative x hx).sub (h.plus_derivative x hx))
      simpa only [zero_mul, add_zero] using hp
    have hp : EqOn fPlus (fun x => a + k * x) (Icc 0 L) := by
      rw [← h.left_inflow]
      exact eq_affine_of_constant_derivative h.plus_continuous (fun x hx => by
        have hd := h.plus_derivative x hx
        change HasDerivAt fPlus (q * (fMinus x - fPlus x)) x at hd
        rwa [hdiff x (Ioo_subset_Icc_self hx)] at hd)
    have hn := eq_affine_of_constant_derivative h.minus_continuous (m := k) (fun x hx => by
      have hd := h.minus_derivative x hx
      change HasDerivAt fMinus (q * (fMinus x - fPlus x)) x at hd
      rwa [hdiff x (Ioo_subset_Icc_self hx)] at hd)
    have hLend : b = fMinus 0 + k * L := h.right_inflow.symm.trans (hn (right_mem_Icc.mpr hL.le))
    have hk : k * (L + 2 * ℓ) = b - a := by
      calc
        _ = k * L + q * (2 * ℓ) * (fMinus 0 - fPlus 0) := by dsimp only [k]; ring
        _ = _ := by rw [hscale, one_mul, h.left_inflow, hLend]; ring
    have hkHalf : k = m / 2 := by
      calc
        _ = (b - a) / (L + 2 * ℓ) := (eq_div_iff hlen.ne').mpr hk
        _ = _ := by dsimp only [m, InflowExtrapolation.slope]; ring
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [hp hx, hkHalf]
      rfl
    · intro x hx
      calc
        _ = fMinus 0 + k * x := hn hx
        _ = a + k * (x + 2 * ℓ) := by linarith only [hk, hLend]
        _ = _ := by rw [hkHalf]; rfl
  · rintro ⟨hp, hn⟩
    have hpd (x : ℝ) : HasDerivAt (plusProfile L v ν ε a b) (m / 2) x := by
      simpa only [zero_add, mul_one] using
        (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul (m / 2))
    have hnd (x : ℝ) : HasDerivAt (minusProfile L v ν ε a b) (m / 2) x := by
      simpa only [zero_add, add_zero, mul_one] using
        (hasDerivAt_const x a).add (((hasDerivAt_id x).add (hasDerivAt_const x (2 * ℓ))).const_mul (m / 2))
    have hderiv (x : ℝ) (hx : x ∈ Ioo 0 L) :
        q * (fMinus x - fPlus x) = m / 2 := by
      rw [hn (Ioo_subset_Icc_self hx), hp (Ioo_subset_Icc_self hx)]
      change q * ((a + m / 2 * (x + 2 * ℓ)) - (a + m / 2 * x)) = m / 2
      calc
        _ = (m / 2) * (q * (2 * ℓ)) := by ring
        _ = _ := by rw [hscale, mul_one]
    have hpc : ContinuousOn (plusProfile L v ν ε a b) (Icc 0 L) :=
      fun x _ => (hpd x).continuousAt.continuousWithinAt
    have hnc : ContinuousOn (minusProfile L v ν ε a b) (Icc 0 L) :=
      fun x _ => (hnd x).continuousAt.continuousWithinAt
    refine ⟨ContinuousOn.congr hpc hp, ContinuousOn.congr hnc hn, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change HasDerivAt fPlus (q * (fMinus x - fPlus x)) x
      rw [hderiv x hx]
      apply (hpd x).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hp hy
    · intro x hx
      change HasDerivAt fMinus (q * (fMinus x - fPlus x)) x
      rw [hderiv x hx]
      apply (hnd x).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hn hy
    · rw [hp (left_mem_Icc.mpr hL.le)]
      simp [plusProfile]
    · rw [hn (right_mem_Icc.mpr hL.le)]
      change a + m / 2 * (L + 2 * ℓ) = b
      calc
        _ = a + (m * (L + 2 * ℓ)) / 2 := by ring
        _ = _ := by rw [hm]; ring

/-- Math Workspace anchor: h-753fc4e63f68da2a
The explicit populations solve the stationary equations and both inflow conditions. -/
theorem steady_exists {L v ν ε a b : ℝ} (hL : 0 < L) (hv : 0 < v) (hν : 0 < ν) (hε : 0 < ε) :
    IsSteadyInflow L v ν ε a b (plusProfile L v ν ε a b) (minusProfile L v ν ε a b) :=
  (isSteadyInflow_iff hL hv hν hε).mpr ⟨eqOn_refl _ _, eqOn_refl _ _⟩

/-- Math Workspace anchor: h-753fc4e63f68da2a
The population sum and scaled difference are precisely the density and flux in (11.4). -/
theorem steady_density_and_flux {L v ν ε a b : ℝ} {fPlus fMinus : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hν : 0 < ν) (hε : 0 < ε)
    (h : IsSteadyInflow L v ν ε a b fPlus fMinus) :
    EqOn (fun x => fPlus x + fMinus x) (density L v ν ε a b) (Icc 0 L) ∧
      EqOn (fun x => (v / ε) * (fPlus x - fMinus x)) (fun _ => flux L v ν ε a b) (Icc 0 L) := by
  obtain ⟨hp, hn⟩ := (isSteadyInflow_iff hL hv hν hε).mp h
  refine ⟨?_, ?_⟩
  · intro x hx
    change fPlus x + fMinus x = _
    rw [hp hx, hn hx]
    unfold plusProfile minusProfile density
    ring
  · intro x hx
    let ℓ := extrapolationLength v ν ε
    let D := diffusionCoefficient v ν
    let m := InflowExtrapolation.slope L v ν ε a b
    have hcoef : v / ε * ℓ = D := by
      change v / ε * (ε * v / ν) = v ^ 2 / ν
      field_simp [hε.ne', hν.ne']
    change (v / ε) * (fPlus x - fMinus x) = -D * m
    rw [hp hx, hn hx]
    change (v / ε) * ((a + m / 2 * x) - (a + m / 2 * (x + 2 * ℓ))) = -D * m
    calc
      _ = -(v / ε * ℓ) * m := by ring
      _ = _ := by rw [hcoef]

private theorem affine_population_nonneg {length offset a b : ℝ} (hlen : 0 < length)
    (hoff : offset ∈ Icc 0 length) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a + (2 * (b - a) / length) / 2 * offset := by
  let t := offset / length
  have ht₀ : 0 ≤ t := div_nonneg hoff.1 hlen.le
  have ht₁ : t ≤ 1 := (div_le_one hlen).mpr hoff.2
  calc
    0 ≤ (1 - t) * a + t * b := add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) ha) (mul_nonneg ht₀ hb)
    _ = _ := by dsimp only [t]; ring

/-- Math Workspace anchor: h-753fc4e63f68da2a
The two populations are convex combinations of the incoming densities at every physical point. -/
theorem steady_populations_nonneg {L v ν ε a b : ℝ} {fPlus fMinus : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hν : 0 < ν) (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : IsSteadyInflow L v ν ε a b fPlus fMinus) {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 ≤ fPlus x ∧ 0 ≤ fMinus x := by
  obtain ⟨hp, hn⟩ := (isSteadyInflow_iff hL hv hν hε).mp h
  let ℓ := extrapolationLength v ν ε
  have hℓ : 0 < ℓ := div_pos (mul_pos hε hv) hν
  have htwo : 0 ≤ 2 * ℓ := mul_nonneg (by norm_num) hℓ.le
  have hlen : 0 < L + 2 * ℓ := add_pos_of_pos_of_nonneg hL htwo
  rw [hp hx, hn hx]
  exact ⟨affine_population_nonneg hlen ⟨hx.1, hx.2.trans (le_add_of_nonneg_right htwo)⟩ ha hb,
    affine_population_nonneg hlen ⟨add_nonneg hx.1 htwo, add_le_add_left hx.2 _⟩ ha hb⟩

/-- The Dirichlet steady total density on the comparison interval. -/
def dirichletDensity (L a b x : ℝ) : ℝ := 2 * a + 2 * (b - a) * x / L

/-- Math Workspace anchor: h-753fc4e63f68da2a
The exact supremum in (11.5) is attained at the left endpoint. -/
theorem steady_density_uniform_error {L v ν ε a b : ℝ} {fPlus fMinus : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hν : 0 < ν) (hε : 0 < ε)
    (h : IsSteadyInflow L v ν ε a b fPlus fMinus) :
    let ℓ := extrapolationLength v ν ε
    sSup ((fun x => |fPlus x + fMinus x - dirichletDensity L a b x|) '' Icc 0 L) =
      2 * |b - a| * ℓ / (L + 2 * ℓ) := by
  intro ℓ
  let s : ℝ := 2 * (b - a) * ℓ / (L + 2 * ℓ)
  have hℓ : 0 < ℓ := div_pos (mul_pos hε hv) hν
  have hlen : 0 < L + 2 * ℓ := add_pos hL (mul_pos (by norm_num) hℓ)
  have hρ := (steady_density_and_flux hL hv hν hε h).1
  have hs : |s| = 2 * |b - a| * ℓ / (L + 2 * ℓ) := by
    dsimp only [s]
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos hℓ, abs_of_pos hlen]
  have hdiff (x : ℝ) (hx : x ∈ Icc 0 L) :
      fPlus x + fMinus x - dirichletDensity L a b x = s * (1 - 2 * x / L) := by
    have hρx : fPlus x + fMinus x = density L v ν ε a b x := hρ hx
    rw [hρx]
    change (2 * a + (x + ℓ) * (2 * (b - a) / (L + 2 * ℓ))) -
      (2 * a + 2 * (b - a) * x / L) = s * (1 - 2 * x / L)
    dsimp only [s]
    field_simp [hL.ne', hlen.ne']
    ring
  rw [← hs]
  apply IsGreatest.csSup_eq
  constructor
  · have hzero := left_mem_Icc.mpr hL.le
    refine ⟨0, hzero, ?_⟩
    change |fPlus 0 + fMinus 0 - dirichletDensity L a b 0| = |s|
    rw [hdiff 0 hzero, mul_zero, zero_div, sub_zero, mul_one]
  · rintro _ ⟨x, hx, rfl⟩
    have hlow : 0 ≤ 2 * x / L := div_nonneg (mul_nonneg (by norm_num) hx.1) hL.le
    have hhigh : 2 * x / L ≤ 2 := (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
    have hfactor : |1 - 2 * x / L| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hhigh], by linarith only [hlow]⟩
    change |fPlus x + fMinus x - dirichletDensity L a b x| ≤ |s|
    rw [hdiff x hx, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hfactor

end

end MathLibrary.KineticTheoryOfGases.InflowSteady
