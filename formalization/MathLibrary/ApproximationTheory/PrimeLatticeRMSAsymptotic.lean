import MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite

namespace MathLibrary.ApproximationTheory.PrimeLatticeRMSAsymptotic
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_axis_attainment {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) :
    (∀ i : Fin d, lPrimeCollisionProbability (p:=p) hd (Pi.single i (1:ℤ)) *
      (lWeight s (Pi.single i (1:ℤ)))⁻¹=lPrimeQ p d ∧
      lPrimeQ p d ∈ lPrimeRiskValues (p:=p) hd s) ∧
    ∃ j, s j=lPrimeMinSmooth hd s ∧
      lPrimeCollisionProbability (p:=p) hd (Pi.single j (p:ℤ)) *
        (lWeight s (Pi.single j (p:ℤ)))⁻¹=(p:ℝ)^(-(2*s j)) ∧
      (p:ℝ)^(-(2*s j)) ∈ lPrimeRiskValues (p:=p) hd s := by
  obtain ⟨j,hj⟩ := (l_prime_min_spec hd s).1
  refine ⟨?_,j,hj,?_,l_prime_scaled_witness hd hs j⟩
  · intro i
    refine ⟨?_,l_prime_unit_witness hd hs i⟩
    rw [l_prime_unit_axis_prob,l_prime_unit_axis_inv,mul_one]
  · rw [l_prime_scaled_axis_prob,l_prime_scaled_axis_inv,one_mul]

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_scaled_q_bounds {d p : ℕ} (hd : 2≤d) (hp : 2≤p) :
    1-(p:ℝ)⁻¹ ≤ (p:ℝ)*lPrimeQ p d ∧ (p:ℝ)*lPrimeQ p d ≤ 1 := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hp0 : (0:ℝ)<p := by linarith
  have hA : (p:ℝ)≤(p:ℝ)^(d-1) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hp1.le (show 1≤d-1 by omega))
  have he : (p:ℝ)^d=(p:ℝ)^(d-1)*p := by
    conv_lhs => rw [show d=d-1+1 by omega,pow_succ]
  have hmul := mul_le_mul_of_nonneg_right hA hp0.le
  have hden : (0:ℝ)<(p:ℝ)^d-1 := by
    rw [he]
    nlinarith
  have hratio : ((p:ℝ)-1)/((p:ℝ)^d-1) ≤ (p:ℝ)⁻¹ := by
    rw [←one_div]
    apply (div_le_div_iff₀ hden hp0).mpr
    rw [he]
    nlinarith
  have hn : 0≤((p:ℝ)-1)/((p:ℝ)^d-1) := div_nonneg (by linarith) hden.le
  have H : (p:ℝ)*lPrimeQ p d=1-((p:ℝ)-1)/((p:ℝ)^d-1) := by
    unfold lPrimeQ
    field_simp [hden.ne']
    rw [he]
    ring
  rw [H]
  constructor <;> linarith

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_scaled_q_tendsto {d : ℕ} (hd : 2≤d) :
    Tendsto (fun p : ℕ=>(p:ℝ)*lPrimeQ p d) atTop (𝓝 1) := by
  have hi : Tendsto (fun p : ℕ=>(p:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun p : ℕ=>1-(p:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with p hp
    exact (l_prime_scaled_q_bounds hd hp).1
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with p hp
    exact (l_prime_scaled_q_bounds hd hp).2

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_scaled_power_tendsto {a : ℝ} (ha : 1/2<a) :
    Tendsto (fun p : ℕ=>(p:ℝ)*(p:ℝ)^(-(2*a))) atTop (𝓝 0) := by
  have H : Tendsto (fun p : ℕ=>(p:ℝ)^(-(2*a-1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y:=2*a-1) (by linarith)).comp tendsto_natCast_atTop_atTop
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with p hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  rw [show -(2*a-1)=(1:ℝ)+(-(2*a)) by ring,Real.rpow_add hp0,Real.rpow_one]

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_worst_scaled_bound_tendsto {d : ℕ} (hd : 0<d) (hd2 : 2≤d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) :
    Tendsto (fun p : ℕ=>(p:ℝ)*lPrimeWorstBound p hd s) atTop (𝓝 1) := by
  have hq := l_prime_scaled_q_tendsto hd2
  have hp := l_prime_scaled_power_tendsto (l_prime_min_gt_half hd hs)
  have H : Tendsto (fun p : ℕ=>max ((p:ℝ)*lPrimeQ p d)
      ((p:ℝ)*(p:ℝ)^(-(2*lPrimeMinSmooth hd s)))) atTop (𝓝 1) := by
    simpa only [max_eq_left (by norm_num : (0:ℝ)≤1)] using hq.max hp
  apply H.congr
  intro p
  exact (mul_max_of_nonneg _ _ (Nat.cast_nonneg p : (0:ℝ)≤p)).symm

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_joint_mse_nonneg {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) (f : C(lTorus d,ℂ)) :
    0≤lPrimeJointMSE (p:=p) hd f := by
  unfold lPrimeJointMSE lPrimeSquaredError
  exact integral_nonneg (fun _=>sq_nonneg _)

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
def lPrimeRMSValues {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) (s : Fin d → ℝ) : Set ℝ :=
  Real.sqrt '' lPrimeRiskValues (p:=p) hd s

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
def lPrimeWorstRMS {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) (s : Fin d → ℝ) : ℝ :=
  sSup (lPrimeRMSValues (p:=p) hd s)

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_worst_rms_greatest {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) :
    IsGreatest (lPrimeRMSValues (p:=p) hd s) (Real.sqrt (lPrimeWorstBound p hd s)) := by
  have H := l_prime_worst_risk_greatest (p:=p) hd hs
  refine ⟨⟨_,H.1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Real.sqrt_le_sqrt (H.2 hx)

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_worst_rms_eq {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) :
    lPrimeWorstRMS (p:=p) hd s=Real.sqrt (lPrimeWorstBound p hd s) :=
  (l_prime_worst_rms_greatest hd hs).csSup_eq

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
abbrev lPrimeIndex := {p : ℕ // p.Prime}

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
def lPrimeAtTop : Filter lPrimeIndex :=
  Filter.comap (Subtype.val : lPrimeIndex → ℕ) atTop

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_atTop_neBot : lPrimeAtTop.NeBot := by
  unfold lPrimeAtTop
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (show ∀ᶠ n : ℕ in atTop, n∈t from ht)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes N
  exact ⟨⟨p,hprime⟩,hN p hp⟩

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_val_tendsto : Tendsto (Subtype.val : lPrimeIndex → ℕ) lPrimeAtTop atTop :=
  tendsto_comap

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_q_ratio_tendsto {d : ℕ} (hd : 2≤d) :
    Tendsto (fun p : lPrimeIndex=>lPrimeQ p.val d/((p.val:ℝ)⁻¹)) lPrimeAtTop (𝓝 1) := by
  have H := (l_prime_scaled_q_tendsto hd).comp l_prime_val_tendsto
  apply H.congr
  intro p
  change (p.val:ℝ)*lPrimeQ p.val d=lPrimeQ p.val d/((p.val:ℝ)⁻¹)
  rw [div_inv_eq_mul,mul_comm]

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
def lPrimeRMSAtPrime {d : ℕ} (hd : 0<d) (s : Fin d → ℝ) (p : lPrimeIndex) : ℝ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact lPrimeWorstRMS (p:=p.val) hd s

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_rms_at_prime_eq {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (p : lPrimeIndex) :
    lPrimeRMSAtPrime hd s p=Real.sqrt (lPrimeWorstBound p.val hd s) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  unfold lPrimeRMSAtPrime
  exact l_prime_worst_rms_eq hd hs

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_rms_ratio_tendsto {d : ℕ} (hd : 0<d) (hd2 : 2≤d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) :
    Tendsto (fun p : lPrimeIndex=>lPrimeRMSAtPrime hd s p/(p.val:ℝ)^(-(1/2:ℝ)))
      lPrimeAtTop (𝓝 1) := by
  have H := (l_prime_worst_scaled_bound_tendsto hd hd2 hs).comp l_prime_val_tendsto
  have HR : Tendsto (fun p : lPrimeIndex=>Real.sqrt ((p.val:ℝ)*lPrimeWorstBound p.val hd s))
      lPrimeAtTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using (Real.continuous_sqrt.continuousAt.tendsto.comp H)
  apply HR.congr
  intro p
  rw [Real.sqrt_mul (Nat.cast_nonneg _),l_prime_rms_at_prime_eq hd hs,
    Real.rpow_neg (Nat.cast_nonneg _),div_inv_eq_mul,←Real.sqrt_eq_rpow,mul_comm]

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_one_dim_min (hd : 0<(1:ℕ)) (s : Fin 1 → ℝ) :
    lPrimeMinSmooth hd s=s 0 := by
  obtain ⟨i,hi⟩ := (l_prime_min_spec hd s).1
  rw [Fin.eq_zero i] at hi
  exact hi.symm

/-- Math Workspace anchor: h-68dfa5ffa9c836d8 -/
theorem l_prime_one_dim_rms {p : ℕ} [Fact p.Prime] (hd : 0<(1:ℕ))
    {s : Fin 1 → ℝ} (hs : ∀ i,1/2<s i) :
    lPrimeWorstRMS (p:=p) hd s=(p:ℝ)^(-(s 0)) := by
  rw [l_prime_worst_rms_eq hd hs,lPrimeWorstBound,l_prime_q_one_dim,l_prime_one_dim_min,
    max_eq_right (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

end
end MathLibrary.ApproximationTheory.PrimeLatticeRMSAsymptotic
