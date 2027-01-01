import MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
import MathLibrary.ApproximationTheory.RankOneLatticeNodes
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
def lDot {d : ℕ} (k z : lFrequency d) : ℤ := ∑ i,k i*z i

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
def lDual {d : ℕ} (N : ℕ) (z : lFrequency d) : Set (lFrequency d) :=
  {k | lDot k z ≡ 0 [ZMOD (N : ℤ)]}

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
def lDualNonzero {d : ℕ} (N : ℕ) (z : lFrequency d) : Set (lFrequency d) :=
  {k | k∈lDual N z ∧ k≠0}

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_dual_iff {d : ℕ} (N : ℕ) (z k : lFrequency d) :
    k∈lDual N z ↔ (N : ℤ) ∣ lDot k z :=
  Int.modEq_zero_iff_dvd

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_dual_zero {d : ℕ} (N : ℕ) (z : lFrequency d) : 0∈lDual N z := by
  rw [l_dual_iff]
  simp [lDot]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_dual_neg {d : ℕ} (N : ℕ) (z k : lFrequency d) : (-k)∈lDual N z ↔ k∈lDual N z := by
  rw [l_dual_iff,l_dual_iff]
  simp [lDot,neg_mul,Finset.sum_neg_distrib]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_dot_complex {d : ℕ} (k z : lFrequency d) :
    (lDot k z : ℂ) = ∑ i,(k i : ℂ)*(z i : ℂ) := by
  simp only [lDot,Int.cast_sum,Int.cast_mul]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_character_translate {d : ℕ} (k : lFrequency d) (x y : lTorus d) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,
    AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
def lRoot {d : ℕ} (N : ℕ) (z k : lFrequency d) : ℂ :=
  Complex.exp ((2 : ℂ)*(Real.pi : ℂ)*Complex.I*(lDot k z : ℂ)/(N : ℂ))

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_root_pow {d : ℕ} {N : ℕ} (hN : 0 < N) (z k : lFrequency d) :
    lRoot N z k ^ N = 1 := by
  have hn : (N : ℂ)≠0 := by exact_mod_cast hN.ne'
  rw [lRoot,← Complex.exp_nat_mul]
  have he : (N : ℂ)*((2 : ℂ)*(Real.pi : ℂ)*Complex.I*(lDot k z : ℂ)/(N : ℂ)) =
      (lDot k z : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by
    calc
      _ = ((2 : ℂ)*(Real.pi : ℂ)*Complex.I*(lDot k z : ℂ)/(N : ℂ))*(N : ℂ) := mul_comm _ _
      _ = (2 : ℂ)*(Real.pi : ℂ)*Complex.I*(lDot k z : ℂ) := div_mul_cancel₀ _ hn
      _ = _ := by ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_root_eq_one {d : ℕ} {N : ℕ} (hN : 0 < N) (z k : lFrequency d) :
    lRoot N z k=1 ↔ k∈lDual N z := by
  have hn : (N : ℂ)≠0 := by exact_mod_cast hN.ne'
  let p : ℂ := 2*(Real.pi : ℂ)*Complex.I
  have hp : p≠0 := by
    unfold p
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  change Complex.exp (p*(lDot k z : ℂ)/(N : ℂ))=1 ↔ _
  rw [Complex.exp_eq_one_iff,l_dual_iff]
  constructor
  · rintro ⟨m,hm⟩
    have he : (lDot k z : ℂ) = (N : ℂ)*(m : ℂ) := by
      apply mul_left_cancel₀ hp
      calc
        _ = (p*(lDot k z : ℂ)/(N : ℂ))*(N : ℂ) := (div_mul_cancel₀ _ hn).symm
        _ = _ := by rw [hm]; ring
    exact ⟨m,by exact_mod_cast he⟩
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have he : (lDot k z : ℂ)=(N : ℂ)*(m : ℂ) := by exact_mod_cast hm
    rw [he]
    calc
      _ = ((m : ℂ)*p)*(N : ℂ)/(N : ℂ) := by ring
      _ = _ := mul_div_cancel_right₀ _ hn

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_offset_mode {d : ℕ} (N : ℕ) (z k : lFrequency d) (ℓ : ℕ) :
    mFourier k (fun i => (((ℓ : ℝ)*(z i : ℝ)/(N : ℝ)) : UnitAddCircle)) = lRoot N z k ^ ℓ := by
  rw [l_mode_exp,lRoot,← Complex.exp_nat_mul]
  congr 1
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast]
  calc
    _ = (2 : ℂ)*(Real.pi : ℂ)*Complex.I*
      (∑ i,((ℓ : ℂ)/(N : ℂ))*((k i : ℂ)*(z i : ℂ))) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = _ := by rw [← Finset.mul_sum,← l_dot_complex]; ring

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_node_mode {d : ℕ} (N : ℕ) (z k : lFrequency d) (θ : lTorus d) (ℓ : ℕ) :
    mFourier k (lNode N z θ ℓ) = mFourier k θ * lRoot N z k ^ ℓ := by
  change mFourier k (θ + (fun i => (((ℓ : ℝ)*(z i : ℝ)/(N : ℝ)) : UnitAddCircle))) = _
  rw [l_character_translate,l_offset_mode]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_geometric_mode_sum {d : ℕ} {N : ℕ} (hN : 0 < N) (z k : lFrequency d) :
    (∑ ℓ ∈ Finset.range N,lRoot N z k ^ ℓ) = if k∈lDual N z then (N : ℂ) else 0 := by
  by_cases hk : k∈lDual N z
  · rw [if_pos hk,(l_root_eq_one hN z k).mpr hk]
    simp
  · rw [if_neg hk]
    have hq : lRoot N z k≠1 := fun h => hk ((l_root_eq_one hN z k).mp h)
    have H := geom_sum_mul (lRoot N z k) N
    rw [l_root_pow hN z k,sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hq)

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_rule_mode {d : ℕ} {N : ℕ} (hN : 0 < N) (z k : lFrequency d) (θ : lTorus d) :
    lRule N z θ (mFourier k) = if k∈lDual N z then mFourier k θ else 0 := by
  have hn : (N : ℂ)≠0 := by exact_mod_cast hN.ne'
  rw [lRule]
  simp_rw [l_node_mode]
  rw [← Finset.mul_sum,l_geometric_mode_sum hN z k]
  split_ifs
  · calc
      _ = ((1/(N : ℂ))*(N : ℂ))*mFourier k θ := by ring
      _ = _ := by rw [one_div_mul_cancel hn,one_mul]
  · ring

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_mode_point_norm {d : ℕ} (k : lFrequency d) (θ : lTorus d) :
    ‖mFourier k θ‖=1 := by
  simp only [mFourier,ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_dual_absolute {d : ℕ} (N : ℕ) (z : lFrequency d) (θ : lTorus d) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => ‖c k‖)) :
    Summable (fun k : ↥(lDualNonzero N z) => ‖c k * mFourier k θ‖) := by
  exact (hc.comp_injective Subtype.val_injective).congr (fun k => by rw [norm_mul,l_mode_point_norm,mul_one]; rfl)

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
def lDualMask {d : ℕ} (N : ℕ) (z : lFrequency d) (θ : lTorus d) (c : lFrequency d → ℂ)
    (k : lFrequency d) : ℂ :=
  if k∈lDual N z then c k*mFourier k θ else 0

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_dual_mask_zero {d : ℕ} (N : ℕ) (z : lFrequency d) (θ : lTorus d) (c : lFrequency d → ℂ) :
    lDualMask N z θ c 0 = c 0 := by
  simp only [lDualMask,if_pos (l_dual_zero N z),mFourier_zero,ContinuousMap.one_apply,mul_one]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_rule_series {d : ℕ} {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d)
    {c : lFrequency d → ℂ} (hc : Summable (fun k => ‖c k‖)) :
    HasSum (lDualMask N z θ c) (lRule N z θ (lSeries c)) := by
  have H := (lRuleCLM N z θ).hasSum (l_series_hasSum hc)
  simp only [map_smul,l_rule_CLM_apply] at H
  apply H.congr_fun
  intro k
  rw [l_rule_mode hN z k θ,lDualMask]
  split_ifs
  · rfl
  · change (0 : ℂ) = c k * 0
    exact (mul_zero _).symm

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_mask_remove_zero {d : ℕ} (N : ℕ) (z : lFrequency d) (θ : lTorus d)
    (c : lFrequency d → ℂ) (k : lFrequency d) :
    (if k=0 then 0 else lDualMask N z θ c k) = (lDualNonzero N z).indicator (fun j => c j*mFourier j θ) k := by
  by_cases hk : k=0
  · simp [hk,lDualNonzero]
  · by_cases hd : k∈lDual N z
    · simp [hk,hd,lDualMask,lDualNonzero]
    · simp [hk,hd,lDualMask,lDualNonzero]

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_error_series {d : ℕ} {N : ℕ} (hN : 0 < N) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    (z : lFrequency d) (θ : lTorus d) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) :
    lRule N z θ (lSeries c) - (∫ x : lTorus d,lSeries c x ∂lMeasure d) =
      ∑' k : ↥(lDualNonzero N z), c k * mFourier k θ := by
  have H := l_rule_series hN z θ (l_absolute_coeff hs hc).1
  have Hsplit := H.summable.tsum_eq_add_tsum_ite (0 : lFrequency d)
  calc
    _ = ∑' k : lFrequency d, if k=0 then 0 else lDualMask N z θ c k := by
      rw [← H.tsum_eq,l_integral_coeff_zero hs hc,Hsplit,l_dual_mask_zero]
      abel
    _ = ∑' k : lFrequency d, (lDualNonzero N z).indicator (fun j => c j*mFourier j θ) k :=
      tsum_congr (l_mask_remove_zero N z θ c)
    _ = _ := (tsum_subtype _ _).symm

/-- Math Workspace anchor: h-548e34e0d9bd1b3b -/
theorem l_rule_exact_error {d : ℕ} {N : ℕ} (hN : 0 < N) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    (z : lFrequency d) (θ : lTorus d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    lRule N z θ f - (∫ x : lTorus d,f x ∂lMeasure d) =
      ∑' k : ↥(lDualNonzero N z),mFourierCoeff f k * mFourier k θ := by
  have hf : f=lSeries (mFourierCoeff f) := l_series_unique hs hc f (fun _ => rfl)
  calc
    _ = lRule N z θ (lSeries (mFourierCoeff f)) -
        (∫ x : lTorus d,lSeries (mFourierCoeff f) x ∂lMeasure d) :=
      congrArg (fun g : C(lTorus d,ℂ) => lRule N z θ g - (∫ x : lTorus d,g x ∂lMeasure d)) hf
    _ = _ := l_error_series hN hs z θ hc

end
end MathLibrary.ApproximationTheory.RankOneLatticeDual
