import MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.ModEq

namespace MathLibrary.ApproximationTheory.IntegerWeightedVariancePositive
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVariance
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
open Filter Set
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_finite_bezout {ι : Type*} (s : Finset ι) (w : ι → ℕ) :
    ∃ z : ι → ℤ, (∑ i ∈ s, (w i : ℤ)*z i) = ((s.gcd w : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := ih
    let z' : ι → ℤ := fun j => if j=i then (w i).gcdA (s.gcd w) else z j*(w i).gcdB (s.gcd w)
    have hi' : z' i = (w i).gcdA (s.gcd w) := by simp [z']
    have hs : (∑ j ∈ s, (w j : ℤ)*z' j) = ((s.gcd w : ℕ) : ℤ)*(w i).gcdB (s.gcd w) := by
      calc
        _ = ∑ j ∈ s, ((w j : ℤ)*z j)*(w i).gcdB (s.gcd w) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [z', hji, mul_assoc]
        _ = _ := by rw [← Finset.sum_mul, hz]
    refine ⟨z', ?_⟩
    rw [Finset.sum_insert hi, hi', hs, Finset.gcd_insert]
    exact (Nat.gcd_eq_gcd_ab (w i) (s.gcd w)).symm

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_full_residue_repr {d : ℕ} (w : Fin d → ℕ) (hg : iGCD w=1) (hM : 0 < iMax w) (r : ℕ) :
    ∃ l : Fin d → ℕ, iCost w l ≡ r [MOD iMax w] := by
  obtain ⟨z,hz⟩ := i_finite_bezout Finset.univ w
  change (∑ i, (w i : ℤ)*z i) = (iGCD w : ℤ) at hz
  rw [hg, Nat.cast_one] at hz
  let l : Fin d → ℕ := fun i => (((r : ℤ)*z i) % (iMax w : ℤ)).toNat
  have hM0 : (iMax w : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hl : ∀ i, (l i : ℤ) ≡ (r : ℤ)*z i [ZMOD (iMax w : ℤ)] := by
    intro i
    unfold l
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM0)]
    exact Int.mod_modEq _ _
  have hs : (∑ i, (w i : ℤ)*(l i : ℤ)) ≡ ∑ i, (w i : ℤ)*((r : ℤ)*z i) [ZMOD (iMax w : ℤ)] :=
    Int.ModEq.sum (fun i _ => (hl i).mul_left (w i : ℤ))
  have hsum : (∑ i, (w i : ℤ)*((r : ℤ)*z i)) = (r : ℤ) := by
    calc
      _ = (r : ℤ)*(∑ i, (w i : ℤ)*z i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hz, mul_one]
  rw [hsum] at hs
  refine ⟨l, Int.natCast_modEq_iff.mp ?_⟩
  simpa only [iCost, Nat.cast_sum, Nat.cast_mul] using hs

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_low_gcd_one {d : ℕ} (w : Fin d → ℕ) (hg : iGCD w=1) :
    Nat.gcd (iMax w) ((iLow w).gcd w)=1 := by
  let g := Nat.gcd (iMax w) ((iLow w).gcd w)
  have hM : g ∣ iMax w := Nat.gcd_dvd_left _ _
  have hD : g ∣ (iLow w).gcd w := Nat.gcd_dvd_right _ _
  have hG : g ∣ iGCD w := by
    unfold iGCD
    apply Finset.dvd_gcd
    intro i _
    by_cases hi : i ∈ iLow w
    · exact hD.trans (Finset.gcd_dvd hi)
    · have he : w i=iMax w := by
        by_contra hn
        exact hi ((i_low_mem w i).mpr hn)
      rw [he]
      exact hM
  rw [hg] at hG
  exact Nat.dvd_one.mp hG

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_low_residue_repr {d : ℕ} (w : Fin d → ℕ) (hg : iGCD w=1) (hM : 0 < iMax w) (r : ℕ) :
    ∃ u : ↥(iLow w) → ℕ, iLowCost w u ≡ r [MOD iMax w] := by
  obtain ⟨l,hl⟩ := i_full_residue_repr w hg hM r
  rw [i_cost_group] at hl
  have hm : iMax w*mLevel (iHighProj w l) ≡ 0 [MOD iMax w] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨mLevel (iHighProj w l),rfl⟩
  have ha : iLowCost w (iLowProj w l)+iMax w*mLevel (iHighProj w l) ≡ iLowCost w (iLowProj w l) [MOD iMax w] := by
    simpa only [add_zero] using (Nat.ModEq.refl (iLowCost w (iLowProj w l))).add hm
  exact ⟨iLowProj w l, ha.symm.trans hl⟩

theorem i_resid_F_zero {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) : iResidF w 0=1 := by
  simp [iResidF, i_coeff_zero hw]

theorem i_resid_weight_nonneg {d : ℕ} (w : Fin d → ℕ) (r : ℕ) (p : iResidPair w) :
    0 ≤ iResidWeight w r p := by
  unfold iResidWeight
  split_ifs
  · exact mul_nonneg (i_residual_E_pos w p.1).le (i_residual_F_nonneg w p.2)
  · exact le_rfl

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_resid_C_pos {d : ℕ} (hd : 0<d) {w : Fin d → ℕ} (hw : ∀ i, 0<w i) (hg : iGCD w=1) (r : ℕ) :
    0 < iResidC w r := by
  obtain ⟨u,hu⟩ := i_low_residue_repr w hg (i_max_pos hd hw) r
  have hp : iResidWeight w r (u,0) = iResidE w u := by simp [iResidWeight,hu,i_resid_F_zero hw]
  have H : (∑ p ∈ ({(u,0)} : Finset (iResidPair w)), iResidWeight w r p) ≤
    ∑' p : iResidPair w, iResidWeight w r p :=
    (i_resid_weight_summable hd hw r).sum_le_tsum _ (fun p _ => i_resid_weight_nonneg w r p)
  rw [Finset.sum_singleton, hp] at H
  exact mul_pos (i_resid_K_pos _ (i_max_pos hd hw)) (lt_of_lt_of_le (i_residual_E_pos w u) H)

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_resid_empty_case {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i,0<w i) (hg : iGCD w=1)
    (h : iLow w = ∅) (u : ↥(iLow w) → ℕ) :
    iMax w=1 ∧ iLowCost w u=0 ∧ iResidE w u=1 ∧ iResidWeight w 0 (u,0)=1 := by
  have hm := i_low_empty_primitive h hg
  have ha := i_low_empty_cost h u
  have hE : iResidE w u=1 := by rw [iResidE, ha, i_low_empty_density h]; simp
  refine ⟨hm,ha,hE,?_⟩
  have hc : 0 ≡ 0 [MOD iMax w] := Nat.ModEq.refl 0
  simp [iResidWeight,ha,hE,i_resid_F_zero hw,hc]

def iResidScaled {d : ℕ} (w : Fin d → ℕ) (L : ℕ) : ℝ :=
  (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iS w L/(L : ℝ)^(iMCount w-1)

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_resid_uniform_scaled {d : ℕ} (hd : 0<d) (w : Fin d → ℕ) (hw : ∀ i,0<w i) (hg : iGCD w=1) :
    ∃ lo hi : ℝ, 0<lo ∧ 0<hi ∧ ∀ᶠ L : ℕ in atTop, lo ≤ iResidScaled w L ∧ iResidScaled w L ≤ hi := by
  let s : Finset ℕ := Finset.range (iMax w)
  have hM := i_max_pos hd hw
  have hz : 0 ∈ s := Finset.mem_range.mpr hM
  have hs : s.Nonempty := ⟨0,hz⟩
  let lo : ℝ := s.inf' hs (iResidC w)/2
  let hi : ℝ := 2*s.sup' hs (iResidC w)
  have hl : 0 < s.inf' hs (iResidC w) := (Finset.lt_inf'_iff hs).mpr (fun r _ => i_resid_C_pos hd hw hg r)
  have hh : 0 < s.sup' hs (iResidC w) := (i_resid_C_pos hd hw hg 0).trans_le (Finset.le_sup' (iResidC w) hz)
  have hlo : 0<lo := by unfold lo; positivity
  have hhi : 0<hi := by unfold hi; positivity
  have hEach : ∀ r ∈ s, ∀ᶠ L : ℕ in atTop, L ≡ r [MOD iMax w] → lo ≤ iResidScaled w L ∧ iResidScaled w L ≤ hi := by
    intro r hr
    have hlr : lo < iResidC w r := by
      have hle := Finset.inf'_le (iResidC w) hr
      unfold lo
      linarith
    have hur : iResidC w r < hi := by
      have hle := Finset.le_sup' (iResidC w) hr
      unfold hi
      linarith
    have H : Tendsto (iResidScaled w) (iResidAtTop (iMax w) r) (𝓝 (iResidC w r)) :=
      i_resid_S_limit hd w hw r
    have hev : ∀ᶠ L in iResidAtTop (iMax w) r, lo ≤ iResidScaled w L ∧ iResidScaled w L ≤ hi := by
      filter_upwards [(tendsto_order.mp H).1 _ hlr,(tendsto_order.mp H).2 _ hur] with L hlL huL
      exact ⟨hlL.le,huL.le⟩
    unfold iResidAtTop at hev
    exact Filter.eventually_inf_principal.mp hev
  refine ⟨lo,hi,hlo,hhi,?_⟩
  filter_upwards [(eventually_all_finset s).mpr hEach] with L hL
  exact hL (L % iMax w) (Finset.mem_range.mpr (Nat.mod_lt L hM)) (Nat.mod_modEq _ _).symm

def iResidScale {d : ℕ} (w : Fin d → ℕ) (L : ℕ) : ℝ :=
  (2 : ℝ)^(-((L : ℝ)/(iMax w : ℝ)))*(1+(L : ℝ))^(iMCount w-1)

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_resid_order {d : ℕ} (hd : 0<d) (w : Fin d → ℕ) (hw : ∀ i,0<w i) (hg : iGCD w=1) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ᶠ L : ℕ in atTop, a*iResidScale w L ≤ iS w L ∧ iS w L ≤ b*iResidScale w L := by
  obtain ⟨lo,hi,hlo,hhi,hbounds⟩ := i_resid_uniform_scaled hd w hw hg
  let k := iMCount w-1
  refine ⟨lo/(2 : ℝ)^k,hi,by positivity,hhi,?_⟩
  filter_upwards [hbounds,eventually_ge_atTop (1 : ℕ)] with L hL hL1
  have hLr : 1≤(L : ℝ) := by exact_mod_cast hL1
  let R : ℝ := (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))
  have hR : 0<R := by unfold R; positivity
  have hpow : 0<(L : ℝ)^k := pow_pos (by linarith) _
  change lo ≤ R*iS w L/(L : ℝ)^k ∧ R*iS w L/(L : ℝ)^k ≤ hi at hL
  have hlow : lo*(L : ℝ)^k/R ≤ iS w L :=
    (div_le_iff₀ hR).mpr (by simpa [mul_comm] using (le_div_iff₀ hpow).mp hL.1)
  have hupp : iS w L ≤ hi*(L : ℝ)^k/R :=
    (le_div_iff₀ hR).mpr (by simpa [mul_comm] using (div_le_iff₀ hpow).mp hL.2)
  have hneg : (2 : ℝ)^(-((L : ℝ)/(iMax w : ℝ))) = R⁻¹ :=
    Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) _
  change lo/(2 : ℝ)^k*((2 : ℝ)^(-((L : ℝ)/(iMax w : ℝ)))*(1+(L : ℝ))^k) ≤ iS w L ∧
    iS w L ≤ hi*((2 : ℝ)^(-((L : ℝ)/(iMax w : ℝ)))*(1+(L : ℝ))^k)
  rw [hneg]
  constructor
  · calc
      _ = (lo/(2 : ℝ)^k)*(1+(L : ℝ))^k/R := by ring
      _ ≤ lo*(L : ℝ)^k/R := by
        apply div_le_div_of_nonneg_right _ hR.le
        calc
          _ ≤ (lo/(2 : ℝ)^k)*(2*(L : ℝ))^k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
          _ = _ := by rw [mul_pow]; field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ _ := hlow
  · calc
      _ ≤ hi*(L : ℝ)^k/R := hupp
      _ ≤ hi*(1+(L : ℝ))^k/R := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hhi.le) hR.le
      _ = _ := by ring

/-- Math Workspace anchor: h-caba5f28ba2fb5c5 -/
theorem i_resid_positive_order_complete {d : ℕ} (hd : 0<d) (w : Fin d → ℕ) (hw : ∀ i,0<w i) (hg : iGCD w=1) :
    Nat.gcd (iMax w) ((iLow w).gcd w)=1 ∧
    (∀ r, ∃ u : ↥(iLow w) → ℕ, iLowCost w u ≡ r [MOD iMax w]) ∧
    (∀ r, 0 < iResidC w r) ∧
    (iLow w=∅ → ∀ u : ↥(iLow w) → ℕ, iMax w=1 ∧ iLowCost w u=0 ∧ iResidE w u=1 ∧ iResidWeight w 0 (u,0)=1) ∧
    (∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ᶠ L : ℕ in atTop, a*iResidScale w L ≤ iS w L ∧ iS w L ≤ b*iResidScale w L) ∧
    (∀ r, Tendsto (iResidScaled w) (iResidAtTop (iMax w) r) (𝓝 (iResidC w r))) :=
  ⟨i_low_gcd_one w hg, fun r => i_low_residue_repr w hg (i_max_pos hd hw) r,
    i_resid_C_pos hd hw hg, i_resid_empty_case hw hg,
    i_resid_order hd w hw hg, i_resid_S_limit hd w hw⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedVariancePositive
