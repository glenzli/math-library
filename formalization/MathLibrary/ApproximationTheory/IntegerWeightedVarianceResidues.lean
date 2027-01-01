import MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
import Mathlib.Data.Nat.ModEq

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVariance
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open scoped BigOperators Classical
noncomputable section

def iResidT (M L a q : ℕ) : ℕ := L - a - M*q
def iResidQ (M L a t : ℕ) : ℕ := (L - a - t)/M

def iResidIndex (M L a : ℕ) : Finset ℕ :=
  (Finset.range (L+1)).filter (fun t => a+t≤L ∧ a+t ≡ L [MOD M])

theorem i_resid_mem (M L a t : ℕ) :
    t ∈ iResidIndex M L a ↔ a+t ≤ L ∧ a+t ≡ L [MOD M] := by
  simp only [iResidIndex, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  omega

/-- Math Workspace anchor: h-4318e244910c74f1 -/
theorem i_resid_T_spec {M L a q : ℕ} (hM : 0 < M) (ha : a ≤ L) (hq : q ≤ (L-a)/M) :
    a+iResidT M L a q+M*q = L ∧ iResidT M L a q ∈ iResidIndex M L a := by
  have hmq : M*q ≤ L-a := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hM).mp hq
  have he : a+iResidT M L a q+M*q=L := by unfold iResidT; omega
  refine ⟨he, (i_resid_mem _ _ _ _).mpr ⟨by omega, ?_⟩⟩
  apply (Nat.modEq_iff_dvd' (by omega : a+iResidT M L a q≤L)).mpr
  rw [show L-(a+iResidT M L a q)=M*q by omega]
  exact ⟨q,rfl⟩

/-- Math Workspace anchor: h-4318e244910c74f1 -/
theorem i_resid_Q_spec {M L a t : ℕ} (hM : 0 < M) (ht : t ∈ iResidIndex M L a) :
    a+t+M*iResidQ M L a t=L ∧ iResidQ M L a t ≤ (L-a)/M := by
  have ht' := (i_resid_mem M L a t).mp ht
  have ha : M ∣ L-a-t := by
    have hd := (Nat.modEq_iff_dvd' ht'.1).mp ht'.2
    rw [show L-a-t=L-(a+t) by omega]
    exact hd
  have hm : M*iResidQ M L a t=L-a-t := by
    unfold iResidQ
    rw [Nat.mul_comm, Nat.div_mul_cancel ha]
  refine ⟨by omega, ?_⟩
  apply (Nat.le_div_iff_mul_le hM).mpr
  rw [Nat.mul_comm, hm]
  omega

/-- Math Workspace anchor: h-4318e244910c74f1 -/
theorem i_resid_T_Q {M L a t : ℕ} (hM : 0 < M) (ht : t ∈ iResidIndex M L a) :
    iResidT M L a (iResidQ M L a t)=t := by
  have h := (i_resid_Q_spec hM ht).1
  unfold iResidT
  omega

/-- Math Workspace anchor: h-4318e244910c74f1 -/
theorem i_resid_Q_T {M L a q : ℕ} (hM : 0 < M) (ha : a≤L) (hq : q≤(L-a)/M) :
    iResidQ M L a (iResidT M L a q)=q := by
  have h := (i_resid_T_spec hM ha hq).1
  unfold iResidQ
  rw [show L-a-iResidT M L a q=M*q by omega, Nat.mul_div_cancel_left _ hM]

def iResidE {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ) : ℝ :=
  (2 : ℝ)^((iLowCost w u : ℝ)/(iMax w : ℝ))*iLowDensity w u

def iResidF {d : ℕ} (w : Fin d → ℕ) (t : ℕ) : ℝ :=
  (2 : ℝ)^((t : ℝ)/(iMax w : ℝ))*(iCoeff w t)^2

/-- Math Workspace anchor: h-4318e244910c74f1 -/
theorem i_resid_scale_identity {M L a q t : ℕ} (hM : 0 < M) (he : a+t+M*q=L) :
    (2 : ℝ)^((L : ℝ)/(M : ℝ))*(1/2 : ℝ)^q =
      (2 : ℝ)^((a : ℝ)/(M : ℝ))*(2 : ℝ)^((t : ℝ)/(M : ℝ)) := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcast : (a : ℝ)+(t : ℝ)+(M : ℝ)*(q : ℝ)=(L : ℝ) := by exact_mod_cast he
  have hdiv : (L : ℝ)/(M : ℝ)=(a : ℝ)/(M : ℝ)+(t : ℝ)/(M : ℝ)+(q : ℝ) := by
    field_simp [hMr]
    nlinarith [hcast]
  have hh : (1/2 : ℝ)^q = (2 : ℝ)^(-(q : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast, ← inv_pow]
    norm_num
  rw [hdiv, Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
    Real.rpow_add (by norm_num : 0 < (2 : ℝ)), hh, mul_assoc,
    ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)) (q : ℝ) (-(q : ℝ)), add_neg_cancel, Real.rpow_zero, mul_one]

theorem i_resid_scaled_term {d : ℕ} {w : Fin d → ℕ} (hM : 0 < iMax w)
    (L : ℕ) (u : ↥(iLow w) → ℕ) {q t : ℕ}
    (he : iLowCost w u+t+iMax w*q=L) :
    (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iLowDensity w u *
      ((1/2 : ℝ)^q*pB (iMCount w) q*(iCoeff w t)^2)/(L : ℝ)^(iMCount w-1) =
      iResidE w u*iResidF w t*(pB (iMCount w) q/(L : ℝ)^(iMCount w-1)) := by
  unfold iResidE iResidF
  calc
    _ = ((2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*(1/2 : ℝ)^q) *
      (iLowDensity w u*pB (iMCount w) q*(iCoeff w t)^2)/(L : ℝ)^(iMCount w-1) := by ring
    _ = _ := by rw [i_resid_scale_identity hM he]; ring

/-- Math Workspace anchor: h-4318e244910c74f1 -/
theorem i_scaled_S_residues {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (hM : 0 < iMax w) (L : ℕ) :
    (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iS w L/(L : ℝ)^(iMCount w-1) =
      ∑ u ∈ iLowIndex w L, ∑ t ∈ iResidIndex (iMax w) L (iLowCost w u),
        iResidE w u*iResidF w t *
          (pB (iMCount w) (iResidQ (iMax w) L (iLowCost w u) t)/(L : ℝ)^(iMCount w-1)) := by
  rw [i_S_grouped hw hM, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u hu
  have ha := (i_low_index_mem hw L u).mp hu
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_bij' (fun q _ => iResidT (iMax w) L (iLowCost w u) q)
    (fun t _ => iResidQ (iMax w) L (iLowCost w u) t) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact (i_resid_T_spec hM ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).2
  · intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (i_resid_Q_spec hM ht).2)
  · intro q hq
    exact i_resid_Q_T hM ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
  · intro t ht
    exact i_resid_T_Q hM ht
  · intro q hq
    have H := i_resid_T_spec hM ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
    change _ = iResidE w u * iResidF w (iResidT (iMax w) L (iLowCost w u) q) *
      (pB (iMCount w) (iResidQ (iMax w) L (iLowCost w u) (iResidT (iMax w) L (iLowCost w u) q)) /
        (L : ℝ)^(iMCount w-1))
    rw [i_resid_Q_T hM ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
    exact i_resid_scaled_term hM L u H.1

/-- Math Workspace anchor: h-4318e244910c74f1 -/
theorem i_residue_formula_complete {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (L : ℕ) :
    (∀ u : ↥(iLow w) → ℕ, ∀ t : ℕ, t ∈ iResidIndex (iMax w) L (iLowCost w u) ↔
      iLowCost w u+t≤L ∧ iLowCost w u+t ≡ L [MOD iMax w]) ∧
    (∀ u : ↥(iLow w) → ℕ, ∀ t ∈ iResidIndex (iMax w) L (iLowCost w u),
      iLowCost w u+t+iMax w*iResidQ (iMax w) L (iLowCost w u) t=L) ∧
    (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iS w L/(L : ℝ)^(iMCount w-1) =
      ∑ u ∈ iLowIndex w L, ∑ t ∈ iResidIndex (iMax w) L (iLowCost w u),
        iResidE w u*iResidF w t *
          (pB (iMCount w) (iResidQ (iMax w) L (iLowCost w u) t)/(L : ℝ)^(iMCount w-1)) :=
  ⟨fun u t => i_resid_mem (iMax w) L (iLowCost w u) t, fun _ _ ht => (i_resid_Q_spec (i_max_pos hd hw) ht).1,
    i_scaled_S_residues hw (i_max_pos hd hw) L⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
