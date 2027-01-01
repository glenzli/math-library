import MathLibrary.ApproximationTheory.RankOneLatticeRMS
import MathLibrary.ApproximationTheory.RankOneLatticeDeterministicOneDimensional
import Mathlib.Data.Fin.SuccPred

namespace MathLibrary.ApproximationTheory.RankOneLatticeRMSOneDimensional
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministicOneDimensional
open MathLibrary.ApproximationTheory.RankOneLatticeRMS
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_rms_value_at_dual_max {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (k : ↥(lDualNonzero N z))
    (hk : ∀ j∈lDualNonzero N z,(lWeight s j)⁻¹≤(lWeight s k.val)⁻¹) :
    lERms s N z=Real.sqrt ((lWeight s k.val)⁻¹) := by
  let M := (lWeight s k.val)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (l_weight_pos s k.val).le
  have hbound : ∀ x∈lRMSErrors s N z,x≤Real.sqrt M := by
    rintro x ⟨f,hc,hu,rfl⟩
    apply Real.sqrt_le_sqrt
    exact (l_shift_risk_upper hs hN z f hc hM hk).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hM)
  have H : IsGreatest (lRMSErrors s N z) (Real.sqrt M) :=
    ⟨l_rms_single_witness hs hN z k,hbound⟩
  exact H.csSup_eq

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_one_inv_attained {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 0 < N)
    (z : lFrequency 1) (hg : lGeneratorGCD N z=1) :
    ∃ k : ↥(lDualNonzero N z), (lWeight (fun _ : Fin 1 => s) k.val)⁻¹=(N : ℝ)^(-(2*s)) ∧
      ∀ j : ↥(lDualNonzero N z),(lWeight (fun _ : Fin 1 => s) j.val)⁻¹≤(N : ℝ)^(-(2*s)) := by
  let k := lOneParam hN z hg ⟨1,by decide⟩
  refine ⟨k,?_,?_⟩
  · change (lWeight (fun _ : Fin 1 => s) (fun _ => (N : ℤ)*1))⁻¹=_
    rw [l_one_inv_scale s hN (by decide : (1:ℤ)≠0)]
    simp [lFactorInv,lFactor]
  · intro j
    obtain ⟨m,rfl⟩ := (l_one_param_bijective hN z hg).2 j
    change (lWeight (fun _ : Fin 1 => s) (fun _ => (N : ℤ)*m.val))⁻¹≤_
    rw [l_one_inv_scale s hN m.property]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (inv_le_one_of_one_le₀ (l_factor_ge_one hs m.val))

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_one_rms_exact {s : ℝ} (hs : 1/2 < s) {N : ℕ} (hN : 0 < N)
    (z : lFrequency 1) (hg : lGeneratorGCD N z=1) :
    lERms (fun _ : Fin 1 => s) N z=(N : ℝ)^(-s) := by
  obtain ⟨k,hk,hm⟩ := l_one_inv_attained (show 0≤s by linarith) hN z hg
  rw [l_rms_value_at_dual_max (fun _ => hs) hN z k (fun j hj => (hm ⟨j,hj⟩).trans_eq hk.symm),hk]
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_one_rms_exact_coprime {s : ℝ} (hs : 1/2 < s) {N : ℕ} (hN : 0 < N)
    (z : lFrequency 1) (hg : Nat.Coprime N (z 0).natAbs) :
    lERms (fun _ : Fin 1 => s) N z=(N : ℝ)^(-s) :=
  l_one_rms_exact hs hN z ((l_1d_generator_gcd N z).trans hg)

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_one_det_rms_ratio {s : ℝ} (hs : 1/2 < s) {N : ℕ} (hN : 0 < N)
    (z : lFrequency 1) (hg : Nat.Coprime N (z 0).natAbs) (θ : lTorus 1) :
    lEDet (fun _ : Fin 1 => s) N z θ =
      Real.sqrt (2*(riemannZeta ((2*s : ℝ) : ℂ)).re)*lERms (fun _ : Fin 1 => s) N z := by
  rw [l_one_det_exact_coprime hs hN z hg θ,l_one_rms_exact_coprime hs hN z hg]

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_rms_sq_le_det_sq {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) :
    lERms s N z ^ 2≤lEDet s N z θ ^ 2 := by
  obtain ⟨k,hk,_,hE,_⟩ := l_rms_exact hd hs hN z
  exact hE.trans_le (l_det_frequency_lower hd hs hN z θ ⟨k,hk⟩)

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
def lAxisGenerator (d : ℕ) : lFrequency (d+1) :=
  Pi.single 0 1

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_axis_missing_frequency {d : ℕ} (N : ℕ) (i : Fin d) :
    (Pi.single i.succ (1:ℤ) : lFrequency (d+1))∈lDualNonzero N (lAxisGenerator d) := by
  constructor
  · rw [l_dual_iff,lDot]
    have H : ∑ j : Fin (d+1),(Pi.single i.succ (1:ℤ) : lFrequency (d+1)) j*lAxisGenerator d j=0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j=0
      · subst j
        rw [Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero i))]
        exact zero_mul _
      · rw [lAxisGenerator,Pi.single_eq_of_ne hj,mul_zero]
    rw [H]
    exact dvd_zero _
  · intro H
    have He := congrFun H i.succ
    simp only [Pi.single_eq_same,Pi.zero_apply] at He
    omega

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_unit_axis_weight {d : ℕ} (s : Fin d → ℝ) (i : Fin d) :
    lWeight s (Pi.single i (1:ℤ))=1 := by
  unfold lWeight
  apply Finset.prod_eq_one
  intro j _
  by_cases h : j=i
  · subst j
    simp [lFactor]
  · simp [Pi.single_eq_of_ne h,lFactor]

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
def lAxisDualFamily {d : ℕ} (N : ℕ) (i : Fin d) : ↥(lDualNonzero N (lAxisGenerator d)) :=
  ⟨Pi.single i.succ (1:ℤ),l_axis_missing_frequency N i⟩

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_axis_dual_family_injective {d : ℕ} (N : ℕ) :
    Function.Injective (lAxisDualFamily (d:=d) N) := by
  intro i j H
  by_contra h
  have hs : i.succ≠j.succ := fun h' => h (Fin.succ_injective _ h')
  have He := congrArg (fun k : ↥(lDualNonzero N (lAxisGenerator d)) => k.val i.succ) H
  change (Pi.single i.succ (1:ℤ) : lFrequency (d+1)) i.succ=(Pi.single j.succ (1:ℤ) : lFrequency (d+1)) i.succ at He
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne hs] at He
  omega

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_axis_rms_one {d : ℕ} (hd : 0 < d) {s : Fin (d+1) → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) :
    lERms s N (lAxisGenerator d)=1 := by
  let i : Fin d := ⟨0,hd⟩
  let k := lAxisDualFamily N i
  have hW : lWeight s k.val=1 := l_unit_axis_weight s i.succ
  have hmax : ∀ j∈lDualNonzero N (lAxisGenerator d),(lWeight s j)⁻¹≤(lWeight s k.val)⁻¹ := by
    intro j _
    rw [hW,inv_one]
    exact inv_le_one_of_one_le₀ (l_weight_ge_one (fun i => by linarith [hs i]) j)
  rw [l_rms_value_at_dual_max hs hN _ k hmax,hW,inv_one,Real.sqrt_one]

/-- Math Workspace anchor: h-5840983a62cc9b28 -/
theorem l_axis_det_sq_lower {d : ℕ} {s : Fin (d+1) → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (θ : lTorus (d+1)) :
    (d:ℝ)≤lEDet s N (lAxisGenerator d) θ ^ 2 := by
  let A := Finset.univ.image (lAxisDualFamily (d:=d) N)
  have hcard : A.card=d := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ (l_axis_dual_family_injective N),Finset.card_univ,Fintype.card_fin]
  have H : ∑ k ∈ A,(lWeight s k.val)⁻¹=(d:ℝ) := by
    calc
      _ = ∑ _ ∈ A,(1:ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        change (lWeight s (Pi.single i.succ (1:ℤ)))⁻¹=1
        rw [l_unit_axis_weight,inv_one]
      _ = _ := by rw [Finset.sum_const,hcard,nsmul_eq_mul,mul_one]
  rw [(l_det_exact_square (d:=d+1) (by omega) hs hN (lAxisGenerator d) θ).2.1,←H]
  exact (l_det_mass_summable hs N (lAxisGenerator d)).sum_le_tsum A
    (fun j _ => inv_nonneg.mpr (l_weight_pos s j).le)

end
end MathLibrary.ApproximationTheory.RankOneLatticeRMSOneDimensional
