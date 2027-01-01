import MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
import Mathlib.Algebra.BigOperators.Fin

namespace MathLibrary.ApproximationTheory.RankOneLatticeDeterministicOneDimensional
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_1d_generator_gcd (N : ℕ) (z : lFrequency 1) :
    lGeneratorGCD N z=Nat.gcd N (z 0).natAbs := by
  unfold lGeneratorGCD
  have h : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp [Fin.eq_zero i]
  rw [h,Finset.gcd_singleton,normalize_eq]

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_1d_dual_iff (N : ℕ) (z k : lFrequency 1) (hg : lGeneratorGCD N z=1) :
    k∈lDual N z ↔ (N : ℤ) ∣ k 0 := by
  rw [l_dual_iff,lDot,Fin.sum_univ_one]
  constructor
  · intro h
    apply l_coordinate_coprime_cancel hg
    intro i
    simpa only [Fin.eq_zero i] using h
  · intro h
    exact dvd_mul_of_dvd_left h _

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_1d_nonzero_iff (N : ℕ) (z k : lFrequency 1) (hg : lGeneratorGCD N z=1) :
    k∈lDualNonzero N z ↔ (N : ℤ) ∣ k 0 ∧ k 0≠0 := by
  change k∈lDual N z ∧ k≠0 ↔ _
  rw [l_1d_dual_iff N z k hg]
  constructor
  · rintro ⟨h,hk⟩
    refine ⟨h,fun h0 => hk ?_⟩
    funext i
    rw [Fin.eq_zero i,h0,Pi.zero_apply]
  · rintro ⟨h,hk⟩
    exact ⟨h,fun h0 => hk (by simpa only [Pi.zero_apply] using congrFun h0 0)⟩

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
def lOneParam {N : ℕ} (hN : 0 < N) (z : lFrequency 1) (hg : lGeneratorGCD N z=1)
    (m : {m : ℤ // m≠0}) : ↥(lDualNonzero N z) :=
  ⟨fun _ => (N : ℤ)*m.val,(l_1d_nonzero_iff N z _ hg).mpr
    ⟨⟨m.val,rfl⟩,mul_ne_zero (by exact_mod_cast hN.ne') m.property⟩⟩

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_one_param_bijective {N : ℕ} (hN : 0 < N) (z : lFrequency 1) (hg : lGeneratorGCD N z=1) :
    Function.Bijective (lOneParam hN z hg) := by
  have hn : (N : ℤ)≠0 := by exact_mod_cast hN.ne'
  constructor
  · intro a b h
    apply Subtype.ext
    apply mul_left_cancel₀ hn
    exact congrArg (fun k : ↥(lDualNonzero N z) => k.val 0) h
  · intro k
    obtain ⟨hdiv,hk⟩ := (l_1d_nonzero_iff N z k.val hg).mp k.property
    obtain ⟨m,hm⟩ := hdiv
    have hm0 : m≠0 := by
      intro h
      exact hk (by rw [hm,h,mul_zero])
    refine ⟨⟨m,hm0⟩,Subtype.ext ?_⟩
    funext i
    change (N : ℤ)*m=k.val i
    rw [Fin.eq_zero i,hm]

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
def lOneDualEquiv {N : ℕ} (hN : 0 < N) (z : lFrequency 1) (hg : lGeneratorGCD N z=1) :
    {m : ℤ // m≠0} ≃ ↥(lDualNonzero N z) :=
  Equiv.ofBijective (lOneParam hN z hg) (l_one_param_bijective hN z hg)

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_one_inv_scale (s : ℝ) {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : m≠0) :
    (lWeight (fun _ : Fin 1 => s) (fun _ => (N : ℤ)*m))⁻¹ =
      (N : ℝ)^(-(2*s))*lFactorInv s m := by
  have hn : (N : ℤ)≠0 := by exact_mod_cast hN.ne'
  rw [l_inv_product,Fin.prod_univ_one,l_factorInv_nonzero s (mul_ne_zero hn hm),l_factorInv_nonzero s hm]
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)]
  exact Real.mul_rpow (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N) (abs_nonneg _)

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_factorInv_punctured {s : ℝ} (hs : 1/2 < s) :
    (∑' m : {m : ℤ // m≠0},lFactorInv s m)=2*(riemannZeta ((2*s : ℝ) : ℂ)).re := by
  have H := (l_factorInv_summable hs).tsum_eq_add_tsum_ite 0
  rw [l_factorInv_tsum hs,l_factorInv_zero] at H
  calc
    _ = ∑' m : ℤ, if m=0 then 0 else lFactorInv s m := by
      change (∑' m : ↥{m : ℤ | m≠0},lFactorInv s m) = _
      rw [tsum_subtype {m : ℤ | m≠0} (lFactorInv s)]
      apply tsum_congr
      intro m
      by_cases hm : m=0 <;> simp [hm,Set.indicator]
    _ = _ := (add_left_cancel H).symm

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_one_det_mass {s : ℝ} (hs : 1/2 < s) {N : ℕ} (hN : 0 < N) (z : lFrequency 1)
    (hg : lGeneratorGCD N z=1) :
    lDetMass (fun _ : Fin 1 => s) N z = (N : ℝ)^(-(2*s))*(2*(riemannZeta ((2*s : ℝ) : ℂ)).re) := by
  let e := lOneDualEquiv hN z hg
  unfold lDetMass
  calc
    _ = ∑' m : {m : ℤ // m≠0},(lWeight (fun _ : Fin 1 => s) (e m))⁻¹ := (e.tsum_eq _).symm
    _ = ∑' m : {m : ℤ // m≠0},(N : ℝ)^(-(2*s))*lFactorInv s m := by
      apply tsum_congr
      intro m
      change (lWeight (fun _ : Fin 1 => s) (fun _ => (N : ℤ)*m.val))⁻¹=_
      exact l_one_inv_scale s hN m.property
    _ = _ := by rw [tsum_mul_left,l_factorInv_punctured hs]

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_one_det_exact {s : ℝ} (hs : 1/2 < s) {N : ℕ} (hN : 0 < N) (z : lFrequency 1)
    (hg : lGeneratorGCD N z=1) (θ : lTorus 1) :
    lEDet (fun _ : Fin 1 => s) N z θ = Real.sqrt (2*(riemannZeta ((2*s : ℝ) : ℂ)).re)*(N : ℝ)^(-s) := by
  rw [(l_det_exact_square (d:=1) (s:=fun _ : Fin 1 => s) (by decide) (fun _ => hs) hN z θ).1,l_one_det_mass hs hN z hg,
    Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have he : Real.sqrt ((N : ℝ)^(-(2*s))) = (N : ℝ)^(-s) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [he,mul_comm]

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_one_det_exact_coprime {s : ℝ} (hs : 1/2 < s) {N : ℕ} (hN : 0 < N) (z : lFrequency 1)
    (hg : Nat.Coprime N (z 0).natAbs) (θ : lTorus 1) :
    lEDet (fun _ : Fin 1 => s) N z θ = Real.sqrt (2*(riemannZeta ((2*s : ℝ) : ℂ)).re)*(N : ℝ)^(-s) :=
  l_one_det_exact hs hN z ((l_1d_generator_gcd N z).trans hg) θ

/-- Math Workspace anchor: h-9f8b48cda5f4f01e -/
theorem l_det_frequency_lower {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d)
    (k : ↥(lDualNonzero N z)) :
    (lWeight s k)⁻¹ ≤ lEDet s N z θ ^ 2 := by
  rw [(l_det_exact_square hd hs hN z θ).2.1]
  exact (l_det_mass_summable hs N z).le_tsum k (fun j _ => inv_nonneg.mpr (l_weight_pos s j).le)

end
end MathLibrary.ApproximationTheory.RankOneLatticeDeterministicOneDimensional
