import MathLibrary.FunctionalAnalysis.HilbertWeakSubsequences
import MathLibrary.FunctionalAnalysis.WeakLimitEstimates
import MathLibrary.FunctionalAnalysis.ConvexEnergyGap
import Mathlib.Analysis.Normed.Lp.ProdLp

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal

namespace MathLibrary.FunctionalAnalysis
variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

local notation "P₂" => WithLp 2 (K × H)

/-- The combined linear part of the measurement and regularization residual. -/
def quadraticEnergyResidualLinear (T : H →L[𝕜] K) (lam : ℝ) : H →L[𝕜] P₂ :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 K H).symm.toContinuousLinearMap.comp
    (T.prod (((Real.sqrt lam : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H))

/-- The actual affine residual in the l2 product norm. -/
def quadraticEnergyResidual (T : H →L[𝕜] K) (b : K) (lam : ℝ) (u : H) : P₂ :=
  quadraticEnergyResidualLinear T lam u - WithLp.toLp 2 (b, (0 : H))

/-- The squared product norm is exactly the original energy, without any norm-equivalence distortion.
Math Workspace anchor: h-702b8ddbb477f314 带约束的二次能量 -/
theorem quadraticEnergyResidual_norm_sq (T : H →L[𝕜] K) (b : K) (lam : ℝ)
    (hlam : 0 ≤ lam) (u : H) :
    ‖quadraticEnergyResidual T b lam u‖ ^ 2 = regularizedQuadraticEnergy T b lam u := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖T u - b‖^2 + ‖((Real.sqrt lam : ℝ) : 𝕜) • u - 0‖^2 = _
  rw [sub_zero, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hlam]
  rfl

/-- This affine residual preserves weak convergence, directly by testing actual bounded linear functionals. -/
theorem quadraticEnergyResidual_weak (T : H →L[𝕜] K) (b : K) (lam : ℝ)
    (u : ℕ → H) (x : H)
    (hu : Tendsto (fun n => toWeakSpace 𝕜 H (u n)) atTop (𝓝 (toWeakSpace 𝕜 H x))) :
    Tendsto (fun n => toWeakSpace 𝕜 P₂ (quadraticEnergyResidual T b lam (u n))) atTop
      (𝓝 (toWeakSpace 𝕜 P₂ (quadraticEnergyResidual T b lam x))) := by
  apply (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mpr
  intro f
  have h := (weakSeq_iff_dual (𝕜 := 𝕜) u x).mp hu (f.comp (quadraticEnergyResidualLinear T lam))
  simpa only [quadraticEnergyResidual, map_sub, ContinuousLinearMap.comp_apply] using
    h.sub (tendsto_const_nhds (x := f (WithLp.toLp 2 (b, (0 : H)))))

/-- Weak limits of energy-convergent sequences cannot increase their energy.
Use the exact product norm and norm liminf, equivalent to the two-component
liminf argument in the source. -/
theorem quadraticEnergy_weak_limit_le (T : H →L[𝕜] K) (b : K) (lam : ℝ)
    (hlam : 0 ≤ lam) (u : ℕ → H) (x : H) (m : ℝ)
    (hu : Tendsto (fun n => toWeakSpace 𝕜 H (u n)) atTop (𝓝 (toWeakSpace 𝕜 H x)))
    (hJ : Tendsto (fun n => regularizedQuadraticEnergy T b lam (u n)) atTop (𝓝 m))
    (hm : 0 ≤ m) :
    regularizedQuadraticEnergy T b lam x ≤ m := by
  have hw := quadraticEnergyResidual_weak T b lam u x hu
  have hnorm := weakSeq_norm_le_liminf (𝕜 := 𝕜) _ _ hw
  have hsq : Tendsto (fun n => ‖quadraticEnergyResidual T b lam (u n)‖^2) atTop (𝓝 m) := by
    simpa only [quadraticEnergyResidual_norm_sq T b lam hlam] using hJ
  have hlim : Tendsto (fun n => ‖quadraticEnergyResidual T b lam (u n)‖) atTop (𝓝 (Real.sqrt m)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  rw [hlim.liminf_eq] at hnorm
  rw [← quadraticEnergyResidual_norm_sq T b lam hlam x, ← Real.sq_sqrt hm]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The genuine minimizing sequence on any nonempty weakly sequentially closed
constraint set has a weak limit attaining the infimum.
Math Workspace anchor: h-702b8ddbb477f314 带约束的二次能量 -/
theorem quadraticEnergy_exists_minimizer (T : H →L[𝕜] K) (b : K) (lam : ℝ)
    (hlam : 0 < lam) (C : Set H) (hCne : C.Nonempty)
    (hC : ∀ (u : ℕ → H) (x : H), (∀ n, u n ∈ C) →
      Tendsto (fun n => toWeakSpace 𝕜 H (u n)) atTop (𝓝 (toWeakSpace 𝕜 H x)) → x ∈ C) :
    ∃ x ∈ C, ∀ y ∈ C, regularizedQuadraticEnergy T b lam x ≤
      regularizedQuadraticEnergy T b lam y := by
  let J := regularizedQuadraticEnergy T b lam
  let m := sInf (J '' C)
  have hJnonneg (x : H) : 0 ≤ J x := by unfold J regularizedQuadraticEnergy; positivity
  have hnonempty : (J '' C).Nonempty := hCne.image _
  have hbelow : BddBelow (J '' C) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hJnonneg x⟩
  have hm : 0 ≤ m := le_csInf hnonempty (by rintro _ ⟨x, _, rfl⟩; exact hJnonneg x)
  have hml (x : H) (hx : x ∈ C) : m ≤ J x := csInf_le hbelow ⟨x, hx, rfl⟩
  have hApprox (n : ℕ) : ∃ x ∈ C, J x < m+1/((n : ℝ)+1) := by
    obtain ⟨z, hz, hlt⟩ := exists_lt_of_csInf_lt (s := J '' C) hnonempty
      (show m < m+1/((n : ℝ)+1) from lt_add_of_pos_right m (by positivity))
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, hlt⟩
  choose u hu hApproxU using hApprox
  have hJ : Tendsto (fun n => J (u n)) atTop (𝓝 m) := by
    have hlim : Tendsto (fun n : ℕ => m+1/((n : ℝ)+1)) atTop (𝓝 m) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => hml (u n) (hu n)) (fun n => (hApproxU n).le)
  let R := Real.sqrt ((m+1)/lam)
  have hrad (n : ℕ) : ‖u n‖ ≤ R := by
    have he : lam * ‖u n‖^2 ≤ J (u n) := by unfold J regularizedQuadraticEnergy; linarith [sq_nonneg ‖T (u n)-b‖]
    have h1 : 1 / ((n : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsq : ‖u n‖^2 ≤ (m+1)/lam := by
      apply (le_div_iff₀ hlam).mpr
      linarith [he, hApproxU n, h1]
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (m+1)/lam)] at hsq
    have h := sq_le_sq.mp hsq
    simpa only [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] using h
  obtain ⟨φ,x,hφ,_,_,hweak⟩ := hilbert_bounded_weak_subseq_closedSpan (𝕜 := 𝕜) u R hrad
  have hx := hC (fun n => u (φ n)) x (fun n => hu (φ n)) hweak
  have hJφ : Tendsto (fun n => J (u (φ n))) atTop (𝓝 m) :=
    hJ.comp hφ.tendsto_atTop
  have hmin : J x ≤ m :=
    quadraticEnergy_weak_limit_le T b lam hlam.le _ x m hweak hJφ hm
  exact ⟨x, hx, fun y hy => hmin.trans (hml y hy)⟩

/-- In the convex case the actual minimizer is unique, by the sharp established
two-term quadratic energy gap (exercise 10.5).
Math Workspace anchor: h-702b8ddbb477f314 带约束的二次能量 -/
theorem quadraticEnergy_exists_unique_minimizer (T : H →L[𝕜] K) (b : K) (lam : ℝ)
    (hlam : 0 < lam) (C : Set H) (hCne : C.Nonempty)
    (hC : ∀ (u : ℕ → H) (x : H), (∀ n, u n ∈ C) →
      Tendsto (fun n => toWeakSpace 𝕜 H (u n)) atTop (𝓝 (toWeakSpace 𝕜 H x)) → x ∈ C) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
    Convex ℝ C → ∃! x : H, x ∈ C ∧ ∀ y ∈ C,
      regularizedQuadraticEnergy T b lam x ≤ regularizedQuadraticEnergy T b lam y := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  intro hconv
  obtain ⟨x,hx,hmin⟩ := quadraticEnergy_exists_minimizer T b lam hlam C hCne hC
  refine ⟨x, ⟨hx,hmin⟩, ?_⟩
  rintro y ⟨hy,hymin⟩
  have hgap := regularizedQuadraticEnergy_gap T b lam C x hx hmin y hy hconv
  have hle : lam*‖y-x‖^2 ≤ 0 := by linarith [hymin x hx, sq_nonneg ‖T (y-x)‖]
  have h0 : ‖y-x‖^2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

end MathLibrary.FunctionalAnalysis
