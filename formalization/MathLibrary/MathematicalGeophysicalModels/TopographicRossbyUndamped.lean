import MathLibrary.MathematicalGeophysicalModels.TopographicRossbyCosine
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field

namespace MathLibrary.MathematicalGeophysicalModels

open Filter Set
open scoped Topology

/-- The zero-initial-data response in the undamped example with k=ℓ=1. -/
noncomputable def topographicRossbyUndampedCoefficient (t : ℝ) : ℂ :=
  -1 + Complex.exp ((↑(t / 3 : ℝ) : ℂ) * Complex.I)

/-- The physical wave is the real part of the evolving Fourier amplitude. -/
noncomputable def topographicRossbyUndampedWave (x y t : ℝ) : ℝ :=
  (topographicRossbyUndampedCoefficient t * Complex.exp ((↑(x + y : ℝ) : ℂ) * Complex.I)).re

/-- In the undamped cosine example the response from zero is a steady wave plus an
undamped oscillation. The physical response has no time limit even at the origin.

Math Workspace anchor: h-f51cc58600b00b2d
Math Workspace anchor: h-ed7aa3c35e677aa8
-/
theorem topographic_rossby_undamped_example :
    let w := topographicRossbyUndampedCoefficient
    let ψ := topographicRossbyUndampedWave
    topographicRossbyInversionFactor 1 1 1 = 3 ∧
    topographicRossbyBackgroundGradient 1 3 1 = 4 ∧
    topographicRossbyFrequency 1 3 1 1 1 = -1 / 3 ∧
    (∀ a : ℂ, topographicRossbySteady 1 3 1 0 1 1 1 a ↔ a = -1) ∧ w 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt w
      (Complex.I / ↑(topographicRossbyInversionFactor 1 1 1) -
        Complex.I * ↑(topographicRossbyFrequency 1 3 1 1 1) * w t) t) ∧
    (∀ (v : ℝ → ℂ), v 0 = 0 → ContinuousOn v (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v ((Complex.I / 3) * (1 + v t)) (Ici t) t) →
      EqOn v w (Ici 0)) ∧
    (∀ t : ℝ, ‖w t - (-1)‖ = 1) ∧
    (∀ x y t : ℝ, ψ x y t = -Real.cos (x + y) + Real.cos (x + y + t / 3)) ∧
    (¬ ∃ L : ℝ, Tendsto (ψ 0 0) atTop (𝓝 L)) := by
  dsimp only
  let w := topographicRossbyUndampedCoefficient
  let ψ := topographicRossbyUndampedWave
  have hμ : topographicRossbyInversionFactor 1 1 1 = 3 := by norm_num [topographicRossbyInversionFactor]
  have hB : topographicRossbyBackgroundGradient 1 3 1 = 4 := by norm_num [topographicRossbyBackgroundGradient]
  have hω : topographicRossbyFrequency 1 3 1 1 1 = -1 / 3 := by
    unfold topographicRossbyFrequency
    rw [hμ, hB]
    norm_num
  have hsteady (a : ℂ) : topographicRossbySteady 1 3 1 0 1 1 1 a ↔ a = -1 := by
    unfold topographicRossbySteady
    rw [hμ, hω]
    push_cast
    simp only [zero_add, mul_one]
    constructor
    · intro heq
      field_simp at heq
      linear_combination -heq
    · rintro rfl
      ring
  have hcoef (t : ℝ) : HasDerivAt (fun z : ℝ => (↑(z / 3 : ℝ) : ℂ)) ((1 : ℂ) / 3) t := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (((hasDerivAt_id t).div_const (3 : ℝ)).ofReal_comp)
  have htime (t : ℝ) : HasDerivAt w (Complex.I / ↑(topographicRossbyInversionFactor 1 1 1) -
      Complex.I * ↑(topographicRossbyFrequency 1 3 1 1 1) * w t) t := by
    have hd := (((hcoef t).mul_const Complex.I).cexp).const_add (-1 : ℂ)
    convert hd using 1
    dsimp only [w, topographicRossbyUndampedCoefficient]
    rw [hμ, hω]
    push_cast
    ring
  have hinit : w 0 = 0 := by simp [w, topographicRossbyUndampedCoefficient]
  have unique (v : ℝ → ℂ) (hv0 : v 0 = 0) (hvcont : ContinuousOn v (Ici 0))
      (hvtime : ∀ t ∈ Ici 0, HasDerivWithinAt v ((Complex.I / 3) * (1 + v t)) (Ici t) t) :
      EqOn v w (Ici 0) := by
    let factor := fun s : ℝ => Complex.exp (-(↑(s / 3 : ℝ) : ℂ) * Complex.I)
    let d := fun s : ℝ => factor s * (v s - w s)
    have hwcont : Continuous w := continuous_iff_continuousAt.mpr (fun t => (htime t).continuousAt)
    have hfcont : Continuous factor := by dsimp [factor]; fun_prop
    have hdcont : ContinuousOn d (Ici 0) :=
      hfcont.continuousOn.mul (hvcont.sub hwcont.continuousOn)
    have hd0 (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt d 0 (Ici t) t := by
      have hf :
          HasDerivAt factor (-(Complex.I / 3) * factor t) t := by
        convert (((hcoef t).neg.mul_const Complex.I).cexp) using 1
        simp only [factor, Pi.neg_apply]
        ring
      have hw : HasDerivWithinAt w ((Complex.I / 3) * (1 + w t)) (Ici t) t := by
        convert (htime t).hasDerivWithinAt using 1
        rw [hμ, hω]
        push_cast
        ring
      convert hf.hasDerivWithinAt.mul ((hvtime t ht).sub hw) using 1
      simp only [Pi.sub_apply]
      ring
    intro t ht
    have hc := constant_of_has_deriv_right_zero (hdcont.mono (fun _ hz => hz.1))
      (fun s hs => hd0 s hs.1) t (right_mem_Icc.mpr ht)
    have hzero : factor t * (v t - w t) = 0 := by simpa [d, hv0, hinit] using hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _))
  have hnorm (t : ℝ) : ‖w t - (-1)‖ = 1 := by
    dsimp only [w, topographicRossbyUndampedCoefficient]
    rw [add_comm (-1 : ℂ), add_sub_cancel_right, mul_comm, Complex.norm_exp_I_mul_ofReal]
  have hphysical (x y t : ℝ) : ψ x y t = -Real.cos (x + y) + Real.cos (x + y + t / 3) := by
    dsimp only [ψ, topographicRossbyUndampedWave, topographicRossbyUndampedCoefficient]
    rw [add_mul, neg_one_mul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.add_re,
      Complex.neg_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    rw [add_comm (t / 3) (x + y)]
  refine ⟨hμ, hB, hω, hsteady, hinit, htime, unique, hnorm, hphysical, ?_⟩
  rintro ⟨L, hL⟩
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) * (6 * Real.pi)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (by positivity : 0 < (6 : ℝ) * Real.pi)).mpr tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) * (6 * Real.pi) + 3 * Real.pi) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ hbase
  have hzero (n : ℕ) : ψ 0 0 ((n : ℝ) * (6 * Real.pi)) = 0 := by
    rw [hphysical, zero_add, Real.cos_zero, zero_add,
      show (n : ℝ) * (6 * Real.pi) / 3 = n * (2 * Real.pi) by ring,
      Real.cos_nat_mul_two_pi]
    norm_num
  have hneg (n : ℕ) : ψ 0 0 ((n : ℝ) * (6 * Real.pi) + 3 * Real.pi) = -2 := by
    rw [hphysical, zero_add, Real.cos_zero, zero_add,
      show ((n : ℝ) * (6 * Real.pi) + 3 * Real.pi) / 3 = n * (2 * Real.pi) + Real.pi by ring,
      Real.cos_nat_mul_two_pi_add_pi]
    norm_num
  have hlim0 : Tendsto (fun n : ℕ => ψ 0 0 ((n : ℝ) * (6 * Real.pi))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (hzero n).symm)
  have hlimNeg : Tendsto (fun n : ℕ => ψ 0 0 ((n : ℝ) * (6 * Real.pi) + 3 * Real.pi)) atTop (𝓝 (-2)) :=
    tendsto_const_nhds.congr (fun n => (hneg n).symm)
  have hLzero : L = 0 := tendsto_nhds_unique (hL.comp hbase) hlim0
  have hLneg : L = -2 := tendsto_nhds_unique (hL.comp hshift) hlimNeg
  exact (by norm_num : (0 : ℝ) ≠ -2) (hLzero.symm.trans hLneg)

end MathLibrary.MathematicalGeophysicalModels
