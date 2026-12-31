import MathLibrary.MathematicalGeophysicalModels.HalfSpaceReboundPeak
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Piecewise

namespace MathLibrary.MathematicalGeophysicalModels

open Filter Set
open scoped Topology

/-- The integrating-factor formula for one constant-load segment of a rebound mode. -/
theorem halfSpace_const_load_segment (r a b : ℝ) (c : ℂ) (w : ℝ → ℂ)
    (hcont : ContinuousOn w (Icc a b))
    (hODE : ∀ t ∈ Ico a b, HasDerivWithinAt w ((r : ℂ) * (c - w t)) (Ici t) t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    w t = c + (↑(Real.exp (-r * (t - a))) : ℂ) * (w a - c) := by
  let factor := fun z : ℝ => (↑(Real.exp (r * (z - a))) : ℂ)
  let u := fun z : ℝ => factor z * (w z - c)
  have hf : Continuous factor := by dsimp [factor]; fun_prop
  have hu : ContinuousOn u (Icc a b) := hf.continuousOn.mul (hcont.sub continuousOn_const)
  have hzero (z : ℝ) (hz : z ∈ Ico a b) : HasDerivWithinAt u 0 (Ici z) z := by
    have haffine : HasDerivAt (fun x : ℝ => r * (x - a)) r z := by
      simpa only [mul_one] using ((hasDerivAt_id z).sub_const a).const_mul r
    have hexp : HasDerivAt factor ((r : ℂ) * factor z) z := by
      simpa only [factor, Complex.ofReal_mul, mul_comm] using haffine.exp.ofReal_comp
    convert hexp.hasDerivWithinAt.mul ((hODE z hz).sub_const c) using 1
    ring
  have hc := constant_of_has_deriv_right_zero hu hzero t ht
  have hcancel : (↑(Real.exp (-r * (t - a))) : ℂ) * factor t = 1 := by
    dsimp only [factor]
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -r * (t - a) + r * (t - a) = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hend : u a = w a - c := by simp [u, factor]
  calc
    w t = c + (↑(Real.exp (-r * (t - a))) : ℂ) * u t := by
      rw [show u t = factor t * (w t - c) from rfl, ← mul_assoc, hcancel, one_mul]
      ring
    _ = c + (↑(Real.exp (-r * (t - a))) : ℂ) * (w a - c) := by rw [hc, hend]

/-- The constant load is applied until t₁ and then removed. -/
noncomputable def halfSpaceReboundLoadSolution (η D K k t₁ : ℝ) (Q : ℂ) (t : ℝ) : ℂ :=
  let r := halfSpaceReboundRate η D K k
  let c := Q / (↑(D * k ^ 4 + K : ℝ) : ℂ)
  if t < t₁ then c * (1 - ↑(Real.exp (-r * t)))
  else c * (1 - ↑(Real.exp (-r * t₁))) * ↑(Real.exp (-r * (t - t₁)))

/-- The piecewise response is continuous, satisfies the loading and unloading equations,
and reaches a smaller amplitude than the steady response to a nonzero sustained load.

Math Workspace anchor: h-c034de6f2730ee9a
Math Workspace anchor: h-32d6d7d4bb6efa3a
-/
theorem halfSpace_rebound_load_solution (η D K k t₁ : ℝ) (Q : ℂ)
    (hη : 0 < η) (hD : 0 < D) (hK : 0 < K) (hk : k ≠ 0) (ht₁ : 0 < t₁) :
    let B := 2 * η * |k|
    let A := D * k ^ 4 + K
    let w := halfSpaceReboundLoadSolution η D K k t₁ Q
    Continuous w ∧ w 0 = 0 ∧
      (∀ t ∈ Ico 0 t₁, HasDerivWithinAt w ((Q - (A : ℂ) * w t) / (B : ℂ)) (Ici t) t) ∧
      (∀ t ∈ Ici t₁, HasDerivWithinAt w (-(A : ℂ) * w t / (B : ℂ)) (Ici t) t) ∧
      (Q ≠ 0 → ‖w t₁‖ < ‖Q / (A : ℂ)‖) := by
  let B := 2 * η * |k|
  let A := D * k ^ 4 + K
  let r := halfSpaceReboundRate η D K k
  let c := Q / (A : ℂ)
  let loading := fun t : ℝ => c * (1 - ↑(Real.exp (-r * t)))
  let unloading := fun t : ℝ => loading t₁ * ↑(Real.exp (-r * (t - t₁)))
  let w := halfSpaceReboundLoadSolution η D K k t₁ Q
  change Continuous w ∧ w 0 = 0 ∧
    (∀ t ∈ Ico 0 t₁, HasDerivWithinAt w ((Q - (A : ℂ) * w t) / (B : ℂ)) (Ici t) t) ∧
    (∀ t ∈ Ici t₁, HasDerivWithinAt w (-(A : ℂ) * w t / (B : ℂ)) (Ici t) t) ∧
    (Q ≠ 0 → ‖w t₁‖ < ‖c‖)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := mul_pos (by positivity) (abs_pos.mpr hk)
  have hr : 0 < r := div_pos hA hB
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hr' : (r : ℂ) = (A : ℂ) / (B : ℂ) := Complex.ofReal_div A B
  have hw : w = piecewise (Iio t₁) loading unloading := rfl
  have hL : Continuous loading := by dsimp [loading]; fun_prop
  have hU : Continuous unloading := by dsimp [unloading]; fun_prop
  have hjunction : loading t₁ = unloading t₁ := by simp [unloading]
  have hwcont : Continuous w := by
    rw [hw]
    refine hL.piecewise ?_ hU
    simpa only [frontier_Iio, mem_singleton_iff, forall_eq] using hjunction
  have hExp (x d : ℝ) :
      HasDerivAt (fun z : ℝ => (↑(Real.exp (-r * (z - d))) : ℂ))
        (-(r : ℂ) * ↑(Real.exp (-r * (x - d)))) x := by
    have h := (((hasDerivAt_id x).sub_const d).const_mul (-r)).exp.ofReal_comp
    simpa [mul_comm] using h
  have hLoading (t : ℝ) : HasDerivAt loading ((r : ℂ) * (c - loading t)) t := by
    have he : HasDerivAt (fun z : ℝ => (↑(Real.exp (-r * z)) : ℂ))
        (-(r : ℂ) * ↑(Real.exp (-r * t))) t := by simpa using hExp t 0
    convert ((he.const_sub (1 : ℂ)).const_mul c) using 1
    dsimp only [loading]
    ring
  have hUnloading (t : ℝ) : HasDerivAt unloading (-(r : ℂ) * unloading t) t := by
    convert (hExp t t₁).const_mul (loading t₁) using 1
    dsimp only [unloading]
    ring
  refine ⟨hwcont, ?_, ?_, ?_, ?_⟩
  · simp [hw, ht₁, loading]
  · intro t ht
    have hEq : w =ᶠ[𝓝[Ici t] t] loading := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with z hz
      rw [hw, piecewise_eq_of_mem (Iio t₁) loading unloading hz]
    have hwt : w t = loading t := by rw [hw, piecewise_eq_of_mem (Iio t₁) loading unloading ht.2]
    have hODE : (r : ℂ) * (c - loading t) = (Q - (A : ℂ) * w t) / (B : ℂ) := by
      rw [hr', hwt]
      dsimp only [c]
      field_simp [hA', hB']
    rw [← hODE]
    exact (hLoading t).hasDerivWithinAt.congr_of_eventuallyEq hEq hwt
  · intro t ht
    have hEq (z : ℝ) (hz : z ∈ Ici t) : w z = unloading z := by
      rw [hw]
      apply piecewise_eq_of_notMem
      exact fun h => (not_lt_of_ge ((mem_Ici.mp ht).trans (mem_Ici.mp hz))) (mem_Iio.mp h)
    have hwt := hEq t (mem_Ici.mpr le_rfl)
    have hODE : -(r : ℂ) * unloading t = -(A : ℂ) * w t / (B : ℂ) := by
      rw [hr', hwt]
      field_simp [hB']
    rw [← hODE]
    exact (hUnloading t).hasDerivWithinAt.congr_of_mem hEq (mem_Ici.mpr le_rfl)
  · intro hQ
    have ht : t₁ ∉ Iio t₁ := by simp
    have hlt : Real.exp (-r * t₁) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hr ht₁])
    have hpos : 0 < Real.exp (-r * t₁) := Real.exp_pos _
    have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr (div_ne_zero hQ hA')
    rw [hw, piecewise_eq_of_notMem (Iio t₁) loading unloading ht, ← hjunction]
    dsimp only [loading]
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hlt)]
    simpa using mul_lt_mul_of_pos_left (show 1 - Real.exp (-r * t₁) < 1 by linarith) hnorm

/-- Any continuous trajectory satisfying the two modal equations and the zero initial
condition agrees with the explicit loading response for all nonnegative times.

Math Workspace anchor: h-c034de6f2730ee9a
-/
theorem halfSpace_rebound_load_solution_unique (η D K k t₁ : ℝ) (Q : ℂ)
    (v : ℝ → ℂ) (hη : 0 < η) (hD : 0 < D) (hK : 0 < K) (hk : k ≠ 0) (ht₁ : 0 < t₁)
    (hvcont : ContinuousOn v (Ici 0)) (hv0 : v 0 = 0)
    (hvLoad : ∀ t ∈ Ico 0 t₁,
      HasDerivWithinAt v ((Q - (↑(D * k ^ 4 + K : ℝ) : ℂ) * v t) / ↑(2 * η * |k| : ℝ)) (Ici t) t)
    (hvUnload : ∀ t ∈ Ici t₁,
      HasDerivWithinAt v (-(↑(D * k ^ 4 + K : ℝ) : ℂ) * v t / ↑(2 * η * |k| : ℝ)) (Ici t) t) :
    EqOn v (halfSpaceReboundLoadSolution η D K k t₁ Q) (Ici 0) := by
  let B := 2 * η * |k|
  let A := D * k ^ 4 + K
  let r := halfSpaceReboundRate η D K k
  let w := halfSpaceReboundLoadSolution η D K k t₁ Q
  let difference := fun t => v t - w t
  have hB : 0 < B := mul_pos (by positivity) (abs_pos.mpr hk)
  have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hr : (r : ℂ) = (A : ℂ) / (B : ℂ) := Complex.ofReal_div A B
  obtain ⟨hwcont, hw0, hwLoad, hwUnload, _⟩ := halfSpace_rebound_load_solution η D K k t₁ Q hη hD hK hk ht₁
  have hcont : ContinuousOn difference (Ici 0) := hvcont.sub hwcont.continuousOn
  have hw0' : w 0 = 0 := hw0
  have hinit : difference 0 = 0 := by simp [difference, hv0, hw0']
  have hd_load (t : ℝ) (ht : t ∈ Ico 0 t₁) :
      HasDerivWithinAt difference ((r : ℂ) * (0 - difference t)) (Ici t) t := by
    convert (hvLoad t ht).sub (hwLoad t ht) using 1
    change (r : ℂ) * (0 - (v t - w t)) =
      (Q - (A : ℂ) * v t) / (B : ℂ) - (Q - (A : ℂ) * w t) / (B : ℂ)
    rw [hr]
    field_simp [hB']
    ring
  have hd_unload (t : ℝ) (ht : t ∈ Ici t₁) :
      HasDerivWithinAt difference ((r : ℂ) * (0 - difference t)) (Ici t) t := by
    convert (hvUnload t ht).sub (hwUnload t ht) using 1
    change (r : ℂ) * (0 - (v t - w t)) =
      -(A : ℂ) * v t / (B : ℂ) - (-(A : ℂ) * w t / (B : ℂ))
    rw [hr]
    field_simp [hB']
    ring
  have loaded_zero (t : ℝ) (ht : t ∈ Icc 0 t₁) : difference t = 0 := by
    have h := halfSpace_const_load_segment r 0 t₁ 0 difference
      (hcont.mono (fun _ hz => hz.1)) hd_load t ht
    simpa [hinit] using h
  have hmid : difference t₁ = 0 := loaded_zero t₁ (right_mem_Icc.mpr ht₁.le)
  intro t ht
  change v t = w t
  apply sub_eq_zero.mp
  change difference t = 0
  by_cases hle : t ≤ t₁
  · exact loaded_zero t ⟨ht, hle⟩
  · have hsub : Icc t₁ t ⊆ Ici (0 : ℝ) := fun _ hz => ht₁.le.trans hz.1
    have h := halfSpace_const_load_segment r t₁ t 0 difference
      (hcont.mono hsub) (fun z hz => hd_unload z hz.1) t (right_mem_Icc.mpr (le_of_not_ge hle))
    simpa [hmid] using h

end MathLibrary.MathematicalGeophysicalModels
