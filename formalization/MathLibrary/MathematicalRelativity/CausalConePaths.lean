import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.DenselyOrdered

/-! # Future causal order, piecewise causal curves, and equality at a null displacement -/

namespace MathLibrary.MathematicalRelativity

open Set
open scoped Topology RealInnerProductSpace

noncomputable section

/-- The future causal cone of one time coordinate and a normed spatial space.
Math Workspace anchor: h-21bfad58c4b0354b -/
def futureCausalCone (E : Type*) [NormedAddCommGroup E] : Set (ℝ × E) :=
  {w | ‖w.2‖ ≤ w.1}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The time-positive Minkowski pairing in any real inner product space.
Math Workspace anchor: h-21bfad58c4b0354b -/
def spacetimePairing (u v : ℝ × E) : ℝ :=
  u.1 * v.1 - inner ℝ u.2 v.2

/-- The signed quadratic form of the displacement.
Math Workspace anchor: h-21bfad58c4b0354b -/
def spacetimeSquare (u : ℝ × E) : ℝ :=
  spacetimePairing u u

/-- The associated quadratic form in coordinates.
Math Workspace anchor: h-21bfad58c4b0354b -/
theorem spacetimeSquare_eq (u : ℝ × E) :
    spacetimeSquare u = u.1 ^ 2 - ‖u.2‖ ^ 2 := by
  rw [spacetimeSquare, spacetimePairing, real_inner_self_eq_norm_sq, pow_two u.1]

/-- Causal precedence includes equality of events.
Math Workspace anchor: h-21bfad58c4b0354b -/
def CausalPrecedes (A B : ℝ × E) : Prop :=
  B - A ∈ futureCausalCone E

omit [InnerProductSpace ℝ E] in
/-- The boundary of the cone has time coordinate equal to spatial norm.
Math Workspace anchor: h-21bfad58c4b0354b -/
theorem frontier_futureCausalCone :
    frontier (futureCausalCone E) = {w | w.1 = ‖w.2‖} := by
  let shift : ℝ × E ≃ₜ ℝ × E := {
    toFun w := (w.1 - ‖w.2‖, w.2)
    invFun w := (w.1 + ‖w.2‖, w.2)
    left_inv := fun w => Prod.ext (sub_add_cancel w.1 ‖w.2‖) rfl
    right_inv := fun w => Prod.ext (add_sub_cancel_right w.1 ‖w.2‖) rfl
    continuous_toFun := (continuous_fst.sub (continuous_norm.comp continuous_snd)).prodMk continuous_snd
    continuous_invFun := (continuous_fst.add (continuous_norm.comp continuous_snd)).prodMk continuous_snd
  }
  let f := fun w : ℝ × E => w.1 - ‖w.2‖
  have ho : IsOpenMap f := isOpenMap_fst.comp shift.isOpenMap
  have hc : Continuous f := continuous_fst.comp shift.continuous
  have he : futureCausalCone E = f ⁻¹' Ici 0 := by
    ext w
    change ‖w.2‖ ≤ w.1 ↔ 0 ≤ w.1 - ‖w.2‖
    exact sub_nonneg.symm
  rw [he, ← ho.preimage_frontier_eq_frontier_preimage hc, frontier_Ici]
  ext w
  change w.1 - ‖w.2‖ = 0 ↔ _
  exact sub_eq_zero

/-- A nonzero future cone vector has positive time, and it is null exactly at the cone boundary.
Math Workspace anchor: h-21bfad58c4b0354b -/
theorem futureCausal_nonzero_and_null {w : ℝ × E} (hw : w ∈ futureCausalCone E) (hne : w ≠ 0) :
    0 < w.1 ∧ (spacetimeSquare w = 0 ↔ w.1 = ‖w.2‖) := by
  change ‖w.2‖ ≤ w.1 at hw
  have ht : 0 ≤ w.1 := (norm_nonneg _).trans hw
  refine ⟨?_, ?_⟩
  · by_contra! hnot
    have he₁ : w.1 = 0 := le_antisymm hnot ht
    have he₂ : w.2 = 0 := norm_eq_zero.mp (le_antisymm (hw.trans hnot) (norm_nonneg _))
    exact hne (Prod.ext he₁ he₂)
  · rw [spacetimeSquare_eq, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs,
      abs_of_nonneg ht, abs_of_nonneg (norm_nonneg _)]

omit [InnerProductSpace ℝ E] in
private theorem causal_cone_add {u v : ℝ × E} (hu : u ∈ futureCausalCone E)
    (hv : v ∈ futureCausalCone E) : u + v ∈ futureCausalCone E :=
  (norm_add_le u.2 v.2).trans (add_le_add hu hv)

omit [InnerProductSpace ℝ E] in
private theorem causal_cone_no_line {u : ℝ × E} (hu : u ∈ futureCausalCone E)
    (hn : -u ∈ futureCausalCone E) : u = 0 := by
  change ‖u.2‖ ≤ u.1 at hu
  have hn' : ‖u.2‖ ≤ -u.1 := by simpa only [futureCausalCone, mem_setOf_eq, Prod.snd_neg,
    Prod.fst_neg, norm_neg] using hn
  have hT : u.1 = 0 := by linarith [norm_nonneg u.2]
  have hx : u.2 = 0 := norm_eq_zero.mp (le_antisymm (hu.trans_eq hT) (norm_nonneg _))
  exact Prod.ext hT hx

omit [InnerProductSpace ℝ E] in
/-- Causal precedence is reflexive, transitive, and antisymmetric.
Math Workspace anchor: h-a4236ebf0a9bfa7b -/
theorem causalPrecedes_partialOrder :
    (∀ A : ℝ × E, CausalPrecedes A A) ∧
    (∀ A B C : ℝ × E, CausalPrecedes A B → CausalPrecedes B C → CausalPrecedes A C) ∧
    (∀ A B : ℝ × E, CausalPrecedes A B → CausalPrecedes B A → A = B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    change ‖(A - A).2‖ ≤ (A - A).1
    simp
  · intro A B C hab hbc
    change C - A ∈ futureCausalCone E
    rw [← sub_add_sub_cancel C B A]
    exact causal_cone_add hbc hab
  · intro A B hab hba
    have hn : -(B - A) ∈ futureCausalCone E := by simpa only [neg_sub] using hba
    exact (sub_eq_zero.mp (causal_cone_no_line hab hn)).symm

/-- A finite partition with closed-piece differentiability and future causal interior tangent.
Math Workspace anchor: h-a4236ebf0a9bfa7b -/
structure CausalPartition (γ : ℝ → ℝ × E) (a b : ℝ) where
  size : ℕ
  point : ℕ → ℝ
  first : point 0 = a
  last : point size = b
  ordered : ∀ i < size, point i < point (i + 1)
  smooth : ∀ i < size, ContDiffOn ℝ 1 γ (Icc (point i) (point (i + 1)))
  future : ∀ i < size, ∀ s ∈ Ioo (point i) (point (i + 1)),
    derivWithin γ (Icc (point i) (point (i + 1))) s ∈ futureCausalCone E

/-- A continuous piecewise differentiable future causal path, allowing zero tangents.
Math Workspace anchor: h-a4236ebf0a9bfa7b -/
def IsPiecewiseFutureCausal (γ : ℝ → ℝ × E) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧ Nonempty (CausalPartition γ a b)

private def coneObserver (z : E) : (ℝ × E) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ E - (innerSL ℝ z).comp (ContinuousLinearMap.snd ℝ ℝ E)

private theorem coneObserver_apply (z : E) (w : ℝ × E) :
    coneObserver z w = w.1 - inner ℝ z w.2 := by
  simp only [coneObserver, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  rfl

private theorem observer_nonnegative {z : E} (hz : ‖z‖ ≤ 1) {w : ℝ × E}
    (hw : w ∈ futureCausalCone E) : 0 ≤ coneObserver z w := by
  rw [coneObserver_apply, sub_nonneg]
  calc
    inner ℝ z w.2 ≤ |inner ℝ z w.2| := le_abs_self _
    _ ≤ ‖z‖ * ‖w.2‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ ≤ w.1 := by simpa only [one_mul] using hw

private theorem normalized_observer {x : E} (hx : 0 < ‖x‖) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ inner ℝ (‖x‖⁻¹ • x) x = ‖x‖ := by
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hx.ne', one_mul]

private theorem mem_future_cone_of_observers {w : ℝ × E}
    (h : ∀ z : E, ‖z‖ ≤ 1 → 0 ≤ coneObserver z w) : w ∈ futureCausalCone E := by
  change ‖w.2‖ ≤ w.1
  rcases eq_or_lt_of_le (norm_nonneg w.2) with he | hp
  · have h₀ := h 0 (by simp)
    rw [coneObserver_apply, inner_zero_left, sub_zero] at h₀
    simpa only [← he] using h₀
  · have hz := normalized_observer hp
    have hpos := h (‖w.2‖⁻¹ • w.2) hz.1.le
    rwa [coneObserver_apply, hz.2, sub_nonneg] at hpos

private theorem causal_observer_monotone {γ : ℝ → ℝ × E} {a b : ℝ}
    (hγ : IsPiecewiseFutureCausal γ a b) {z : E} (hz : ‖z‖ ≤ 1) :
    MonotoneOn (fun s => coneObserver z (γ s)) (Icc a b) := by
  obtain ⟨p⟩ := hγ.2.2
  have hstep (i : ℕ) (hi : i < p.size) :
      MonotoneOn (fun s => coneObserver z (γ s)) (Icc (p.point i) (p.point (i + 1))) := by
    have hder (s : ℝ) (hs : s ∈ interior (Icc (p.point i) (p.point (i + 1)))) :
        HasDerivAt (fun t => coneObserver z (γ t))
          (coneObserver z (derivWithin γ (Icc (p.point i) (p.point (i + 1))) s)) s := by
      rw [interior_Icc] at hs
      have hdiff := (p.smooth i hi).differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)
      have hd := hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      exact (coneObserver z).hasFDerivAt.comp_hasDerivAt s hd
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((coneObserver z).continuous.comp_continuousOn (p.smooth i hi).continuousOn)
      (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hder s hs).deriv]
    rw [interior_Icc] at hs
    exact observer_nonnegative hz (p.future i hi s hs)
  have hp : MonotoneOn p.point (Iic p.size) :=
    (strictMonoOn_Iic_of_lt_succ p.ordered).monotoneOn
  have hStart (i : ℕ) (hi : i ≤ p.size) : a ≤ p.point i := by
    have h : p.point 0 ≤ p.point i := hp (Nat.zero_le _) hi (Nat.zero_le _)
    simpa only [p.first] using h
  have hprefix (i : ℕ) (hi : i ≤ p.size) :
      MonotoneOn (fun s => coneObserver z (γ s)) (Icc a (p.point i)) := by
    induction i with
    | zero =>
      rw [p.first, Icc_self]
      exact monotoneOn_singleton _
    | succ i ih =>
      have hi' : i < p.size := hi
      have h₁ := hStart i hi'.le
      have h₂ := (p.ordered i hi').le
      have hu := (ih hi'.le).union_right (hstep i hi') (isGreatest_Icc h₁) (isLeast_Icc h₂)
      simpa only [Icc_union_Icc_eq_Icc h₁ h₂] using hu
  simpa only [p.last] using hprefix p.size le_rfl

/-- Any two ordered parameters on a causal path yield causally ordered events.
Math Workspace anchor: h-a4236ebf0a9bfa7b -/
theorem causal_path_displacement {γ : ℝ → ℝ × E} {a b s t : ℝ}
    (hγ : IsPiecewiseFutureCausal γ a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    CausalPrecedes (γ s) (γ t) := by
  apply mem_future_cone_of_observers
  intro z hz
  rw [map_sub, sub_nonneg]
  exact causal_observer_monotone hγ hz hs ht hst

/-- A causal precedence relation is witnessed by an actual piecewise causal path;
a single affine segment, including a constant segment, suffices for the reverse direction.
Math Workspace anchor: h-a4236ebf0a9bfa7b -/
theorem causalPrecedes_iff_path (A B : ℝ × E) :
    CausalPrecedes A B ↔
      ∃ γ : ℝ → ℝ × E, IsPiecewiseFutureCausal γ 0 1 ∧ γ 0 = A ∧ γ 1 = B := by
  constructor
  · intro h
    let γ := fun s : ℝ => A + s • (B - A)
    have hC : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hd (s : ℝ) : HasDerivAt γ (B - A) s := by
      apply (hasDerivAt_const_add_iff A).2
      simpa using (hasDerivAt_id s).smul (hasDerivAt_const s (B - A))
    let p : CausalPartition γ 0 1 := {
      size := 1
      point := fun i => if i = 0 then 0 else 1
      first := rfl
      last := rfl
      ordered := by
        intro i hi
        have he : i = 0 := by omega
        subst i
        exact zero_lt_one
      smooth := fun _ _ => hC.contDiffOn
      future := by
        intro i hi s hs
        have he : i = 0 := by omega
        subst i
        change s ∈ Ioo (0 : ℝ) 1 at hs
        change derivWithin γ (Icc 0 1) s ∈ futureCausalCone E
        rw [(hd s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s (Ioo_subset_Icc_self hs))]
        exact h
    }
    exact ⟨γ, ⟨zero_lt_one, hC.continuous.continuousOn, ⟨p⟩⟩,
      by simp [γ], by simp [γ]⟩
  · rintro ⟨γ, hγ, hA, hB⟩
    have h := causal_path_displacement hγ (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one
    simpa only [hA, hB] using h

/-- A causal path with a nonzero null endpoint displacement stays on the same null segment.
Its progress parameter is continuous and nondecreasing, and it may stay constant on subintervals.
Math Workspace anchor: h-a4236ebf0a9bfa7b -/
theorem null_endpoint_causal_path_on_segment {γ : ℝ → ℝ × E} {a b : ℝ}
    (hγ : IsPiecewiseFutureCausal γ a b) (hne : γ b ≠ γ a)
    (hnull : spacetimeSquare (γ b - γ a) = 0) :
    ∃ ρ : ℝ → ℝ,
      ContinuousOn ρ (Icc a b) ∧ MonotoneOn ρ (Icc a b) ∧ ρ a = 0 ∧ ρ b = 1 ∧
      ∀ s ∈ Icc a b, ρ s ∈ Icc 0 1 ∧ γ s = γ a + ρ s • (γ b - γ a) := by
  let Δ := γ b - γ a
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hγ.1.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hγ.1.le
  have hΔ : Δ ∈ futureCausalCone E := causal_path_displacement hγ ha hb hγ.1.le
  have hNonzero : Δ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨hΔT, hΔnull⟩ := futureCausal_nonzero_and_null hΔ hNonzero
  have hNorm : Δ.1 = ‖Δ.2‖ := hΔnull.mp hnull
  let z := Δ.1⁻¹ • Δ.2
  have hz : ‖z‖ = 1 ∧ inner ℝ z Δ.2 = ‖Δ.2‖ := by
    simpa only [z, hNorm] using normalized_observer (hNorm ▸ hΔT)
  have hObsEndpoints : coneObserver z (γ b) = coneObserver z (γ a) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    change coneObserver z Δ = 0
    rw [coneObserver_apply, hz.2, hNorm, sub_self]
  have hMonObs := causal_observer_monotone hγ hz.1.le
  have hObs (s : ℝ) (hs : s ∈ Icc a b) : coneObserver z (γ s) = coneObserver z (γ a) :=
    le_antisymm ((hMonObs hs hb hs.2).trans_eq hObsEndpoints) (hMonObs ha hs hs.1)
  let ρ := fun s => ((γ s).1 - (γ a).1) / Δ.1
  have hCρ : ContinuousOn ρ (Icc a b) := (hγ.2.1.fst.sub continuousOn_const).div_const _
  have hMρ : MonotoneOn ρ (Icc a b) := by
    intro s hs t ht hst
    have hd : ‖(γ t - γ s).2‖ ≤ (γ t - γ s).1 := causal_path_displacement hγ hs ht hst
    have htime : (γ s).1 ≤ (γ t).1 := sub_nonneg.mp ((norm_nonneg _).trans hd)
    exact div_le_div_of_nonneg_right (sub_le_sub_right htime _) hΔT.le
  have hρa : ρ a = 0 := by simp [ρ]
  have hρb : ρ b = 1 := div_self hΔT.ne'
  refine ⟨ρ, hCρ, hMρ, hρa, hρb, ?_⟩
  intro s hs
  refine ⟨⟨hρa ▸ hMρ ha hs hs.1, hρb ▸ hMρ hs hb hs.2⟩, ?_⟩
  let d := γ s - γ a
  have hd : ‖d.2‖ ≤ d.1 := causal_path_displacement hγ ha hs hs.1
  have hd₀ : 0 ≤ d.1 := (norm_nonneg _).trans hd
  have hProjection : inner ℝ z d.2 = d.1 := by
    have ht : coneObserver z d = 0 := by dsimp only [d]; rw [map_sub, hObs s hs, sub_self]
    rw [coneObserver_apply, sub_eq_zero] at ht
    exact ht.symm
  have hzScale : ‖d.1 • z‖ ^ 2 = d.1 ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd₀, hz.1, mul_one]
  have hSq : ‖d.2‖ ^ 2 ≤ d.1 ^ 2 := (sq_le_sq₀ (norm_nonneg _) hd₀).2 hd
  have hDiffSq : ‖d.2 - d.1 • z‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm z d.2, hProjection, hzScale]
    linarith
  have hEq : d.2 = d.1 • z :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hDiffSq (sq_nonneg _))))
  have hVec : d = ρ s • Δ := by
    refine Prod.ext ?_ ?_
    · change d.1 = d.1 / Δ.1 * Δ.1
      exact (div_mul_cancel₀ _ hΔT.ne').symm
    · change d.2 = (d.1 / Δ.1) • Δ.2
      rw [hEq]
      dsimp [z]
      rw [smul_smul, div_eq_mul_inv]
  calc
    γ s = γ a + d := by simp [d]
    _ = _ := by rw [hVec]

end

end MathLibrary.MathematicalRelativity
