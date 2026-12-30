import MathLibrary.FunctionalAnalysis.PointwiseDualLimits
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite coordinate duals and series of point evaluations

Exercises 3.1 and 3.5 both use conjugate phases to attain the norm of a finite
sum. For evaluations, the prescribed phase values are interpolated in order.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def dualPhase (z : 𝕜) : 𝕜 := by
  classical
  exact if z = 0 then 0 else starRingEnd 𝕜 z / ((‖z‖ : ℝ) : 𝕜)

private theorem norm_dualPhase_le_one (z : 𝕜) : ‖dualPhase z‖ ≤ 1 := by
  classical
  unfold dualPhase
  split_ifs with hz
  · simp
  · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private theorem mul_dualPhase (z : 𝕜) : z * dualPhase z = ((‖z‖ : ℝ) : 𝕜) := by
  classical
  unfold dualPhase
  split_ifs with hz
  · simp [hz]
  · rw [← mul_div_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_div,
      pow_two, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]

/-- The coefficient of a linear functional is its value on the corresponding coordinate vector.

Math Workspace anchor: h-4b9528695e0760b5
-/
noncomputable def finiteDualCoefficients {d : ℕ} (φ : (Fin d → 𝕜) →ₗ[𝕜] 𝕜) (i : Fin d) : 𝕜 :=
  φ (Pi.single i 1)

theorem finiteDualCoefficients_apply {d : ℕ} (φ : (Fin d → 𝕜) →ₗ[𝕜] 𝕜) (x : Fin d → 𝕜) :
    φ x = ∑ i, finiteDualCoefficients φ i * x i := by
  calc
    φ x = φ (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, φ (Pi.single i (x i)) := map_sum φ _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let e : Fin d → 𝕜 := Pi.single i 1
      have h : (Pi.single i (x i) : Fin d → 𝕜) = x i • e := by
        funext j
        by_cases hij : j = i <;> simp [e, Pi.single_apply, hij]
      rw [h, map_smul, smul_eq_mul, mul_comm]
      rfl

/-- The coordinate representation is unique.

Math Workspace anchor: h-4b9528695e0760b5
-/
theorem finiteDualCoefficients_existsUnique {d : ℕ} (φ : (Fin d → 𝕜) →ₗ[𝕜] 𝕜) :
    ∃! a : Fin d → 𝕜, ∀ x, φ x = ∑ i, a i * x i := by
  refine ⟨finiteDualCoefficients φ, finiteDualCoefficients_apply φ, fun a ha => ?_⟩
  funext i
  simpa [Pi.single_apply, mul_ite, finiteDualCoefficients] using (ha (Pi.single i 1)).symm

theorem continuous_finiteDualLinearMap {d : ℕ} (φ : (Fin d → 𝕜) →ₗ[𝕜] 𝕜) : Continuous φ :=
  φ.continuous_of_finiteDimensional

/-- The dual norm of the maximum coordinate norm is the sum of the coefficient norms.

Math Workspace anchor: h-4b9528695e0760b5
-/
theorem norm_finiteDualLinearMap {d : ℕ} (φ : (Fin d → 𝕜) →ₗ[𝕜] 𝕜) :
    ‖φ.toContinuousLinearMap‖ = ∑ i, ‖finiteDualCoefficients φ i‖ := by
  let L : (Fin d → 𝕜) →L[𝕜] 𝕜 := φ.toContinuousLinearMap
  let a := finiteDualCoefficients φ
  have hnonneg : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  change ‖L‖ = ∑ i, ‖a i‖
  apply le_antisymm
  · refine L.opNorm_le_bound hnonneg fun x => ?_
    change ‖φ x‖ ≤ _
    rw [finiteDualCoefficients_apply, Finset.sum_mul]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hi : ‖x i‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).1 le_rfl i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  · let x : Fin d → 𝕜 := fun i => dualPhase (a i)
    have hx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_dualPhase_le_one (a i)
    have hvalue : L x = ((∑ i, ‖a i‖ : ℝ) : 𝕜) := by
      change φ x = _
      rw [finiteDualCoefficients_apply, RCLike.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => mul_dualPhase (a i)
    have h := L.le_opNorm_of_le hx
    rw [hvalue, RCLike.norm_ofReal, abs_of_nonneg hnonneg, mul_one] at h
    exact h

/-- A continuous interpolant, affine between consecutive nodes and constant beyond the end nodes.

Math Workspace anchor: h-62178cd658916cb2
-/
structure UnitIntervalLinearInterpolation (nodes : Finset unitInterval)
    (v : unitInterval → 𝕜) (f : C(unitInterval, 𝕜)) : Prop where
  eq_at_node : ∀ t ∈ nodes, f t = v t
  left : ∀ a ∈ nodes, (∀ t ∈ nodes, a ≤ t) → ∀ u ≤ a, f u = v a
  right : ∀ a ∈ nodes, (∀ t ∈ nodes, t ≤ a) → ∀ u ≥ a, f u = v a
  segment : ∀ a ∈ nodes, ∀ b ∈ nodes, a < b →
    (∀ t ∈ nodes, ¬ (a < t ∧ t < b)) → ∀ u, a ≤ u → u ≤ b →
      let r := ((u : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
      f u = ((1 - r : ℝ) : 𝕜) * v a + (r : 𝕜) * v b

/-- Nodal values in the closed unit ball admit exactly the ordered interpolation of the solution.

Math Workspace anchor: h-62178cd658916cb2
-/
theorem exists_unitIntervalLinearInterpolation (nodes : Finset unitInterval)
    (v : unitInterval → 𝕜) (hv : ∀ t ∈ nodes, ‖v t‖ ≤ 1) :
    ∃ f : C(unitInterval, 𝕜), ‖f‖ ≤ 1 ∧ UnitIntervalLinearInterpolation nodes v f := by
  classical
  induction nodes using Finset.induction_on_max with
  | empty =>
    exact ⟨0, by simp, ⟨by simp, by simp, by simp, by simp⟩⟩
  | insert a s hmax ih =>
    by_cases hs : s.Nonempty
    · let b := s.max' hs
      have hb : b ∈ s := s.max'_mem hs
      have hba : b < a := hmax b hb
      have hmaxb (t : unitInterval) (ht : t ∈ s) : t ≤ b := s.le_max' t ht
      obtain ⟨f, hf, hfI⟩ := ih fun x hx => hv x (Finset.mem_insert_of_mem hx)
      let R := unitIntervalEvaluationRamp ℝ b a hba
      let θ (u : unitInterval) := (1 - R u) / 2
      have hθ : Continuous θ := (continuous_const.sub R.continuous).div_const _
      have hθmem (u : unitInterval) : 0 ≤ θ u ∧ θ u ≤ 1 := by
        have h := (R.norm_coe_le_norm u).trans (norm_unitIntervalEvaluationRamp ℝ b a hba).le
        rw [Real.norm_eq_abs, abs_le] at h
        dsimp only [θ]
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      have hθleft (u : unitInterval) (hu : u ≤ b) : θ u = 0 := by
        change (1 - unitIntervalEvaluationRamp ℝ b a hba u) / 2 = _
        rw [(unitIntervalEvaluationRamp_values ℝ b a hba u).1 hu, sub_self, zero_div]
      have hθright (u : unitInterval) (hu : a ≤ u) : θ u = 1 := by
        change (1 - unitIntervalEvaluationRamp ℝ b a hba u) / 2 = _
        rw [(unitIntervalEvaluationRamp_values ℝ b a hba u).2.2 hu]
        norm_num
      have hθmid (u : unitInterval) (hl : b ≤ u) (hr : u ≤ a) :
          θ u = ((u : ℝ) - (b : ℝ)) / ((a : ℝ) - (b : ℝ)) := by
        change (1 - unitIntervalEvaluationRamp ℝ b a hba u) / 2 = _
        rw [(unitIntervalEvaluationRamp_values ℝ b a hba u).2.1 hl hr]
        change (1 - (1 - 2 * (((u : ℝ) - (b : ℝ)) / ((a : ℝ) - (b : ℝ))))) / 2 = _
        ring
      let g : C(unitInterval, 𝕜) :=
        ⟨fun u => ((1 - θ u : ℝ) : 𝕜) * f u + ((θ u : ℝ) : 𝕜) * v a,
          ((RCLike.continuous_ofReal.comp (continuous_const.sub hθ)).mul f.continuous).add
            ((RCLike.continuous_ofReal.comp hθ).mul continuous_const)⟩
      have hg_left (u : unitInterval) (hu : u ≤ b) : g u = f u := by
        change ((1 - θ u : ℝ) : 𝕜) * f u + ((θ u : ℝ) : 𝕜) * v a = _
        rw [hθleft u hu]
        simp
      have hg_right (u : unitInterval) (hu : a ≤ u) : g u = v a := by
        change ((1 - θ u : ℝ) : 𝕜) * f u + ((θ u : ℝ) : 𝕜) * v a = _
        rw [hθright u hu]
        simp
      have hg_mid (u : unitInterval) (hbu : b ≤ u) (hua : u ≤ a) :
          let r := ((u : ℝ) - (b : ℝ)) / ((a : ℝ) - (b : ℝ))
          g u = ((1 - r : ℝ) : 𝕜) * v b + (r : 𝕜) * v a := by
        dsimp only
        change ((1 - θ u : ℝ) : 𝕜) * f u + ((θ u : ℝ) : 𝕜) * v a = _
        rw [hθmid u hbu hua, hfI.right b hb hmaxb u hbu]
      refine ⟨g, (ContinuousMap.norm_le _ zero_le_one).2 fun u => ?_, ?_⟩
      · have hu := hθmem u
        have hfu := (f.norm_coe_le_norm u).trans hf
        have hva := hv a (Finset.mem_insert_self _ _)
        change ‖((1 - θ u : ℝ) : 𝕜) * f u + ((θ u : ℝ) : 𝕜) * v a‖ ≤ 1
        calc
          _ ≤ ‖((1 - θ u : ℝ) : 𝕜) * f u‖ + ‖((θ u : ℝ) : 𝕜) * v a‖ := norm_add_le _ _
          _ = (1 - θ u) * ‖f u‖ + θ u * ‖v a‖ := by
            rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
          _ ≤ (1 - θ u) * 1 + θ u * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hfu (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left hva hu.1)
          _ = _ := by ring
      · constructor
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact hg_right _ le_rfl
          · exact (hg_left t (hmaxb t ht)).trans (hfI.eq_at_node t ht)
        · intro t ht hleft u hu
          have hta : t ≠ a := by
            intro hta
            subst t
            exact hba.not_ge (hleft b (Finset.mem_insert_of_mem hb))
          have ht' : t ∈ s := (Finset.mem_insert.mp ht).resolve_left hta
          have hleft' (x : unitInterval) (hx : x ∈ s) : t ≤ x := hleft x (Finset.mem_insert_of_mem hx)
          exact (hg_left u (hu.trans (hmaxb t ht'))).trans (hfI.left t ht' hleft' u hu)
        · intro t ht hright u hu
          have hat : a ≤ t := hright a (Finset.mem_insert_self _ _)
          have hta : t = a := by
            rcases Finset.mem_insert.mp ht with hta | ht'
            · exact hta
            · exact ((hmax t ht').not_ge hat).elim
          subst t
          exact hg_right u hu
        · intro x hx y hy hxy hadj u hxu huy
          have hxa : x ≠ a := by
            intro he
            subst x
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact (lt_irrefl _ hxy)
            · exact (hxy.not_ge (hmax _ hy).le)
          have hx' : x ∈ s := (Finset.mem_insert.mp hx).resolve_left hxa
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · have hxb : x = b := (hmaxb x hx').antisymm (le_of_not_gt fun hxb =>
              hadj b (Finset.mem_insert_of_mem hb) ⟨hxb, hba⟩)
            subst x
            exact hg_mid u hxu huy
          · exact (hg_left u (huy.trans (hmaxb y hy'))).trans (hfI.segment x hx' y hy' hxy
              (fun t ht => hadj t (Finset.mem_insert_of_mem ht)) u hxu huy)
    · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      let f := ContinuousMap.const unitInterval (v a)
      refine ⟨f, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
      · refine (ContinuousMap.norm_le _ zero_le_one).2 fun _ => ?_
        exact hv a (Finset.mem_insert_self _ _)
      · intro t ht
        have ht' : t = a := by simpa using ht
        subst t
        rfl
      · intro t ht _ u _
        have ht' : t = a := by simpa using ht
        subst t
        rfl
      · intro t ht _ u _
        have ht' : t = a := by simpa using ht
        subst t
        rfl
      · intro x hx y hy hxy
        have hx' : x = a := by simpa using hx
        have hy' : y = a := by simpa using hy
        subst x
        subst y
        exact (lt_irrefl _ hxy).elim

/-- A scalar multiple of one point evaluation. -/
noncomputable def unitIntervalEvalAtom (t : unitInterval) (c : 𝕜) : C(unitInterval, 𝕜) →L[𝕜] 𝕜 :=
  c • ContinuousMap.evalCLM 𝕜 t

theorem unitIntervalEvalAtom_apply (t : unitInterval) (c : 𝕜) (f : C(unitInterval, 𝕜)) :
    unitIntervalEvalAtom t c f = c * f t :=
  rfl

theorem norm_unitIntervalEvalAtom (t : unitInterval) (c : 𝕜) :
    ‖unitIntervalEvalAtom t c‖ = ‖c‖ := by
  let E : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 t
  apply le_antisymm
  · change ‖c • E‖ ≤ _
    have he : ‖E‖ = 1 := norm_unitIntervalEval 𝕜 t
    exact (ContinuousLinearMap.opNorm_smul_le c E).trans_eq (by rw [he, mul_one])
  · have h := (unitIntervalEvalAtom t c).le_opNorm (1 : C(unitInterval, 𝕜))
    rw [unitIntervalEvalAtom_apply, show (1 : C(unitInterval, 𝕜)) t = 1 from rfl,
      mul_one, norm_one, mul_one] at h
    exact h

/-- The first `N` terms of the series of point evaluations.

Math Workspace anchor: h-62178cd658916cb2
-/
noncomputable def unitIntervalEvalPartial (t : ℕ → unitInterval) (c : ℕ → 𝕜) (N : ℕ) :
    C(unitInterval, 𝕜) →L[𝕜] 𝕜 :=
  ∑ n ∈ Finset.range N, unitIntervalEvalAtom (t n) (c n)

theorem unitIntervalEvalPartial_apply (t : ℕ → unitInterval) (c : ℕ → 𝕜) (N : ℕ)
    (f : C(unitInterval, 𝕜)) :
    unitIntervalEvalPartial t c N f = ∑ n ∈ Finset.range N, c n * f (t n) := by
  simp only [unitIntervalEvalPartial, ContinuousLinearMap.sum_apply, unitIntervalEvalAtom_apply]

theorem norm_unitIntervalEvalPartial_sub_le (t : ℕ → unitInterval) (c : ℕ → 𝕜) {N M : ℕ}
    (hNM : N ≤ M) :
    ‖unitIntervalEvalPartial t c M - unitIntervalEvalPartial t c N‖ ≤ ∑ n ∈ Finset.Ico N M, ‖c n‖ := by
  let a : ℕ → C(unitInterval, 𝕜) →L[𝕜] 𝕜 := fun n => unitIntervalEvalAtom (t n) (c n)
  change ‖(∑ n ∈ Finset.range M, a n) - ∑ n ∈ Finset.range N, a n‖ ≤ _
  have hsum := Finset.sum_Ico_eq_sub a hNM
  rw [← hsum]
  have hanorm (n : ℕ) : ‖a n‖ = ‖c n‖ := norm_unitIntervalEvalAtom (t n) (c n)
  simpa only [hanorm] using norm_sum_le (Finset.Ico N M) a

/-- Distinct nodes let the phases attain the sum of the norms in each finite partial sum.

Math Workspace anchor: h-62178cd658916cb2
-/
theorem norm_unitIntervalEvalPartial (t : ℕ → unitInterval) (c : ℕ → 𝕜)
    (ht : Function.Injective t) (N : ℕ) :
    ‖unitIntervalEvalPartial t c N‖ = ∑ n ∈ Finset.range N, ‖c n‖ := by
  classical
  let nodes := (Finset.range N).image t
  let v (x : unitInterval) := dualPhase (c (Function.invFun t x))
  obtain ⟨f, hf, hI⟩ := exists_unitIntervalLinearInterpolation nodes v fun x _ =>
    norm_dualPhase_le_one (c (Function.invFun t x))
  have hvalues (n : ℕ) (hn : n ∈ Finset.range N) : f (t n) = dualPhase (c n) := by
    rw [hI.eq_at_node (t n) (Finset.mem_image_of_mem t hn)]
    change dualPhase (c (Function.invFun t (t n))) = _
    rw [Function.leftInverse_invFun ht n]
  apply le_antisymm
  · let a : ℕ → C(unitInterval, 𝕜) →L[𝕜] 𝕜 := fun n => unitIntervalEvalAtom (t n) (c n)
    change ‖∑ n ∈ Finset.range N, a n‖ ≤ _
    have hanorm (n : ℕ) : ‖a n‖ = ‖c n‖ := norm_unitIntervalEvalAtom (t n) (c n)
    simpa only [hanorm] using norm_sum_le (Finset.range N) a
  · have hvalue : unitIntervalEvalPartial t c N f = ((∑ n ∈ Finset.range N, ‖c n‖ : ℝ) : 𝕜) := by
      rw [unitIntervalEvalPartial_apply, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hvalues n hn, mul_dualPhase]
    have h := (unitIntervalEvalPartial t c N).le_opNorm_of_le hf
    rw [hvalue, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      mul_one] at h
    exact h

theorem unitIntervalEvalAtoms_summable (t : ℕ → unitInterval) (c : ℕ → 𝕜)
    (hc : Summable fun n => ‖c n‖) : Summable fun n => unitIntervalEvalAtom (t n) (c n) := by
  letI : CompleteSpace (C(unitInterval, 𝕜) →L[𝕜] 𝕜) :=
    ContinuousLinearMap.instCompleteSpace (E := C(unitInterval, 𝕜)) (F := 𝕜) (σ := RingHom.id 𝕜)
  exact Summable.of_norm_bounded (E := C(unitInterval, 𝕜) →L[𝕜] 𝕜)
    (f := fun n => unitIntervalEvalAtom (t n) (c n)) hc
    fun n => (norm_unitIntervalEvalAtom (t n) (c n)).le

/-- The dual-norm limit of the atomic evaluation series.

Math Workspace anchor: h-62178cd658916cb2
-/
noncomputable def unitIntervalEvalSeries (t : ℕ → unitInterval) (c : ℕ → 𝕜) :
    C(unitInterval, 𝕜) →L[𝕜] 𝕜 :=
  ∑' n, unitIntervalEvalAtom (t n) (c n)

theorem unitIntervalEvalPartial_tendsto (t : ℕ → unitInterval) (c : ℕ → 𝕜)
    (hc : Summable fun n => ‖c n‖) :
    Tendsto (unitIntervalEvalPartial t c) atTop (𝓝 (unitIntervalEvalSeries t c)) :=
  (unitIntervalEvalAtoms_summable t c hc).hasSum.tendsto_sum_nat

theorem unitIntervalEvalSeries_apply (t : ℕ → unitInterval) (c : ℕ → 𝕜)
    (hc : Summable fun n => ‖c n‖) (f : C(unitInterval, 𝕜)) :
    unitIntervalEvalSeries t c f = ∑' n, c n * f (t n) :=
  (ContinuousLinearMap.apply 𝕜 𝕜 f).map_tsum (unitIntervalEvalAtoms_summable t c hc)

theorem unitIntervalEvalSeries_values_summable_norm (t : ℕ → unitInterval) (c : ℕ → 𝕜)
    (hc : Summable fun n => ‖c n‖) (f : C(unitInterval, 𝕜)) :
    Summable fun n => ‖c n * f (t n)‖ := by
  refine Summable.of_norm_bounded (hc.mul_right ‖f‖) fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (t n)) (norm_nonneg _)

/-- For distinct nodes the norm of the limit equals the sum of all coefficient norms.

Math Workspace anchor: h-62178cd658916cb2
-/
theorem norm_unitIntervalEvalSeries (t : ℕ → unitInterval) (c : ℕ → 𝕜) (ht : Function.Injective t)
    (hc : Summable fun n => ‖c n‖) :
    ‖unitIntervalEvalSeries t c‖ = ∑' n, ‖c n‖ := by
  have h := Filter.Tendsto.norm (E := C(unitInterval, 𝕜) →L[𝕜] 𝕜)
    (f := unitIntervalEvalPartial t c) (unitIntervalEvalPartial_tendsto t c hc)
  have h' : Tendsto (fun N => ∑ n ∈ Finset.range N, ‖c n‖) atTop (𝓝 ‖unitIntervalEvalSeries t c‖) :=
    h.congr' (Eventually.of_forall (norm_unitIntervalEvalPartial t c ht))
  exact tendsto_nhds_unique h' hc.hasSum.tendsto_sum_nat

end MathLibrary.FunctionalAnalysis
