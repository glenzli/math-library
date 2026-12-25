import MathLibrary.Analysis.RiemannStieltjesIntegrationByParts
import MathLibrary.Analysis.RiemannStieltjesJumps
import MathLibrary.Analysis.StieltjesHellyBray
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite atomic readings and midpoint quadrature

An atom at the left endpoint contributes on the first interval. The
midpoint cumulative function is rounded counting, and its readings converge
by the Stieltjes convergence theorem.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open BoxIntegral Darboux Filter Set
open scoped BigOperators BoxIntegral Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

private def pointAtom (a c t : ℝ) : ℝ := if a < t ∧ c ≤ t then 1 else 0

/-- At the left endpoint the cumulative value is zero. For later times
it includes every weight at a node at or before that time. -/
def atomicCumulative (a : ℝ) (node weight : ι → ℝ) : ℝ → ℝ :=
  ∑ i, weight i • pointAtom a (node i)

private theorem atomicCumulative_eq_ite_sum (a : ℝ) (node weight : ι → ℝ) (t : ℝ) :
    atomicCumulative a node weight t = ∑ i, if a < t ∧ node i ≤ t then weight i else 0 := by
  simp only [atomicCumulative, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pointAtom]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem atomicCumulative_at_left (a : ℝ) (node weight : ι → ℝ) :
    atomicCumulative a node weight a = 0 := by
  simp [atomicCumulative_eq_ite_sum]

theorem atomicCumulative_of_lt {a t : ℝ} (ht : a < t) (node weight : ι → ℝ) :
    atomicCumulative a node weight t = ∑ i ∈ Finset.univ.filter (fun i => node i ≤ t), weight i := by
  simp [atomicCumulative_eq_ite_sum, ht, Finset.sum_filter]

theorem atomicCumulative_at_right {a b : ℝ} (hab : a < b) {node weight : ι → ℝ}
    (hnode : ∀ i, node i ∈ Icc a b) : atomicCumulative a node weight b = ∑ i, weight i := by
  have hle (i : ι) : node i ≤ b := (hnode i).2
  simp [atomicCumulative_eq_ite_sum, hab, hle]

theorem atomicCumulative_monotone (a : ℝ) (node : ι → ℝ) {weight : ι → ℝ}
    (hw : ∀ i, 0 ≤ weight i) : Monotone (atomicCumulative a node weight) := by
  intro x y hxy
  rw [atomicCumulative_eq_ite_sum, atomicCumulative_eq_ite_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : a < x ∧ node i ≤ x
  · rw [if_pos hx, if_pos ⟨hx.1.trans_le hxy, hx.2.trans hxy⟩]
  · rw [if_neg hx]
    split_ifs
    · exact hw i
    · exact le_rfl

/-- Nonnegative atomic weights give total variation exactly equal to total mass. -/
theorem atomicCumulative_eVariationOn {a b : ℝ} (hab : a < b) {node weight : ι → ℝ}
    (hnode : ∀ i, node i ∈ Icc a b) (hw : ∀ i, 0 ≤ weight i) :
    eVariationOn (atomicCumulative a node weight) (Icc a b) = ENNReal.ofReal (∑ i, weight i) := by
  let A := atomicCumulative a node weight
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hAₐ : A a = 0 := atomicCumulative_at_left a node weight
  have hAᵦ : A b = ∑ i, weight i := atomicCumulative_at_right hab hnode
  have hMass : 0 ≤ ∑ i, weight i := Finset.sum_nonneg fun i _ => hw i
  refine le_antisymm ?_ ?_
  · have hMono : MonotoneOn A (Icc a b) := (atomicCumulative_monotone a node hw).monotoneOn _
    simpa only [inter_self, hAᵦ, hAₐ, sub_zero] using hMono.eVariationOn_le ha hb
  · have hn := eVariationOn.edist_le A hb ha
    rwa [edist_dist, Real.dist_eq, hAᵦ, hAₐ, sub_zero, abs_of_nonneg hMass] at hn

private theorem hasIntegral_pointAtom {a b c : ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments (pointAtom a c)).toSMul (f c) := by
  rcases hc.1.lt_or_eq with hac | hac
  · have hAtom : pointAtom a c = (Ici c).indicator 1 := by
      funext t
      by_cases ht : c ≤ t
      · simp [pointAtom, ht, hac.trans_le ht]
      · simp [pointAtom, ht]
    rw [hAtom]
    exact hasIntegral_closedStep hab hac hc.2 (hf c hc)
  · subst c
    have hAtom : pointAtom a a = (Ioi a).indicator 1 := by
      funext t
      by_cases ht : a < t
      · simp [pointAtom, ht, ht.le]
      · simp [pointAtom, ht]
    rw [hAtom]
    exact hasIntegral_openStep hab le_rfl hab (hf a (left_mem_Icc.mpr hab.le))

private theorem hasIntegral_zero_integrator (I : Cell) (f : (Fin 1 → ℝ) → ℝ) :
    HasIntegral I IntegrationParams.Riemann f (increments (fun _ => 0)).toSMul 0 := by
  refine hasIntegral_iff_uniform_mesh.mpr fun ε hε => ⟨1, zero_lt_one, fun π _ _ _ => ?_⟩
  simpa only [integralSum, BoxAdditiveMap.toSMul_apply, increments_apply, sub_self, zero_smul,
    Finset.sum_const_zero, dist_self] using hε.le

/-- The finite atomic reading is the Stieltjes integral of the actual
endpoint-normalized cumulative function. The identity also permits
signed weights and coincident nodes. -/
theorem hasIntegral_atomicCumulative {a b : ℝ} (hab : a < b) {node weight : ι → ℝ}
    (hnode : ∀ i, node i ∈ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0))
      (increments (atomicCumulative a node weight)).toSMul (∑ i, weight i * f (node i)) := by
  classical
  have hSum (s : Finset ι) : HasIntegral (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0))
      (increments (∑ i ∈ s, weight i • pointAtom a (node i))).toSMul (∑ i ∈ s, weight i * f (node i)) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using hasIntegral_zero_integrator (intervalBox hab) (fun z => f (z 0))
    | @insert i s hi ih =>
        have h := hasIntegral_add_smul_integrator ih (hasIntegral_pointAtom hab (hnode i) hf) (weight i)
        simpa only [Finset.sum_insert hi, add_comm] using h
  exact hSum Finset.univ

/-- Indexing starts at zero, so this is the textbook node with index i+1. -/
def midpointNode {n : ℕ} (i : Fin n) : ℝ := ((i.val : ℝ) + 1 / 2) / (n : ℝ)

def midpointCumulative (n : ℕ) : ℝ → ℝ :=
  atomicCumulative 0 (midpointNode (n := n)) (fun _ => 1 / (n : ℝ))

def midpointReading (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f (midpointNode i)

theorem midpointNode_mem_Ioo {n : ℕ} (i : Fin n) : midpointNode i ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  refine ⟨div_pos (by positivity) hn, (div_lt_iff₀ hn).mpr ?_⟩
  rw [one_mul]
  linarith

private theorem midpointWeights_sum {n : ℕ} (hn : 0 < n) :
    (∑ _i : Fin n, (1 : ℝ) / n) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [nsmul_eq_mul, hnR]

private theorem midpointCumulative_variation_all (n : ℕ) :
    eVariationOn (midpointCumulative n) (Icc 0 1) = ENNReal.ofReal (∑ _i : Fin n, (1 : ℝ) / n) :=
  atomicCumulative_eVariationOn zero_lt_one (fun i => Ioo_subset_Icc_self (midpointNode_mem_Ioo i))
    (fun _ => by positivity)

theorem midpointCumulative_endpoints_and_variation {n : ℕ} (hn : 0 < n) :
    midpointCumulative n 0 = 0 ∧ midpointCumulative n 1 = 1 ∧
      Monotone (midpointCumulative n) ∧
      eVariationOn (midpointCumulative n) (Icc 0 1) = 1 := by
  refine ⟨atomicCumulative_at_left _ _ _, ?_,
    atomicCumulative_monotone _ _ (fun _ => by positivity), ?_⟩
  · unfold midpointCumulative
    rw [atomicCumulative_at_right zero_lt_one (fun i => Ioo_subset_Icc_self (midpointNode_mem_Ioo i)),
      midpointWeights_sum hn]
  · rw [midpointCumulative_variation_all, midpointWeights_sum hn, ENNReal.ofReal_one]

private theorem midpointCumulative_eq_natFloor {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    midpointCumulative n t = (⌊(n : ℝ) * t + 1 / 2⌋₊ : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 0 ≤ (n : ℝ) * t + 1 / 2 := by
    have ht₀ := ht.1
    positivity
  let m := ⌊(n : ℝ) * t + 1 / 2⌋₊
  have hm : m ≤ n := by
    have hBound : (n : ℝ) * t + 1 / 2 < ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h := mul_le_mul_of_nonneg_left ht.2 hnR.le
      linarith
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt hz).mpr hBound)
  have hNode (i : Fin n) : midpointNode i ≤ t ↔ i.val < m := by
    rw [midpointNode, div_le_iff₀ hnR]
    constructor
    · intro hi
      apply Nat.lt_of_succ_le
      apply (Nat.le_floor_iff hz).mpr
      push_cast
      linarith [mul_comm (n : ℝ) t]
    · intro hi
      have h := (Nat.le_floor_iff hz).mp (Nat.succ_le_of_lt hi)
      push_cast at h
      linarith [mul_comm (n : ℝ) t]
  have hCondition (i : Fin n) : (0 < t ∧ midpointNode i ≤ t) ↔ i.val < m :=
    ⟨fun h => (hNode i).mp h.2, fun h => ⟨(midpointNode_mem_Ioo i).1.trans_le ((hNode i).mpr h), (hNode i).mpr h⟩⟩
  have hRange : (Finset.range n).filter (fun k => k < m) = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  change midpointCumulative n t = (m : ℝ) / (n : ℝ)
  unfold midpointCumulative
  rw [atomicCumulative_eq_ite_sum]
  simp_rw [hCondition]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then (1 : ℝ) / n else 0) n, ← Finset.sum_filter, hRange]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- Exact rounded counting, using the integer floor from the written formula. -/
theorem midpointCumulative_eq_floor {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    midpointCumulative n t = (⌊(n : ℝ) * t + 1 / 2⌋ : ℝ) / (n : ℝ) := by
  have hz : 0 ≤ (n : ℝ) * t + 1 / 2 := by
    have ht₀ := ht.1
    positivity
  rw [midpointCumulative_eq_natFloor hn ht, ← Int.natCast_floor_eq_floor hz, Int.cast_natCast]

/-- The same error bound holds at every point of the closed interval. -/
theorem midpointCumulative_error {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |midpointCumulative n t - t| ≤ 1 / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let m : ℤ := ⌊(n : ℝ) * t + 1 / 2⌋
  have hLow : (m : ℝ) ≤ (n : ℝ) * t + 1 / 2 := Int.floor_le _
  have hHigh : (n : ℝ) * t + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  rw [midpointCumulative_eq_floor hn ht]
  change |(m : ℝ) / n - t| ≤ 1 / (2 * (n : ℝ))
  have hEq : (m : ℝ) / n - t = ((m : ℝ) - (n : ℝ) * t) / n := by field_simp
  rw [hEq, abs_div, abs_of_pos hnR, ← div_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hnR.le

theorem midpointCumulative_tendstoUniformlyOn :
    TendstoUniformlyOn midpointCumulative id atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hRadius : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hSmall : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) / n < ε := hRadius.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hSmall] with n hn hεn t ht
  change dist t (midpointCumulative n t) < ε
  rw [dist_comm, Real.dist_eq]
  exact (midpointCumulative_error hn ht).trans_lt (by simpa only [div_div] using hεn)

/-- The discrete midpoint reading is the actual Riemann–Stieltjes integral
against its endpoint-normalized cumulative function. -/
theorem hasIntegral_midpointReading {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (n : ℕ) :
    HasIntegral (intervalBox (zero_lt_one : (0 : ℝ) < 1)) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments (midpointCumulative n)).toSMul (midpointReading f n) := by
  have h := hasIntegral_atomicCumulative (node := midpointNode (n := n)) (weight := fun _ => 1 / (n : ℝ))
    (zero_lt_one : (0 : ℝ) < 1) (fun i => Ioo_subset_Icc_self (midpointNode_mem_Ioo i)) hf
  simpa only [midpointCumulative, midpointReading, Finset.mul_sum] using h

private theorem hasIntegral_unit_identity {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    HasIntegral (intervalBox (zero_lt_one : (0 : ℝ) < 1)) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments id).toSMul (∫ t in (0 : ℝ)..1, f t) := by
  let g := fun t => f t * derivWithin id (Icc 0 1) t
  have hG : EqOn g f (Icc 0 1) := by
    intro t ht
    have hd : derivWithin id (Icc 0 1) t = 1 :=
      (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    simp [g, hd]
  have hC := hf.congr hG
  have hEq : lowerIntegral g 0 1 = ∫ t in (0 : ℝ)..1, f t := by
    rw [← orientedIntegral_of_le zero_le_one,
      orientedIntegral_eq_intervalIntegral_of_continuousOn (by simpa only [uIcc_of_le zero_le_one] using hC)]
    exact intervalIntegral.integral_congr (by simpa only [uIcc_of_le zero_le_one] using hG)
  have h := (hasIntegral_of_contDiffOn_integrator (α := id) zero_lt_one hf contDiff_id.contDiffOn).2
  change HasIntegral _ _ _ _ (lowerIntegral g 0 1) at h
  rwa [hEq] at h

/-- For every continuous test function, midpoint quadrature converges to
the ordinary integral by the Helly–Bray theorem for Stieltjes readings. -/
theorem midpointReading_tendsto_intervalIntegral {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (midpointReading f) atTop (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have hBV (n : ℕ) : BoundedVariationOn (midpointCumulative n) (Icc 0 1) := by
    unfold BoundedVariationOn
    rw [midpointCumulative_variation_all]
    exact ENNReal.ofReal_ne_top
  have hUniform : BddAbove (range fun n : ℕ => (eVariationOn (midpointCumulative n) (Icc 0 1)).toReal) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change (eVariationOn (midpointCumulative n) (Icc 0 1)).toReal ≤ 1
    rw [midpointCumulative_variation_all, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)]
    by_cases hn : n = 0
    · subst n
      simp
    · rw [midpointWeights_sum (Nat.pos_of_ne_zero hn)]
  have hId : BoundedVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
    by simpa only [univ_inter] using
      (monotone_id.monotoneOn (univ : Set ℝ)).locallyBoundedVariationOn 0 1 (mem_univ 0) (mem_univ 1)
  have hCon := midpointCumulative_tendstoUniformlyOn
  have hT := tendsto_integral_hellyBray_at_continuity_points
    (β := midpointCumulative) (α := id) zero_lt_one hBV hId hUniform
    (hCon.tendsto_at ⟨le_rfl, zero_le_one⟩) (hCon.tendsto_at ⟨zero_le_one, le_rfl⟩)
    (fun x hx _ => hCon.tendsto_at (Ioo_subset_Icc_self hx)) hf
  have hF : (fun n => BoxIntegral.integral (intervalBox (zero_lt_one : (0 : ℝ) < 1))
      IntegrationParams.Riemann (fun z => f (z 0)) (increments (midpointCumulative n)).toSMul) =
      midpointReading f := funext fun n => (hasIntegral_midpointReading hf n).integral_eq
  change Tendsto (fun n => BoxIntegral.integral (intervalBox (zero_lt_one : (0 : ℝ) < 1))
    IntegrationParams.Riemann (fun z => f (z 0)) (increments (midpointCumulative n)).toSMul)
    atTop (𝓝 (BoxIntegral.integral (intervalBox (zero_lt_one : (0 : ℝ) < 1)) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments id).toSMul)) at hT
  rwa [hF, (hasIntegral_unit_identity hf).integral_eq] at hT

end

end MathLibrary.Analysis.RiemannStieltjes
