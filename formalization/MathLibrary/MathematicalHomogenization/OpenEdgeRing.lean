import MathLibrary.MathematicalHomogenization.PeriodicRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Open edges of a periodic resistor ring -/

set_option autoImplicit false

open Filter
open scoped BigOperators Topology

namespace MathLibrary.MathematicalHomogenization

noncomputable section

variable {n : ℕ}

/-- The edges carrying zero conductance. -/
def openRingEdges (a : Fin (n + 1) → ℝ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => a i = 0

@[simp] theorem mem_openRingEdges {a : Fin (n + 1) → ℝ} {i : Fin (n + 1)} :
    i ∈ openRingEdges a ↔ a i = 0 := by simp [openRingEdges]

/-- Differences of zero-mean minimizers have zero drops on all conducting edges. -/
def openRingCorrectorDirection (a : Fin (n + 1) → ℝ) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {φ | (∑ i, φ i) = 0 ∧ ∀ i, 0 < a i → ringDrop 0 φ i = 0}
  zero_mem' := by simp [ringDrop]
  add_mem' := by
    intro φ ψ hφ hψ
    obtain ⟨hmφ, hdφ⟩ := hφ
    obtain ⟨hmψ, hdψ⟩ := hψ
    refine ⟨by simp [Pi.add_apply, Finset.sum_add_distrib, hmφ, hmψ], ?_⟩
    intro i hi
    have hφ := hdφ i hi
    have hψ := hdψ i hi
    simp [ringDrop] at hφ hψ ⊢
    linarith
  smul_mem' := by
    intro r φ hφ
    obtain ⟨hmφ, hdφ⟩ := hφ
    refine ⟨by simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hmφ], ?_⟩
    intro i hi
    have hzero := hdφ i hi
    simp [ringDrop] at hzero ⊢
    rw [sub_eq_zero.mp hzero]
    ring

private theorem zero_of_conducting_edge {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {ξ : ℝ} {φ : Fin (n + 1) → ℝ} (henergy : ringEnergy a ξ φ = 0) :
    ∀ i, 0 < a i → ringDrop ξ φ i = 0 := by
  have hsum : ∑ i, a i * ringDrop ξ φ i ^ 2 = 0 := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp henergy).resolve_right hn
  have hEach := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (ha i) (sq_nonneg _))).mp hsum
  intro i hi
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (hEach i (Finset.mem_univ i))).resolve_left hi.ne')

private theorem min_with_open_edges {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {j : Fin (n + 1)} (hj : a j = 0) (ξ : ℝ) :
    ∃ base : Fin (n + 1) → ℝ, IsRingCorrector a ξ base ∧ ringEnergy a ξ base = 0 ∧
      ∀ φ : Fin (n + 1) → ℝ, IsRingCorrector a ξ φ ↔
        (∑ i, φ i) = 0 ∧ (∀ i, 0 < a i → ringDrop ξ φ i = 0) := by
  let d (i : Fin (n + 1)) := if i = j then (n + 1 : ℝ) * ξ else 0
  have hd : ∑ i, d i = (n + 1 : ℝ) * ξ := by simp [d]
  obtain ⟨base, hMean, hDrop⟩ := exists_ringDrop ξ d hd
  have hFactor (i : Fin (n + 1)) : a i * (d i) ^ 2 = 0 := by
    by_cases hi : i = j
    · simp [d, hi, hj]
    · simp [d, hi]
  have hEnergy : ringEnergy a ξ base = 0 := by
    unfold ringEnergy
    simp only [hDrop, hFactor, Finset.sum_const_zero, zero_div]
  have hCurrent (φ : Fin (n + 1) → ℝ) (hφ : ∀ i, 0 < a i → ringDrop ξ φ i = 0) (i) :
      ringCurrent a ξ φ i = 0 := by
    obtain hzero | hpos := (ha i).eq_or_lt
    · simp [ringCurrent, ← hzero]
    · simp [ringCurrent, hφ i hpos]
  have hBaseMin := min_of_constant_current ha hMean (hCurrent base (zero_of_conducting_edge ha hEnergy))
  refine ⟨base, hBaseMin, hEnergy, fun φ => ?_⟩
  constructor
  · intro hφ
    have hEnergyφ : ringEnergy a ξ φ = 0 := by
      exact (le_antisymm (hφ.2 base hMean) (hBaseMin.2 φ hφ.1)).trans hEnergy
    exact ⟨hφ.1, zero_of_conducting_edge ha hEnergyφ⟩
  · rintro ⟨hφ, hDropφ⟩
    exact min_of_constant_current ha hφ (hCurrent φ hDropφ)

/-- Choosing one open edge leaves the drops on all other open edges as free
linear coordinates for differences of minimum-energy corrections. -/
def openRingCorrectorCoordinates {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {j : Fin (n + 1)} (hj : a j = 0) :
    openRingCorrectorDirection a ≃ₗ[ℝ] ((openRingEdges a).erase j → ℝ) := by
  let F : openRingCorrectorDirection a →ₗ[ℝ] ((openRingEdges a).erase j → ℝ) :=
    { toFun := fun φ i => ringDrop 0 φ.1 i.1
      map_add' := by
        intro φ ψ
        ext i
        change ringDrop 0 (φ.1 + ψ.1) i.1 = ringDrop 0 φ.1 i.1 + ringDrop 0 ψ.1 i.1
        simp [ringDrop]
        ring
      map_smul' := by
        intro r φ
        ext i
        change ringDrop 0 (r • φ.1) i.1 = r * ringDrop 0 φ.1 i.1
        simp [ringDrop, smul_eq_mul]
        ring }
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro φ ψ h
    have hDifferent (i : Fin (n + 1)) (hi : i ≠ j) : ringDrop 0 φ.1 i = ringDrop 0 ψ.1 i := by
      by_cases hz : a i = 0
      · have hmem := Finset.mem_erase.mpr ⟨hi, mem_openRingEdges.mpr hz⟩
        exact congrFun h ⟨i, hmem⟩
      · have hp := lt_of_le_of_ne (ha i) (Ne.symm hz)
        exact (φ.2.2 i hp).trans (ψ.2.2 i hp).symm
    have hSum : ∑ i ∈ Finset.univ.erase j, ringDrop 0 φ.1 i =
        ∑ i ∈ Finset.univ.erase j, ringDrop 0 ψ.1 i :=
      Finset.sum_congr rfl fun i hi => hDifferent i (Finset.mem_erase.mp hi).1
    have htotal (v : Fin (n + 1) → ℝ) :
        (∑ i ∈ Finset.univ.erase j, ringDrop 0 v i) + ringDrop 0 v j = 0 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), sum_ringDrop, mul_zero]
    apply Subtype.ext
    apply eq_of_ringDrop_eq 0 φ.2.1 ψ.2.1
    intro i
    by_cases hi : i = j
    · rw [hi]
      linarith [htotal φ.1, htotal ψ.1]
    · exact hDifferent i hi
  · intro x
    let x₀ (i : Fin (n + 1)) :=
      if hi : i ∈ (openRingEdges a).erase j then x ⟨i, hi⟩ else 0
    let s := ∑ i ∈ Finset.univ.erase j, x₀ i
    let d (i : Fin (n + 1)) := if i = j then -s else x₀ i
    have hs : ∑ i ∈ Finset.univ.erase j, d i = s := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [d, (Finset.mem_erase.mp hi).1]
    have htotal : ∑ i, d i = (n + 1 : ℝ) * 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hs, mul_zero]
      simp [d]
    obtain ⟨φ, hMean, hDrop⟩ := exists_ringDrop 0 d htotal
    have hφ : φ ∈ openRingCorrectorDirection a := by
      refine ⟨hMean, ?_⟩
      intro i hi
      have hij : i ≠ j := by rintro rfl; exact hi.ne' hj
      have hmem : i ∉ (openRingEdges a).erase j := by
        simp [Finset.mem_erase, hi.ne']
      rw [hDrop]
      simp only [d, if_neg hij, x₀, dif_neg hmem]
    refine ⟨⟨φ, hφ⟩, funext fun i => ?_⟩
    change ringDrop 0 φ i.1 = x i
    rw [hDrop]
    simp only [d, if_neg (Finset.mem_erase.mp i.2).1, x₀, dif_pos i.2]

/-- Conductances after replacing every open edge by the same positive value. -/
def fillOpenRingEdges (a : Fin (n + 1) → ℝ) (ε : ℝ) (i : Fin (n + 1)) : ℝ :=
  if a i = 0 then ε else a i

/-- Total resistance of the conducting edges of the unperturbed ring. -/
def conductingRingResistance (a : Fin (n + 1) → ℝ) : ℝ := ∑ i, (a i)⁻¹

/-- Exact edge drop in a ring with uniformly filled open edges. -/
def filledRingDrop (a : Fin (n + 1) → ℝ) (ξ ε : ℝ) (i : Fin (n + 1)) : ℝ :=
  let k : ℝ := (openRingEdges a).card
  let J := (n + 1 : ℝ) * ξ / (k + ε * conductingRingResistance a)
  if a i = 0 then J else J * ε / a i

private theorem sum_fillOpenRingEdges_inv (a : Fin (n + 1) → ℝ) (ε : ℝ) :
    ∑ i, (fillOpenRingEdges a ε i)⁻¹ =
      ((openRingEdges a).card : ℝ) * ε⁻¹ + conductingRingResistance a := by
  have hTerm (i : Fin (n + 1)) :
      (fillOpenRingEdges a ε i)⁻¹ = (if a i = 0 then ε⁻¹ else 0) + (a i)⁻¹ := by
    by_cases hi : a i = 0 <;> simp [fillOpenRingEdges, hi]
  simp_rw [hTerm, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Uniform share of the total drop on the open edges, and zero drop elsewhere. -/
def sharedOpenRingDrop (a : Fin (n + 1) → ℝ) (ξ : ℝ) (i : Fin (n + 1)) : ℝ :=
  if a i = 0 then (n + 1 : ℝ) * ξ / ((openRingEdges a).card : ℝ) else 0

private theorem filled_ring_drop_formula {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hk : 0 < ((openRingEdges a).card : ℝ)) {ε : ℝ} (hε : 0 < ε) {ξ : ℝ}
    {φ : Fin (n + 1) → ℝ} (hφ : IsRingCorrector (fillOpenRingEdges a ε) ξ φ)
    (i : Fin (n + 1)) : ringDrop ξ φ i = filledRingDrop a ξ ε i := by
  let k : ℝ := (openRingEdges a).card
  let S := conductingRingResistance a
  let J := (n + 1 : ℝ) * ξ / (k + ε * S)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (ha j))
  have hden : 0 < k + ε * S := add_pos_of_pos_of_nonneg hk (mul_nonneg hε.le hS)
  have hPos (j : Fin (n + 1)) : 0 < fillOpenRingEdges a ε j := by
    by_cases hz : a j = 0
    · simpa [fillOpenRingEdges, hz] using hε
    · simpa [fillOpenRingEdges, hz] using lt_of_le_of_ne (ha j) (Ne.symm hz)
  have hR : ∑ j, (fillOpenRingEdges a ε j)⁻¹ = (k + ε * S) / ε := by
    rw [sum_fillOpenRingEdges_inv]
    change k * ε⁻¹ + S = (k + ε * S) / ε
    field_simp [hε.ne']
  have hCurrent : ringHarmonic (fillOpenRingEdges a ε) * ξ = J * ε := by
    rw [ringHarmonic, hR, inv_div]
    dsimp [J]
    field_simp [hε.ne', hden.ne']
  have hDrop : ringDrop ξ φ i = ringHarmonic (fillOpenRingEdges a ε) * ξ /
      fillOpenRingEdges a ε i := by
    have hLaw := ((periodic_ring_corrector _ hPos ξ).2.2 φ hφ).1 i
    rw [ringCurrent] at hLaw
    exact (eq_div_iff (hPos i).ne').mpr (by simpa [mul_comm] using hLaw)
  rw [hDrop, hCurrent]
  by_cases hz : a i = 0 <;> simp [J, k, S, filledRingDrop, fillOpenRingEdges, hz, hε.ne']

/-- Exercise 3.3. All minimal drops are supported on the open edges and have
prescribed sum. The affine family has one degree of freedom per open edge
except for the sum constraint. Uniform positive replacements select the
minimizer sharing the drop equally among open edges.
Math Workspace anchor: h-da37e1348010b115 -/
theorem open_edge_ring_minimizers {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {j : Fin (n + 1)} (hj : a j = 0) (ξ : ℝ) :
    (∀ d : Fin (n + 1) → ℝ, (∃ φ, IsRingCorrector a ξ φ ∧ ∀ i, ringDrop ξ φ i = d i) ↔
      (∑ i, d i) = (n + 1 : ℝ) * ξ ∧ (∀ i, 0 < a i → d i = 0)) ∧
    (∃ φ₀, IsRingCorrector a ξ φ₀ ∧ ∀ φ, IsRingCorrector a ξ φ ↔
      (φ - φ₀) ∈ openRingCorrectorDirection a) ∧
    Module.finrank ℝ (openRingCorrectorDirection a) = (openRingEdges a).card - 1 ∧
    (∀ ε : ℝ, 0 < ε → ∀ φ, IsRingCorrector (fillOpenRingEdges a ε) ξ φ →
      ∀ i, ringDrop ξ φ i = filledRingDrop a ξ ε i) ∧
    (∀ i, Tendsto (fun ε => filledRingDrop a ξ ε i) (𝓝[>] 0) (𝓝 (sharedOpenRingDrop a ξ i))) ∧
    ∃ φ, IsRingCorrector a ξ φ ∧ ∀ i, ringDrop ξ φ i = sharedOpenRingDrop a ξ i := by
  obtain ⟨base, hBase, _, hMin⟩ := min_with_open_edges ha hj ξ
  have hjmem : j ∈ openRingEdges a := mem_openRingEdges.mpr hj
  have hk : 0 < ((openRingEdges a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨j, hjmem⟩
  have hCorrections (d : Fin (n + 1) → ℝ) :
      (∃ φ, IsRingCorrector a ξ φ ∧ ∀ i, ringDrop ξ φ i = d i) ↔
      (∑ i, d i) = (n + 1 : ℝ) * ξ ∧ (∀ i, 0 < a i → d i = 0) := by
    constructor
    · rintro ⟨φ, hφ, hd⟩
      refine ⟨?_, fun i hi => (hd i).symm.trans (((hMin φ).mp hφ).2 i hi)⟩
      simpa only [hd] using sum_ringDrop ξ φ
    · rintro ⟨hSum, hPos⟩
      obtain ⟨φ, hMean, hDrop⟩ := exists_ringDrop ξ d hSum
      exact ⟨φ, (hMin φ).mpr ⟨hMean, fun i hi => (hDrop i).trans (hPos i hi)⟩, hDrop⟩
  refine ⟨hCorrections, ⟨base, hBase, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro φ
    rw [hMin]
    have hBaseDrop := ((hMin base).mp hBase).2
    have hDifference (i : Fin (n + 1)) :
        ringDrop 0 (φ - base) i = ringDrop ξ φ i - ringDrop ξ base i := by
      simp [ringDrop]
      ring
    change _ ↔ (∑ i, (φ - base) i) = 0 ∧ _
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hBase.1, sub_zero, hDifference]
    constructor
    · rintro ⟨hMean, hPos⟩
      exact ⟨hMean, fun i hi => by rw [hPos i hi, hBaseDrop i hi, sub_self]⟩
    · rintro ⟨hMean, hPos⟩
      refine ⟨hMean, fun i hi => ?_⟩
      simpa only [hBaseDrop i hi, sub_zero] using hPos i hi
  · rw [(openRingCorrectorCoordinates ha hj).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Finset.card_erase_of_mem hjmem]
  · intro ε hε φ hφ i
    exact filled_ring_drop_formula ha hk hε hφ i
  · intro i
    let k : ℝ := (openRingEdges a).card
    let S := conductingRingResistance a
    have hDen : ContinuousAt (fun ε : ℝ => k + ε * S) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hNe : k + 0 * S ≠ 0 := by
      rw [zero_mul, add_zero]
      exact hk.ne'
    have hJ : ContinuousAt (fun ε : ℝ => (n + 1 : ℝ) * ξ / (k + ε * S)) 0 :=
      continuousAt_const.div hDen hNe
    by_cases hi : a i = 0
    · simpa [filledRingDrop, sharedOpenRingDrop, hi, k, S] using
        hJ.tendsto.mono_left nhdsWithin_le_nhds
    · have hJε : ContinuousAt (fun ε : ℝ => (n + 1 : ℝ) * ξ / (k + ε * S) * ε / a i) 0 :=
        (hJ.mul continuousAt_id).div_const _
      simpa [filledRingDrop, sharedOpenRingDrop, hi, k, S] using
        hJε.tendsto.mono_left nhdsWithin_le_nhds
  · apply (hCorrections (sharedOpenRingDrop a ξ)).mpr
    refine ⟨?_, fun i hi => by simp [sharedOpenRingDrop, hi.ne']⟩
    unfold sharedOpenRingDrop
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hk.ne'

end

end MathLibrary.MathematicalHomogenization
