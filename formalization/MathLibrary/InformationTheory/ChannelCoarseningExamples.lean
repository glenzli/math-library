import MathLibrary.InformationTheory.ChannelRelativeEntropy
import MathLibrary.InformationTheory.DeterministicChannel
import MathLibrary.InformationTheory.FiniteExamples

/-! Finite observation mergers can preserve or erase an infinite support discrepancy. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

/-- Merge the low and middle labels and keep the high label distinct. -/
def sensorMergerLabel (x : Fin 3) : Bool := decide (x = 2)

/-- Separate the first label, merging the middle label with the last. -/
def recoveryCollisionLabel (x : Fin 3) : Bool := decide (x ≠ 0)

/-- The three reference masses in the sensor example. -/
def sensorReference : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ((![1 / 8, 1 / 8, 3 / 4] : Fin 3 → ℝ≥0) i : ℝ≥0∞)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    congr 1
    norm_num [Fin.sum_univ_succ])

/-- The alternative input that shifts the low-label mass to the middle label. -/
def sensorAlternative : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ((![0, 1 / 2, 1 / 2] : Fin 3 → ℝ≥0) i : ℝ≥0∞)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    congr 1
    norm_num [Fin.sum_univ_succ])

/-- The actual two sensor display masses sum the first two input cells and retain the last. -/
theorem sensorMerger_output (r : PMF (Fin 3)) :
    let W := deterministicChannel sensorMergerLabel
    r.bind W false = r 0 + r 1 ∧ r.bind W true = r 2 := by
  have h₀ : sensorMergerLabel 0 = false := by decide
  have h₁ : sensorMergerLabel 1 = false := by decide
  have h₂ : sensorMergerLabel 2 = true := by decide
  dsimp only
  constructor <;> rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_three] <;>
    simp [deterministicChannel, h₀, h₁, h₂, PMF.pure_apply]

private theorem sensor_merged_log : ((1 / 2 : ℝ) * Real.log 2 + (1 / 2) * Real.log (2 / 3)) / Real.log 2 =
    (1 / 2 : ℝ) * Real.logb 2 (4 / 3) := by
  rw [Real.logb, show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- The two input priors give an identical output, but the second loses exactly one half bit. -/
theorem sensor_merger_finite_example :
    let W := deterministicChannel sensorMergerLabel
    let p := quarterQuarterHalf
    let p' := sensorAlternative
    let q := sensorReference
    p.bind W = p'.bind W ∧
      (klDivergence (p.bind W) (q.bind W)).toReal = (1 / 2) * Real.logb 2 (4 / 3) ∧
      klDivergence (p.bind W) (q.bind W) = klDivergence p q ∧
      (klDivergence p' q).toReal = (klDivergence (p'.bind W) (q.bind W)).toReal + 1 / 2 := by
  let W := deterministicChannel sensorMergerLabel
  let p := quarterQuarterHalf
  let p' := sensorAlternative
  let q := sensorReference
  have hp₀ : p 0 = ((↑(1 / 4 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hp₁ : p 1 = ((↑(1 / 4 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hp₂ : p 2 = ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hp'₀ : p' 0 = 0 := rfl
  have hp'₁ : p' 1 = ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hp'₂ : p' 2 = ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hq₀ : q 0 = ((↑(1 / 8 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hq₁ : q 1 = ((↑(1 / 8 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hq₂ : q 2 = ((↑(3 / 4 : ℝ≥0)) : ℝ≥0∞) := rfl
  have hq (x : Fin 3) : q x ≠ 0 := by
    fin_cases x
    · change q 0 ≠ 0; rw [hq₀]; exact ENNReal.coe_ne_zero.2 (by norm_num)
    · change q 1 ≠ 0; rw [hq₁]; exact ENNReal.coe_ne_zero.2 (by norm_num)
    · change q 2 ≠ 0; rw [hq₂]; exact ENNReal.coe_ne_zero.2 (by norm_num)
  have hsu (r : PMF (Fin 3)) : r.support ⊆ q.support := fun x _ => (q.mem_support_iff x).2 (hq x)
  have hpf : p.bind W false = ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) := by
    rw [(sensorMerger_output p).1, hp₀, hp₁, ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  have hpt : p.bind W true = ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) := (sensorMerger_output p).2.trans hp₂
  have hqf : q.bind W false = ((↑(1 / 4 : ℝ≥0)) : ℝ≥0∞) := by
    rw [(sensorMerger_output q).1, hq₀, hq₁, ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  have hqt : q.bind W true = ((↑(3 / 4 : ℝ≥0)) : ℝ≥0∞) := (sensorMerger_output q).2.trans hq₂
  have hOut : p.bind W = p'.bind W := by
    apply PMF.ext
    intro y
    cases y
    · rw [hpf, (sensorMerger_output p').1, hp'₀, hp'₁, zero_add]
    · exact hpt.trans ((sensorMerger_output p').2.trans hp'₂).symm
  have hDout : (klDivergence (p.bind W) (q.bind W)).toReal = (1 / 2) * Real.logb 2 (4 / 3) := by
    rw [klDivergence_toReal _ _ (channel_support_mono p q W (hsu p)), Fintype.sum_bool, hpt, hpf, hqt, hqf,
      ← sensor_merged_log]
    simp only [ENNReal.coe_toReal]
    norm_num
    exact add_comm _ _
  have hDin : (klDivergence p q).toReal = (1 / 2) * Real.logb 2 (4 / 3) := by
    rw [klDivergence_toReal p q (hsu p), Fin.sum_univ_three, hp₀, hp₁, hp₂, hq₀, hq₁, hq₂,
      ← sensor_merged_log]
    simp only [ENNReal.coe_toReal]
    norm_num
    ring
  have he : klDivergence (p.bind W) (q.bind W) = klDivergence p q :=
    (ENNReal.toReal_eq_toReal_iff' ((klDivergence_ne_top_iff _ _).2 (channel_support_mono p q W (hsu p)))
      ((klDivergence_ne_top_iff _ _).2 (hsu p))).1 (hDout.trans hDin.symm)
  refine ⟨hOut, hDout, he, ?_⟩
  change (klDivergence p' q).toReal = (klDivergence (p'.bind W) (q.bind W)).toReal + 1 / 2
  rw [← hOut, hDout, klDivergence_toReal p' q (hsu p'), Fin.sum_univ_three, hp'₀, hp'₁, hp'₂, hq₀, hq₁, hq₂,
    ← sensor_merged_log]
  have hlog₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  simp only [ENNReal.toReal_zero, zero_mul, zero_add, ENNReal.coe_toReal]
  norm_num [hlog₄]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring

private theorem point_pair_divergence {α : Type*} [Fintype α] (x y : α) (h : x ≠ y) :
    klDivergence (PMF.pure x) (PMF.pure y) = ⊤ := by
  rw [← not_ne_iff, klDivergence_ne_top_iff, PMF.support_pure, PMF.support_pure, Set.singleton_subset_iff,
    Set.mem_singleton_iff]
  exact h

/-- A deterministic merger can remove a support discrepancy or leave it at a different output. -/
theorem sensor_merger_infinite_examples :
    let W := deterministicChannel sensorMergerLabel
    let p := PMF.pure (0 : Fin 3)
    let q := PMF.pure (1 : Fin 3)
    let r := PMF.pure (2 : Fin 3)
    p.bind W = PMF.pure false ∧ q.bind W = PMF.pure false ∧ r.bind W = PMF.pure true ∧
      klDivergence p q = ⊤ ∧ klDivergence (p.bind W) (q.bind W) = 0 ∧
      klDivergence p r = ⊤ ∧ klDivergence (p.bind W) (r.bind W) = ⊤ := by
  let W := deterministicChannel sensorMergerLabel
  let p := PMF.pure (0 : Fin 3)
  let q := PMF.pure (1 : Fin 3)
  let r := PMF.pure (2 : Fin 3)
  have hp : p.bind W = PMF.pure false := by
    change (PMF.pure (0 : Fin 3)).bind W = _
    rw [PMF.pure_bind]
    rfl
  have hq : q.bind W = PMF.pure false := by
    change (PMF.pure (1 : Fin 3)).bind W = _
    rw [PMF.pure_bind]
    rfl
  have hr : r.bind W = PMF.pure true := by
    change (PMF.pure (2 : Fin 3)).bind W = _
    rw [PMF.pure_bind]
    rfl
  refine ⟨hp, hq, hr, point_pair_divergence _ _ (by decide), ?_, point_pair_divergence _ _ (by decide), ?_⟩
  · change klDivergence (p.bind W) (q.bind W) = 0
    exact (klDivergence_eq_zero_iff _ _).2 (hp.trans hq.symm)
  · change klDivergence (p.bind W) (r.bind W) = ⊤
    rw [hp, hr]
    exact point_pair_divergence _ _ (by decide)

private theorem recoveryCollision_prior_mass :
    halfFirstTwo 0 = (1 / 2 : ℝ≥0∞) ∧ halfFirstTwo 1 = (1 / 2 : ℝ≥0∞) ∧ halfFirstTwo 2 = 0 := by
  change ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) = 1 / 2 ∧ ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) = 1 / 2 ∧
      ((↑(0 : ℝ≥0)) : ℝ≥0∞) = 0
  norm_num

/-- Both divergences can be infinite while no common reverse channel recovers the input laws. -/
theorem channel_infinite_equality_without_recovery :
    let p := halfFirstTwo
    let q := PMF.pure (2 : Fin 3)
    let W := deterministicChannel recoveryCollisionLabel
    p.bind W false = 1 / 2 ∧ p.bind W true = 1 / 2 ∧ q.bind W = PMF.pure true ∧
      klDivergence p q = ⊤ ∧ klDivergence (p.bind W) (q.bind W) = ⊤ ∧
      ¬ ∃ R : Bool → PMF (Fin 3), (p.bind W).bind R = p ∧ (q.bind W).bind R = q := by
  let p := halfFirstTwo
  let q := PMF.pure (2 : Fin 3)
  let W := deterministicChannel recoveryCollisionLabel
  have h₀ : recoveryCollisionLabel 0 = false := by decide
  have h₁ : recoveryCollisionLabel 1 = true := by decide
  have h₂ : recoveryCollisionLabel 2 = true := by decide
  have hb (r : PMF (Fin 3)) : r.bind W = r.map recoveryCollisionLabel := by
    rw [← channelJoint_snd]
    exact deterministicChannel_output r recoveryCollisionLabel
  have hq : q.bind W = PMF.pure true := by
    rw [hb]
    change (PMF.pure (2 : Fin 3)).map recoveryCollisionLabel = _
    rw [PMF.pure_map, h₂]
  have hm := recoveryCollision_prior_mass
  have hp₀ : p.bind W false = 1 / 2 := by
    rw [hb, PMF.map_apply, tsum_fintype, Fin.sum_univ_three, h₀, h₁, h₂]
    simp [p, hm.1]
  have hp₁ : p.bind W true = 1 / 2 := by
    rw [hb, PMF.map_apply, tsum_fintype, Fin.sum_univ_three, h₀, h₁, h₂]
    simp [p, hm.2.1, hm.2.2]
  have hsing : ¬ p.support ⊆ q.support := by
    intro h
    have hp0 : (0 : Fin 3) ∈ p.support := by
      change (0 : Fin 3) ∈ halfFirstTwo.support
      rw [three_law_supports.1]
      simp
    have hq0 : (0 : Fin 3) ∈ q.support := h hp0
    simp [q, PMF.support_pure, show (0 : Fin 3) ≠ 2 by decide] at hq0
  have hi : klDivergence p q = ⊤ := not_ne_iff.mp fun h => hsing ((klDivergence_ne_top_iff p q).1 h)
  have ht : klDivergence (p.bind W) (q.bind W) = ⊤ := by
    rw [← hi, channel_kl_eq_iff_singular p q W hsing]
    refine ⟨false, ?_, ?_⟩
    · rw [hq, PMF.pure_apply_of_ne _ _ (by decide)]
    · rw [hp₀]; norm_num
  refine ⟨hp₀, hp₁, hq, hi, ht, ?_⟩
  rintro ⟨R, hpR, hqR⟩
  change (p.bind W).bind R = p at hpR
  change (q.bind W).bind R = q at hqR
  rw [hq, PMF.pure_bind] at hqR
  have htrue : true ∈ (p.bind W).support := by rw [PMF.mem_support_iff, hp₁]; norm_num
  have htwo : (2 : Fin 3) ∈ (R true).support := by
    rw [hqR, PMF.support_pure]
    exact Set.mem_singleton _
  have hx := (PMF.mem_support_bind_iff (p.bind W) R 2).2 ⟨true, htrue, htwo⟩
  rw [hpR, PMF.mem_support_iff] at hx
  exact hx hm.2.2

end

end MathLibrary.InformationTheory
