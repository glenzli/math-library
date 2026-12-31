import MathLibrary.StochasticControl.MultichainPath
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Logic.Equiv.Fin.Basic

/-! Uniform block bounds and the mean time to reach a closed set. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.StochasticControl.AverageCost.Kernel

noncomputable section

variable {S : Type*} [Fintype S]

/-- Mass outside the target after `n` steps. -/
def survivalMass (P : Kernel S) (A : Finset S) (n : ℕ) (x : S) : ℝ :=
  1 - P.entryMass A n x

private theorem survivalMass_eq_expect (P : Kernel S) (A : Finset S) (n : ℕ) :
    P.survivalMass A n = (P.power n).expect ((fun _ => 1) - stateIndicator A) := by
  rw [expect_sub, expect_const]
  rfl

private theorem survivalMass_le_one (P : Kernel S) (A : Finset S) (n : ℕ) (x : S) :
    P.survivalMass A n x ≤ 1 :=
  sub_le_self _ (P.entryMass_nonneg A n x)

private theorem IsClosed.survivalMass_add_le {P : Kernel S} {A : Finset S}
    (hA : P.IsClosed A) {M : ℕ} {ρ : ℝ} (hblock : ∀ x, P.survivalMass A M x ≤ ρ)
    (n : ℕ) (x : S) : P.survivalMass A (n + M) x ≤ ρ * P.survivalMass A n x := by
  classical
  have hc (z : S) : P.survivalMass A M z ≤ ρ * (1 - stateIndicator A z) := by
    by_cases hz : z ∈ A
    · simp [survivalMass, hA.entryMass_eq_one hz, stateIndicator, hz]
    · simpa [stateIndicator, hz] using hblock z
  have hadd : P.survivalMass A (n + M) = (P.power n).expect (P.survivalMass A M) := by
    rw [P.survivalMass_eq_expect, P.power_expect_add, ← P.survivalMass_eq_expect]
  rw [hadd]
  calc
    _ ≤ (P.power n).expect (fun z => ρ * (1 - stateIndicator A z)) x :=
      (P.power n).expect_mono hc x
    _ = _ := by rw [expect_scale, survivalMass_eq_expect]; rfl

theorem IsClosed.survivalMass_geometric {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    {M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hblock : ∀ x, P.survivalMass A M x ≤ ρ)
    (k : ℕ) (x : S) : P.survivalMass A (k * M) x ≤ ρ ^ k := by
  induction k with
  | zero => simpa using P.survivalMass_le_one A 0 x
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ']
    exact (hA.survivalMass_add_le hblock (k * M) x).trans (mul_le_mul_of_nonneg_left ih hρ)

theorem IsClosed.exists_entry_block [Nonempty S] {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    (hreach : ∀ x, ∃ y ∈ A, P.Reaches x y) :
    ∃ M : ℕ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x, δ ≤ P.entryMass A M x := by
  choose y hy n hn using hreach
  obtain ⟨L, hL⟩ := Finite.exists_le n
  let M := max L 1
  have hp (x : S) : 0 < P.entryMass A M x :=
    (hn x).trans_le ((P.weight_le_entryMass (hy x) (n x) x).trans
      (hA.entryMass_mono x ((hL x).trans (le_max_left _ _))))
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ (P.entryMass A M) Finset.univ_nonempty
  exact ⟨M, Nat.zero_lt_one.trans_le (le_max_right _ _), P.entryMass A M z, hp z,
    P.entryMass_le_one A M z, fun x => hz x (Finset.mem_univ x)⟩

end

end MathLibrary.StochasticControl.AverageCost.Kernel

namespace MathLibrary.StochasticControl.AverageCost.MarkovPath

noncomputable section

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

private def missed (A : Finset S) (n : ℕ) : Set (ℕ → S) :=
  {ω | (n : WithTop ℕ) < hittingAfter (fun t (z : ℕ → S) => z t) (A : Set S) 0 ω}

omit [Nonempty S] in
private theorem measurableSet_missed (A : Finset S) (n : ℕ) : MeasurableSet (missed A n) := by
  have he : missed A n = (⋃ k : Set.Icc (0 : ℕ) n, {ω | ω k.val ∈ A})ᶜ := by
    ext ω
    simpa only [missed, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, ← not_le,
      SetCoe.exists, exists_prop] using
      not_congr (hittingAfter_le_iff (u := fun t (z : ℕ → S) => z t)
        (s := (A : Set S)) (n := 0) (ω := ω) (i := n))
  rw [he]
  exact (MeasurableSet.iUnion fun k : Set.Icc (0 : ℕ) n =>
    measurable_pi_apply k.val ((Set.to_countable (A : Set S)).measurableSet)).compl

theorem hitting_tail_eq_survivalMass {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    (x : S) (n : ℕ) :
    (path_law P x).real
      {ω | (n : WithTop ℕ) < hittingAfter (fun t (z : ℕ → S) => z t) (A : Set S) 0 ω} =
      P.survivalMass A n x := by
  have he : missed A n =ᵐ[path_law P x] {ω | ω n ∈ A}ᶜ := by
    filter_upwards [ae_closed_set_persists hA x] with ω hω
    apply propext
    change (n : WithTop ℕ) < hittingAfter (fun t (z : ℕ → S) => z t) (A : Set S) 0 ω ↔ ω n ∉ A
    rw [← not_le]
    exact not_congr ((hittingAfter_le_iff (u := fun t (z : ℕ → S) => z t)
      (s := (A : Set S)) (n := 0) (ω := ω) (i := n)).trans
      ⟨fun ⟨k, hk, hm⟩ => hω hk.2 hm, fun hm => ⟨n, ⟨Nat.zero_le _, le_rfl⟩, hm⟩⟩)
  change (path_law P x).real (missed A n) = 1 - P.entryMass A n x
  have hm : MeasurableSet {ω : ℕ → S | ω n ∈ A} :=
    measurable_pi_apply n ((Set.to_countable (A : Set S)).measurableSet)
  calc
    _ = (path_law P x).real {ω | ω n ∈ A}ᶜ := measureReal_congr he
    _ = _ := by
      have hc := measureReal_compl (μ := path_law P x) hm
      rw [probReal_univ, real_stateEvent_eq_entryMass] at hc
      exact hc

/-- Math Workspace anchor: h-28bae21641ef9850

All point starts share a geometric bound at multiples of a common block length. -/
theorem firstRecurrentTime_geometric (P : Kernel S) :
    ∃ M : ℕ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (k : ℕ) (x : S), (path_law P x).real
        {ω | (↑(k * M) : WithTop ℕ) < firstRecurrentTime P ω} ≤ (1 - δ) ^ k := by
  obtain ⟨M, hM, δ, hδ, hδ₁, hblock⟩ := P.isClosed_recurrentStates.exists_entry_block (fun x => by
    obtain ⟨C, y, hy, h⟩ := P.reaches_closedClass x
    exact ⟨y, Kernel.mem_recurrentStates.mpr ⟨C, hy⟩, h⟩)
  refine ⟨M, hM, δ, hδ, hδ₁, fun k x => ?_⟩
  unfold firstRecurrentTime
  rw [hitting_tail_eq_survivalMass P.isClosed_recurrentStates]
  exact P.isClosed_recurrentStates.survivalMass_geometric (sub_nonneg.mpr hδ₁)
    (fun y => sub_le_sub_left (hblock y) 1) k x

omit [Nonempty S] in
/-- Math Workspace anchor: h-95d8e238149d01fc

A recurrent starting state has zero waiting time almost surely. -/
theorem firstRecurrentTime_eq_zero_ae (P : Kernel S) {x : S} (hx : x ∈ P.recurrentStates) :
    ∀ᵐ ω ∂path_law P x, firstRecurrentTime P ω = 0 := by
  filter_upwards [path_law_initial P x] with ω hω
  have hm : ω 0 ∈ P.recurrentStates := hω.symm ▸ hx
  have hle : firstRecurrentTime P ω ≤ (0 : WithTop ℕ) :=
    hittingAfter_le_of_mem (Nat.zero_le 0) hm
  have hge : (0 : WithTop ℕ) ≤ firstRecurrentTime P ω :=
    le_hittingAfter (u := fun t (z : ℕ → S) => z t) (s := (P.recurrentStates : Set S)) (n := 0) ω
  exact le_antisymm hle hge

private theorem enat_eq_tsum_tail (t : ℕ∞) :
    (t : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < t then (1 : ℝ≥0∞) else 0 := by
  classical
  rcases eq_or_ne t ⊤ with rfl | ht
  · simp [ENNReal.tsum_const_eq_top_of_ne_zero (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)]
  · lift t to ℕ using ht with m
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range m)]
    · calc
        _ = ∑ _n ∈ Finset.range m, (1 : ℝ≥0∞) := by simp
        _ = _ := Finset.sum_congr rfl fun n hn =>
          (if_pos (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn))).symm
    · intro n hn
      exact if_neg (fun h => hn (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp h)))

omit [Nonempty S] in
/-- Math Workspace anchor: h-95d8e238149d01fc

A nonnegative hitting time has expectation equal to the sum of its tail probabilities. -/
theorem hitting_time_mean_eq_tail (P : Kernel S) (A : Finset S) (x : S) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun t (z : ℕ → S) => z t) (A : Set S) 0 ω)
      ∂path_law P x) =
      ∑' n : ℕ, path_law P x {ω | (n : WithTop ℕ) <
        hittingAfter (fun t (z : ℕ → S) => z t) (A : Set S) 0 ω} := by
  classical
  let F (n : ℕ) : (ℕ → S) → ℝ≥0∞ := (missed A n).indicator (fun _ => 1)
  have ht (ω : ℕ → S) :
      ENat.toENNReal (hittingAfter (fun t (z : ℕ → S) => z t) (A : Set S) 0 ω) = ∑' n, F n ω := by
    rw [enat_eq_tsum_tail]
    apply tsum_congr
    intro n
    by_cases h : ω ∈ missed A n
    · exact (if_pos h).trans (Set.indicator_of_mem h (fun _ => (1 : ℝ≥0∞))).symm
    · exact (if_neg h).trans (Set.indicator_of_notMem h (fun _ => (1 : ℝ≥0∞))).symm
  simp only [ht]
  rw [lintegral_tsum (fun n => (measurable_const.indicator (measurableSet_missed A n)).aemeasurable)]
  exact tsum_congr fun n => by
    rw [lintegral_indicator_const (measurableSet_missed A n), one_mul]
    rfl

omit [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem missed_subset (A : Finset S) {m n : ℕ} (h : m ≤ n) :
    missed A n ⊆ missed A m :=
  fun _ hω => (WithTop.coe_le_coe.mpr h).trans_lt hω

/-- Math Workspace anchor: h-95d8e238149d01fc

The mean wait is bounded by block length divided by the common entry probability. -/
theorem firstRecurrentTime_mean_le (P : Kernel S) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hblock : ∀ x : S, δ ≤ (path_law P x).real {ω | firstRecurrentTime P ω ≤ (M : WithTop ℕ)})
    (x : S) :
    (∫⁻ ω, ENat.toENNReal (firstRecurrentTime P ω) ∂path_law P x) ≤
      ENNReal.ofReal ((M : ℝ) / δ) := by
  let A := P.recurrentStates
  let μ := path_law P x
  have hm (y : S) : P.survivalMass A M y ≤ 1 - δ := by
    have hc : {ω | firstRecurrentTime P ω ≤ (M : WithTop ℕ)} = (missed A M)ᶜ := by
      ext ω
      simp [firstRecurrentTime, A, missed, not_lt]
    have hb := hblock y
    rw [hc, measureReal_compl (μ := path_law P y) (measurableSet_missed A M), probReal_univ] at hb
    have he := hitting_tail_eq_survivalMass P.isClosed_recurrentStates y M
    change (path_law P y).real (missed A M) = P.survivalMass A M y at he
    linarith only [hb, he]
  have htail (k : ℕ) : μ (missed A (k * M)) ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    exact (hitting_tail_eq_survivalMass P.isClosed_recurrentStates x (k * M)).trans_le
      (P.isClosed_recurrentStates.survivalMass_geometric (sub_nonneg.mpr hδ₁) hm k x)
  letI : NeZero M := ⟨hM.ne'⟩
  have hsum : (∑' n, μ (missed A n)) =
      ∑' k : ℕ, ∑' j : Fin M, μ (missed A (k * M + j.val)) := by
    calc
      _ = ∑' p : ℕ × Fin M, μ (missed A (p.1 * M + p.2.val)) :=
        ((Nat.divModEquiv M).symm.tsum_eq (fun n => μ (missed A n))).symm
      _ = _ := ENNReal.tsum_prod (f := fun k (j : Fin M) => μ (missed A (k * M + j.val)))
  have hlt : 1 - δ < 1 := by linarith
  calc
    _ = ∑' n, μ (missed A n) := hitting_time_mean_eq_tail P A x
    _ = ∑' k : ℕ, ∑' j : Fin M, μ (missed A (k * M + j.val)) := hsum
    _ ≤ ∑' k : ℕ, (M : ℝ≥0∞) * ENNReal.ofReal ((1 - δ) ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        _ ≤ ∑' _j : Fin M, ENNReal.ofReal ((1 - δ) ^ k) :=
          ENNReal.tsum_le_tsum fun j =>
            (measure_mono (missed_subset A (Nat.le_add_right (k * M) j.val))).trans (htail k)
        _ = _ := by simp [tsum_fintype, nsmul_eq_mul]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg
        (sub_nonneg.mpr hδ₁) k) (summable_geometric_of_lt_one (sub_nonneg.mpr hδ₁) hlt),
        tsum_geometric_of_lt_one (sub_nonneg.mpr hδ₁) hlt, sub_sub_cancel,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M), div_eq_mul_inv]

end

end MathLibrary.StochasticControl.AverageCost.MarkovPath
