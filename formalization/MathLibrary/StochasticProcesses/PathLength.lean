import MathLibrary.StochasticProcesses.FirstStep
import Mathlib.Data.Nat.Find

/-!
# Explicit lengths for positive paths to an absorbing set

A shortest positive path uses each nonabsorbing initial vertex at most once. This count gives a
specified block length and probability bound. A deterministic countdown attains the length.
-/

open Filter Finset MeasureTheory
open scoped BigOperators ENat ENNReal Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {P : Matrix S S ℝ} {A : Set S}

omit [Fintype S] [DecidableEq S] in
private theorem positiveWalk_sequence {n : ℕ} {i a : S} (h : PositiveWalk P n i a) :
    ∃ u : ℕ → S, u 0 = i ∧ u n = a ∧ ∀ k < n, 0 < P (u k) (u (k + 1)) := by
  induction n generalizing i with
  | zero =>
    exact ⟨fun _ => i, rfl, h, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    obtain ⟨j, hij, hja⟩ := h
    obtain ⟨v, hv₀, hv₁, hv⟩ := ih hja
    let u : ℕ → S
      | 0 => i
      | k + 1 => v k
    refine ⟨u, rfl, hv₁, fun k hk => ?_⟩
    cases k with
    | zero => simpa [u, hv₀] using hij
    | succ k => exact hv k (Nat.lt_of_succ_lt_succ hk)

omit [Fintype S] [DecidableEq S] in
private theorem positiveWalk_segment (u : ℕ → S) {D : ℕ}
    (hu : ∀ k < D, 0 < P (u k) (u (k + 1))) (m n : ℕ) (hmn : m + n ≤ D) :
    PositiveWalk P n (u m) (u (m + n)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    refine ⟨u (m + 1), hu m (by omega), ?_⟩
    rw [show m + (n + 1) = (m + 1) + n by omega]
    exact ih (m + 1) (by omega)

omit [Fintype S] [DecidableEq S] in
private theorem positiveWalk_append {m n : ℕ} {i j a : S}
    (hij : PositiveWalk P m i j) (hja : PositiveWalk P n j a) :
    PositiveWalk P (m + n) i a := by
  induction m generalizing i with
  | zero =>
    have he : i = j := hij
    subst i
    simpa only [Nat.zero_add] using hja
  | succ m ih =>
    obtain ⟨k, hik, hkj⟩ := hij
    rw [Nat.succ_add]
    exact ⟨k, hik, ih hkj⟩

omit [DecidableEq S] in
/-- The shortest positive walk into the designated absorbing set has at most as many transitions
as states outside the set. Its vertices before the final vertex inject into the complement. -/
theorem shortest_positive_walk (hA : IsAbsorbingSet P A) (i : S) :
    ∃ n ≤ Nat.card ↥(Aᶜ : Set S), ∃ a ∈ A, PositiveWalk P n i a ∧
      ∀ m : ℕ, ∀ b ∈ A, PositiveWalk P m i b → n ≤ m := by
  classical
  let Reaches (n : ℕ) := ∃ a ∈ A, PositiveWalk P n i a
  have hex : ∃ n, Reaches n := by
    by_cases hi : i ∈ A
    · exact ⟨0, i, hi, rfl⟩
    · obtain ⟨n, _, a, ha, hwalk⟩ := hA.reaches i hi
      exact ⟨n, a, ha, hwalk⟩
  let d := Nat.find hex
  obtain ⟨a, ha, haWalk⟩ := Nat.find_spec hex
  obtain ⟨u, hu₀, hu₁, hu⟩ := positiveWalk_sequence haWalk
  have hmin {m : ℕ} {b : S} (hb : b ∈ A) (hwalk : PositiveWalk P m i b) : d ≤ m :=
    Nat.find_min' hex (show Reaches m from ⟨b, hb, hwalk⟩)
  have hbefore (k : Fin d) : u k ∉ A := by
    intro hk
    have hl : 0 + k.val ≤ d := by rw [Nat.zero_add]; exact k.isLt.le
    have hwalk := positiveWalk_segment u hu 0 k.val hl
    have he := hmin hk (by simpa [hu₀] using hwalk)
    exact (Nat.not_le_of_gt k.isLt) he
  have herase {k l : ℕ} (hkl : k < l) (hld : l < d) (he : u k = u l) : False := by
    have hleft : PositiveWalk P k i (u k) := by
      simpa [hu₀] using positiveWalk_segment u hu 0 k (by omega)
    have hright : PositiveWalk P (d - l) (u l) a := by
      have hs := positiveWalk_segment u hu l (d - l) (by omega : l + (d - l) ≤ d)
      rwa [Nat.add_sub_of_le hld.le, hu₁] at hs
    rw [← he] at hright
    have hn := hmin ha (positiveWalk_append hleft hright)
    omega
  let f : Fin d → ↥(Aᶜ : Set S) := fun k => ⟨u k, hbefore k⟩
  have hf : Function.Injective f := by
    intro k l hkl
    have he : u k = u l := congrArg Subtype.val hkl
    apply Fin.ext
    rcases lt_trichotomy k.val l.val with hlt | heq | hgt
    · exact (herase hlt l.isLt he).elim
    · exact heq
    · exact (herase hgt k.isLt he.symm).elim
  refine ⟨d, ?_, a, ha, haWalk, fun _ _ => hmin⟩
  simpa using Nat.card_le_card_of_injective f hf

/-- A lower bound on all positive edges gives its `n`-th power as a lower bound on the
`n`-step entry along a positive walk. -/
theorem positiveWalk_pow_lower (hP : P ∈ Matrix.rowStochastic ℝ S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδP : ∀ i j, 0 < P i j → δ ≤ P i j) {n : ℕ} {i j : S}
    (h : PositiveWalk P n i j) : δ ^ n ≤ (P ^ n) i j := by
  induction n generalizing i with
  | zero =>
    have he : i = j := h
    simp [he]
  | succ n ih =>
    obtain ⟨k, hik, hkj⟩ := h
    rw [pow_succ' δ, pow_succ' P, Matrix.mul_apply]
    have hprod (a : S) : 0 ≤ P i a * (P ^ n) a j := mul_nonneg
      (Matrix.nonneg_of_mem_rowStochastic hP)
      (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))
    exact (mul_le_mul (hδP i k hik) (ih hkj) (pow_nonneg hδ n) hik.le).trans
      (Finset.single_le_sum (fun a _ => hprod a) (Finset.mem_univ k))

omit [DecidableEq S] in
/-- The least positive matrix entry exists and lies in `(0,1]`. -/
theorem exists_min_positive_entry (hA : IsAbsorbingSet P A) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ i j, δ = P i j) ∧ ∀ i j, 0 < P i j → δ ≤ P i j := by
  classical
  let F := (Finset.univ : Finset (S × S)).filter fun ij => 0 < P ij.1 ij.2
  obtain ⟨a, ha⟩ := hA.nonempty
  have hmem : (a, a) ∈ F := by simp [F, hA.self_loop a ha]
  obtain ⟨⟨i, j⟩, hij, hmin⟩ := Finset.exists_min_image F (fun ij => P ij.1 ij.2) ⟨(a,a), hmem⟩
  refine ⟨P i j, (Finset.mem_filter.mp hij).2, ?_, ⟨i, j, rfl⟩, fun b c hbc => ?_⟩
  · simpa [hA.self_loop a ha] using hmin (a, a) hmem
  · exact hmin (b,c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩)

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
variable {μ : Measure Ω} {X : ℕ → Ω → S}

private theorem probability_hit_by_path_length (h : IsFiniteHomogeneousMarkov μ X P)
    (hA : IsAbsorbingSet P A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hδP : ∀ i j, 0 < P i j → δ ≤ P i j) (i : S) (hi : marginal μ X 0 = pointMass i) :
    let N := Nat.card ↥(Aᶜ : Set S)
    δ ^ N ≤ μ.real {ω | hittingAfter X A 0 ω ≤ (N : WithTop ℕ)} := by
  letI := h.probability
  dsimp only
  obtain ⟨n, hn, a, ha, hw, _⟩ := shortest_positive_walk hA i
  have hsub : stateEvent X n a ⊆ {ω | hittingAfter X A 0 ω ≤ (Nat.card ↥(Aᶜ : Set S) : WithTop ℕ)} := by
    intro ω hω
    have hstate : X n ω = a := hω
    have ht : hittingAfter X A 0 ω ≤ (n : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le _) (hstate.symm ▸ ha)
    exact ht.trans (WithTop.coe_le_coe.mpr hn)
  calc
    δ ^ Nat.card ↥(Aᶜ : Set S) ≤ δ ^ n := pow_le_pow_of_le_one hδ hδ₁ hn
    _ ≤ (P ^ n) i a := positiveWalk_pow_lower h.stochastic hδ hδP hw
    _ = μ.real (stateEvent X n a) := (h.marginal_from_state i hi n a).symm
    _ ≤ _ := measureReal_mono hsub

private theorem survivalMass_le_at_path_length (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hA : IsAbsorbingSet P A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hδP : ∀ i j, 0 < P i j → δ ≤ P i j) (i : S) :
    let N := Nat.card ↥(Aᶜ : Set S)
    survivalMass P A N i ≤ 1 - δ ^ N := by
  let N := Nat.card ↥(Aᶜ : Set S)
  let ν := chainMeasure P hP (pointMass i) (pointMass_isProbabilityRow i)
  let Z := fun n (w : ℕ → S) => w n
  obtain ⟨h, hi⟩ := chainMeasure_spec P hP (pointMass i) (pointMass_isProbabilityRow i)
  change IsFiniteHomogeneousMarkov ν Z P at h
  change marginal ν Z 0 = pointMass i at hi
  letI := h.probability
  have hhit := probability_hit_by_path_length h hA hδ hδ₁ hδP i hi
  change δ ^ N ≤ ν.real {ω | hittingAfter Z A 0 ω ≤ (N : WithTop ℕ)} at hhit
  have hcompl : {ω | hittingAfter Z A 0 ω ≤ (N : WithTop ℕ)} =
      {ω | (N : WithTop ℕ) < hittingAfter Z A 0 ω}ᶜ := by ext; simp
  rw [hcompl, measureReal_compl (h.measurableSet_hittingTail A N), probReal_univ,
    h.hitting_tail_eq_survivalMass hA i hi N] at hhit
  change survivalMass P A N i ≤ 1 - δ ^ N
  linarith

/-- The number of nonabsorbing states is a valid common block length. Taking the least positive
entry as `δ` gives the specified probability bound, its geometric tail, and the mean bound. -/
theorem finite_absorption_path_length (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A)
    (hN : 0 < Nat.card ↥(Aᶜ : Set S)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hδP : ∀ i j, 0 < P i j → δ ≤ P i j) (i : S) (h : IsFiniteHomogeneousMarkov μ X P)
    (hi : marginal μ X 0 = pointMass i) :
    let N := Nat.card ↥(Aᶜ : Set S)
    let ε := δ ^ N
    0 < ε ∧ ε ≤ 1 ∧
      ε ≤ μ.real {ω | hittingAfter X A 0 ω ≤ (N : WithTop ℕ)} ∧
      (∀ k : ℕ, μ.real {ω | (↑(k * N) : WithTop ℕ) < hittingAfter X A 0 ω} ≤ (1 - ε) ^ k) ∧
      (∀ᵐ ω ∂μ, hittingAfter X A 0 ω ≠ ⊤) ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter X A 0 ω) ∂μ) ≤ ENNReal.ofReal ((N : ℝ) / ε) := by
  let N := Nat.card ↥(Aᶜ : Set S)
  have hε : 0 < δ ^ N := pow_pos hδ N
  have hε₁ : δ ^ N ≤ 1 := pow_le_one₀ hδ.le hδ₁
  exact ⟨hε, hε₁, finite_absorption_of_block hP hA hN hε hε₁
    (survivalMass_le_at_path_length hP hA hδ.le hδ₁ hδP) i h hi⟩

end Probability

section Countdown

/-- Lower a state by `n` steps, stopping the deterministic countdown at zero. -/
def countdownState (N n : ℕ) (i : Fin (N + 1)) : Fin (N + 1) :=
  ⟨i.val - n, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- The countdown matrix moves one unit toward the designated outlet zero each step. -/
noncomputable def countdownMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => pointMass (countdownState N 1 i) j

theorem countdown_stochastic (N : ℕ) : countdownMatrix N ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun i j => (pointMass_isProbabilityRow (countdownState N 1 i)).1 j,
    fun i => (pointMass_isProbabilityRow (countdownState N 1 i)).2⟩

theorem countdown_pow (N n : ℕ) (i j : Fin (N + 1)) :
    (countdownMatrix N ^ n) i j = pointMass (countdownState N n i) j := by
  induction n generalizing i with
  | zero =>
    have he : countdownState N 0 i = i := Fin.ext (Nat.sub_zero _)
    simp [he, Matrix.one_apply, pointMass, eq_comm]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    change (∑ k, pointMass (countdownState N 1 i) k * (countdownMatrix N ^ n) k j) = _
    simp only [pointMass, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [ih]
    have he : countdownState N n (countdownState N 1 i) = countdownState N (n + 1) i := by
      apply Fin.ext
      change i.val - 1 - n = i.val - (n + 1)
      omega
    rw [he, pointMass]

theorem countdown_nonabsorbing_count (N : ℕ) : Nat.card ↥(({0} : Set (Fin (N + 1)))ᶜ) = N := by
  let e : Fin N ≃ ↥(({0} : Set (Fin (N + 1)))ᶜ) :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun i => i.val.pred i.property
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun i => Subtype.ext (Fin.succ_pred i.val i.property) }
  simpa using (Nat.card_congr e).symm

theorem countdown_isAbsorbingSet (N : ℕ) : IsAbsorbingSet (countdownMatrix N) {0} := by
  refine ⟨⟨0, rfl⟩, fun a ha => ?_, fun i hi => ?_⟩
  · have he : a = 0 := ha
    subst a
    have hzero : countdownState N 1 0 = 0 := Fin.ext (by simp [countdownState])
    simp [countdownMatrix, hzero, pointMass]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun he => hi (Fin.ext he)
    refine ⟨i.val, hpos, 0, rfl, (positiveWalk_iff_pow_pos (countdown_stochastic N) i.val i 0).mpr ?_⟩
    have he : countdownState N i.val i = 0 := Fin.ext (by simp [countdownState])
    simp [countdown_pow, he, pointMass]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Starting the countdown at its largest state forces exactly `N` steps to the outlet. -/
theorem countdown_hitting_time (N : ℕ) {X : ℕ → Ω → Fin (N + 1)}
    (h : IsFiniteHomogeneousMarkov μ X (countdownMatrix N))
    (hi : marginal μ X 0 = pointMass (Fin.last N)) :
    ∀ᵐ ω ∂μ, hittingAfter X {0} 0 ω = (N : WithTop ℕ) := by
  letI := h.probability
  have hp (n : ℕ) : ∀ᵐ ω ∂μ, X n ω = countdownState N n (Fin.last N) := by
    let j := countdownState N n (Fin.last N)
    have hm : MeasurableSet (stateEvent X n j) := h.measurable_state n (measurableSet_singleton j)
    apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr
    have hr : μ.real (stateEvent X n j) = 1 := by
      change marginal μ X n j = 1
      rw [h.marginal_from_state (Fin.last N) hi, countdown_pow]
      simp [pointMass, j]
    rw [← ofReal_measureReal (measure_ne_top μ (stateEvent X n j)), hr, ENNReal.ofReal_one, measure_univ]
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  have h0 : countdownState N N (Fin.last N) = 0 := Fin.ext (by simp [countdownState])
  have hs : X N ω ∈ ({0} : Set (Fin (N + 1))) := (hω N).trans h0
  refine le_antisymm (hittingAfter_le_of_mem (Nat.zero_le _) hs) (not_lt.mp ?_)
  intro ht
  obtain ⟨n, hn, hb⟩ := hittingAfter_lt_iff.mp ht
  have he : countdownState N n (Fin.last N) = 0 := (hω n).symm.trans hb
  have hz : N - n = 0 := congrArg Fin.val he
  exact (Nat.sub_pos_of_lt hn.2).ne' hz

/-- No smaller block length can give a positive absorption probability from the largest start. -/
theorem countdown_no_shorter_block (N : ℕ) {X : ℕ → Ω → Fin (N + 1)}
    (h : IsFiniteHomogeneousMarkov μ X (countdownMatrix N))
    (hi : marginal μ X 0 = pointMass (Fin.last N)) {m : ℕ} (hm : m < N) :
    μ.real {ω | hittingAfter X {0} 0 ω ≤ (m : WithTop ℕ)} = 0 := by
  have he : {ω | hittingAfter X {0} 0 ω ≤ (m : WithTop ℕ)} =ᵐ[μ] (∅ : Set Ω) := by
    filter_upwards [countdown_hitting_time N h hi] with ω hω
    apply propext
    change hittingAfter X {0} 0 ω ≤ (m : WithTop ℕ) ↔ False
    rw [hω]
    exact iff_false_intro fun hle => (not_le_of_gt hm) (WithTop.coe_le_coe.mp hle)
  simpa using measureReal_congr he

/-- The path-space law of the countdown witnesses sharpness for each positive choice of `N`. -/
theorem countdown_sharp (N : ℕ) :
    ∃ ν : Measure (ℕ → Fin (N + 1)),
      IsFiniteHomogeneousMarkov ν (fun n w => w n) (countdownMatrix N) ∧
      marginal ν (fun n w => w n) 0 = pointMass (Fin.last N) ∧
      (∀ᵐ w ∂ν, hittingAfter (fun n x => x n) {0} 0 w = (N : WithTop ℕ)) ∧
      ∀ m : ℕ, m < N → ν.real {w | hittingAfter (fun n x => x n) {0} 0 w ≤ (m : WithTop ℕ)} = 0 := by
  let ν := chainMeasure (countdownMatrix N) (countdown_stochastic N) (pointMass (Fin.last N))
    (pointMass_isProbabilityRow (Fin.last N))
  obtain ⟨h, hi⟩ := chainMeasure_spec (countdownMatrix N) (countdown_stochastic N) (pointMass (Fin.last N))
    (pointMass_isProbabilityRow (Fin.last N))
  exact ⟨ν, h, hi, countdown_hitting_time N h hi, fun _ hm => countdown_no_shorter_block N h hi hm⟩

end Countdown

end MathLibrary.StochasticProcesses
