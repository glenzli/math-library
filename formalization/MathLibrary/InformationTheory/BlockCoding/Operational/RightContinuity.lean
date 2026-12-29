import MathLibrary.InformationTheory.RateDistortion.Finite.Optimization

/-!
# Right continuity of the actual finite rate-distortion function

At an information cap, minimizing distortion over the compact simplex of all
test channels produces a closed ray of budgets. This includes the endpoint
of the feasible distortion interval.
-/

open scoped BigOperators ENNReal Topology
open Set Filter

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]

private def rowWeights (W : α → PMF β) : α → β → ℝ :=
  fun x y => (W x y).toReal

private def matrixDistortion (p : PMF α) (d : α → β → ℝ) (w : α → β → ℝ) : ℝ :=
  ∑ x, (p x).toReal * ∑ y, w x y * d x y

private def matrixInformation (p : PMF α) (w : α → β → ℝ) : ℝ :=
  (∑ y, Real.negMulLog (∑ x, (p x).toReal * w x y)) / Real.log 2 -
    ∑ x, (p x).toReal * ((∑ y, Real.negMulLog (w x y)) / Real.log 2)

omit [Nonempty β] in
private theorem matrixDistortion_continuous (p : PMF α) (d : α → β → ℝ) :
    Continuous (matrixDistortion p d) := by
  unfold matrixDistortion
  fun_prop

omit [Nonempty β] in
private theorem matrixInformation_continuous (p : PMF α) :
    Continuous (matrixInformation (β := β) p) := by
  unfold matrixInformation
  fun_prop

omit [Nonempty β] in
private theorem matrixInformation_rows (p : PMF α) (W : α → PMF β) :
    matrixInformation p (rowWeights W) = mutualInformation (channelJoint p W) := by
  have h (y : β) : (p.bind W y).toReal = ∑ x, (p x).toReal * (W x y).toReal := by
    rw [← channelJoint_snd p W, channelOutput_mass, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · exact fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)
  simp only [matrixInformation, rowWeights, channel_mutualInformation_rows, entropy, h]

omit [Nonempty β] in
private theorem matrixDistortion_rows (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) :
    matrixDistortion p d (rowWeights W) = channelDistortion p d W :=
  (channelDistortion_rows p d W).symm

private def simplexChannel (w : α → β → ℝ)
    (hw : w ∈ pi (univ : Set α) (fun _ => stdSimplex ℝ β)) : α → PMF β :=
  fun x => PMF.ofFintype (fun y => ENNReal.ofReal (w x y)) (by
    have hx := hw x (mem_univ x)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hx.1 y), hx.2, ENNReal.ofReal_one])

omit [Nonempty β] [Fintype α] in
private theorem rowWeights_simplex (W : α → PMF β) :
    rowWeights W ∈ pi (univ : Set α) (fun _ => stdSimplex ℝ β) := by
  exact fun x _ => ⟨fun _ => ENNReal.toReal_nonneg, sum_mass_toReal (W x)⟩

omit [Nonempty β] [Fintype α] in
private theorem rowWeights_simplexChannel (w : α → β → ℝ)
    (hw : w ∈ pi (univ : Set α) (fun _ => stdSimplex ℝ β)) :
    rowWeights (simplexChannel w hw) = w := by
  funext x y
  exact ENNReal.toReal_ofReal ((hw x (mem_univ x)).1 y)

theorem rateDistortion_information_cap_iff (p : PMF α) (d : α → β → ℝ) (D r : ℝ)
    (hr : 0 ≤ r) : rateDistortion p d D ≤ ENNReal.ofReal r ↔
      ∃ W, channelDistortion p d W ≤ D ∧ mutualInformation (channelJoint p W) ≤ r := by
  constructor
  · intro h
    have hfinite : rateDistortion p d D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hD : minimumDistortion p d ≤ D := le_of_not_gt fun hbad =>
      hfinite ((rateDistortion_top_iff p d D).2 hbad)
    obtain ⟨W, hW, hR⟩ := rateDistortion_attained p d hD
    rw [hR] at h
    refine ⟨W, hW, ?_⟩
    simpa only [ENNReal.toReal_ofReal (mutualInformation_nonneg _), ENNReal.toReal_ofReal hr] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  · rintro ⟨W, hW, hI⟩
    exact (rateDistortion_le_of_feasible p d W hW).trans (ENNReal.ofReal_le_ofReal hI)

/-- At each fixed nonnegative information cap, the distortion budgets
achievable by a test channel form a closed set. -/
theorem isClosed_rateDistortion_sublevel (p : PMF α) (d : α → β → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    IsClosed {D | rateDistortion p d D ≤ ENNReal.ofReal r} := by
  let S : Set (α → β → ℝ) :=
    pi (univ : Set α) (fun _ => stdSimplex ℝ β) ∩ {w | matrixInformation p w ≤ r}
  have hS : IsCompact S := (isCompact_univ_pi (fun _ : α => isCompact_stdSimplex ℝ β)).inter_right
    (isClosed_le (matrixInformation_continuous p) continuous_const)
  have hmat (D : ℝ) : rateDistortion p d D ≤ ENNReal.ofReal r ↔
      ∃ w ∈ S, matrixDistortion p d w ≤ D := by
    rw [rateDistortion_information_cap_iff p d D r hr]
    constructor
    · rintro ⟨W, hW, hI⟩
      exact ⟨rowWeights W, ⟨rowWeights_simplex W, (matrixInformation_rows p W).trans_le hI⟩,
        (matrixDistortion_rows p d W).trans_le hW⟩
    · rintro ⟨w, hw, hD⟩
      refine ⟨simplexChannel w hw.1, ?_, ?_⟩
      · rw [← matrixDistortion_rows, rowWeights_simplexChannel]
        exact hD
      · rw [← matrixInformation_rows, rowWeights_simplexChannel]
        exact hw.2
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn hne (matrixDistortion_continuous p d).continuousOn
    have heq : {D | rateDistortion p d D ≤ ENNReal.ofReal r} = Ici (matrixDistortion p d w) := by
      ext D
      change rateDistortion p d D ≤ ENNReal.ofReal r ↔ matrixDistortion p d w ≤ D
      rw [hmat]
      exact ⟨fun ⟨v, hv, hD⟩ => (hmin hv).trans hD, fun hD => ⟨w, hw, hD⟩⟩
    rw [heq]
    exact isClosed_Ici
  · have hempty : {D | rateDistortion p d D ≤ ENNReal.ofReal r} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D hD
      obtain ⟨w, hw, _⟩ := (hmat D).1 hD
      exact hne ⟨w, hw⟩
    rw [hempty]
    exact isClosed_empty

theorem rateDistortion_rightContinuous_real (p : PMF α) (d : α → β → ℝ) (D : ℝ)
    (hD : minimumDistortion p d ≤ D) :
    ContinuousWithinAt (fun E => (rateDistortion p d E).toReal) (Ici D) D := by
  have hfinite (E : ℝ) (hE : D ≤ E) : rateDistortion p d E ≠ ⊤ := fun h =>
    ((rateDistortion_top_iff p d E).1 h).not_ge (hD.trans hE)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    by_cases hr₀ : 0 ≤ r
    · have hn : D ∉ {E | rateDistortion p d E ≤ ENNReal.ofReal r} := by
        intro h
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        rw [ENNReal.toReal_ofReal hr₀] at hle
        exact hr.not_ge hle
      have hop := (isClosed_rateDistortion_sublevel p d r hr₀).isOpen_compl
      have huv : ∀ᶠ E in 𝓝 D, E ∈ {E | rateDistortion p d E ≤ ENNReal.ofReal r}ᶜ :=
        hop.mem_nhds hn
      filter_upwards [huv.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s := Ici D) (a := D)] with E hbad hE
      by_contra! he
      have hh : rateDistortion p d E ≤ ENNReal.ofReal r := (ENNReal.toReal_le_toReal (hfinite E hE) ENNReal.ofReal_ne_top).mp
        (by simpa only [ENNReal.toReal_ofReal hr₀] using he)
      exact hbad hh
    · exact Eventually.of_forall fun _ => (lt_of_not_ge hr₀).trans_le ENNReal.toReal_nonneg
  · intro r hr
    filter_upwards [self_mem_nhdsWithin (s := Ici D) (a := D)] with E hE
    exact (ENNReal.toReal_mono (hfinite D le_rfl) (rateDistortion_antitone p d hE)).trans_lt hr

/-- The rate is right-continuous even as an extended nonnegative real.
Below the smallest feasible distortion it is locally constant at infinity. -/
theorem rateDistortion_rightContinuous (p : PMF α) (d : α → β → ℝ) (D : ℝ) :
    ContinuousWithinAt (rateDistortion p d) (Ici D) D := by
  by_cases hD : minimumDistortion p d ≤ D
  · have hfinite (E : ℝ) (hE : D ≤ E) : rateDistortion p d E ≠ ⊤ := fun h =>
      ((rateDistortion_top_iff p d E).1 h).not_ge (hD.trans hE)
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (rateDistortion_rightContinuous_real p d D hD)
    rw [ENNReal.ofReal_toReal (hfinite D le_rfl)] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ici D) (a := D)] with E hE
    exact ENNReal.ofReal_toReal (hfinite E hE)
  · have hdlt := lt_of_not_ge hD
    rw [ContinuousWithinAt, (rateDistortion_top_iff p d D).2 hdlt]
    refine (tendsto_const_nhds (x := (⊤ : ℝ≥0∞))).congr' ?_
    have huv : ∀ᶠ E in 𝓝 D, E < minimumDistortion p d := gt_mem_nhds hdlt
    filter_upwards [huv.filter_mono nhdsWithin_le_nhds] with E hE
    exact ((rateDistortion_top_iff p d E).2 hE).symm

end

end MathLibrary.InformationTheory.RateDistortion
