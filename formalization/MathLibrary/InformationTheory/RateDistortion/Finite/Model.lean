import MathLibrary.InformationTheory.FiniteChannel

/-!
# Rate distortion for a finite source and reproduction alphabet
-/

open scoped BigOperators ENNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The expected distortion of a finite joint law. -/
def jointDistortion (d : α → β → ℝ) (J : PMF (α × β)) : ℝ :=
  ∑ x, ∑ y, (J (x, y)).toReal * d x y

/-- The source distribution selects the row of the test channel. -/
def channelDistortion (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) : ℝ :=
  jointDistortion d (channelJoint p W)

theorem channelDistortion_rows (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) :
    channelDistortion p d W = ∑ x, (p x).toReal * ∑ y, (W x y).toReal * d x y := by
  unfold channelDistortion jointDistortion
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  simp_rw [channelJoint_mass, ENNReal.toReal_mul, mul_assoc]

/-- Math Workspace anchor: #h-edac1c4800ed176b

Minimize mutual information in bits over every test channel meeting the
expected-distortion budget. The empty infimum is positive infinity.
-/
def rateDistortion (p : PMF α) (d : α → β → ℝ) (D : ℝ) : ℝ≥0∞ :=
  ⨅ W : {W : α → PMF β // channelDistortion p d W ≤ D},
    ENNReal.ofReal (mutualInformation (channelJoint p W.1))

theorem rateDistortion_le_of_feasible (p : PMF α) (d : α → β → ℝ) {D : ℝ}
    (W : α → PMF β) (hW : channelDistortion p d W ≤ D) :
    rateDistortion p d D ≤ ENNReal.ofReal (mutualInformation (channelJoint p W)) := by
  unfold rateDistortion
  exact iInf_le (fun V : {V : α → PMF β // channelDistortion p d V ≤ D} =>
    ENNReal.ofReal (mutualInformation (channelJoint p V.1))) ⟨W, hW⟩

theorem le_rateDistortion (p : PMF α) (d : α → β → ℝ) {D : ℝ} {r : ℝ≥0∞}
    (h : ∀ W, channelDistortion p d W ≤ D → r ≤ ENNReal.ofReal (mutualInformation (channelJoint p W))) :
    r ≤ rateDistortion p d D :=
  le_iInf fun W => h W.1 W.2

theorem rateDistortion_eq_of_optimal (p : PMF α) (d : α → β → ℝ) {D : ℝ}
    (W : α → PMF β) (hW : channelDistortion p d W ≤ D)
    (hopt : ∀ V, channelDistortion p d V ≤ D →
      mutualInformation (channelJoint p W) ≤ mutualInformation (channelJoint p V)) :
    rateDistortion p d D = ENNReal.ofReal (mutualInformation (channelJoint p W)) :=
  le_antisymm (rateDistortion_le_of_feasible p d W hW)
    (le_rateDistortion p d fun V hV => ENNReal.ofReal_le_ofReal (hopt V hV))

theorem rateDistortion_top_of_infeasible (p : PMF α) (d : α → β → ℝ) {D : ℝ}
    (h : ∀ W, ¬channelDistortion p d W ≤ D) : rateDistortion p d D = ⊤ :=
  top_unique (le_rateDistortion p d fun W hW => (h W hW).elim)

theorem rateDistortion_antitone (p : PMF α) (d : α → β → ℝ) :
    Antitone (rateDistortion p d) := by
  intro D E h
  exact le_rateDistortion p d fun W hW => rateDistortion_le_of_feasible p d W (hW.trans h)

/-- Read a joint distribution as a channel on its input marginal. At a zero
input mass, choosing a point law completes the row without affecting the joint. -/
def rowsOfJoint [Nonempty β] (J : PMF (α × β)) (x : α) : PMF β :=
  if hx : J.map Prod.fst x ≠ 0 then conditionalRow J x hx else PMF.pure (Classical.choice ‹Nonempty β›)

theorem channelJoint_rowsOfJoint [Nonempty β] (J : PMF (α × β)) :
    channelJoint (J.map Prod.fst) (rowsOfJoint J) = J := by
  apply PMF.ext
  rintro ⟨x, y⟩
  rw [channelJoint_mass, rowsOfJoint]
  by_cases hx : J.map Prod.fst x = 0
  · have hz : J (x, y) = 0 := nonpos_iff_eq_zero.mp ((cell_le_fst J x y).trans_eq hx)
    simp [hx, hz]
  · rw [dif_pos hx, conditionalRow_mass, mul_comm]
    exact ENNReal.div_mul_cancel hx ((J.map Prod.fst).apply_ne_top x)

end

end MathLibrary.InformationTheory.RateDistortion
