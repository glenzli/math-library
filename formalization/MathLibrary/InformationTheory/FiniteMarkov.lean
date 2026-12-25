import MathLibrary.InformationTheory.ConditionalMutualInformation

/-! Finite conditional independence and the data processing inequality with its equality case. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {θ α β γ : Type*}

private theorem factorization_iff_constant_row [Fintype α] [Fintype β] (q : PMF (α × β)) :
    (∀ a b, q (a, b) = q.map Prod.fst a * q.map Prod.snd b) ↔
      ∀ a (ha : q.map Prod.fst a ≠ 0), conditionalRow q a ha = q.map Prod.snd := by
  constructor
  · intro h a ha
    ext b
    rw [conditionalRow_mass, h a b, mul_comm, ENNReal.mul_div_cancel_right ha ((q.map Prod.fst).apply_ne_top a)]
  · intro h a b
    by_cases ha : q.map Prod.fst a = 0
    · rw [ha, zero_mul]
      exact le_antisymm (ha ▸ cell_le_fst q a b) (zero_le _)
    · rw [← h a ha, conditionalRow_mass, mul_comm, ENNReal.div_mul_cancel ha ((q.map Prod.fst).apply_ne_top a)]

/-- The first coordinate separates the two members of the remaining pair at every supported
observation. Thus if the coordinates are (Y,(X,Z)), the condition is X → Y → Z. -/
def FiniteMarkov [Fintype θ] [Fintype α] [Fintype β] (p : PMF (θ × (α × β))) : Prop :=
  ∀ y (hy : p.map Prod.fst y ≠ 0), ∀ x z,
    conditionalRow p y hy (x, z) =
      (conditionalRow p y hy).map Prod.fst x * (conditionalRow p y hy).map Prod.snd z

/-- Zero conditional mutual information is exactly the finite Markov condition. -/
theorem conditionalMutualInformation_eq_zero_iff_markov [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) : conditionalMutualInformation p = 0 ↔ FiniteMarkov p := by
  rw [conditionalMutualInformation_eq_zero_iff_rows]
  simp only [FiniteMarkov, mutualInformation_eq_zero_iff]

/-- The positive pair condition in the transition formula is equivalent to positivity of the
first marginal of the conditional joint law. -/
theorem conditional_first_marginal_nonzero_iff [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) (y : θ) (hy : p.map Prod.fst y ≠ 0) (x : α) :
    (conditionalRow p y hy).map Prod.fst x ≠ 0 ↔
      p.map (fun z => (z.1, z.2.1)) (y, x) ≠ 0 := by
  have hm : (p.map fun z => (z.1, z.2.1)).map Prod.fst = p.map Prod.fst := PMF.map_comp _ _ _
  rw [← conditionalRow_map_second p Prod.fst y hy, conditionalRow_mass, hm]
  simp only [ne_eq, ENNReal.div_eq_zero_iff, (p.map Prod.fst).apply_ne_top y, or_false]

/-- A positive joint pair has a positive mass at its observing coordinate. -/
theorem observation_pair_nonzero_implies_observation_nonzero [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) (y : θ) (x : α)
    (h : p.map (fun z => (z.1, z.2.1)) (y, x) ≠ 0) : p.map Prod.fst y ≠ 0 := by
  have hm : (p.map fun z => (z.1, z.2.1)).map Prod.fst = p.map Prod.fst := PMF.map_comp _ _ _
  have hle := cell_le_fst (p.map fun z => (z.1, z.2.1)) y x
  rw [hm] at hle
  exact ne_of_gt ((pos_iff_ne_zero.mpr h).trans_le hle)

/-- Given a supported observing label, the last-coordinate law is unchanged by specifying an
additional positive-mass first label of that conditional pair. -/
theorem finiteMarkov_iff_transition [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) :
    FiniteMarkov p ↔ ∀ y (hy : p.map Prod.fst y ≠ 0) x
      (hx : p.map (fun z => (z.1, z.2.1)) (y, x) ≠ 0),
      conditionalRow (conditionalRow p y hy) x ((conditional_first_marginal_nonzero_iff p y hy x).mpr hx) =
        (conditionalRow p y hy).map Prod.snd := by
  constructor
  · intro h y hy x hx
    exact (factorization_iff_constant_row _).mp (h y hy) x
      ((conditional_first_marginal_nonzero_iff p y hy x).mpr hx)
  · intro h y hy
    apply (factorization_iff_constant_row _).mpr
    intro x hx
    exact h y hy x ((conditional_first_marginal_nonzero_iff p y hy x).mp hx)

private theorem mutualInformation_map_equiv_snd [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (e : β ≃ γ) :
    mutualInformation (p.map fun z => (z.1, e z.2)) = mutualInformation p := by
  let q := p.map fun z => (z.1, e z.2)
  have hx : q.map Prod.fst = p.map Prod.fst := PMF.map_comp _ _ _
  have hy : q.map Prod.snd = (p.map Prod.snd).map e := by
    simp only [q, PMF.map_comp, Function.comp_def]
  have hj : entropy q = entropy p := entropy_map_equiv (Equiv.prodCongr (Equiv.refl α) e) p
  change mutualInformation q = mutualInformation p
  rw [mutualInformation_entropy_identity q, mutualInformation_entropy_identity p, hx, hy, hj,
    entropy_map_equiv]

/-- Along a finite Markov chain X → Y → Z, observing Z cannot provide more information about X
than observing Y. Equality holds exactly when Z also separates X from Y conditionally. -/
theorem finite_markov_data_processing [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) (h : FiniteMarkov p) :
    mutualInformation (p.map fun z => (z.2.1, z.2.2)) ≤ mutualInformation (p.map fun z => (z.2.1, z.1)) ∧
      (mutualInformation (p.map fun z => (z.2.1, z.2.2)) =
        mutualInformation (p.map fun z => (z.2.1, z.1)) ↔
          FiniteMarkov (p.map fun z => (z.2.2, (z.2.1, z.1)))) := by
  let q := p.map fun z => (z.2.2, (z.2.1, z.1))
  have h0 := (conditionalMutualInformation_eq_zero_iff_markov p).mpr h
  have h1 := mutualInformation_chain_conditional p
  have h2 := mutualInformation_chain_conditional q
  simp only [q, PMF.map_comp, Function.comp_def] at h2
  have hreorder : mutualInformation (p.map fun z => (z.2.1, (z.2.2, z.1))) =
      mutualInformation (p.map fun z => (z.2.1, (z.1, z.2.2))) := by
    have he := mutualInformation_map_equiv_snd (p.map fun z => (z.2.1, (z.1, z.2.2))) (Equiv.prodComm θ β)
    rw [PMF.map_comp] at he
    exact he
  have hgap : mutualInformation (p.map fun z => (z.2.1, z.1)) -
      mutualInformation (p.map fun z => (z.2.1, z.2.2)) = conditionalMutualInformation q := by
    linarith only [h0, h1, h2, hreorder]
  change _ ∧ (_ ↔ FiniteMarkov q)
  constructor
  · linarith only [hgap, conditionalMutualInformation_nonneg q]
  · rw [← conditionalMutualInformation_eq_zero_iff_markov q]
    constructor <;> intro hz <;> linarith only [hz, hgap]

end

end MathLibrary.InformationTheory
