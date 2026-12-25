import MathLibrary.InformationTheory.ConditionalKLAverage

/-! Conditional mutual information for a finite joint law with the observing coordinate first. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {θ α β γ : Type*}

/-- Average of the row mutual informations, omitting observations of marginal mass zero. -/
def conditionalMutualInformation [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) : ℝ := by
  classical
  exact ∑ y, if hy : p.map Prod.fst y ≠ 0 then
    (p.map Prod.fst y).toReal * mutualInformation (conditionalRow p y hy) else 0

private theorem conditionalMutualInformation_row_nonneg [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) (y : θ) :
    0 ≤ (if hy : p.map Prod.fst y ≠ 0 then
      (p.map Prod.fst y).toReal * mutualInformation (conditionalRow p y hy) else 0) := by
  split
  · exact mul_nonneg ENNReal.toReal_nonneg (mutualInformation_nonneg _)
  · exact le_rfl

theorem conditionalMutualInformation_nonneg [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) : 0 ≤ conditionalMutualInformation p := by
  unfold conditionalMutualInformation
  exact Finset.sum_nonneg fun y _ => conditionalMutualInformation_row_nonneg p y

/-- A positive-weight conditional group cannot hide positive mutual information. -/
theorem conditionalMutualInformation_eq_zero_iff_rows [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) : conditionalMutualInformation p = 0 ↔
      ∀ y (hy : p.map Prod.fst y ≠ 0), mutualInformation (conditionalRow p y hy) = 0 := by
  classical
  unfold conditionalMutualInformation
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => conditionalMutualInformation_row_nonneg p y)]
  constructor
  · intro h y hy
    have h0 := h y (Finset.mem_univ y)
    have hpos := ENNReal.toReal_pos hy ((p.map Prod.fst).apply_ne_top y)
    simp only [dif_pos hy, mul_eq_zero] at h0
    exact h0.resolve_left hpos.ne'
  · intro h y _
    by_cases hy : p.map Prod.fst y ≠ 0
    · simp only [dif_pos hy, h y hy, mul_zero]
    · simp only [dif_neg hy]

open scoped Classical in
private theorem map_second_mass [Fintype θ] [Fintype α] (p : PMF (θ × α))
    (f : α → β) (y : θ) (b : β) :
    (p.map fun z => (z.1, f z.2)) (y, b) = ∑ a, if b = f a then p (y, a) else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun a _ => if_neg ?_
    exact fun he => hx (congrArg Prod.fst he).symm
  · simp

/-- Mapping the second coordinate commutes with conditioning on a positive first coordinate. -/
theorem conditionalRow_map_second [Fintype θ] [Fintype α] [Fintype β] (p : PMF (θ × α))
    (f : α → β) (y : θ) (hy : p.map Prod.fst y ≠ 0) :
    conditionalRow (p.map fun z => (z.1, f z.2)) y (by
      have hm : (p.map fun z => (z.1, f z.2)).map Prod.fst = p.map Prod.fst := PMF.map_comp _ _ _
      rwa [hm]) = (conditionalRow p y hy).map f := by
  classical
  have hm : (p.map fun z => (z.1, f z.2)).map Prod.fst = p.map Prod.fst := PMF.map_comp _ _ _
  ext b
  rw [conditionalRow_mass, hm, map_second_mass, PMF.map_apply f (conditionalRow p y hy) b, tsum_fintype]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : b = f a
  · simp only [if_pos hb, conditionalRow_mass, div_eq_mul_inv]
  · simp only [if_neg hb, zero_mul]

private theorem conditionalEntropy_map_second [Fintype θ] [Fintype α] [Fintype β] (p : PMF (θ × α))
    (f : α → β) :
    conditionalEntropy (p.map fun z => (z.1, f z.2)) =
      ∑ y, if hy : p.map Prod.fst y ≠ 0 then
        (p.map Prod.fst y).toReal * entropy ((conditionalRow p y hy).map f) else 0 := by
  classical
  let q := p.map fun z => (z.1, f z.2)
  have hm : q.map Prod.fst = p.map Prod.fst := PMF.map_comp _ _ _
  unfold conditionalEntropy
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if hy : q.map Prod.fst y ≠ 0 then
    (q.map Prod.fst y).toReal * entropy (conditionalRow q y hy) else 0) = _
  by_cases hy : p.map Prod.fst y = 0
  · have hq : q.map Prod.fst y = 0 := by rwa [hm]
    simp only [dif_neg (not_not_intro hy), dif_neg (not_not_intro hq)]
  · have hq : q.map Prod.fst y ≠ 0 := by rwa [hm]
    rw [dif_pos hq, dif_pos hy]
    have hrow : conditionalRow q y hq = (conditionalRow p y hy).map f :=
      conditionalRow_map_second p f y hy
    rw [hrow, hm]

/-- The groupwise entropy identity for conditional mutual information. -/
theorem conditionalMutualInformation_entropy_identity [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) :
    conditionalMutualInformation p =
      conditionalEntropy (p.map fun z => (z.1, z.2.1)) +
      conditionalEntropy (p.map fun z => (z.1, z.2.2)) - conditionalEntropy p := by
  classical
  rw [conditionalMutualInformation, conditionalEntropy_map_second p Prod.fst,
    conditionalEntropy_map_second p Prod.snd, conditionalEntropy, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : p.map Prod.fst y ≠ 0
  · simp only [dif_pos hy, mutualInformation_entropy_identity]
    ring
  · simp only [dif_neg hy, zero_add, sub_zero]

/-- Observing a second coordinate reduces conditional entropy by the conditional mutual
information. The last expression conditions on the whole pair of observed labels. -/
theorem conditionalMutualInformation_eq_entropy_sub [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) :
    conditionalMutualInformation p = conditionalEntropy (p.map fun z => (z.1, z.2.1)) -
      conditionalEntropy (p.map fun z => ((z.1, z.2.2), z.2.1)) := by
  let e : θ × (α × β) ≃ (θ × β) × α :=
    (Equiv.prodCongr (Equiv.refl θ) (Equiv.prodComm α β)).trans (Equiv.prodAssoc θ β α).symm
  have he : entropy (p.map fun z => ((z.1, z.2.2), z.2.1)) = entropy p := entropy_map_equiv e p
  have hm : (p.map fun z => ((z.1, z.2.2), z.2.1)).map Prod.fst = p.map (fun z => (z.1, z.2.2)) :=
    PMF.map_comp _ _ _
  have hmf : (p.map fun z => (z.1, z.2.2)).map Prod.fst = p.map Prod.fst := PMF.map_comp _ _ _
  have h := entropy_pair_chain p
  have h1 := entropy_pair_chain (p.map fun z => (z.1, z.2.2))
  have h2 := entropy_pair_chain (p.map fun z => ((z.1, z.2.2), z.2.1))
  rw [hmf] at h1
  rw [he, hm] at h2
  linarith only [conditionalMutualInformation_entropy_identity p, h, h1, h2]

/-- A single supported observation leaves the original two-coordinate law unchanged. -/
theorem conditionalMutualInformation_of_observation_point [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) (y : θ) (hy : p.map Prod.fst y = 1) :
    conditionalMutualInformation p = mutualInformation (p.map Prod.snd) := by
  classical
  have h0 : p.map Prod.fst y ≠ 0 := by rw [hy]; exact one_ne_zero
  have hs := ((p.map Prod.fst).apply_eq_one_iff y).mp hy
  have other (x : θ) (hx : x ≠ y) : p.map Prod.fst x = 0 := by
    exact ((p.map Prod.fst).apply_eq_zero_iff x).mpr (by simpa only [hs, Set.mem_singleton_iff] using hx)
  have hRow : conditionalRow p y h0 = p.map Prod.snd := by
    ext z
    rw [conditionalRow_mass, hy, div_one, snd_mass, Finset.sum_eq_single y]
    · intro x _ hx
      exact le_antisymm ((other x hx) ▸ cell_le_fst p x z) (zero_le _)
    · simp
  rw [conditionalMutualInformation, Finset.sum_eq_single y]
  · rw [dif_pos h0, hRow, hy, ENNReal.toReal_one, one_mul]
  · intro x _ hx
    simp only [dif_neg (not_not_intro (other x hx))]
  · simp

/-- Chain rule with the already observed coordinate first in the original joint law. -/
theorem mutualInformation_chain_conditional [Fintype θ] [Fintype α] [Fintype β]
    (p : PMF (θ × (α × β))) :
    mutualInformation (p.map fun z => (z.2.1, (z.1, z.2.2))) =
      mutualInformation (p.map fun z => (z.2.1, z.1)) + conditionalMutualInformation p := by
  let q := p.map fun z => (z.2.1, (z.1, z.2.2))
  let r := p.map fun z => (z.2.1, z.1)
  have hx : q.map Prod.fst = r.map Prod.fst := by
    simp only [q, r, PMF.map_comp, Function.comp_def]
  have hq : q.map Prod.swap = p.map (fun z => ((z.1, z.2.2), z.2.1)) := PMF.map_comp _ _ _
  have hr : r.map Prod.swap = p.map (fun z => (z.1, z.2.1)) := PMF.map_comp _ _ _
  have h1 := (mutualInformation_conditional_entropy q).1
  have h2 := (mutualInformation_conditional_entropy r).1
  rw [hx, hq] at h1
  rw [hr] at h2
  change mutualInformation q = mutualInformation r + _
  linarith only [h1, h2, conditionalMutualInformation_eq_entropy_sub p]

end

end MathLibrary.InformationTheory
