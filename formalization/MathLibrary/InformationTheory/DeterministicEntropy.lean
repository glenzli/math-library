import MathLibrary.InformationTheory.FiniteEntropy

/-! Zero conditional entropy and equality in entropy under a deterministic map. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α β : Type*}

theorem conditionalEntropy_eq_zero_iff_rows [Fintype α] [Fintype β] (p : PMF (α × β)) :
    conditionalEntropy p = 0 ↔ ∀ a (ha : p.map Prod.fst a ≠ 0), entropy (conditionalRow p a ha) = 0 := by
  classical
  let term : α → ℝ := fun a => if ha : p.map Prod.fst a ≠ 0 then
    (p.map Prod.fst a).toReal * entropy (conditionalRow p a ha) else 0
  have hnonnegative (a : α) : 0 ≤ term a := by
    unfold term
    split
    · exact mul_nonneg ENNReal.toReal_nonneg (entropy_nonneg _)
    · exact le_rfl
  change (∑ a, term a) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnonnegative a)]
  constructor
  · intro h a ha
    have hz := h a (Finset.mem_univ a)
    have hpos := ENNReal.toReal_pos ha ((p.map Prod.fst).apply_ne_top a)
    simp only [term, dif_pos ha, mul_eq_zero] at hz
    exact hz.resolve_left hpos.ne'
  · intro h a _
    by_cases ha : p.map Prod.fst a ≠ 0
    · simp only [term, dif_pos ha, h a ha, mul_zero]
    · simp only [term, dif_neg ha]

private theorem conditionalRow_mem_support [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α)
    (ha : p.map Prod.fst a ≠ 0) (b : β) :
    b ∈ (conditionalRow p a ha).support ↔ (a, b) ∈ p.support := by
  rw [conditionalRow, PMF.mem_support_normalize_iff, PMF.mem_support_iff]

/-- The conditional entropy is zero exactly when a single graph carries all the joint mass. -/
theorem conditionalEntropy_eq_zero_iff_function [Fintype α] [Fintype β] (p : PMF (α × β)) :
    conditionalEntropy p = 0 ↔ ∃ f : α → β, p.toOuterMeasure {ab | ab.2 = f ab.1} = 1 := by
  classical
  rw [conditionalEntropy_eq_zero_iff_rows]
  constructor
  · intro h
    obtain ⟨z, _⟩ := p.support_nonempty
    have point (a : α) (ha : p.map Prod.fst a ≠ 0) : ∃ b, conditionalRow p a ha b = 1 :=
      (entropy_eq_zero_iff _).mp (h a ha)
    let f (a : α) := if ha : p.map Prod.fst a ≠ 0 then Classical.choose (point a ha) else z.2
    refine ⟨f, (p.toOuterMeasure_apply_eq_one_iff _).mpr ?_⟩
    intro ab hab
    have ha : p.map Prod.fst ab.1 ≠ 0 := ne_of_gt
      (((p.apply_pos_iff ab).mpr hab).trans_le (cell_le_fst p ab.1 ab.2))
    have hRow := (conditionalRow_mem_support p ab.1 ha ab.2).mpr hab
    have hs := ((conditionalRow p ab.1 ha).apply_eq_one_iff _).mp (Classical.choose_spec (point ab.1 ha))
    change ab.2 = f ab.1
    simpa only [f, dif_pos ha, hs, Set.mem_singleton_iff] using hRow
  · rintro ⟨f, hf⟩ a ha
    have hWholeGraph := (p.toOuterMeasure_apply_eq_one_iff _).mp hf
    have hSupported : (conditionalRow p a ha).support ⊆ {f a} := fun b hb =>
      Set.mem_singleton_iff.mpr (hWholeGraph ((conditionalRow_mem_support p a ha b).mp hb))
    have hOne := ((conditionalRow p a ha).toOuterMeasure_apply_eq_one_iff _).mpr hSupported
    exact (entropy_eq_zero_iff _).mpr ⟨f a, by simpa only [PMF.toOuterMeasure_apply_singleton] using hOne⟩

/-- A deterministic pushforward cannot increase entropy. Equality means injectivity on support. -/
theorem entropy_map_le_and_eq_iff [Fintype α] [Fintype β] (p : PMF α) (f : α → β) :
    entropy (p.map f) ≤ entropy p ∧
      (entropy (p.map f) = entropy p ↔ Set.InjOn f p.support) := by
  let j := p.map (fun a => (a, f a))
  have hx : j.map Prod.fst = p := by
    simp only [j, PMF.map_comp]
    exact p.map_id
  have hy : j.map Prod.snd = p.map f := PMF.map_comp _ _ _
  have hGraph : j.toOuterMeasure {ab | ab.2 = f ab.1} = 1 := by
    apply (j.toOuterMeasure_apply_eq_one_iff _).mpr
    simp only [j, PMF.support_map]
    rintro _ ⟨a, _, rfl⟩
    rfl
  have hzero := (conditionalEntropy_eq_zero_iff_function j).mpr ⟨f, hGraph⟩
  have hj := entropy_pair_chain j
  rw [hx, hzero, add_zero] at hj
  have hsplit := entropy_pair_chain_swap j
  rw [hy, hj] at hsplit
  have hSwap : (j.map Prod.swap).support = (fun a => (f a, a)) '' p.support := by
    simp only [j, PMF.map_comp, PMF.support_map, Function.comp_def]
    rfl
  constructor
  · linarith only [hsplit, conditionalEntropy_nonneg (j.map Prod.swap)]
  · constructor
    · intro he
      have hzero' : conditionalEntropy (j.map Prod.swap) = 0 := by linarith only [he, hsplit]
      obtain ⟨g, hg⟩ := (conditionalEntropy_eq_zero_iff_function (j.map Prod.swap)).mp hzero'
      have inverse (a : α) (ha : a ∈ p.support) : g (f a) = a := by
        have hm : (f a, a) ∈ (j.map Prod.swap).support := by rw [hSwap]; exact ⟨a, ha, rfl⟩
        exact ((j.map Prod.swap).toOuterMeasure_apply_eq_one_iff _).mp hg hm |>.symm
      intro a ha b hb h
      rw [← inverse a ha, ← inverse b hb, h]
    · intro hf
      obtain ⟨a, _⟩ := p.support_nonempty
      letI : Nonempty α := ⟨a⟩
      let g := Function.invFunOn f p.support
      have hg : (j.map Prod.swap).toOuterMeasure {ba | ba.2 = g ba.1} = 1 := by
        apply ((j.map Prod.swap).toOuterMeasure_apply_eq_one_iff _).mpr
        rw [hSwap]
        rintro _ ⟨x, hx, rfl⟩
        exact (hf.leftInvOn_invFunOn hx).symm
      have hzero' := (conditionalEntropy_eq_zero_iff_function (j.map Prod.swap)).mpr ⟨g, hg⟩
      linarith only [hzero', hsplit]

end

end MathLibrary.InformationTheory
