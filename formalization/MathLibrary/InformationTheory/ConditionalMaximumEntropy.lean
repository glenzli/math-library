import MathLibrary.InformationTheory.MaximumEntropy

/-! Conditional entropy with constrained rows and a fixed first marginal. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α β : Type*}

/-- Each positive row attains its support constraint bound only at its uniform law. -/
theorem conditionalEntropy_le_and_eq_iff_uniform_rows [Fintype α] [Fintype β] (q : PMF (α × β))
    (allowed : α → Finset β) (hn : ∀ a, q.map Prod.fst a ≠ 0 → (allowed a).Nonempty)
    (hc : ∀ a (ha : q.map Prod.fst a ≠ 0), (conditionalRow q a ha).support ⊆ (allowed a : Set β)) :
    conditionalEntropy q ≤ (∑ a, (q.map Prod.fst a).toReal * Real.logb 2 (allowed a).card) ∧
      (conditionalEntropy q = (∑ a, (q.map Prod.fst a).toReal * Real.logb 2 (allowed a).card) ↔
        ∀ a (ha : q.map Prod.fst a ≠ 0), conditionalRow q a ha = PMF.uniformOfFinset (allowed a) (hn a ha)) := by
  classical
  let term : α → ℝ := fun a => if ha : q.map Prod.fst a ≠ 0 then
    (q.map Prod.fst a).toReal * entropy (conditionalRow q a ha) else 0
  let bound : α → ℝ := fun a => (q.map Prod.fst a).toReal * Real.logb 2 (allowed a).card
  have hle (a : α) : term a ≤ bound a := by
    by_cases ha : q.map Prod.fst a = 0
    · simp only [term, bound, dif_neg (not_not_intro ha), ha, ENNReal.toReal_zero, zero_mul, le_refl]
    · simp only [term, bound, dif_pos ha]
      exact mul_le_mul_of_nonneg_left
        (entropy_le_log_finset_card _ _ (hn a ha) (hc a ha)) ENNReal.toReal_nonneg
  have equal_row (a : α) (ha : q.map Prod.fst a ≠ 0) : term a = bound a ↔
      conditionalRow q a ha = PMF.uniformOfFinset (allowed a) (hn a ha) := by
    have hpos := ENNReal.toReal_pos ha ((q.map Prod.fst).apply_ne_top a)
    simp only [term, bound, dif_pos ha, mul_right_inj' hpos.ne']
    exact entropy_eq_log_finset_card_iff _ _ (hn a ha) (hc a ha)
  change (∑ a, term a) ≤ (∑ a, bound a) ∧ ((∑ a, term a) = (∑ a, bound a) ↔ _)
  refine ⟨Finset.sum_le_sum fun a _ => hle a, ?_⟩
  constructor
  · intro h a ha
    have hsum : (∑ x, (bound x - term x)) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (hle x)).mp
      hsum a (Finset.mem_univ a)
    exact (equal_row a ha).mp (sub_eq_zero.mp hz).symm
  · intro h
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : q.map Prod.fst a = 0
    · simp only [term, bound, dif_neg (not_not_intro ha), ha, ENNReal.toReal_zero, zero_mul]
    · exact (equal_row a ha).mpr (h a ha)

/-- The specified marginal followed by the uniform law on each supported row. -/
def uniformRowJoint (p : PMF α) (allowed : α → Finset β)
    (hn : ∀ a ∈ p.support, (allowed a).Nonempty) : PMF (α × β) :=
  p.bindOnSupport fun a ha => (PMF.uniformOfFinset (allowed a) (hn a ha)).map (Prod.mk a)

private theorem map_row_apply [Fintype β] (r : PMF β) (a : α) (b : β) :
    r.map (Prod.mk a) (a, b) = r b := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem other_row_apply (r : PMF β) (a a' : α) (b : β) (h : a ≠ a') :
    r.map (Prod.mk a') (a, b) = 0 := by
  classical
  have hpair (x : β) : (a, b) ≠ (a', x) := fun he => h (congrArg Prod.fst he)
  simp [hpair]

open scoped Classical in
theorem uniformRowJoint_mass [Fintype α] [Fintype β] (p : PMF α) (allowed : α → Finset β)
    (hn : ∀ a ∈ p.support, (allowed a).Nonempty) (a : α) (b : β) :
    uniformRowJoint p allowed hn (a, b) =
      if ha : p a ≠ 0 then p a * PMF.uniformOfFinset (allowed a) (hn a ha) b else 0 := by
  rw [uniformRowJoint, PMF.bindOnSupport_apply, tsum_fintype, Finset.sum_eq_single a]
  · by_cases ha : p a = 0
    · simp [ha]
    · rw [dif_neg ha, dif_pos ha, map_row_apply]
  · intro x _ hx
    by_cases hz : p x = 0
    · simp [hz]
    · rw [dif_neg hz, other_row_apply _ _ _ _ (Ne.symm hx), mul_zero]
  · simp

theorem uniformRowJoint_fst [Fintype α] [Fintype β] (p : PMF α) (allowed : α → Finset β)
    (hn : ∀ a ∈ p.support, (allowed a).Nonempty) : (uniformRowJoint p allowed hn).map Prod.fst = p := by
  classical
  ext a
  rw [fst_mass]
  simp_rw [uniformRowJoint_mass]
  by_cases ha : p a = 0
  · simp [ha]
  · have htotal : (∑ b, PMF.uniformOfFinset (allowed a) (hn a ha) b) = 1 := by
      simpa only [tsum_fintype] using (PMF.uniformOfFinset (allowed a) (hn a ha)).tsum_coe
    simp only [dif_pos ha, ← Finset.mul_sum, htotal, mul_one]

theorem uniformRowJoint_conditional [Fintype α] [Fintype β] (p : PMF α) (allowed : α → Finset β)
    (hn : ∀ a ∈ p.support, (allowed a).Nonempty) (a : α) (ha : p a ≠ 0) :
    conditionalRow (uniformRowJoint p allowed hn) a (by rwa [uniformRowJoint_fst]) =
      PMF.uniformOfFinset (allowed a) (hn a ha) := by
  classical
  ext b
  rw [conditionalRow_mass, uniformRowJoint_fst, uniformRowJoint_mass, dif_pos ha, mul_comm]
  exact ENNReal.mul_div_cancel_right ha (p.apply_ne_top a)

/-- The upper bound is attained by a joint law with the prescribed marginal and all row constraints. -/
theorem exists_conditionalEntropy_maximizer [Fintype α] [Fintype β] (p : PMF α) (allowed : α → Finset β)
    (hn : ∀ a ∈ p.support, (allowed a).Nonempty) :
    ∃ q : PMF (α × β), q.map Prod.fst = p ∧
      (∀ a (ha : q.map Prod.fst a ≠ 0), (conditionalRow q a ha).support ⊆ (allowed a : Set β)) ∧
      conditionalEntropy q = ∑ a, (p a).toReal * Real.logb 2 (allowed a).card := by
  let q := uniformRowJoint p allowed hn
  have hm : q.map Prod.fst = p := uniformRowJoint_fst p allowed hn
  have hpn (a : α) (ha : q.map Prod.fst a ≠ 0) : p a ≠ 0 := by rwa [hm] at ha
  have hLocal (a : α) (ha : q.map Prod.fst a ≠ 0) : (allowed a).Nonempty := hn a (hpn a ha)
  have hRow (a : α) (ha : q.map Prod.fst a ≠ 0) :
      conditionalRow q a ha = PMF.uniformOfFinset (allowed a) (hLocal a ha) :=
    uniformRowJoint_conditional p allowed hn a (hpn a ha)
  have hSub (a : α) (ha : q.map Prod.fst a ≠ 0) :
      (conditionalRow q a ha).support ⊆ (allowed a : Set β) := by
    rw [hRow a ha, PMF.support_uniformOfFinset]
  refine ⟨q, hm, hSub, ?_⟩
  simpa only [hm] using (conditionalEntropy_le_and_eq_iff_uniform_rows q allowed hLocal hSub).2.mpr hRow

end

end MathLibrary.InformationTheory
