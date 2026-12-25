import MathLibrary.InformationTheory.NaturalRelativeEntropy

/-! The relative-entropy minimizer under a probability-one support constraint. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α : Type*}

local instance (α : Type*) : MeasurableSpace α := ⊤
local instance (α : Type*) : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
local notation "Dₙ[" p ", " q "]" => _root_.InformationTheory.klDiv (PMF.toMeasure p) (PMF.toMeasure q)

private theorem event_mass_le_one (q : PMF α) (A : Set α) : q.toOuterMeasure A ≤ 1 := by
  calc
    _ ≤ q.toOuterMeasure Set.univ := q.toOuterMeasure.mono (Set.subset_univ A)
    _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

/-- A positive event has a supported label, the premise used by Mathlib's conditional PMF. -/
theorem positive_event_iff_filter_supported (q : PMF α) (A : Set α) :
    0 < q.toOuterMeasure A ↔ ∃ a ∈ A, a ∈ q.support := by
  classical
  constructor
  · intro hp
    by_contra hn
    have hd : Disjoint q.support A := Set.disjoint_left.2 fun a hq ha => hn ⟨a, ha, hq⟩
    exact hp.ne' ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 hd)
  · rintro ⟨a, ha, hq⟩
    apply pos_iff_ne_zero.mpr
    intro hz
    exact Set.disjoint_left.mp ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 hz) hq ha

private theorem event_mass_toReal_pos (q : PMF α) (A : Set α) (h : ∃ a ∈ A, a ∈ q.support) :
    0 < (q.toOuterMeasure A).toReal :=
  ENNReal.toReal_pos ((positive_event_iff_filter_supported q A).2 h).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (event_mass_le_one q A))

private theorem event_log_cost_nonneg (q : PMF α) (A : Set α) (h : ∃ a ∈ A, a ∈ q.support) :
    0 ≤ Real.log (1 / (q.toOuterMeasure A).toReal) := by
  apply Real.log_nonneg
  apply (le_div_iff₀ (event_mass_toReal_pos q A h)).2
  simpa only [one_mul, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (event_mass_le_one q A)

private theorem filter_mass_toReal (q : PMF α) (A : Set α) (h : ∃ a ∈ A, a ∈ q.support)
    (a : α) (ha : a ∈ A) : ((q.filter A h) a).toReal = (q a).toReal / (q.toOuterMeasure A).toReal := by
  rw [PMF.filter_apply, Set.indicator_of_mem ha, ← PMF.toOuterMeasure_apply, ← div_eq_mul_inv,
    ENNReal.toReal_div]

/-- Constraining the first law to an event splits the divergence into the cost of conditioning
on the event and the divergence from the conditional reference. Both sides may be infinite. -/
theorem klDiv_nats_filter_decomposition [Fintype α] (p q : PMF α) (A : Set α)
    (h : ∃ a ∈ A, a ∈ q.support) (hp : p.toOuterMeasure A = 1) :
    Dₙ[p, q] = Dₙ[p, q.filter A h] + ENNReal.ofReal (Real.log (1 / (q.toOuterMeasure A).toReal)) := by
  classical
  let r := q.filter A h
  let w := (q.toOuterMeasure A).toReal
  have hA : p.support ⊆ A := (PMF.toOuterMeasure_apply_eq_one_iff _ _).1 hp
  have hs : p.support ⊆ r.support ↔ p.support ⊆ q.support := by
    simp only [r, PMF.support_filter]
    exact ⟨fun hs a ha => (hs ha).2, fun hs a ha => ⟨hA ha, hs ha⟩⟩
  by_cases hsub : p.support ⊆ q.support
  · have hr := hs.2 hsub
    have hf := (klDiv_nats_ne_top_iff_support p q).2 hsub
    have hg := (klDiv_nats_ne_top_iff_support p r).2 hr
    have hw : 0 < w := event_mass_toReal_pos q A h
    have hreal : Dₙ[p, q].toReal = Dₙ[p, r].toReal + Real.log (1 / w) := by
      rw [klDiv_nats_toReal_sum _ _ hsub, klDiv_nats_toReal_sum _ _ hr]
      calc
        _ = ∑ a, (p a).toReal * (Real.log ((p a).toReal / (r a).toReal) + Real.log (1 / w)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : p a = 0
          · simp [ha]
          · have ha' := (p.mem_support_iff _).2 ha
            have hx := ENNReal.toReal_pos ha (p.apply_ne_top a)
            have hy := ENNReal.toReal_pos ((q.mem_support_iff _).1 (hsub ha')) (q.apply_ne_top a)
            have hm : (r a).toReal = (q a).toReal / w := filter_mass_toReal q A h a (hA ha')
            rw [hm, Real.log_div hx.ne' hy.ne', Real.log_div hx.ne' (div_pos hy hw).ne',
              Real.log_div hy.ne' hw.ne', Real.log_div one_ne_zero hw.ne', Real.log_one]
            ring
        _ = _ := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass_toReal p, one_mul]
    calc
      Dₙ[p, q] = ENNReal.ofReal Dₙ[p, q].toReal := (ENNReal.ofReal_toReal hf).symm
      _ = Dₙ[p, r] + ENNReal.ofReal (Real.log (1 / w)) := by
        rw [hreal, ENNReal.ofReal_add ENNReal.toReal_nonneg (event_log_cost_nonneg q A h),
          ENNReal.ofReal_toReal hg]
  · have hq' : Dₙ[p, q] = ∞ := by
      by_contra hn
      exact hsub ((klDiv_nats_ne_top_iff_support p q).1 hn)
    have hr' : Dₙ[p, r] = ∞ := by
      by_contra hn
      exact hsub (hs.1 ((klDiv_nats_ne_top_iff_support p r).1 hn))
    change Dₙ[p, q] = Dₙ[p, r] + _
    simp only [hq', hr', top_add]

/-- The conditional reference is feasible, attains the minimum, and is the unique minimizer. -/
theorem klDiv_nats_filter_minimum [Fintype α] (q : PMF α) (A : Set α)
    (h : ∃ a ∈ A, a ∈ q.support) :
    let r := q.filter A h
    let c := ENNReal.ofReal (Real.log (1 / (q.toOuterMeasure A).toReal))
    r.toOuterMeasure A = 1 ∧ Dₙ[r, q] = c ∧
      ∀ p : PMF α, p.toOuterMeasure A = 1 → c ≤ Dₙ[p, q] ∧ (Dₙ[p, q] = c ↔ p = r) := by
  let r := q.filter A h
  let c := ENNReal.ofReal (Real.log (1 / (q.toOuterMeasure A).toReal))
  have hr : r.toOuterMeasure A = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (by
    intro a ha
    exact ((PMF.mem_support_filter_iff h).1 ha).1)
  have hd : Dₙ[r, r] = 0 := _root_.InformationTheory.klDiv_self _
  refine ⟨hr, ?_, ?_⟩
  · rw [klDiv_nats_filter_decomposition r q A h hr, hd, zero_add]
  · intro p hp
    rw [klDiv_nats_filter_decomposition p q A h hp]
    refine ⟨le_add_of_nonneg_left (zero_le _), ?_⟩
    constructor
    · intro hz
      change Dₙ[p, r] + c = c at hz
      have h0 : Dₙ[p, r] = 0 := by
        apply (ENNReal.add_right_inj (a := c) ENNReal.ofReal_ne_top).1
        calc
          c + Dₙ[p, r] = Dₙ[p, r] + c := add_comm _ _
          _ = c := hz
          _ = c + 0 := (add_zero _).symm
      exact PMF.toMeasure_inj.1 (_root_.InformationTheory.klDiv_eq_zero_iff.1 h0)
    · intro he
      subst p
      rw [hd, zero_add]

/-- In the reversed direction the divergence is finite only when the constraint already has
probability one. Its value then is zero. -/
theorem klDiv_nats_reverse_filter [Fintype α] (q : PMF α) (A : Set α)
    (h : ∃ a ∈ A, a ∈ q.support) :
    Dₙ[q, q.filter A h] = if q.toOuterMeasure A = 1 then 0 else ∞ := by
  classical
  by_cases hA : q.toOuterMeasure A = 1
  · have hsub : q.support ⊆ A := (PMF.toOuterMeasure_apply_eq_one_iff _ _).1 hA
    have hsame : q.filter A h = q := by
      apply PMF.ext
      intro a
      by_cases ha : a ∈ A
      · rw [PMF.filter_apply, Set.indicator_of_mem ha, ← PMF.toOuterMeasure_apply, hA, inv_one, mul_one]
      · rw [PMF.filter_apply_eq_zero_of_notMem h ha]
        exact ((q.apply_eq_zero_iff _).2 fun hq => ha (hsub hq)).symm
    rw [hsame, _root_.InformationTheory.klDiv_self, if_pos hA]
  · rw [if_neg hA]
    by_contra hn
    have hsub := (klDiv_nats_ne_top_iff_support _ _).1 hn
    exact hA ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ ha =>
      ((PMF.mem_support_filter_iff h).1 (hsub ha)).1)

end

end MathLibrary.InformationTheory
