import MathLibrary.StochasticControl.BeliefAlpha

/-! The attained finite LP margin for deleting one candidate from a lower envelope. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation.Alpha

noncomputable section

variable {S : Type*} [Fintype S]

def rivalGap (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) (b : Distribution S) : ℝ :=
  R.inf' hR fun β => b.mean (β - α)

theorem rivalGap_eq (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) (b : Distribution S) :
    rivalGap R hR α b = lowerEnvelope R hR b.weight - b.mean α := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun β hb => ?_)
  · obtain ⟨β, hb, he⟩ := lowerEnvelope_attained hR b.weight
    rw [he, linearCost_mean, ← Distribution.mean_sub]
    exact Finset.inf'_le _ hb
  · change lowerEnvelope R hR b.weight - b.mean α ≤ b.mean (fun x => β x - α x)
    rw [Distribution.mean_sub]
    exact sub_le_sub_right (lowerEnvelope_le hR b.weight hb) _

theorem rivalGap_continuous (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) :
    Continuous (rivalGap R hR α) :=
  Continuous.finset_inf'_apply hR fun β _ => continuous_mean (β - α)

def feasibleMargin (R : Finset (S → ℝ)) (α : S → ℝ) (d : ℝ) (b : Distribution S) : Prop :=
  ∀ β ∈ R, d ≤ b.mean (β - α)

theorem feasibleMargin_iff (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) (d : ℝ) (b : Distribution S) :
    feasibleMargin R α d b ↔ d ≤ rivalGap R hR α b := (Finset.le_inf'_iff hR (fun β => b.mean (β - α))).symm

theorem rivalGap_pos_iff (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) (b : Distribution S) :
    0 < rivalGap R hR α b ↔ ∀ β ∈ R, b.mean α < b.mean β := by
  constructor
  · intro hp β hb
    exact sub_pos.mp ((Distribution.mean_sub b β α) ▸ hp.trans_le (Finset.inf'_le _ hb))
  · intro hp
    obtain ⟨β, hb, he⟩ := Finset.exists_mem_eq_inf' hR (fun β => b.mean (β - α))
    change 0 < R.inf' hR (fun β => b.mean (β - α))
    rw [he]
    change 0 < b.mean (fun x => β x - α x)
    rw [Distribution.mean_sub]
    exact sub_pos.mpr (hp β hb)

variable [Nonempty S]

private theorem rivalGap_hasMax (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) :
    ∃ b, ∀ q, rivalGap R hR α q ≤ rivalGap R hR α b := by
  let b₀ : Distribution S := Distribution.dirac (Classical.choice inferInstance)
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn ⟨b₀, Set.mem_univ _⟩
    (rivalGap_continuous R hR α).continuousOn
  exact ⟨b, fun q => (isMaxOn_iff.1 hb) q (Set.mem_univ _)⟩

def pruningMargin (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) : ℝ :=
  rivalGap R hR α ((rivalGap_hasMax R hR α).choose)

theorem pruningMargin_gap_max (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) :
    IsGreatest (Set.range (rivalGap R hR α)) (pruningMargin R hR α) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (rivalGap_hasMax R hR α).choose_spec q

/-- Math Workspace anchor: h-2795c38b61469b81

The margin maximizes the slack in the original finite collection of affine inequalities. -/
theorem pruningMargin_lp (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) :
    IsGreatest {d : ℝ | ∃ b, feasibleMargin R α d b} (pruningMargin R hR α) := by
  obtain ⟨⟨b, hb⟩, hm⟩ := pruningMargin_gap_max R hR α
  refine ⟨⟨b, (feasibleMargin_iff R hR α _ b).2 hb.symm.le⟩, ?_⟩
  rintro d ⟨q, hq⟩
  exact ((feasibleMargin_iff R hR α d q).1 hq).trans (hm ⟨q, rfl⟩)

theorem pruningMargin_pos_iff (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) :
    0 < pruningMargin R hR α ↔ ∃ b : Distribution S, ∀ β ∈ R, b.mean α < b.mean β := by
  obtain ⟨⟨b, hb⟩, hm⟩ := pruningMargin_gap_max R hR α
  constructor
  · intro h
    exact ⟨b, (rivalGap_pos_iff R hR α b).1 (hb ▸ h)⟩
  · rintro ⟨q, hq⟩
    exact ((rivalGap_pos_iff R hR α q).2 hq).trans_le (hm ⟨q, rfl⟩)

open Classical in
omit [Nonempty S] in
theorem lowerEnvelope_insert (R : Finset (S → ℝ)) (hR : R.Nonempty) (α b : S → ℝ) :
    lowerEnvelope (insert α R) (Finset.insert_nonempty α R) b =
      min (linearCost α b) (lowerEnvelope R hR b) :=
  Finset.inf'_insert hR _

open Classical in
theorem pruningMargin_nonpos_iff (R : Finset (S → ℝ)) (hR : R.Nonempty) (α : S → ℝ) :
    pruningMargin R hR α ≤ 0 ↔ ∀ b : Distribution S, lowerEnvelope (insert α R) (Finset.insert_nonempty α R) b.weight =
      lowerEnvelope R hR b.weight := by
  obtain ⟨⟨b, hb⟩, hm⟩ := pruningMargin_gap_max R hR α
  constructor
  · intro hh q
    have hq : rivalGap R hR α q ≤ 0 := (hm ⟨q, rfl⟩).trans hh
    rw [rivalGap_eq, sub_nonpos] at hq
    rw [lowerEnvelope_insert R hR, linearCost_mean, min_eq_right hq]
  · intro h
    have he := h b
    rw [lowerEnvelope_insert R hR, linearCost_mean, min_eq_right_iff] at he
    rw [← hb, rivalGap_eq, sub_nonpos]
    exact he

open Classical in
/-- Math Workspace anchor: h-2795c38b61469b81

Erasing one candidate preserves the envelope at every belief exactly when its margin is nonpositive. -/
theorem erase_preserves_iff (Γ : Finset (S → ℝ)) {α : S → ℝ} (hα : α ∈ Γ) (hR : (Γ.erase α).Nonempty) :
    pruningMargin (Γ.erase α) hR α ≤ 0 ↔ ∀ b : Distribution S, lowerEnvelope Γ ⟨α, hα⟩ b.weight =
      lowerEnvelope (Γ.erase α) hR b.weight := by
  simpa only [Finset.insert_erase hα] using pruningMargin_nonpos_iff (Γ.erase α) hR α

open Classical in
theorem positive_margin_witness (Γ : Finset (S → ℝ)) {α : S → ℝ} (hα : α ∈ Γ)
    (hR : (Γ.erase α).Nonempty) (h : 0 < pruningMargin (Γ.erase α) hR α) :
    ∃ b : Distribution S, lowerEnvelope Γ ⟨α, hα⟩ b.weight = b.mean α ∧
      b.mean α < lowerEnvelope (Γ.erase α) hR b.weight := by
  obtain ⟨⟨b, hb⟩, _⟩ := pruningMargin_gap_max (Γ.erase α) hR α
  have hgap : 0 < rivalGap (Γ.erase α) hR α b := hb ▸ h
  rw [rivalGap_eq, sub_pos] at hgap
  refine ⟨b, ?_, hgap⟩
  · have he := lowerEnvelope_insert (Γ.erase α) hR α b.weight
    simpa only [Finset.insert_erase hα, linearCost_mean, min_eq_left hgap.le] using he

omit [Nonempty S] in
theorem indexed_duplicate_removal {I : Type*} [DecidableEq I] (D : Finset I) {i j : I}
    (hj : j ∈ D.erase i) (v : I → S → ℝ) (he : v j = v i) (b : Distribution S) :
    (D.erase i).inf' ⟨j, hj⟩ (fun k => b.mean (v k)) =
      D.inf' ⟨j, Finset.mem_of_mem_erase hj⟩ (fun k => b.mean (v k)) := by
  refine le_antisymm (Finset.le_inf' _ _ fun k hk => ?_) (Finset.le_inf' _ _ fun k hk => ?_)
  · by_cases hi : k = i
    · simpa only [hi, ← he] using (Finset.inf'_le (fun k => b.mean (v k)) hj)
    · exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hi, hk⟩)
  · exact Finset.inf'_le _ (Finset.mem_of_mem_erase hk)

namespace TwoRivals

def left : Bool → ℝ := fun x => if x then 2 else 0

def right : Bool → ℝ := fun x => if x then 0 else 2

open Classical in
def rivals : Finset (Bool → ℝ) := {left, right}

theorem rivals_nonempty : rivals.Nonempty := by
  classical
  exact ⟨left, Finset.mem_insert_self _ _⟩

def midpoint : Distribution Bool := Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)

theorem rival_values (b : Distribution Bool) : b.mean left = 2 * b.weight true ∧
    b.mean right = 2 * (1 - b.weight true) := by
  have hb := b.sum_eq_one
  rw [Fintype.sum_bool] at hb
  constructor <;> simp only [Distribution.mean, Fintype.sum_bool, left, right, if_true, Bool.false_eq_true,
    if_false, mul_zero, zero_add, add_zero] <;> linarith only [hb]

theorem rival_envelope (b : Distribution Bool) : lowerEnvelope rivals rivals_nonempty b.weight =
    min (2 * b.weight true) (2 * (1 - b.weight true)) := by
  classical
  change lowerEnvelope (insert left {right}) _ b.weight = _
  rw [lowerEnvelope_insert {right} (Finset.singleton_nonempty right) left b.weight]
  simp [lowerEnvelope, linearCost_mean, rival_values]

theorem rival_envelope_le_one (b : Distribution Bool) : lowerEnvelope rivals rivals_nonempty b.weight ≤ 1 := by
  rw [rival_envelope]
  by_cases h : b.weight true ≤ 1 / 2
  · exact (min_le_left _ _).trans (by linarith only [h])
  · exact (min_le_right _ _).trans (by linarith only [lt_of_not_ge h])

theorem midpoint_envelope : lowerEnvelope rivals rivals_nonempty midpoint.weight = 1 := by
  rw [rival_envelope]
  norm_num [midpoint, Distribution.bernoulli]

theorem flat_margin (v : ℝ) : pruningMargin rivals rivals_nonempty (fun _ => v) = 1 - v := by
  obtain ⟨⟨b, hb⟩, hmax⟩ := pruningMargin_gap_max rivals rivals_nonempty (fun _ => v)
  refine le_antisymm ?_ ?_
  · rw [← hb, rivalGap_eq, Distribution.mean_const]
    exact sub_le_sub_right (rival_envelope_le_one b) v
  · have h := hmax (show rivalGap rivals rivals_nonempty (fun _ => v) midpoint ∈ _ from ⟨midpoint, rfl⟩)
    rwa [rivalGap_eq, midpoint_envelope, Distribution.mean_const] at h

theorem neither_rival_dominates : ∀ β ∈ rivals, ¬ ∀ x, β x ≤ (6 / 5 : ℝ) := by
  classical
  intro β h
  change β ∈ ({left, right} : Finset (Bool → ℝ)) at h
  rcases Finset.mem_insert.mp h with rfl | h
  · intro hh
    have h := hh true
    norm_num [left] at h
  · obtain rfl := Finset.mem_singleton.mp h
    intro hh
    have h := hh false
    norm_num [right] at h

open Classical in
/-- Math Workspace anchor: h-9191310e2e363a0f

The first flat vector is removable even though neither rival alone dominates it. -/
theorem six_fifths_removable : pruningMargin rivals rivals_nonempty (fun _ => 6 / 5) = -1 / 5 ∧
    (∀ b : Distribution Bool,
      lowerEnvelope (insert (fun _ => 6 / 5) rivals) (Finset.insert_nonempty _ _) b.weight =
        lowerEnvelope rivals rivals_nonempty b.weight) := by
  have h := flat_margin (6 / 5)
  refine ⟨by rw [h]; norm_num, (pruningMargin_nonpos_iff rivals rivals_nonempty (fun _ => 6 / 5)).1 ?_⟩
  rw [h]
  norm_num

theorem four_fifths_strict : pruningMargin rivals rivals_nonempty (fun _ => 4 / 5) = 1 / 5 ∧
    midpoint.mean (fun _ => 4 / 5) < midpoint.mean left ∧ midpoint.mean (fun _ => 4 / 5) < midpoint.mean right := by
  rw [flat_margin, Distribution.mean_const, (rival_values midpoint).1, (rival_values midpoint).2]
  norm_num [midpoint, Distribution.bernoulli]

end TwoRivals

end

end MathLibrary.StochasticControl.PartialObservation.Alpha
