import MathLibrary.Combinatorics.IntervalOrders.Characterization.FiniteIntervals
import MathLibrary.Combinatorics.ChainDecompositions.Dilworth.WidthPartitions
import Mathlib.Data.Fintype.Option

/-!
# Maximum interval overlap and greedy chain partitioning

A finite antichain of closed intervals has a common point. To append an
interval, scan in order of left endpoints and use a chain whose last right
endpoint is strictly before the new left endpoint.
-/

namespace MathLibrary.Combinatorics.ChainDecompositions.IntervalGreedy

open MathLibrary.Combinatorics.IntervalOrders (IntervalModel)
open scoped Classical

universe u

variable {P : Type u} [PartialOrder P] [Fintype P]
variable (model : IntervalModel P)

/-- The actual intervals in the family containing the given real number. -/
noncomputable def covering (t : ℝ) : Finset P :=
  Finset.univ.filter (fun x => model.left x ≤ t ∧ t ≤ model.right x)

theorem mem_covering {x : P} {t : ℝ} :
    x ∈ covering model t ↔ model.left x ≤ t ∧ t ≤ model.right x := by
  simp [covering]

/-- Intervals sharing a point are an antichain, including contact at a closed endpoint. -/
theorem covering_antichain (t : ℝ) : IsAntichain (· ≤ ·) (covering model t : Set P) := by
  intro a ha b hb different h
  have hbefore := (model.lt_iff a b).1 (lt_of_le_of_ne h different)
  exact hbefore.not_ge (((mem_covering model).1 hb).1.trans ((mem_covering model).1 ha).2)

/-- Any finite antichain of intervals has a common point, namely its largest left endpoint
when the antichain is nonempty. -/
theorem antichain_has_common_point {A : Finset P} (anti : IsAntichain (· ≤ ·) (A : Set P)) :
    ∃ t : ℝ, A ⊆ covering model t := by
  rcases A.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨0, by simp [empty]⟩
  obtain ⟨x, hx, leftMax⟩ := A.exists_max_image model.left nonempty
  refine ⟨model.left x, fun y hy => (mem_covering model).2 ⟨leftMax y hy, ?_⟩⟩
  by_contra forbidden
  have hyx := (model.lt_iff y x).2 (lt_of_not_ge forbidden)
  exact anti hy hx hyx.ne hyx.le

/-- The maximum overlap count exists and is the width. -/
theorem width_is_maximum_overlap :
    IsGreatest (Set.range fun t : ℝ => (covering model t).card) (Dilworth.width (Finset.univ : Finset P)) := by
  have bound (t : ℝ) : (covering model t).card ≤ Dilworth.width (Finset.univ : Finset P) :=
    Dilworth.card_antichain_le_width (Finset.subset_univ _) (covering_antichain model t)
  obtain ⟨A, _, anti, hsize⟩ := Dilworth.exists_width_antichain (Finset.univ : Finset P)
  obtain ⟨t, overlap⟩ := antichain_has_common_point model anti
  exact ⟨⟨t, (bound t).antisymm (hsize ▸ Finset.card_le_card overlap)⟩,
    fun _ ⟨x, hx⟩ => hx ▸ bound x⟩

/-- An available label has no earlier interval still covering the new left endpoint. -/
def Available {S : Finset P} {d : ℕ} (label : S → Fin d) (x : P) (i : Fin d) : Prop :=
  ∀ y : S, label y = i → model.right y.val < model.left x

omit [Fintype P] in
/-- In a nonempty chain, availability can be checked at its last right endpoint. -/
theorem available_iff_tail {S : Finset P} {d : ℕ} (label : S → Fin d) {x : P} {i : Fin d}
    (tail : S) (same : label tail = i)
    (rightMax : ∀ y : S, label y = i → model.right y.val ≤ model.right tail.val) :
    Available model label x i ↔ model.right tail.val < model.left x :=
  ⟨fun h => h tail same, fun h y hy => (rightMax y hy).trans_lt h⟩

omit [Fintype P] in
/-- An occupied label has a point of largest right endpoint in its finite fiber. -/
theorem exists_tail {S : Finset P} {d : ℕ} (label : S → Fin d) {i : Fin d}
    (occupied : ∃ y : S, label y = i) :
    ∃ tail : S, label tail = i ∧ ∀ y : S, label y = i → model.right y.val ≤ model.right tail.val := by
  classical
  let fiber := Finset.univ.filter (fun y : S => label y = i)
  obtain ⟨y, hy⟩ := occupied
  have nonempty : fiber.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  obtain ⟨tail, htail, largest⟩ := fiber.exists_max_image (fun y => model.right y.val) nonempty
  exact ⟨tail, (Finset.mem_filter.mp htail).2, fun y hy =>
    largest y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩

omit [Fintype P] in
/-- An interval meeting the new left endpoint blocks its label. -/
theorem touching_blocks_label {S : Finset P} {d : ℕ} (label : S → Fin d) {x : P}
    (old : S) (touch : model.right old.val = model.left x) : ¬ Available model label x (label old) :=
  fun h => (h old rfl).ne touch

/-- If every label were blocked, one interval from each old label and the new interval
would all meet at the new left endpoint. -/
theorem exists_available {S : Finset P} {d : ℕ} (label : S → Fin d) {x : P} (outside : x ∉ S)
    (oldFirst : ∀ y ∈ S, model.left y ≤ model.left x)
    (bound : (covering model (model.left x)).card ≤ d) : ∃ i, Available model label x i := by
  classical
  by_contra failure
  have blocked (i : Fin d) : ∃ y : S, label y = i ∧ model.left x ≤ model.right y.val := by
    have notAvailable : ¬ Available model label x i := fun h => failure ⟨i, h⟩
    obtain ⟨y, stops⟩ := not_forall.mp notAvailable
    have ⟨used, stillPresent⟩ := Classical.not_imp.mp stops
    exact ⟨y, used, le_of_not_gt stillPresent⟩
  let choose (i : Fin d) := Classical.choose (blocked i)
  have chooseLabel (i : Fin d) : label (choose i) = i := (Classical.choose_spec (blocked i)).1
  have chooseCovers (i : Fin d) : (choose i).val ∈ covering model (model.left x) :=
    (mem_covering model).2 ⟨oldFirst _ (choose i).property, (Classical.choose_spec (blocked i)).2⟩
  let encode : Option (Fin d) → covering model (model.left x)
    | none => ⟨x, (mem_covering model).2 ⟨le_rfl, model.valid x⟩⟩
    | some i => ⟨(choose i).val, chooseCovers i⟩
  have injective : Function.Injective encode := by
    intro i j same
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have equal : x = (choose j).val := congrArg Subtype.val same
        exact (outside (equal.symm ▸ (choose j).property)).elim
    | some i =>
      cases j with
      | none =>
        have equal : (choose i).val = x := congrArg Subtype.val same
        exact (outside (equal ▸ (choose i).property)).elim
      | some j =>
        have equal := congrArg (fun a : covering model (model.left x) => a.val) same
        change (choose i).val = (choose j).val at equal
        exact congrArg some ((chooseLabel i).symm.trans ((congrArg label (Subtype.ext equal)).trans (chooseLabel j)))
  have tooMany : d + 1 ≤ (covering model (model.left x)).card := by
    simpa only [Fintype.card_option, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective encode injective
  omega

/-- Use an occupied available label whenever possible, and open a new chain only otherwise. -/
theorem exists_preferred_available {S : Finset P} {d : ℕ} (label : S → Fin d) {x : P}
    (outside : x ∉ S) (oldFirst : ∀ y ∈ S, model.left y ≤ model.left x)
    (bound : (covering model (model.left x)).card ≤ d) :
    ∃ i, Available model label x i ∧
      ((∃ j, Available model label x j ∧ ∃ y : S, label y = j) → ∃ y : S, label y = i) := by
  classical
  by_cases existing : ∃ j, Available model label x j ∧ ∃ y : S, label y = j
  · obtain ⟨i, free, occupied⟩ := existing
    exact ⟨i, free, fun _ => occupied⟩
  · obtain ⟨i, free⟩ := exists_available model label outside oldFirst bound
    exact ⟨i, free, fun h => (existing h).elim⟩

/-- A labeling is valid when every fiber is a chain. -/
def ChainLabels {S : Finset P} {d : ℕ} (label : S → Fin d) : Prop :=
  ∀ {x y : S}, label x = label y → x.val ≤ y.val ∨ y.val ≤ x.val

omit [Fintype P] in
private theorem extend_labels {S : Finset P} {d : ℕ} {label : S → Fin d}
    (valid : ChainLabels label) (x : P) {i : Fin d} (free : Available model label x i) :
    ∃ longer : ↥(insert x S) → Fin d, ChainLabels longer := by
  classical
  let longer (p : ↥(insert x S)) :=
    if equal : p.val = x then i
    else label ⟨p.val, (Finset.mem_insert.mp p.property).resolve_left equal⟩
  refine ⟨longer, ?_⟩
  intro a b same
  by_cases aNew : a.val = x <;> by_cases bNew : b.val = x
  · exact Or.inl (aNew.trans bNew.symm).le
  · let old : S := ⟨b.val, (Finset.mem_insert.mp b.property).resolve_left bNew⟩
    have agrees : label old = i := by simpa [longer, old, aNew, bNew] using same.symm
    exact Or.inr (aNew.symm ▸ ((model.lt_iff old.val x).2 (free old agrees)).le)
  · let old : S := ⟨a.val, (Finset.mem_insert.mp a.property).resolve_left aNew⟩
    have agrees : label old = i := by simpa [longer, old, aNew, bNew] using same
    exact Or.inl (bNew.symm ▸ ((model.lt_iff old.val x).2 (free old agrees)).le)
  · let oldA : S := ⟨a.val, (Finset.mem_insert.mp a.property).resolve_left aNew⟩
    let oldB : S := ⟨b.val, (Finset.mem_insert.mp b.property).resolve_left bNew⟩
    have agrees : label oldA = label oldB := by simpa [longer, oldA, oldB, aNew, bNew] using same
    exact valid agrees

/-- Color the actual points of the finite set by processing left endpoints in increasing order,
preserving each earlier assignment at each greedy extension. -/
theorem exists_greedy_labels {d : ℕ} (bound : ∀ t : ℝ, (covering model t).card ≤ d) (S : Finset P) :
    ∃ label : S → Fin d, ChainLabels label := by
  classical
  refine Finset.strongInductionOn S ?_
  intro U earlier
  rcases U.eq_empty_or_nonempty with empty | nonempty
  · subst U
    exact ⟨fun p => (Finset.notMem_empty p.val p.property).elim,
      fun {p _} _ => (Finset.notMem_empty p.val p.property).elim⟩
  obtain ⟨x, hx, last⟩ := U.exists_max_image model.left nonempty
  obtain ⟨label, valid⟩ := earlier (U.erase x) (Finset.erase_ssubset hx)
  have previous : ∀ y ∈ U.erase x, model.left y ≤ model.left x :=
    fun y hy => last y (Finset.mem_of_mem_erase hy)
  obtain ⟨i, free, _⟩ := exists_preferred_available model label (Finset.notMem_erase x U) previous (bound _)
  obtain ⟨longer, chain⟩ := extend_labels model valid x free
  let embed (z : U) : ↥(insert x (U.erase x)) := ⟨z.val, by
    by_cases same : z.val = x
    · exact Finset.mem_insert.mpr (Or.inl same)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨same, z.property⟩))⟩
  exact ⟨fun z => longer (embed z), fun h => chain h⟩

/-- The greedy fit with width many available labels uses every label. A maximum antichain
has that many points, and its points must all receive different labels. -/
theorem interval_greedy_partition (model : IntervalModel P) :
    Nonempty (Dilworth.ChainPartition (Finset.univ : Finset P) (Dilworth.width (Finset.univ : Finset P))) := by
  classical
  let all := (Finset.univ : Finset P)
  let width := Dilworth.width all
  have overlapBound (t : ℝ) : (covering model t).card ≤ width :=
    (width_is_maximum_overlap model).2 ⟨t, rfl⟩
  obtain ⟨label, valid⟩ := exists_greedy_labels model overlapBound all
  obtain ⟨A, included, anti, count⟩ := Dilworth.exists_width_antichain all
  let seen (x : A) := label ⟨x.val, included x.property⟩
  have inj : Function.Injective seen := by
    intro x y same
    apply Subtype.ext
    by_contra different
    exact (valid same).elim (anti x.property y.property different) (anti y.property x.property (Ne.symm different))
  have full : Function.Surjective seen :=
    ((Fintype.bijective_iff_injective_and_card seen).2 ⟨inj, by simpa only [Fintype.card_fin, Fintype.card_coe] using count⟩).2
  exact ⟨⟨label, valid, fun i => let ⟨x, seenI⟩ := full i; ⟨⟨x.val, included x.property⟩, seenI⟩⟩⟩

end MathLibrary.Combinatorics.ChainDecompositions.IntervalGreedy
