import MathLibrary.Topology.RipsStages.RealIntervals

/-!
# Rank inversion for a finite family of real persistence intervals

The rank of a structure map counts the intervals alive at both ends. For a finite
family, one can choose cutoffs strictly below the desired endpoints without crossing
an endpoint of either family. Successive rank differences then recover finite
multiplicities. A cutoff above all finite deaths recovers the infinite ones.
-/

namespace MathLibrary.Topology.RipsStages

open Finset

variable {ι κ F : Type*}

noncomputable section

private def rank_labels [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ) (r s : ℝ) :
    Finset ι :=
  Finset.univ.filter (fun i => birth i ≤ r ∧ (s : WithTop ℝ) < death i)

private theorem mem_rank_labels [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (r s : ℝ) (i : ι) :
    i ∈ rank_labels birth death r s ↔ birth i ≤ r ∧ (s : WithTop ℝ) < death i := by
  simp [rank_labels]

/-- For increasing thresholds, the rank count is the number of intervals alive at both.

Math Workspace anchor: h-b3df4d068aba9966 -/
def realRankCount [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ) (r s : ℝ) : ℕ :=
  (rank_labels birth death r s).card

/-- The multiplicity of a finite nonempty interval. -/
def realFiniteMultiplicity [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (p q : ℝ) : ℕ :=
  if p < q then (Finset.univ.filter (fun i => birth i = p ∧ death i = (q : WithTop ℝ))).card else 0

theorem realFiniteMultiplicity_eq_zero_of_ge [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    {p q : ℝ} (h : q ≤ p) : realFiniteMultiplicity birth death p q = 0 := by
  simp [realFiniteMultiplicity, h.not_gt]

/-- The multiplicity of the unbounded interval born at the specified endpoint. -/
def realInfiniteMultiplicity [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ) (p : ℝ) :
    ℕ :=
  (Finset.univ.filter (fun i => birth i = p ∧ death i = ⊤)).card

section LinearMaps

variable [Field F]

private abbrev Surviving (birth : ι → ℝ) (death : ι → WithTop ℝ) (r s : ℝ) :=
  {i // birth i ≤ r ∧ (s : WithTop ℝ) < death i}

private def restrict_surviving (birth : ι → ℝ) (death : ι → WithTop ℝ) {r s : ℝ}
    (hrs : r ≤ s) : RealSlice F birth death r →ₗ[F] (Surviving birth death r s → F) where
  toFun v i := v ⟨i.val, i.property.1, (WithTop.coe_le_coe.mpr hrs).trans_lt i.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extend_surviving (birth : ι → ℝ) (death : ι → WithTop ℝ) (r s : ℝ) :
    (Surviving birth death r s → F) →ₗ[F] RealSlice F birth death s where
  toFun v i := if h : birth i.val ≤ r then v ⟨i.val, h, i.property.2⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : birth i.val ≤ r <;> simp [h]
  map_smul' a v := by
    funext i
    by_cases h : birth i.val ≤ r <;> simp [h]

private theorem restrict_surviving_surjective (birth : ι → ℝ) (death : ι → WithTop ℝ)
    {r s : ℝ} (hrs : r ≤ s) : Function.Surjective (restrict_surviving (F := F) birth death hrs) := by
  intro v
  refine ⟨fun i => if h : (s : WithTop ℝ) < death i.val then v ⟨i.val, i.property.1, h⟩ else 0, ?_⟩
  funext i
  simp [restrict_surviving, i.property.2]

private theorem extend_surviving_injective (birth : ι → ℝ) (death : ι → WithTop ℝ)
    {r s : ℝ} (hrs : r ≤ s) : Function.Injective (extend_surviving (F := F) birth death r s) := by
  intro v w h
  funext i
  have equal := congrFun h ⟨i.val, i.property.1.trans hrs, i.property.2⟩
  simpa [extend_surviving, i.property.1] using equal

private theorem real_transition_factor (birth : ι → ℝ) (death : ι → WithTop ℝ) {r s : ℝ}
    (hrs : r ≤ s) : realTransition (F := F) birth death r s =
      (extend_surviving birth death r s).comp (restrict_surviving birth death hrs) := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  by_cases h : birth i.val ≤ r
  · have alive_r : realAlive birth death r i.val :=
      ⟨h, (WithTop.coe_le_coe.mpr hrs).trans_lt i.property.2⟩
    simp [realTransition, restrict_surviving, extend_surviving, h, alive_r]
  · have not_alive_r : ¬realAlive birth death r i.val := fun hi => h hi.1
    simp [realTransition, extend_surviving, h, not_alive_r]

/-- The rank is the number of surviving coordinates for every coefficient field.

Math Workspace anchor: h-b3df4d068aba9966 -/
theorem realTransition_finrank [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (r s : ℝ) (hrs : r ≤ s) :
    Module.finrank F (realTransition (F := F) birth death r s).range =
      realRankCount birth death r s := by
  classical
  rw [real_transition_factor birth death hrs, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (restrict_surviving_surjective (F := F) birth death hrs),
    Submodule.map_top]
  let e := LinearEquiv.ofInjective (extend_surviving (F := F) birth death r s)
    (extend_surviving_injective birth death hrs)
  calc
    _ = Module.finrank F (Surviving birth death r s → F) := e.finrank_eq.symm
    _ = _ := by rw [Module.finrank_pi, Fintype.card_subtype]; rfl

end LinearMaps

private def born_surviving [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ) (p s : ℝ) :
    Finset ι :=
  Finset.univ.filter (fun i => birth i = p ∧ (s : WithTop ℝ) < death i)

private theorem mem_born_surviving [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (p s : ℝ) (i : ι) :
    i ∈ born_surviving birth death p s ↔ birth i = p ∧ (s : WithTop ℝ) < death i := by
  simp [born_surviving]

private theorem born_surviving_count [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    {p₀ p : ℝ} (hpp : p₀ < p) (cut : ∀ i, birth i < p ↔ birth i ≤ p₀) (s : ℝ) :
    (born_surviving birth death p s).card =
      realRankCount birth death p s - realRankCount birth death p₀ s := by
  classical
  have contained : rank_labels birth death p₀ s ⊆ rank_labels birth death p s := by
    intro i hi
    obtain ⟨hb, hd⟩ := (mem_rank_labels birth death p₀ s i).mp hi
    exact (mem_rank_labels birth death p s i).mpr ⟨hb.trans hpp.le, hd⟩
  have hdiff : rank_labels birth death p s \ rank_labels birth death p₀ s =
      born_surviving birth death p s := by
    ext i
    simp only [Finset.mem_sdiff, mem_rank_labels, mem_born_surviving]
    constructor
    · rintro ⟨⟨hb, hd⟩, hn⟩
      refine ⟨le_antisymm hb (le_of_not_gt ?_), hd⟩
      exact fun hlt => hn ⟨(cut i).mp hlt, hd⟩
    · rintro ⟨hb, hd⟩
      rw [hb]
      exact ⟨⟨le_rfl, hd⟩, fun h => hpp.not_ge h.1⟩
  rw [← hdiff, Finset.card_sdiff_of_subset contained]
  rfl

/-- Two finite rank differences distinguish a nonempty interval from other labels.

Math Workspace anchor: h-b3df4d068aba9966 -/
theorem realFiniteMultiplicity_eq_rank_differences [Fintype ι]
    (birth : ι → ℝ) (death : ι → WithTop ℝ) {p₀ p q₀ q : ℝ}
    (hpp : p₀ < p) (hpq : p < q) (hqq : q₀ < q)
    (birth_cut : ∀ i, birth i < p ↔ birth i ≤ p₀)
    (death_cut : ∀ i, death i < (q : WithTop ℝ) ↔ death i ≤ (q₀ : WithTop ℝ)) :
    realFiniteMultiplicity birth death p q =
      (realRankCount birth death p q₀ - realRankCount birth death p₀ q₀) -
        (realRankCount birth death p q - realRankCount birth death p₀ q) := by
  classical
  have hq : (q₀ : WithTop ℝ) < (q : WithTop ℝ) := WithTop.coe_lt_coe.mpr hqq
  have contained : born_surviving birth death p q ⊆ born_surviving birth death p q₀ := by
    intro i hi
    obtain ⟨hb, hd⟩ := (mem_born_surviving birth death p q i).mp hi
    exact (mem_born_surviving birth death p q₀ i).mpr ⟨hb, hq.trans hd⟩
  have hdiff : born_surviving birth death p q₀ \ born_surviving birth death p q =
      Finset.univ.filter (fun i => birth i = p ∧ death i = (q : WithTop ℝ)) := by
    ext i
    simp only [Finset.mem_sdiff, mem_born_surviving, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hb, hd⟩, hn⟩
      refine ⟨hb, le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
      · exact fun h => hn ⟨hb, h⟩
      · exact fun h => hd.not_ge ((death_cut i).mp h)
    · rintro ⟨hb, hd⟩
      rw [hd]
      exact ⟨⟨hb, hq⟩, fun h => lt_irrefl _ h.2⟩
  rw [realFiniteMultiplicity, if_pos hpq, ← hdiff, Finset.card_sdiff_of_subset contained,
    born_surviving_count birth death hpp birth_cut q₀,
    born_surviving_count birth death hpp birth_cut q]

/-- Above all finite deaths, a single rank difference counts the unbounded intervals.

Math Workspace anchor: h-b3df4d068aba9966 -/
theorem realInfiniteMultiplicity_eq_rank_difference [Fintype ι]
    (birth : ι → ℝ) (death : ι → WithTop ℝ) {p₀ p s : ℝ}
    (hpp : p₀ < p) (birth_cut : ∀ i, birth i < p ↔ birth i ≤ p₀)
    (above : ∀ (i : ι) (q : ℝ), death i = (q : WithTop ℝ) → q ≤ s) :
    realInfiniteMultiplicity birth death p =
      realRankCount birth death p s - realRankCount birth death p₀ s := by
  classical
  have remaining (i : ι) : (s : WithTop ℝ) < death i ↔ death i = ⊤ := by
    generalize he : death i = endpoint
    cases endpoint using WithTop.recTopCoe with
    | top => simp
    | coe q => simp [not_lt_of_ge (above i q he)]
  have hset : born_surviving birth death p s =
      Finset.univ.filter (fun i => birth i = p ∧ death i = ⊤) := by
    ext i
    simp only [mem_born_surviving, Finset.mem_filter, Finset.mem_univ, true_and, remaining]
  rw [realInfiniteMultiplicity, ← hset, born_surviving_count birth death hpp birth_cut s]

private def sample_endpoints [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ) : Finset ℝ :=
  Finset.univ.image birth ∪
    (Finset.univ.filter (fun i => death i ≠ ⊤)).image (fun i => (death i).untopD 0)

private theorem birth_in_sample_endpoints [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (i : ι) : birth i ∈ sample_endpoints birth death :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private theorem death_in_sample_endpoints [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (i : ι) {q : ℝ} (he : death i = (q : WithTop ℝ)) : q ∈ sample_endpoints birth death := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩, by simp [he]⟩

private theorem left_sample (ends : Finset ℝ) {a p : ℝ} (hap : a < p) :
    ∃ t : ℝ, a ≤ t ∧ t < p ∧ ∀ x ∈ ends, x < p ↔ x ≤ t := by
  let before := insert a (ends.filter (· < p))
  have ha : a ∈ before := Finset.mem_insert_self _ _
  have hn : before.Nonempty := ⟨a, ha⟩
  have ht : before.max' hn < p := by
    apply (Finset.max'_lt_iff _ _).2
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hap
    · exact (Finset.mem_filter.mp hx).2
  refine ⟨before.max' hn, Finset.le_max' _ _ ha, ht, fun x hx => ?_⟩
  exact ⟨fun h => Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, h⟩)),
    fun h => h.trans_lt ht⟩

private theorem right_sample (ends : Finset ℝ) (p : ℝ) :
    ∃ t : ℝ, p ≤ t ∧ ∀ x ∈ ends, x ≤ t := by
  have hp : p ∈ insert p ends := Finset.mem_insert_self _ _
  exact ⟨(insert p ends).max' ⟨p, hp⟩, Finset.le_max' _ _ hp,
    fun x hx => Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)⟩

private theorem death_cut_of_left_sample (ends : Finset ℝ) {p₀ p : ℝ}
    (cut : ∀ x ∈ ends, x < p ↔ x ≤ p₀) {w : WithTop ℝ}
    (hmem : ∀ x : ℝ, w = (x : WithTop ℝ) → x ∈ ends) :
    w < (p : WithTop ℝ) ↔ w ≤ (p₀ : WithTop ℝ) := by
  generalize he : w = endpoint
  cases endpoint using WithTop.recTopCoe with
  | top => simp
  | coe x => simpa only [WithTop.coe_lt_coe, WithTop.coe_le_coe] using cut x (hmem x he)

/-- The real rank profile of a finite family determines all its nonempty interval
multiplicities, including the unbounded intervals.

Math Workspace anchor: h-b3df4d068aba9966 -/
theorem real_rank_determines_multiplicities [Fintype ι] [Fintype κ]
    (b₁ : ι → ℝ) (d₁ : ι → WithTop ℝ) (b₂ : κ → ℝ) (d₂ : κ → WithTop ℝ)
    (h : ∀ r s : ℝ, r ≤ s → realRankCount b₁ d₁ r s = realRankCount b₂ d₂ r s) :
    (∀ p q : ℝ, realFiniteMultiplicity b₁ d₁ p q = realFiniteMultiplicity b₂ d₂ p q) ∧
      (∀ p : ℝ, realInfiniteMultiplicity b₁ d₁ p = realInfiniteMultiplicity b₂ d₂ p) := by
  let ends := sample_endpoints b₁ d₁ ∪ sample_endpoints b₂ d₂
  have birth₁ (i : ι) : b₁ i ∈ ends := Finset.mem_union_left _ (birth_in_sample_endpoints b₁ d₁ i)
  have birth₂ (i : κ) : b₂ i ∈ ends := Finset.mem_union_right _ (birth_in_sample_endpoints b₂ d₂ i)
  have death₁ (i : ι) (q : ℝ) (he : d₁ i = (q : WithTop ℝ)) : q ∈ ends :=
    Finset.mem_union_left _ (death_in_sample_endpoints b₁ d₁ i he)
  have death₂ (i : κ) (q : ℝ) (he : d₂ i = (q : WithTop ℝ)) : q ∈ ends :=
    Finset.mem_union_right _ (death_in_sample_endpoints b₂ d₂ i he)
  constructor
  · intro p q
    by_cases hpq : p < q
    · obtain ⟨p₀, _, hpp, cut_p⟩ := left_sample ends (sub_lt_self p zero_lt_one)
      obtain ⟨q₀, hpq₀, hqq, cut_q⟩ := left_sample ends hpq
      have birth_cut₁ (i : ι) := cut_p (b₁ i) (birth₁ i)
      have birth_cut₂ (i : κ) := cut_p (b₂ i) (birth₂ i)
      have death_cut₁ (i : ι) := death_cut_of_left_sample ends cut_q (death₁ i)
      have death_cut₂ (i : κ) := death_cut_of_left_sample ends cut_q (death₂ i)
      rw [realFiniteMultiplicity_eq_rank_differences b₁ d₁ hpp hpq hqq birth_cut₁ death_cut₁,
        realFiniteMultiplicity_eq_rank_differences b₂ d₂ hpp hpq hqq birth_cut₂ death_cut₂,
        h p q₀ hpq₀, h p₀ q₀ (hpp.le.trans hpq₀), h p q hpq.le, h p₀ q (hpp.le.trans hpq.le)]
    · rw [realFiniteMultiplicity_eq_zero_of_ge b₁ d₁ (le_of_not_gt hpq),
        realFiniteMultiplicity_eq_zero_of_ge b₂ d₂ (le_of_not_gt hpq)]
  · intro p
    obtain ⟨p₀, _, hpp, cut_p⟩ := left_sample ends (sub_lt_self p zero_lt_one)
    obtain ⟨s, hps, above⟩ := right_sample ends p
    rw [realInfiniteMultiplicity_eq_rank_difference b₁ d₁ hpp
        (fun i => cut_p _ (birth₁ i)) (fun i q he => above q (death₁ i q he)),
      realInfiniteMultiplicity_eq_rank_difference b₂ d₂ hpp
        (fun i => cut_p _ (birth₂ i)) (fun i q he => above q (death₂ i q he)),
      h p s hps, h p₀ s (hpp.le.trans hps)]

end

end MathLibrary.Topology.RipsStages
