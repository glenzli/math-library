import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Order.WithBot
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Ranks in a finite sum of persistence intervals

The interval coordinates are explicit. The results start from a barcode,
after a filtered chain complex has been decomposed into intervals.
-/

namespace MathLibrary.Topology.Persistence

open scoped BigOperators

variable {ι K : Type*} [Field K]

/-- An interval contributes a copy of the coefficient field at times when
it has started and has not reached its endpoint. -/
def alive (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) (i : ι) : Prop :=
  birth i ≤ t ∧ (t : WithTop ℕ) < death i

abbrev Slice (K : Type*) (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) :=
  {i // alive birth death t i} → K

abbrev Common (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) :=
  {i // alive birth death r i ∧ alive birth death s i}

noncomputable section

/-- Math Workspace anchor: h-183a4218a4c6e261
Preserve coordinates active in both slices, extending by zero at
coordinates absent from the source slice. -/
def transition (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) :
    Slice K birth death r →ₗ[K] Slice K birth death s := by
  classical
  exact
    { toFun := fun v i => if h : alive birth death r i.1 then v ⟨i.1, h⟩ else 0
      map_add' := fun v w => by
        funext i
        by_cases h : alive birth death r i.1 <;> simp [h]
      map_smul' := fun c v => by
        funext i
        by_cases h : alive birth death r i.1 <;> simp [h] }

/-- Math Workspace anchor: h-183a4218a4c6e261
The transition at one time is the identity. -/
@[simp] theorem transition_same (birth : ι → ℕ) (death : ι → WithTop ℕ) (r : ℕ) :
    transition (K := K) birth death r r = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  simp [transition, i.property]

/-- Math Workspace anchor: h-183a4218a4c6e261
The transition maps compose in increasing time order. -/
theorem transition_comp (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s t : ℕ)
    (hrs : r ≤ s) (hst : s ≤ t) :
    (transition (K := K) birth death s t).comp (transition birth death r s) =
      transition birth death r t := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  by_cases hr : alive birth death r i.1
  · have hs : alive birth death s i.1 :=
      ⟨hr.1.trans hrs, lt_of_le_of_lt (by exact_mod_cast hst) i.property.2⟩
    simp [transition, hr, hs]
  · by_cases hs : alive birth death s i.1 <;> simp [transition, hr, hs]

private def restrict_common (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) :
    Slice K birth death r →ₗ[K] (Common birth death r s → K) where
  toFun v i := v ⟨i.1, i.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extend_common (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) :
    (Common birth death r s → K) →ₗ[K] Slice K birth death s := by
  classical
  exact
    { toFun := fun v i => if h : alive birth death r i.1 then v ⟨i.1, h, i.2⟩ else 0
      map_add' := fun v w => by
        funext i
        by_cases h : alive birth death r i.1 <;> simp [h]
      map_smul' := fun c v => by
        funext i
        by_cases h : alive birth death r i.1 <;> simp [h] }

private theorem restrict_common_surjective (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) :
    Function.Surjective (restrict_common (K := K) birth death r s) := by
  classical
  intro v
  refine ⟨fun i => if h : alive birth death s i.1 then v ⟨i.1, i.2, h⟩ else 0, ?_⟩
  funext i
  simp [restrict_common, i.2.2]

private theorem extend_common_injective (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) :
    Function.Injective (extend_common (K := K) birth death r s) := by
  classical
  intro v w h
  funext i
  have hc := congrFun h ⟨i.1, i.2.2⟩
  simpa [extend_common, i.2.1] using hc

private theorem transition_factor (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) :
    transition (K := K) birth death r s =
      (extend_common birth death r s).comp (restrict_common birth death r s) := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  by_cases h : alive birth death r i.1 <;> simp [transition, extend_common, restrict_common, h]

/-- Math Workspace anchor: h-183a4218a4c6e261
The image has one independent coordinate for each interval that
contains both ends of the transition. -/
theorem transition_finrank [Fintype ι] (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ)
    (hrs : r ≤ s) :
    Module.finrank K (transition (K := K) birth death r s).range =
      Nat.card {i // birth i ≤ r ∧ (s : WithTop ℕ) < death i} := by
  classical
  rw [transition_factor, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (restrict_common_surjective (K := K) birth death r s),
    Submodule.map_top]
  let e := LinearEquiv.ofInjective (extend_common (K := K) birth death r s)
    (extend_common_injective birth death r s)
  calc
    _ = Module.finrank K (Common birth death r s → K) := e.finrank_eq.symm
    _ = Nat.card (Common birth death r s) := by
      rw [Module.finrank_pi, Nat.card_eq_fintype_card]
    _ = _ := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      constructor
      · exact fun h => ⟨h.1.1, h.2.2⟩
      · intro h
        have hle : (r : WithTop ℕ) ≤ (s : WithTop ℕ) := by exact_mod_cast hrs
        exact ⟨⟨h.1, lt_of_le_of_lt hle h.2⟩, ⟨h.1.trans hrs, h.2⟩⟩

/-- The interval rank count considered over the integers so successive
differences have their usual signed meaning. -/
def rank_count [Fintype ι] (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) : ℤ :=
  ∑ i, if birth i ≤ r ∧ (s : WithTop ℕ) < death i then 1 else 0

/-- Math Workspace anchor: h-183a4218a4c6e261
Express the rank as an integer-valued sum of interval indicators. -/
theorem transition_rank_count [Fintype ι] (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ)
    (hrs : r ≤ s) :
    (Module.finrank K (transition (K := K) birth death r s).range : ℤ) =
      rank_count birth death r s := by
  classical
  rw [transition_finrank birth death r s hrs, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [rank_count]

private theorem birth_indicator_difference (b r : ℕ) (hr : 0 < r) :
    (if b ≤ r then (1 : ℤ) else 0) - (if b ≤ r - 1 then (1 : ℤ) else 0) =
      if b = r then 1 else 0 := by
  split <;> split <;> split <;> omega

private theorem death_indicator_difference (d : WithTop ℕ) (s : ℕ) (hs : 0 < s) :
    (if ((s - 1 : ℕ) : WithTop ℕ) < d then (1 : ℤ) else 0) -
      (if (s : WithTop ℕ) < d then (1 : ℤ) else 0) =
        if d = (s : WithTop ℕ) then 1 else 0 := by
  cases d using WithTop.recTopCoe with
  | top => simp
  | coe d =>
    change (if WithTop.some (s - 1) < WithTop.some d then (1 : ℤ) else 0) -
        (if WithTop.some s < WithTop.some d then (1 : ℤ) else 0) =
          if WithTop.some d = WithTop.some s then 1 else 0
    have h1 : WithTop.some (s - 1) < WithTop.some d ↔ s - 1 < d := WithTop.coe_lt_coe
    have h2 : WithTop.some s < WithTop.some d ↔ s < d := WithTop.coe_lt_coe
    have h3 : WithTop.some d = WithTop.some s ↔ d = s := WithTop.coe_inj
    simp only [h1, h2, h3]
    split <;> split <;> split <;> omega

private theorem indicator_pair (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℤ) else 0) =
      (if P then (1 : ℤ) else 0) * (if Q then (1 : ℤ) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- The number of copies of the interval with the given finite endpoints. -/
def finite_multiplicity [Fintype ι] (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) : ℤ :=
  ∑ i, if birth i = r ∧ death i = (s : WithTop ℕ) then 1 else 0

/-- The number of unbounded intervals born at the given time. -/
def infinite_multiplicity [Fintype ι] (birth : ι → ℕ) (death : ι → WithTop ℕ) (r : ℕ) : ℤ :=
  ∑ i, if birth i = r ∧ death i = ⊤ then 1 else 0

/-- Math Workspace anchor: h-1fd817ed65511bda
Two successive rank differences select precisely the intervals
born at the first time and dying at the second time. -/
theorem finite_interval_count [Fintype ι] (birth : ι → ℕ) (death : ι → WithTop ℕ)
    (r s : ℕ) (hr : 0 < r) (hrs : r < s) :
    rank_count birth death r (s - 1) -
          rank_count birth death (r - 1) (s - 1) -
          rank_count birth death r s +
          rank_count birth death (r - 1) s = finite_multiplicity birth death r s := by
  classical
  simp only [rank_count, finite_multiplicity, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [indicator_pair]
  let born : ℕ → ℤ := fun t => if birth i ≤ t then 1 else 0
  let lives : ℕ → ℤ := fun t => if (t : WithTop ℕ) < death i then 1 else 0
  calc
    _ = (born r - born (r - 1)) * (lives (s - 1) - lives s) := by
      dsimp only [born, lives]
      ring
    _ = _ := by
      dsimp only [born, lives]
      rw [birth_indicator_difference _ _ hr, death_indicator_difference _ _ (by omega)]

/-- Math Workspace anchor: h-1fd817ed65511bda
At the last threshold, all finite intervals have died; one birth
difference therefore counts exactly the unbounded intervals. -/
theorem infinite_interval_count [Fintype ι] (birth : ι → ℕ) (death : ι → WithTop ℕ)
    (r last : ℕ) (hr : 0 < r) (hend : ∀ i, death i ≠ ⊤ → death i ≤ (last : WithTop ℕ)) :
    rank_count birth death r last - rank_count birth death (r - 1) last =
      infinite_multiplicity birth death r := by
  classical
  simp only [rank_count, infinite_multiplicity, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : death i = ⊤
  · simpa [hi] using birth_indicator_difference (birth i) r hr
  · have hlast : ¬ (last : WithTop ℕ) < death i := not_lt_of_ge (hend i hi)
    simp [hi, hlast]

/-- Math Workspace anchor: h-1fd817ed65511bda
The sampled ranks determine the nonempty interval multiplicities for births
after the initial slice, provided finite deaths lie within the sample. -/
theorem rank_profile_determines_multiplicities {κ : Type*} [Fintype ι] [Fintype κ]
    (birth : ι → ℕ) (death : ι → WithTop ℕ) (birth' : κ → ℕ) (death' : κ → WithTop ℕ)
    (last : ℕ) (hend : ∀ i, death i ≠ ⊤ → death i ≤ (last : WithTop ℕ))
    (hend' : ∀ i, death' i ≠ ⊤ → death' i ≤ (last : WithTop ℕ))
    (agree : ∀ r s, r ≤ s → s ≤ last → rank_count birth death r s = rank_count birth' death' r s) :
    (∀ r s, 0 < r → r < s → s ≤ last →
      finite_multiplicity birth death r s = finite_multiplicity birth' death' r s) ∧
      (∀ r, 0 < r → r ≤ last →
        infinite_multiplicity birth death r = infinite_multiplicity birth' death' r) := by
  constructor
  · intro r s hr hrs hs
    rw [← finite_interval_count birth death r s hr hrs,
      ← finite_interval_count birth' death' r s hr hrs,
      agree r (s - 1) (by omega) (by omega),
      agree (r - 1) (s - 1) (by omega) (by omega),
      agree r s (by omega) hs, agree (r - 1) s (by omega) hs]
  · intro r hr hl
    rw [← infinite_interval_count birth death r last hr hend,
      ← infinite_interval_count birth' death' r last hr hend',
      agree r last hl le_rfl, agree (r - 1) last (by omega) le_rfl]

/-- The example uses indices shifted by one, so zero is the empty initial
slice. These births correspond to the grades zero, one, and one. -/
def example_birth : Fin 3 → ℕ := ![1, 2, 2]

/-- The first two deaths correspond to grades two and three. -/
def example_death : Fin 3 → WithTop ℕ := ![3, 4, ⊤]

/-- Math Workspace anchor: h-1a43d23b23bc1de8
The three sample intervals give the ten ranks in the supplied table. -/
theorem example_rank_profile :
    rank_count example_birth example_death 1 1 = 1 ∧
    rank_count example_birth example_death 1 2 = 1 ∧
    rank_count example_birth example_death 1 3 = 0 ∧
    rank_count example_birth example_death 1 4 = 0 ∧
    rank_count example_birth example_death 2 2 = 3 ∧
    rank_count example_birth example_death 2 3 = 2 ∧
    rank_count example_birth example_death 2 4 = 1 ∧
    rank_count example_birth example_death 3 3 = 2 ∧
    rank_count example_birth example_death 3 4 = 1 ∧
    rank_count example_birth example_death 4 4 = 1 := by
  decide

/-- Math Workspace anchor: h-1a43d23b23bc1de8
The initial slice before all four sample grades is empty. -/
theorem example_rank_initial (s : ℕ) : rank_count example_birth example_death 0 s = 0 := by
  have hb : ∀ i, ¬example_birth i ≤ 0 := by decide
  simp [rank_count, hb]

/-- Math Workspace anchor: h-1a43d23b23bc1de8
Every finite endpoint of the sample occurs by the final sample grade. -/
theorem example_finite_death_bound : ∀ i, example_death i ≠ ⊤ →
    example_death i ≤ (4 : WithTop ℕ) := by
  decide

/-- Math Workspace anchor: h-1a43d23b23bc1de8
Rank differences recover each of the three listed intervals with multiplicity one. -/
theorem example_multiplicities :
    finite_multiplicity example_birth example_death 1 3 = 1 ∧
      finite_multiplicity example_birth example_death 2 4 = 1 ∧
      infinite_multiplicity example_birth example_death 2 = 1 := by
  rw [← finite_interval_count example_birth example_death 1 3 (by decide) (by decide),
    ← finite_interval_count example_birth example_death 2 4 (by decide) (by decide),
    ← infinite_interval_count example_birth example_death 2 4 (by decide) example_finite_death_bound]
  decide

end

end MathLibrary.Topology.Persistence
