import MathLibrary.NetworkFlow.MinimumCutLattice
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! # Undirected cuts with real capacities -/

set_option autoImplicit false
set_option warningAsError true

open Finset
open scoped BigOperators

namespace MathLibrary.Combinatorics.WeightedCuts

/-- A finite undirected capacitated graph can be specified by its symmetric
capacity function. A missing edge has capacity zero. -/
structure Capacity (V : Type*) where
  weight : V → V → ℝ
  symm : ∀ u v, weight u v = weight v u
  nonneg : ∀ u v, 0 ≤ weight u v
  diagonal : ∀ u, weight u u = 0

namespace Capacity

variable {V : Type*} (c : Capacity V)

def between (A B : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ B, c.weight u v

theorem between_comm (A B : Finset V) : c.between A B = c.between B A := by
  unfold between
  rw [Finset.sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => c.symm u v

theorem between_nonneg (A B : Finset V) : 0 ≤ c.between A B :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => c.nonneg u v

theorem between_eq_zero_iff (A B : Finset V) :
    c.between A B = 0 ↔ ∀ u ∈ A, ∀ v ∈ B, c.weight u v = 0 := by
  unfold between
  rw [sum_eq_zero_iff_of_nonneg (fun u _ => sum_nonneg fun v _ => c.nonneg u v)]
  exact forall₂_congr fun u _ => sum_eq_zero_iff_of_nonneg (fun v _ => c.nonneg u v)

variable [Fintype V] [DecidableEq V]

/-- The outgoing sum counts each undirected edge crossing the cut once. -/
def cut (S : Finset V) : ℝ :=
  c.between S Sᶜ

theorem cut_compl (S : Finset V) : c.cut Sᶜ = c.cut S := by
  change c.between Sᶜ (Sᶜ)ᶜ = c.between S Sᶜ
  rw [compl_compl, c.between_comm Sᶜ S]

theorem weight_le_cut {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    c.weight u v ≤ c.cut S := by
  have hv' : c.weight u v ≤ ∑ w ∈ Sᶜ, c.weight u w :=
    single_le_sum (fun w _ => c.nonneg u w) (mem_compl.mpr hv)
  exact hv'.trans (single_le_sum (fun w _ => sum_nonneg fun x _ => c.nonneg w x) hu)

private def pair_network (V : Type*) : NetworkFlow.Network V (V × V) :=
  ⟨Prod.fst, Prod.snd⟩

private theorem sum_univ_ite_mem (A : Finset V) (f : V → ℝ) :
    ∑ u, (if u ∈ A then f u else 0) = ∑ u ∈ A, f u := by
  rw [← sum_filter, filter_univ_mem]

private theorem directed_between_eq (A B : Finset V) :
    (pair_network V).capacity_between (fun e => c.weight e.1 e.2) A B = c.between A B := by
  simp only [NetworkFlow.Network.capacity_between, sum_filter, pair_network, Fintype.sum_prod_type,
    between]
  calc
    _ = ∑ u, if u ∈ A then ∑ v, (if v ∈ B then c.weight u v else 0) else 0 := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ A <;> simp [hu]
    _ = _ := by simp_rw [sum_univ_ite_mem]

private theorem directed_cut_eq (S : Finset V) :
    (pair_network V).cut_capacity (fun e => c.weight e.1 e.2) S = c.cut S := by
  rw [cut, ← c.directed_between_eq]
  simp only [NetworkFlow.Network.cut_capacity, NetworkFlow.Network.leaving,
    NetworkFlow.Network.capacity_between, Finset.mem_compl]

/-- The exact correction term is twice the capacity between the disagreement blocks.

Math Workspace anchor: h-11c3c3485c8b29fe -/
theorem cut_inter_union_identity (X Y : Finset V) :
    c.cut X + c.cut Y - c.cut (X ∩ Y) - c.cut (X ∪ Y) =
      2 * c.between (X \ Y) (Y \ X) := by
  have h := (pair_network V).cut_capacity_uncrossing_identity (fun e => c.weight e.1 e.2) X Y
  simp only [c.directed_cut_eq, c.directed_between_eq] at h
  rw [h, c.between_comm (Y \ X) (X \ Y), two_mul]

/-- Math Workspace anchor: h-11c3c3485c8b29fe -/
theorem cut_submodular (X Y : Finset V) :
    c.cut (X ∩ Y) + c.cut (X ∪ Y) ≤ c.cut X + c.cut Y := by
  have h := c.cut_inter_union_identity X Y
  have hnonneg := c.between_nonneg (X \ Y) (Y \ X)
  linarith

/-- Math Workspace anchor: h-11c3c3485c8b29fe -/
theorem cut_submodular_eq_iff (X Y : Finset V) :
    c.cut X + c.cut Y = c.cut (X ∩ Y) + c.cut (X ∪ Y) ↔
      ∀ u ∈ X \ Y, ∀ v ∈ Y \ X, c.weight u v = 0 := by
  rw [← c.between_eq_zero_iff]
  have h := c.cut_inter_union_identity X Y
  constructor <;> intro heq <;> linarith

/-- The two differences give the complementary cut inequality and its exact correction.

Math Workspace anchor: h-c0588b9ec9f1bd66 -/
theorem cut_differences_identity (X Y : Finset V) :
    c.cut X + c.cut Y - c.cut (X \ Y) - c.cut (Y \ X) =
      2 * c.between (X ∩ Y) (X ∪ Y)ᶜ := by
  have hunion : X ∪ Yᶜ = (Y \ X)ᶜ := by
    ext v
    by_cases hv : v ∈ Y <;> simp [hv]
  have hdiff : Yᶜ \ X = (X ∪ Y)ᶜ := by
    ext v
    simp [and_comm]
  have h := c.cut_inter_union_identity X Yᶜ
  rw [← sdiff_eq_inter_compl X Y, hunion, hdiff, c.cut_compl Y,
    c.cut_compl (Y \ X), sdiff_eq_inter_compl X Yᶜ, compl_compl] at h
  exact h

/-- Math Workspace anchor: h-c0588b9ec9f1bd66 -/
theorem cut_differences_le (X Y : Finset V) :
    c.cut (X \ Y) + c.cut (Y \ X) ≤ c.cut X + c.cut Y := by
  have h := c.cut_differences_identity X Y
  have hnonneg := c.between_nonneg (X ∩ Y) (X ∪ Y)ᶜ
  linarith

private noncomputable def cut_values (s t : V) : Finset ℝ := by
  classical
  exact (univ.powerset.filter fun X : Finset V => s ∈ X ∧ t ∉ X).image c.cut

private theorem mem_cut_values {s t : V} {a : ℝ} :
    a ∈ c.cut_values s t ↔ ∃ X : Finset V, s ∈ X ∧ t ∉ X ∧ c.cut X = a := by
  classical
  simp [cut_values, and_assoc]

private theorem cut_values_nonempty {s t : V} (hst : s ≠ t) : (c.cut_values s t).Nonempty := by
  refine ⟨c.cut {s}, c.mem_cut_values.mpr ⟨{s}, by simp, ?_, rfl⟩⟩
  simpa using Ne.symm hst

/-- The attained minimum of all oriented cut values for distinct endpoints. -/
noncomputable def min_cut {s t : V} (hst : s ≠ t) : ℝ :=
  (c.cut_values s t).min' (c.cut_values_nonempty hst)

theorem min_cut_exists {s t : V} (hst : s ≠ t) :
    ∃ X : Finset V, s ∈ X ∧ t ∉ X ∧ c.cut X = c.min_cut hst :=
  c.mem_cut_values.mp (min'_mem _ _)

theorem min_cut_le_cut {s t : V} (hst : s ≠ t) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    c.min_cut hst ≤ c.cut X :=
  min'_le _ _ (c.mem_cut_values.mpr ⟨X, hs, ht, rfl⟩)

theorem min_cut_eq_of_bounds {s t : V} (hst : s ≠ t) {a : ℝ}
    (witness : ∃ X : Finset V, s ∈ X ∧ t ∉ X ∧ c.cut X = a)
    (lower : ∀ X : Finset V, s ∈ X → t ∉ X → a ≤ c.cut X) : c.min_cut hst = a := by
  obtain ⟨X, hs, ht, heq⟩ := witness
  obtain ⟨Y, hyS, hyT, hy⟩ := c.min_cut_exists hst
  exact le_antisymm (heq ▸ c.min_cut_le_cut hst hs ht) (hy ▸ lower Y hyS hyT)

/-- A cut side containing the source and omitting the sink that attains the minimum. -/
def IsMinimumCut {s t : V} (hst : s ≠ t) (X : Finset V) : Prop :=
  s ∈ X ∧ t ∉ X ∧ c.cut X = c.min_cut hst

private theorem is_minimum_cut_directed_iff {s t : V} (hst : s ≠ t) (X : Finset V) :
    (pair_network V).IsMinimumCut s t (fun e => c.weight e.1 e.2) X ↔ c.IsMinimumCut hst X := by
  simp only [NetworkFlow.Network.IsMinimumCut, IsMinimumCut, c.directed_cut_eq]
  constructor
  · rintro ⟨hs, ht, hminimal⟩
    exact ⟨hs, ht, (c.min_cut_eq_of_bounds hst ⟨X, hs, ht, rfl⟩ hminimal).symm⟩
  · rintro ⟨hs, ht, heq⟩
    exact ⟨hs, ht, fun Y hyS hyT => heq ▸ c.min_cut_le_cut hst hyS hyT⟩

theorem min_cut_le_cut_of_reverse {s t : V} (hst : s ≠ t) {X : Finset V}
    (ht : t ∈ X) (hs : s ∉ X) : c.min_cut hst ≤ c.cut X := by
  rw [← c.cut_compl X]
  exact c.min_cut_le_cut hst (mem_compl.mpr hs) (notMem_compl.mpr ht)

theorem min_cut_symm {s t : V} (hst : s ≠ t) : c.min_cut hst = c.min_cut hst.symm := by
  have le_reverse {a b : V} (hab : a ≠ b) : c.min_cut hab ≤ c.min_cut hab.symm := by
    obtain ⟨X, hb, ha, hX⟩ := c.min_cut_exists hab.symm
    exact hX ▸ c.min_cut_le_cut_of_reverse hab hb ha
  exact le_antisymm (le_reverse hst) (le_reverse hst.symm)

/-- Minimum sides are closed under intersection and union, and every edge
between their disagreement blocks has zero capacity.

Math Workspace anchor: h-538ff2714ca3e7c8 -/
theorem min_cuts_uncross {s t : V} {hst : s ≠ t} {X Y : Finset V}
    (hX : c.IsMinimumCut hst X) (hY : c.IsMinimumCut hst Y) :
    c.IsMinimumCut hst (X ∩ Y) ∧ c.IsMinimumCut hst (X ∪ Y) ∧
      ∀ u ∈ X \ Y, ∀ v ∈ Y \ X, c.weight u v = 0 := by
  have h := (pair_network V).minimum_cuts_uncross (fun e => c.nonneg e.1 e.2)
    ((c.is_minimum_cut_directed_iff hst X).mpr hX) ((c.is_minimum_cut_directed_iff hst Y).mpr hY)
  simp only [c.is_minimum_cut_directed_iff hst, c.directed_between_eq] at h
  exact ⟨h.1, h.2.1, (c.between_eq_zero_iff _ _).mp h.2.2.1⟩

/-- Collapse all vertices outside the kept side to one vertex. -/
def collapse (S : Finset V) (v : V) : Option {u : V // u ∈ S} :=
  if hv : v ∈ S then some ⟨v, hv⟩ else none

omit [Fintype V] in
@[simp] theorem collapse_kept {S : Finset V} {v : V} (hv : v ∈ S) :
    collapse S v = some ⟨v, hv⟩ := by simp [collapse, hv]

omit [Fintype V] in
@[simp] theorem collapse_outside {S : Finset V} {v : V} (hv : v ∉ S) :
    collapse S v = none := by simp [collapse, hv]

/-- The vertices of the original cut on the chosen side of the collapsed graph. -/
def pullback (S : Finset V) (T : Finset (Option {u : V // u ∈ S})) : Finset V :=
  univ.filter fun v => collapse S v ∈ T

@[simp] theorem mem_pullback {S : Finset V} {T : Finset (Option {u : V // u ∈ S})} {v : V} :
    v ∈ pullback S T ↔ collapse S v ∈ T := by simp [pullback]

private theorem pullback_compl (S : Finset V) (T : Finset (Option {u : V // u ∈ S})) :
    pullback S Tᶜ = (pullback S T)ᶜ := by
  ext v
  simp only [mem_pullback, mem_compl]

private def fiber (S : Finset V) (x : Option {u : V // u ∈ S}) : Finset V :=
  univ.filter fun v => collapse S v = x

private theorem fiber_kept (S : Finset V) (u : {v : V // v ∈ S}) :
    fiber S (some u) = {u.val} := by
  ext v
  by_cases hv : v ∈ S
  · simp [fiber, hv, Subtype.ext_iff]
  · have hne : v ≠ u.val := fun h => hv (h.symm ▸ u.property)
    simp [fiber, hv, hne]

private theorem fiber_outside (S : Finset V) : fiber S none = Sᶜ := by
  ext v
  by_cases hv : v ∈ S <;> simp [fiber, hv]

/-- Distinct collapsed vertices are joined by the sum of the capacities between
their preimages. Internal edges make no contribution to the collapsed graph.

Math Workspace anchor: h-e93e19c9f05d91b3 -/
def contract (S : Finset V) : Capacity (Option {v : V // v ∈ S}) where
  weight a b := if a = b then 0 else c.between (fiber S a) (fiber S b)
  symm a b := by
    by_cases hab : a = b
    · subst b
      rfl
    · simp [hab, Ne.symm hab, c.between_comm (fiber S a) (fiber S b)]
  nonneg a b := by
    by_cases hab : a = b <;> simp [hab, c.between_nonneg]
  diagonal a := if_pos rfl

/-- Math Workspace anchor: h-e93e19c9f05d91b3 -/
theorem contract_kept_weight (S : Finset V) (u v : {x : V // x ∈ S}) :
    (c.contract S).weight (some u) (some v) = c.weight u.val v.val := by
  by_cases huv : u = v
  · subst v
    rw [(c.contract S).diagonal, c.diagonal]
  · simp [contract, huv, fiber_kept, between]

/-- Math Workspace anchor: h-e93e19c9f05d91b3 -/
theorem contract_outside_weight (S : Finset V) (u : {x : V // x ∈ S}) :
    (c.contract S).weight (some u) none = ∑ v ∈ Sᶜ, c.weight u.val v := by
  simp [contract, fiber_kept, fiber_outside, between]

/-- The cut capacity is unchanged under pullback.

Math Workspace anchor: h-e93e19c9f05d91b3 -/
theorem contract_cut (S : Finset V) (T : Finset (Option {v : V // v ∈ S})) :
    (c.contract S).cut T = c.cut (pullback S T) := by
  change (∑ a ∈ T, ∑ b ∈ Tᶜ, (c.contract S).weight a b) = _
  calc
    _ = ∑ a ∈ T, ∑ b ∈ Tᶜ, ∑ u ∈ fiber S a, ∑ v ∈ fiber S b, c.weight u v := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := fun he => (mem_compl.mp hb) (he ▸ ha)
      simp only [contract, if_neg hab, between]
    _ = ∑ a ∈ T, ∑ u ∈ fiber S a, ∑ v ∈ pullback S Tᶜ, c.weight u v := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      exact sum_fiberwise_eq_sum_filter univ Tᶜ (collapse S) (c.weight u)
    _ = _ := by
      rw [cut, between, ← pullback_compl]
      exact sum_fiberwise_eq_sum_filter univ T (collapse S) (fun u =>
        ∑ v ∈ pullback S Tᶜ, c.weight u v)

theorem pullback_kept_subset {S X : Finset V} (hX : X ⊆ S) :
    ∃ T : Finset (Option {v : V // v ∈ S}), none ∉ T ∧ pullback S T = X := by
  classical
  let T : Finset (Option {v : V // v ∈ S}) :=
    univ.filter fun a => a.elim False (fun u => u.val ∈ X)
  refine ⟨T, by simp [T], ?_⟩
  ext v
  by_cases hv : v ∈ S
  · simp [T, hv]
  · have hnot : v ∉ X := fun h => hv (hX h)
    simp [T, hv, hnot]

/-- A cut lifts from the contracted graph exactly when the collapsed block
lies on one side of the cut.

Math Workspace anchor: h-e93e19c9f05d91b3 -/
theorem pullback_iff_no_split (S X : Finset V) :
    (∃ T : Finset (Option {v : V // v ∈ S}), pullback S T = X) ↔ X ⊆ S ∨ Xᶜ ⊆ S := by
  constructor
  · rintro ⟨T, rfl⟩
    by_cases hnone : none ∈ T
    · right
      intro v hv
      by_contra h
      exact (mem_compl.mp hv) (mem_pullback.mpr (by rwa [collapse_outside h]))
    · left
      intro v hv
      by_contra h
      exact hnone (by simpa only [collapse_outside h] using mem_pullback.mp hv)
  · rintro (h | h)
    · obtain ⟨T, _, hT⟩ := pullback_kept_subset h
      exact ⟨T, hT⟩
    · obtain ⟨T, _, hT⟩ := pullback_kept_subset h
      exact ⟨Tᶜ, by rw [pullback_compl, hT, compl_compl]⟩

/-- If the collapsed block is nonempty, distinct cuts have distinct pullbacks.

Math Workspace anchor: h-e93e19c9f05d91b3 -/
theorem pullback_injective {S : Finset V} {t : V} (ht : t ∉ S) :
    Function.Injective (pullback S) := by
  intro T U hTU
  ext a
  have hw : ∃ v, collapse S v = a := by
    cases a with
    | none => exact ⟨t, collapse_outside ht⟩
    | some u => exact ⟨u.val, collapse_kept u.property⟩
  obtain ⟨v, hv⟩ := hw
  rw [← hv, ← mem_pullback, ← mem_pullback, hTU]

/-- Collapsing the opposite side of a minimum cut preserves the minimum
cut value between every two distinct kept vertices.

Math Workspace anchor: h-e93e19c9f05d91b3 -/
theorem min_cut_contract_eq {s t : V} {hst : s ≠ t} {S : Finset V}
    (hS : c.IsMinimumCut hst S) (u v : {x : V // x ∈ S}) (huv : u ≠ v) :
    (c.contract S).min_cut (show some u ≠ some v from fun h => huv (Option.some.inj h)) =
      c.min_cut (show u.val ≠ v.val from fun h => huv (Subtype.ext h)) := by
  let huv' : u.val ≠ v.val := fun h => huv (Subtype.ext h)
  let hsome : some u ≠ some v := fun h => huv (Option.some.inj h)
  change (c.contract S).min_cut hsome = c.min_cut huv'
  apply le_antisymm
  · obtain ⟨X, huX, hvX, hx⟩ := c.min_cut_exists huv'
    have horiented : ∃ Y : Finset V, t ∉ Y ∧
        ((u.val ∈ Y ∧ v.val ∉ Y) ∨ (v.val ∈ Y ∧ u.val ∉ Y)) ∧
        c.cut Y = c.min_cut huv' := by
      by_cases htX : t ∈ X
      · exact ⟨Xᶜ, notMem_compl.mpr htX,
          Or.inr ⟨mem_compl.mpr hvX, notMem_compl.mpr huX⟩, (c.cut_compl X).trans hx⟩
      · exact ⟨X, htX, Or.inl ⟨huX, hvX⟩, hx⟩
    obtain ⟨Y, htY, hsep, hy⟩ := horiented
    have hSUnion : c.cut S ≤ c.cut (S ∪ Y) := by
      rw [hS.2.2]
      exact c.min_cut_le_cut hst (mem_union.mpr (Or.inl hS.1))
        (fun h => (mem_union.mp h).elim hS.2.1 htY)
    have hbound : c.cut (S ∩ Y) ≤ c.min_cut huv' := by
      have hsub := c.cut_submodular S Y
      linarith
    obtain ⟨T, _, hT⟩ := pullback_kept_subset (inter_subset_left (s₂ := Y) (s₁ := S))
    have hmem (w : {x : V // x ∈ S}) : some w ∈ T ↔ w.val ∈ Y := by
      rw [← collapse_kept w.property, ← mem_pullback, hT, mem_inter, and_iff_right w.property]
    rw [← hT, ← c.contract_cut] at hbound
    rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ((c.contract S).min_cut_le_cut hsome ((hmem u).mpr hu)
        (fun h => hv ((hmem v).mp h))).trans hbound
    · exact ((c.contract S).min_cut_le_cut_of_reverse hsome ((hmem v).mpr hv)
        (fun h => hu ((hmem u).mp h))).trans hbound
  · obtain ⟨T, hu, hv, ht⟩ := (c.contract S).min_cut_exists hsome
    rw [← ht, c.contract_cut]
    exact c.min_cut_le_cut huv' (mem_pullback.mpr (by simpa only [collapse_kept u.property]))
      (fun h => hv (by simpa only [collapse_kept v.property] using mem_pullback.mp h))

/-- Fixing one endpoint still attains the least capacity of a nontrivial cut.

Math Workspace anchor: h-327a2b39c5ac22db -/
theorem fixed_source_global_minimum (s : V) (hcard : 2 ≤ Fintype.card V) :
    ∃ m : ℝ,
      IsLeast {a | ∃ (t : V) (hst : s ≠ t), c.min_cut hst = a} m ∧
      IsLeast {a | ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ c.cut X = a} m := by
  classical
  let values : Finset ℝ :=
    (univ.powerset.filter fun X : Finset V => X.Nonempty ∧ Xᶜ.Nonempty).image c.cut
  have mem_values {a : ℝ} :
      a ∈ values ↔ ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ c.cut X = a := by
    simp [values, and_assoc]
  obtain ⟨t₀, ht₀⟩ := Fintype.exists_ne_of_one_lt_card hcard s
  have hn : values.Nonempty :=
    ⟨c.cut {s}, mem_values.mpr ⟨{s}, ⟨s, by simp⟩, ⟨t₀, by simpa using ht₀⟩, rfl⟩⟩
  let m := values.min' hn
  obtain ⟨X, hxIn, hxOut, hx⟩ := mem_values.mp (min'_mem values hn)
  have global_lower {a : ℝ} (ha : a ∈ values) : m ≤ a := min'_le values a ha
  have terminal_lower {t : V} (hst : s ≠ t) : m ≤ c.min_cut hst := by
    obtain ⟨Y, hsY, htY, hy⟩ := c.min_cut_exists hst
    exact global_lower (mem_values.mpr ⟨Y, ⟨s, hsY⟩, ⟨t, mem_compl.mpr htY⟩, hy⟩)
  have attained : ∃ (t : V) (hst : s ≠ t), c.min_cut hst = m := by
    by_cases hsX : s ∈ X
    · obtain ⟨t, ht⟩ := hxOut
      have htX := mem_compl.mp ht
      have hst : s ≠ t := fun he => htX (he ▸ hsX)
      exact ⟨t, hst, le_antisymm ((c.min_cut_le_cut hst hsX htX).trans_eq hx)
        (terminal_lower hst)⟩
    · obtain ⟨t, htX⟩ := hxIn
      have hst : s ≠ t := fun he => hsX (he.symm ▸ htX)
      exact ⟨t, hst, le_antisymm ((c.min_cut_le_cut_of_reverse hst htX hsX).trans_eq hx)
        (terminal_lower hst)⟩
  refine ⟨m, ⟨attained, ?_⟩, ⟨⟨X, hxIn, hxOut, hx⟩, ?_⟩⟩
  · rintro a ⟨t, hst, rfl⟩
    exact terminal_lower hst
  · intro a ha
    exact global_lower (mem_values.mpr ha)

end Capacity
end MathLibrary.Combinatorics.WeightedCuts
