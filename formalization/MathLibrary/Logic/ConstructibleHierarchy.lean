import MathLibrary.Logic.ConstructibleInitialStages

namespace MathLibrary.Logic.ConstructibleHierarchy

open ZFSet Ordinal Order Set
open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
universe u

private def allF {n : ℕ} (p : Formula (n+1)) : Formula n := .neg (.ex (.neg p))
private def impF {n : ℕ} (p q : Formula n) : Formula n := .neg (.conj p (.neg q))

private theorem realize_allF (M : ZFSet.{u}) {n : ℕ} (p : Formula (n+1))
    (s : Fin n → ZFSet.{u}) : Relative M (allF p) s ↔ ∀ z ∈ M, Relative M p (Fin.cons z s) := by
  classical
  change (¬ ∃ z, z ∈ M ∧ ¬ Relative M p (Fin.cons z s)) ↔ _
  push Not
  rfl

private theorem realize_impF (M : ZFSet.{u}) {n : ℕ} (p q : Formula n)
    (s : Fin n → ZFSet.{u}) : Relative M (impF p q) s ↔ (Relative M p s → Relative M q s) := by
  classical
  change (¬ (Relative M p s ∧ ¬ Relative M q s)) ↔ _
  tauto

/-- Bounded formula saying the set at context index i is transitive. -/
private def transitiveF {n : ℕ} (i : Fin n) : Formula n :=
  allF (impF (.member 0 i.succ) (allF (impF (.member 0 1) (.member 0 i.succ.succ))))

private theorem realize_transitiveF (M : ZFSet.{u}) (hM : M.IsTransitive) {n : ℕ}
    (i : Fin n) (s : Fin n → ZFSet.{u}) (hi : s i ∈ M) :
    Relative M (transitiveF i) s ↔ (s i).IsTransitive := by
  simp only [transitiveF, realize_allF, realize_impF, Relative, Realize,
    Fin.cons_zero, Fin.cons_succ]
  -- The index 1 in the innermost context denotes the first bound element.
  change (∀ y ∈ M, y ∈ s i → ∀ z ∈ M, z ∈ y → z ∈ s i) ↔ _
  constructor
  · intro h y hy z hz
    exact h y (hM.mem_trans hy hi) hy z (hM.mem_trans hz (hM.mem_trans hy hi)) hz
  · intro h y _ hy z _ hz
    exact h.mem_trans hz hy

/-- Bounded ordinal predicate: a transitive set of transitive sets. It is
interpreted internally with actual membership, rather than an oracle. -/
def ordinalF : Formula 1 :=
  .conj (transitiveF 0) (allF (impF (.member 0 1) (transitiveF 0)))

private theorem realize_ordinalF (M : ZFSet.{u}) (hM : M.IsTransitive)
    (x : ZFSet.{u}) (hx : x ∈ M) (s : Fin 0 → ZFSet.{u}) :
    Relative M ordinalF (Fin.cons x s) ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  change (Relative M (transitiveF 0) (Fin.cons x s) ∧
    Relative M (allF (impF (.member 0 1) (transitiveF 0))) (Fin.cons x s)) ↔ _
  rw [realize_transitiveF M hM 0 (Fin.cons x s) (by simpa using hx), realize_allF]
  simp only [Fin.cons_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    have hyM := hM.mem_trans hy hx
    have hy' := (realize_impF M (.member 0 1) (transitiveF 0) (Fin.cons y (Fin.cons x s))).mp (h y hyM)
    exact (realize_transitiveF M hM 0 _ (by simpa using hyM)).mp (hy' (by simpa [Relative, Realize] using hy))
  · intro h y hyM
    apply (realize_impF M _ _ _).mpr
    intro hy
    apply (realize_transitiveF M hM 0 _ (by simpa using hyM)).mpr
    exact h y (by simpa [Relative, Realize] using hy)

private theorem def_subset (M : ZFSet.{u}) : Def M ⊆ M.powerset := ZFSet.sep_subset

private theorem memDef_from_code (M : ZFSet.{u}) (c : DefCode M) : definedSubset M c ∈ Def M :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset,c,rfl⟩

private theorem transitive_subset_Def (M : ZFSet.{u}) (hM : M.IsTransitive) : M ⊆ Def M := by
  intro a ha
  let c : DefCode M := ⟨1,.member 0 1,fun _ => ⟨a,ha⟩⟩
  have he : definedSubset M c = a := by
    apply ZFSet.ext
    intro z
    rw [definedSubset, ZFSet.mem_sep]
    change (z ∈ M ∧ z ∈ a) ↔ z ∈ a
    exact ⟨fun h => h.2, fun hz => ⟨hM.mem_trans hz ha,hz⟩⟩
  exact he ▸ memDef_from_code M c

private theorem Def_transitive (M : ZFSet.{u}) (hM : M.IsTransitive) : (Def M).IsTransitive := by
  intro a ha z hz
  exact transitive_subset_Def M hM ((ZFSet.mem_powerset.mp (def_subset M ha)) hz)

private theorem ordinal_part_in_Def (M : ZFSet.{u}) (hM : M.IsTransitive) (α : Ordinal.{u})
    (hpart : ∀ x : ZFSet.{u}, (x ∈ M ∧ x.IsOrdinal) ↔ x ∈ α.toZFSet) : α.toZFSet ∈ Def M := by
  let c : DefCode M := ⟨0,ordinalF,Fin.elim0⟩
  have he : definedSubset M c = α.toZFSet := by
    apply ZFSet.ext
    intro x
    rw [definedSubset, ZFSet.mem_sep, ← hpart]
    constructor
    · rintro ⟨hx,hf⟩
      exact ⟨hx,(realize_ordinalF M hM x hx _).mp hf⟩
    · rintro ⟨hx,ho⟩
      exact ⟨hx,(realize_ordinalF M hM x hx _).mpr ho⟩
  exact he ▸ memDef_from_code M c

/-- The full constructible hierarchy, by the actual ordinal recursion of
Def at successors and union of all earlier levels at nonzero limits. -/
noncomputable def constructible (α : Ordinal.{u}) : ZFSet.{u} :=
  α.limitRecOn ∅ (fun _ M => Def M) (fun a _ f => ⋃ b : Iio a, f b.1 b.2)

theorem constructible_zero : constructible (0 : Ordinal.{u}) = ∅ := by
  rw [constructible, Ordinal.limitRecOn_zero]

theorem constructible_succ (α : Ordinal.{u}) : constructible (succ α) = Def (constructible α) := by
  rw [constructible, Ordinal.limitRecOn_succ, constructible]

theorem constructible_limit (α : Ordinal.{u}) (h : IsSuccLimit α) :
    constructible α = ⋃ b : Iio α, constructible b.1 := by
  rw [constructible, Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

/-- The induction assertion includes every earlier stage's inclusion, and
recognizes the genuine ambient ordinals in the current stage exactly. -/
private def Properties (α : Ordinal.{u}) : Prop :=
  (constructible α).IsTransitive ∧
  (∀ β < α, constructible β ⊆ constructible α) ∧
  constructible α ⊆ vonNeumann α ∧
  (∀ x : ZFSet.{u}, (x ∈ constructible α ∧ x.IsOrdinal) ↔ x ∈ α.toZFSet)

private theorem constructible_properties (α : Ordinal.{u}) : Properties α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    unfold Properties
    rw [constructible_zero, ZFSet.vonNeumann_zero, Ordinal.toZFSet_zero]
    refine ⟨ZFSet.isTransitive_empty, ?_, fun _ h => h, ?_⟩
    · intro β hβ
      exact False.elim ((not_lt_of_ge (zero_le β)) hβ)
    · simp
  | succ α ih =>
    obtain ⟨hT,hprev,hV,hpart⟩ := ih
    unfold Properties
    rw [constructible_succ, ZFSet.vonNeumann_succ, Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
    have hstep := transitive_subset_Def (constructible α) hT
    have hao := ordinal_part_in_Def (constructible α) hT α hpart
    refine ⟨Def_transitive _ hT, ?_, ?_, ?_⟩
    · intro β hβ
      have hle : β ≤ α := Order.lt_succ_iff.mp (by simpa only [Order.succ_eq_add_one] using hβ)
      rcases hle.eq_or_lt with rfl | hlt
      · exact hstep
      · exact (hprev β hlt).trans hstep
    · intro x hx
      exact ZFSet.mem_powerset.mpr ((ZFSet.mem_powerset.mp (def_subset _ hx)).trans hV)
    · intro x
      constructor
      · rintro ⟨hx,hxo⟩
        have hsub : x ⊆ α.toZFSet := by
          intro y hy
          exact (hpart y).mp ⟨(ZFSet.mem_powerset.mp (def_subset _ hx)) hy, hxo.mem hy⟩
        exact ZFSet.mem_insert_iff.mpr (hxo.eq_or_mem_of_subset (ZFSet.isOrdinal_toZFSet α) hsub)
      · intro hx
        rcases ZFSet.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨hao, ZFSet.isOrdinal_toZFSet α⟩
        · obtain ⟨hxL,hxo⟩ := (hpart x).mpr hx
          exact ⟨hstep hxL,hxo⟩
  | limit α hlim ih =>
    unfold Properties
    rw [constructible_limit α hlim]
    refine ⟨ZFSet.IsTransitive.iUnion (fun b => (ih b.1 b.2).1), ?_, ?_, ?_⟩
    · intro β hβ x hx
      exact ZFSet.mem_iUnion.mpr ⟨⟨β,hβ⟩,hx⟩
    · intro x hx
      obtain ⟨b,hb⟩ := ZFSet.mem_iUnion.mp hx
      exact vonNeumann_subset_of_le b.2.le ((ih b.1 b.2).2.2.1 hb)
    · intro x
      constructor
      · rintro ⟨hx,hxo⟩
        obtain ⟨b,hb⟩ := ZFSet.mem_iUnion.mp hx
        exact Ordinal.toZFSet_monotone b.2.le (((ih b.1 b.2).2.2.2 x).mp ⟨hb,hxo⟩)
      · intro hx
        obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        have hs : succ a < α := hlim.succ_lt ha
        have hm : a.toZFSet ∈ (succ a).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)
        obtain ⟨hL,hOrdinal⟩ := ((ih (succ a) hs).2.2.2 a.toZFSet).mpr hm
        exact ⟨ZFSet.mem_iUnion.mpr ⟨⟨succ a,hs⟩,hL⟩,hOrdinal⟩

/-- Math Workspace anchor: h-c5ec6ac8e874de40
All constructible levels are transitive and contained in V at the same
index; levels increase, and their ambient ordinal part is exactly the index. -/
theorem constructible_layer_properties :
    (∀ α : Ordinal.{u}, (constructible α).IsTransitive) ∧
    (∀ α β : Ordinal.{u}, α ≤ β → constructible α ⊆ constructible β) ∧
    (∀ α : Ordinal.{u}, constructible α ⊆ vonNeumann α) ∧
    (∀ α : Ordinal.{u}, ∀ x : ZFSet.{u}, (x ∈ constructible α ∧ x.IsOrdinal) ↔ x ∈ α.toZFSet) := by
  refine ⟨fun α => (constructible_properties α).1, ?_,
    fun α => (constructible_properties α).2.2.1, fun α => (constructible_properties α).2.2.2⟩
  intro α β h
  rcases h.eq_or_lt with rfl | hlt
  · exact fun _ hx => hx
  · exact (constructible_properties β).2.1 α hlt

/-- The newly defined entire hierarchy agrees with the earlier module's
finite initial recursion, not merely up to cardinality. -/
theorem constructible_nat_agrees (n : ℕ) : constructible (n : Ordinal.{u}) =
    MathLibrary.Logic.ConstructibleInitialStages.constructible_finite n := by
  induction n with
  | zero => rw [Nat.cast_zero, constructible_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, ← Order.succ_eq_add_one, constructible_succ, ih]
    rfl

/-- At the first limit, the full recursion agrees with the prior initial stage. -/
theorem constructible_omega_agrees : constructible (Ordinal.omega0 : Ordinal.{u}) =
    MathLibrary.Logic.ConstructibleInitialStages.constructible_omega := by
  apply ZFSet.ext
  intro x
  rw [constructible_limit _ Ordinal.isSuccLimit_omega0, ZFSet.mem_iUnion,
    MathLibrary.Logic.ConstructibleInitialStages.constructible_omega, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp b.2
    exact ⟨n, by rw [← constructible_nat_agrees, ← hn]; exact hb⟩
  · rintro ⟨n,hn⟩
    exact ⟨⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩,
      (constructible_nat_agrees n).symm ▸ hn⟩

/-- The first successor of the limit agrees with the relevant previous stage. -/
theorem constructible_omega_succ_agrees : constructible (succ (Ordinal.omega0 : Ordinal.{u})) =
    MathLibrary.Logic.ConstructibleInitialStages.constructible_omega_succ := by
  rw [constructible_succ, constructible_omega_agrees]
  rfl

end MathLibrary.Logic.ConstructibleHierarchy
