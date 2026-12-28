import MathLibrary.Logic.ConstructibleCodeWellorder
import MathLibrary.Logic.ConstructibleCardinality
import MathLibrary.Logic.ConstructibleExamples
import MathLibrary.Logic.ReflectionExamples

namespace MathLibrary.Logic.GlobalConstructibleOrder
open ZFSet Ordinal Order Set Cardinal
open MathLibrary.Logic.ConstructibleHierarchy
open MathLibrary.Logic.ConstructibleCodeWellorder
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
universe u

private def toDef (α : Ordinal.{u}) (x : constructible (succ α)) : Def (constructible α) :=
  ⟨x.1,constructible_succ α ▸ x.2⟩

private theorem toDef_injective (α : Ordinal.{u}) : Function.Injective (toDef α) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : Def (constructible α) => x.1) h)

private noncomputable def nextRel (α : Ordinal.{u}) (r : constructible α → constructible α → Prop)
    (x y : constructible (succ α)) : Prop := by
  classical
  exact if h : IsWellOrder (constructible α) r then
    letI := h
    successorRel _ r (toDef α x) (toDef α y)
  else False

/-- Actual recursive relation at every ordinal. The fallback is never used, as
proved below jointly with wellordering and initial segment compatibility. -/
noncomputable def stageRel (α : Ordinal.{u}) : constructible α → constructible α → Prop :=
  α.limitRecOn (fun _ _ => False) (fun a r => nextRel a r)
    (fun _ _ f => limitRel (fun b => f b.1 b.2))

private theorem stageRel_zero :
    stageRel (0 : Ordinal.{u}) = fun _ _ => False := by
  rw [stageRel,Ordinal.limitRecOn_zero]

private theorem stageRel_succ (α : Ordinal.{u}) :
    stageRel (succ α) = nextRel α (stageRel α) := by
  rw [stageRel,Ordinal.limitRecOn_succ,stageRel]

private theorem stageRel_limit (α : Ordinal.{u}) (h : IsSuccLimit α) :
    stageRel α = limitRel (fun b => stageRel b.1) := by
  rw [stageRel,Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

private theorem nextRel_eq (α : Ordinal.{u}) (r : constructible α → constructible α → Prop)
    [h : IsWellOrder (constructible α) r] (x y : constructible (succ α)) :
    nextRel α r x y ↔ successorRel _ r (toDef α x) (toDef α y) := by
  simp [nextRel,h]

private theorem nextRel_wellorder (α : Ordinal.{u}) (r : constructible α → constructible α → Prop)
    [h : IsWellOrder (constructible α) r] :
    IsWellOrder (constructible (succ α)) (nextRel α r) := by
  have he : nextRel α r = InvImage (successorRel _ r) (toDef α) :=
    funext fun x => funext fun y => propext (nextRel_eq α r x y)
  rw [he]
  letI := successor_wellorder (constructible α) r
  letI : IsWellFounded (constructible (succ α)) (InvImage (successorRel _ r) (toDef α)) :=
    ⟨InvImage.wf _ (IsWellFounded.wf (r := successorRel _ r))⟩
  letI : Std.Trichotomous (InvImage (successorRel _ r) (toDef α)) :=
    InvImage.trichotomous (toDef_injective α)
  exact IsWellOrder.mk

private theorem nextRel_old (α : Ordinal.{u}) (r : constructible α → constructible α → Prop)
    [h : IsWellOrder (constructible α) r] (x y : constructible (succ α))
    (hx : x.1 ∈ constructible α) (hy : y.1 ∈ constructible α) :
    nextRel α r x y ↔ r ⟨x.1,hx⟩ ⟨y.1,hy⟩ := by
  rw [nextRel_eq α r x y]
  exact old_order_unchanged _ _ _ _ hx hy

private theorem nextRel_new (α : Ordinal.{u}) (r : constructible α → constructible α → Prop)
    [h : IsWellOrder (constructible α) r] (x y : constructible (succ α))
    (hx : x.1 ∈ constructible α) (hy : y.1 ∉ constructible α) :
    nextRel α r x y := by
  rw [nextRel_eq α r x y]
  exact old_before_new _ _ _ _ hx hy

/-- The simultaneous induction invariant on real levels. -/
def StageProperties (α : Ordinal.{u}) : Prop :=
    IsWellOrder (constructible α) (stageRel α) ∧
    (∀ β ≤ α, ∀ (x y : constructible α)
      (hx : x.1 ∈ constructible β) (hy : y.1 ∈ constructible β),
      stageRel α x y ↔ stageRel β ⟨x.1,hx⟩ ⟨y.1,hy⟩) ∧
    (∀ β ≤ α, ∀ (x y : constructible α),
      x.1 ∈ constructible β → y.1 ∉ constructible β → stageRel α x y)

theorem stage_properties (α : Ordinal.{u}) : StageProperties α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    have he : IsEmpty (constructible (0 : Ordinal.{u})) := by
      constructor
      intro x
      exact notMem_empty x.1 (constructible_zero ▸ x.2)
    letI := he
    unfold StageProperties
    refine ⟨?_,?_,?_⟩
    · letI : IsWellFounded (constructible (0 : Ordinal.{u})) (stageRel 0) :=
        ⟨⟨fun x => isEmptyElim x⟩⟩
      letI : Std.Trichotomous (stageRel (0 : Ordinal.{u})) :=
        ⟨fun x => isEmptyElim x⟩
      exact IsWellOrder.mk
    · intro β hβ x
      exact isEmptyElim x
    · intro β hβ x
      exact isEmptyElim x
  | succ α ih =>
    letI := ih.1
    unfold StageProperties
    refine ⟨stageRel_succ α ▸ nextRel_wellorder α (stageRel α),?_,?_⟩
    · intro β hβ x y hx hy
      rcases hβ.eq_or_lt with rfl | hlt
      · rfl
      · have hle : β ≤ α := lt_succ_iff.mp hlt
        have hxα := constructible_layer_properties.2.1 β α hle hx
        have hyα := constructible_layer_properties.2.1 β α hle hy
        rw [stageRel_succ, nextRel_old α _ _ _ hxα hyα]
        exact ih.2.1 β hle _ _ hx hy
    · intro β hβ x y hx hy
      rcases hβ.eq_or_lt with rfl | hlt
      · exact False.elim (hy y.2)
      · have hle : β ≤ α := lt_succ_iff.mp hlt
        have hxα := constructible_layer_properties.2.1 β α hle hx
        rw [stageRel_succ]
        by_cases hyα : y.1 ∈ constructible α
        · rw [nextRel_old α _ _ _ hxα hyα]
          exact ih.2.2 β hle _ _ hx hy
        · exact nextRel_new α _ _ _ hxα hyα
  | limit α hlim ih =>
    let r : ∀ b : Iio α, constructible b.1 → constructible b.1 → Prop := fun b => stageRel b.1
    have hw : ∀ b : Iio α, IsWellOrder (constructible b.1) (r b) :=
      fun b => (ih b.1 b.2).1
    have agree : ∀ (β γ : Iio α) (h : β.1 ≤ γ.1) (x y : constructible β.1),
        r γ (liftStage h x) (liftStage h y) ↔ r β x y := by
      intro β γ h x y
      exact (ih γ.1 γ.2).2.1 β.1 h _ _ x.2 y.2
    have earlier : ∀ (β γ : Iio α), β.1 ≤ γ.1 → ∀ (x y : constructible γ.1),
        x.1 ∈ constructible β.1 → y.1 ∉ constructible β.1 → r γ x y :=
      fun β γ h x y hx hy => (ih γ.1 γ.2).2.2 β.1 h x y hx hy
    have ht := constructible_limit_local r hw agree earlier hlim
    have he : stageRel α = limitRel r := stageRel_limit α hlim
    unfold StageProperties
    refine ⟨he ▸ ht.1,?_,?_⟩
    · intro β hβ x y hx hy
      rcases hβ.eq_or_lt with rfl | hlt
      · rfl
      · rw [he]
        exact ht.2.1 ⟨β,hlt⟩ x y hx hy
    · intro β hβ x y hx hy
      rcases hβ.eq_or_lt with rfl | hlt
      · exact False.elim (hy y.2)
      · rw [he]
        exact ht.2.2 ⟨β,hlt⟩ x y hx hy

local instance stageWO (α : Ordinal.{u}) :
    IsWellOrder (constructible α) (stageRel α) := (stage_properties α).1

noncomputable def ordinalPoint (α δ : Ordinal.{u}) (h : δ < α) : constructible α :=
  ⟨δ.toZFSet,((constructible_layer_properties.2.2.2 α _).mpr
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)).1⟩

theorem stage_ordinal_order (α δ γ : Ordinal.{u}) (hd : δ < α) (hg : γ < α) :
    stageRel α (ordinalPoint α δ hd) (ordinalPoint α γ hg) ↔ δ < γ := by
  have earlier (d g : Ordinal.{u}) (hda : d < α) (hga : g < α) (h : d < g) :
      stageRel α (ordinalPoint α d hda) (ordinalPoint α g hga) := by
    apply (stage_properties α).2.2 g hga.le
    · exact (ordinalPoint g d h).2
    · intro hbad
      have hb := (constructible_layer_properties.2.2.2 g g.toZFSet).mp
        ⟨hbad,isOrdinal_toZFSet g⟩
      exact (lt_irrefl g) (Ordinal.toZFSet_mem_toZFSet_iff.mp hb)
  refine ⟨?_, earlier δ γ hd hg⟩
  intro h
  by_contra! hbad
  rcases hbad.eq_or_lt with he | hlt
  · subst γ
    exact (IsWellFounded.wf (r := stageRel α)).asymmetric _ _ h h
  · exact (IsWellFounded.wf (r := stageRel α)).asymmetric _ _ h
      (earlier γ δ hg hd hlt)

/-- Actual order type of the real recursive order. The member subtype of a
ZFSet lives in the next universe, so this order type is one universe above α. -/
noncomputable def stageType (α : Ordinal.{u}) : Ordinal.{u+1} :=
  Ordinal.type (stageRel α)

private theorem finite_stage (n : ℕ) : Finite (constructible (n : Ordinal.{u})) := by
  rw [constructible_nat_agrees,
    MathLibrary.Logic.ConstructibleInitialStages.first_strict_difference.1 n]
  rw [← Cardinal.lt_aleph0_iff_finite,ZFSet.cardinalMk_coe_sort,
    ZFSet.card_vonNeumann,Cardinal.preBeth_nat,Cardinal.lift_natCast]
  exact Cardinal.natCast_lt_aleph0

private theorem omega_stage_mem_finite (x : constructible (ω : Ordinal.{u})) :
    ∃ n : ℕ, x.1 ∈ constructible (n : Ordinal.{u}) := by
  rcases x with ⟨x,hx⟩
  rw [constructible_omega_agrees,
    MathLibrary.Logic.ConstructibleInitialStages.constructible_omega, ZFSet.mem_iUnion] at hx
  obtain ⟨n,hn⟩ := hx
  exact ⟨n,constructible_nat_agrees n ▸ hn⟩

private theorem pred_finite (x : constructible (ω : Ordinal.{u})) :
    Finite {y : constructible (ω : Ordinal.{u}) // stageRel ω y x} := by
  obtain ⟨n,hn⟩ := omega_stage_mem_finite x
  have hmem (y : constructible (ω : Ordinal.{u})) (hy : stageRel ω y x) :
      y.1 ∈ constructible (n : Ordinal.{u}) := by
    by_contra! h
    have hxy := (stage_properties (ω : Ordinal.{u})).2.2 n
      (natCast_lt_omega0 n).le x y hn h
    exact (IsWellFounded.wf (r := stageRel (ω : Ordinal.{u}))).asymmetric _ _ hy hxy
  let f : {y : constructible (ω : Ordinal.{u}) // stageRel ω y x} →
      constructible (n : Ordinal.{u}) := fun y => ⟨y.1.1,hmem y.1 y.2⟩
  letI := finite_stage.{u} n
  exact Finite.of_injective f fun a b h => Subtype.ext (Subtype.ext
    (congrArg (fun z : constructible (n : Ordinal.{u}) => z.1) h))

private theorem type_card (α : Ordinal.{u}) (hα : ω ≤ α) :
    (stageType α).card = ℵ₀ ↔ α.card = ℵ₀ := by
  rw [stageType,Ordinal.card_type,ZFSet.cardinalMk_coe_sort,
    MathLibrary.Logic.ConstructibleCardinality.constructible_card_eq α hα]
  constructor
  · intro h
    apply Cardinal.lift_inj.mp
    rwa [Cardinal.lift_aleph0]
  · intro h
    rw [h,Cardinal.lift_aleph0]

theorem omega_type : stageType (ω : Ordinal.{u}) = ω := by
  have hc : (stageType (ω : Ordinal.{u})).card = ℵ₀ :=
    (type_card ω le_rfl).mpr Ordinal.card_omega0
  have hlo : (ω : Ordinal.{u+1}) ≤ stageType (ω : Ordinal.{u}) := by
    by_contra! h
    have h' := Ordinal.card_lt_aleph0.mpr h
    rw [hc] at h'
    exact lt_irrefl _ h'
  apply le_antisymm _ hlo
  by_contra! hhi
  obtain ⟨x,hx⟩ := Ordinal.typein_surj (stageRel (ω : Ordinal.{u})) hhi
  have ht := Cardinal.lt_aleph0_iff_finite.mpr (pred_finite x)
  rw [← Ordinal.card_typein,hx,Ordinal.card_omega0] at ht
  exact lt_irrefl _ ht

open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ReflectionExamples (allF impF transitiveAt ordinalAt)
open MathLibrary.Logic.ConstructibleExamples (code_mem_Def)

private def orF {n : ℕ} (p q : Formula n) : Formula n := .neg (.conj (.neg p) (.neg q))

private theorem rel_all (M : ZFSet.{u}) {n : ℕ} (p : Formula (n+1))
    (s : Fin n → ZFSet.{u}) : Relative M (allF p) s ↔ ∀ z ∈ M, Relative M p (Fin.cons z s) := by
  change (¬ ∃ z, z ∈ M ∧ ¬ Relative M p (Fin.cons z s)) ↔ _
  push Not
  rfl

private theorem rel_imp (M : ZFSet.{u}) {n : ℕ} (p q : Formula n)
    (s : Fin n → ZFSet.{u}) : Relative M (impF p q) s ↔ (Relative M p s → Relative M q s) := by
  change (¬ (Relative M p s ∧ ¬ Relative M q s)) ↔ _
  tauto

private theorem rel_or (M : ZFSet.{u}) {n : ℕ} (p q : Formula n)
    (s : Fin n → ZFSet.{u}) : Relative M (orF p q) s ↔ (Relative M p s ∨ Relative M q s) := by
  change (¬ (¬ Relative M p s ∧ ¬ Relative M q s)) ↔ _
  tauto

private theorem rel_transitive (M : ZFSet.{u}) (hm : M.IsTransitive)
    {n : ℕ} (i : Fin n) (s : Fin n → ZFSet.{u}) (hs : s i ∈ M) :
    Relative M (transitiveAt i) s ↔ (s i).IsTransitive := by
  simp only [transitiveAt, rel_all, rel_imp, Realize, Fin.cons_zero, Fin.cons_succ]
  change (∀ y ∈ M, y ∈ s i → ∀ z ∈ M, z ∈ y → z ∈ s i) ↔ _
  exact ⟨fun h y hy z hz => h y (hm.mem_trans hy hs) hy z (hm.mem_trans hz (hm.mem_trans hy hs)) hz,
    fun h y _ hy z _ hz => h.mem_trans hz hy⟩

private theorem rel_ordinalAt (M : ZFSet.{u}) (hm : M.IsTransitive)
    {n : ℕ} (i : Fin n) (s : Fin n → ZFSet.{u}) (hs : s i ∈ M) :
    Relative M (ordinalAt i) s ↔ (s i).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  change (Relative M (transitiveAt i) s ∧
    Relative M (allF (impF (.member 0 i.succ) (transitiveAt 0))) s) ↔ _
  rw [rel_transitive M hm i _ hs,rel_all]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    have hyM := hm.mem_trans hy hs
    exact (rel_transitive M hm 0 _ (by simpa using hyM)).mp
      ((rel_imp M _ _ _).mp (h y hyM) (by simpa [Realize] using hy))
  · intro h y hyM
    apply (rel_imp M _ _ _).mpr
    intro hy
    exact (rel_transitive M hm 0 _ (by simpa using hyM)).mpr (h y (by simpa [Realize] using hy))

/-- The real source formula “z is ordinal, and z=n or n∈z”. -/
def tailFormula : Formula 2 := .conj (ordinalAt 0) (orF (.equal 0 1) (.member 1 0))

noncomputable def tailCode (n : ℕ) : DefCode (constructible (ω : Ordinal.{u})) :=
  ⟨1,tailFormula,fun _ => ordinalPoint ω n (natCast_lt_omega0 n)⟩

noncomputable def ordinalTail (n : ℕ) : ZFSet.{u} :=
  definedSubset _ (tailCode n)

private theorem tail_iff (n : ℕ) (x : ZFSet.{u}) :
    x ∈ ordinalTail n ↔ ∃ j : ℕ, n ≤ j ∧ x = (j : Ordinal.{u}).toZFSet := by
  let M := constructible (ω : Ordinal.{u})
  unfold ordinalTail definedSubset
  rw [ZFSet.mem_sep]
  change (x ∈ M ∧ Relative M tailFormula
    (Fin.cons x (fun _ : Fin 1 => (n : Ordinal.{u}).toZFSet))) ↔ _
  have hrel (hx : x ∈ M) :
      Relative M tailFormula (Fin.cons x (fun _ : Fin 1 => (n : Ordinal.{u}).toZFSet)) ↔
        x.IsOrdinal ∧ (x = (n : Ordinal.{u}).toZFSet ∨ (n : Ordinal.{u}).toZFSet ∈ x) := by
    unfold tailFormula
    change (Relative M (ordinalAt 0) (Fin.cons x _) ∧
      Relative M (orF (.equal 0 1) (.member 1 0)) (Fin.cons x _)) ↔ _
    rw [rel_ordinalAt M (constructible_layer_properties.1 ω) 0 _ (by simpa using hx),rel_or]
    rfl
  constructor
  · rintro ⟨hx,hr⟩
    obtain ⟨ho,hord⟩ := (hrel hx).mp hr
    have hmem := (constructible_layer_properties.2.2.2 ω x).mp ⟨hx,ho⟩
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmem
    obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp ha
    refine ⟨j,?_,rfl⟩
    rcases hord with h | h
    · exact le_of_eq (Nat.cast_inj.mp (Ordinal.toZFSet_injective h)).symm
    · exact (Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h)).le
  · rintro ⟨j,hj,rfl⟩
    have hx := (ordinalPoint ω (j : Ordinal.{u}) (natCast_lt_omega0 j)).2
    refine ⟨hx,(hrel hx).mpr ⟨isOrdinal_toZFSet _,?_⟩⟩
    rcases hj.eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))

theorem tail_in_later (n : ℕ) : ordinalTail.{u} n ∈ constructible (succ (ω : Ordinal.{u})) := by
  rw [constructible_succ]
  exact code_mem_Def _ (tailCode n)

theorem tail_not_in_earlier (n : ℕ) : ordinalTail.{u} n ∉ constructible (ω : Ordinal.{u}) := by
  intro h
  obtain ⟨k,hk⟩ := omega_stage_mem_finite ⟨ordinalTail n,h⟩
  let j := max n k
  have hmem : (j : Ordinal.{u}).toZFSet ∈ ordinalTail n :=
    (tail_iff n _).mpr ⟨j,le_max_left _ _,rfl⟩
  have hL := (constructible_layer_properties.1 (k : Ordinal.{u})).mem_trans hmem hk
  have hlt := Ordinal.toZFSet_mem_toZFSet_iff.mp
    ((constructible_layer_properties.2.2.2 k _).mp ⟨hL,isOrdinal_toZFSet _⟩)
  exact (not_lt_of_ge (Nat.cast_le.mpr (le_max_right n k))) hlt

private theorem tail_member_iff (n j : ℕ) :
    (j : Ordinal.{u}).toZFSet ∈ ordinalTail n ↔ n ≤ j := by
  rw [tail_iff]
  constructor
  · rintro ⟨k,hk,he⟩
    have h := Nat.cast_inj.mp (Ordinal.toZFSet_injective he)
    simpa [h] using hk
  · exact fun h => ⟨j,h,rfl⟩

theorem tails_injective : Function.Injective (ordinalTail.{u}) := by
  intro n m h
  rcases lt_trichotomy n m with hlt | he | hlt
  · have hn := (tail_member_iff.{u} n n).mpr le_rfl
    rw [h] at hn
    exact False.elim ((not_le_of_gt hlt) ((tail_member_iff m n).mp hn))
  · exact he
  · have hm := (tail_member_iff.{u} m m).mpr le_rfl
    rw [← h] at hm
    exact False.elim ((not_le_of_gt hlt) ((tail_member_iff n m).mp hm))

theorem tail_infinite (n : ℕ) : Infinite (ordinalTail.{u} n) := by
  let e : ℕ → ordinalTail.{u} n := fun k =>
    ⟨((n+k : ℕ) : Ordinal.{u}).toZFSet,(tail_member_iff n (n+k)).mpr (Nat.le_add_right _ _)⟩
  apply Infinite.of_injective e
  intro a b h
  exact Nat.add_left_cancel (Nat.cast_inj.mp (Ordinal.toZFSet_injective
    (congrArg (fun z : ordinalTail.{u} n => z.1) h)))

abbrev NewLayer := {x : constructible (succ (ω : Ordinal.{u})) //
    x.1 ∉ constructible (ω : Ordinal.{u})}

def newRel (x y : NewLayer.{u}) : Prop := stageRel (succ ω) x.1 y.1

private theorem newRel_wellorder : IsWellOrder (NewLayer.{u}) newRel := by
  letI : IsWellFounded (NewLayer.{u}) newRel :=
    ⟨InvImage.wf Subtype.val (IsWellFounded.wf (r := stageRel (succ (ω : Ordinal.{u}))))⟩
  letI : Std.Trichotomous (newRel.{u}) :=
    InvImage.trichotomous (fun _ _ h => Subtype.ext h)
  exact IsWellOrder.mk

local instance : IsWellOrder (NewLayer.{u}) newRel := newRel_wellorder

private noncomputable def layerSumEquiv :
    constructible (ω : Ordinal.{u}) ⊕ NewLayer.{u} ≃ constructible (succ (ω : Ordinal.{u})) := by
  classical
  refine ⟨Sum.elim (liftStage (le_succ _)) Subtype.val,
    fun x => if h : x.1 ∈ constructible (ω : Ordinal.{u}) then Sum.inl ⟨x.1,h⟩
      else Sum.inr ⟨x,h⟩,?_,?_⟩
  · intro z
    cases z with
    | inl x =>
      simp only [Sum.elim_inl]
      split
      · rfl
      · rename_i h; exact False.elim (h x.2)
    | inr x =>
      simp only [Sum.elim_inr]
      rw [dif_neg x.2]
  · intro x
    by_cases hx : x.1 ∈ constructible (ω : Ordinal.{u})
    · simp only [dif_pos hx,Sum.elim_inl]
      rfl
    · simp only [dif_neg hx,Sum.elim_inr]

private noncomputable def layerSumIso :
    Sum.Lex (stageRel (ω : Ordinal.{u})) newRel ≃r stageRel (succ (ω : Ordinal.{u})) := by
  refine ⟨layerSumEquiv,?_⟩
  intro a b
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      change (stageRel (succ ω) (liftStage (le_succ ω) x) (liftStage (le_succ ω) y) ↔
        Sum.Lex (stageRel (ω : Ordinal.{u})) newRel (.inl x) (.inl y))
      rw [(stage_properties (succ (ω : Ordinal.{u}))).2.1 _ (le_succ _) _ _ x.2 y.2]
      constructor
      · exact Sum.Lex.inl
      · intro h; cases h with | inl h => exact h
    | inr y =>
      change (stageRel (succ ω) (liftStage (le_succ ω) x) y.1 ↔
        Sum.Lex (stageRel (ω : Ordinal.{u})) newRel (.inl x) (.inr y))
      exact ⟨fun _ => Sum.Lex.sep _ _,fun _ =>
        (stage_properties (succ (ω : Ordinal.{u}))).2.2 _ (le_succ _) _ _ x.2 y.2⟩
  | inr x =>
    cases b with
    | inl y =>
      change (stageRel (succ ω) x.1 (liftStage (le_succ ω) y) ↔
        Sum.Lex (stageRel (ω : Ordinal.{u})) newRel (.inr x) (.inl y))
      constructor
      · intro h
        have hyx := (stage_properties (succ (ω : Ordinal.{u}))).2.2 _ (le_succ _)
          (liftStage (le_succ ω) y) x.1 y.2 x.2
        exact False.elim ((IsWellFounded.wf (r := stageRel (succ (ω : Ordinal.{u})))).asymmetric _ _ h hyx)
      · intro h; cases h
    | inr y =>
      change (newRel x y ↔ Sum.Lex (stageRel (ω : Ordinal.{u})) newRel (.inr x) (.inr y))
      constructor
      · exact Sum.Lex.inr
      · intro h; cases h with | inr h => exact h

theorem new_layer_infinite : Infinite (NewLayer.{u}) := by
  let f : ℕ → NewLayer.{u} := fun n => ⟨⟨ordinalTail n,tail_in_later n⟩,tail_not_in_earlier n⟩
  exact Infinite.of_injective f fun _ _ h => tails_injective
    (congrArg (fun x : NewLayer.{u} => x.1.1) h)

theorem omega_succ_type_lower :
    (ω : Ordinal.{u+1}) + ω ≤ stageType (succ (ω : Ordinal.{u})) := by
  have hnew : (ω : Ordinal.{u+1}) ≤ Ordinal.type newRel.{u} := by
    by_contra! h
    have hc := Ordinal.card_lt_aleph0.mpr h
    rw [Ordinal.card_type,Cardinal.lt_aleph0_iff_finite] at hc
    letI := new_layer_infinite.{u}
    letI := hc
    exact not_finite (NewLayer.{u})
  unfold stageType
  rw [← layerSumIso.ordinal_type_eq,Ordinal.type_sum_lex]
  change (ω : Ordinal.{u+1}) + ω ≤ stageType (ω : Ordinal.{u}) + Ordinal.type newRel.{u}
  rw [omega_type]
  exact (isNormal_add_right (ω : Ordinal.{u+1})).monotone hnew

private theorem omega_succ_card : (constructible (succ (ω : Ordinal.{u}))).card = ℵ₀ := by
  rw [MathLibrary.Logic.ConstructibleCardinality.constructible_card_eq _ (le_succ _),
    Order.succ_eq_add_one,Ordinal.card_add_one,Ordinal.card_omega0]
  simp

/-- Math Workspace anchor: h-5a9647912883ef12
The globally recursive actual constructible wellorders, preserved ordinal
order, and the different first-limit and successor order types. -/
theorem global_constructible_order_example :
    (∀ α : Ordinal.{u}, StageProperties α) ∧
    (∀ α δ γ : Ordinal.{u}, ∀ (hd : δ < α) (hg : γ < α),
      stageRel α (ordinalPoint α δ hd) (ordinalPoint α γ hg) ↔ δ < γ) ∧
    stageType (ω : Ordinal.{u}) = ω ∧
    (ω : Ordinal.{u+1}) + ω ≤ stageType (succ (ω : Ordinal.{u})) ∧
    Function.Injective (ordinalTail.{u}) ∧
    (∀ n : ℕ, (∀ x : ZFSet.{u}, x ∈ ordinalTail n ↔
        ∃ j : ℕ, n ≤ j ∧ x = (j : Ordinal.{u}).toZFSet) ∧
      Infinite (ordinalTail.{u} n) ∧
      ordinalTail.{u} n ∈ constructible (succ (ω : Ordinal.{u})) ∧
      ordinalTail.{u} n ∉ constructible (ω : Ordinal.{u})) ∧
    (constructible (ω : Ordinal.{u})).card = ℵ₀ ∧
    (constructible (succ (ω : Ordinal.{u}))).card = ℵ₀ := by
  exact ⟨stage_properties,stage_ordinal_order,omega_type,omega_succ_type_lower,
    tails_injective,fun n => ⟨tail_iff n,tail_infinite n,tail_in_later n,tail_not_in_earlier n⟩,
    (MathLibrary.Logic.ConstructibleCardinality.constructible_card_eq _ le_rfl).trans Ordinal.card_omega0,
    omega_succ_card⟩

end MathLibrary.Logic.GlobalConstructibleOrder
