import Mathlib.SetTheory.ZFC.Cardinal

namespace MathLibrary.Logic.PowersetSingletonRetraction
open ZFSet Cardinal
universe u

/-- Actual Kuratowski graph of the source's singleton retraction:
a singleton is sent to its member; a nonsingleton to the fixed default. -/
def retractionGraph (A a₀ : ZFSet.{u}) : ZFSet.{u} :=
  pairSep (fun S a => S = {a} ∨ ((∀ b : ZFSet.{u}, S ≠ {b}) ∧ a = a₀))
    (powerset A) A

theorem graph_pair_iff (A a₀ S a : ZFSet.{u}) :
    ZFSet.pair S a ∈ retractionGraph A a₀ ↔
      S ∈ powerset A ∧ a ∈ A ∧ (S = {a} ∨ ((∀ b : ZFSet.{u}, S ≠ {b}) ∧ a = a₀)) := by
  unfold retractionGraph
  rw [mem_pairSep]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp hxy
    exact ⟨hx,hy,h⟩
  · exact fun ⟨hx,hy,h⟩ => ⟨S,hx,a,hy,rfl,h⟩

private theorem singleton_mem_power {A a : ZFSet.{u}} (ha : a ∈ A) :
    ({a} : ZFSet.{u}) ∈ powerset A := by
  apply mem_powerset.mpr
  intro x hx
  exact (mem_singleton.mp hx).symm ▸ ha

theorem singleton_value (A a₀ a : ZFSet.{u}) (ha : a ∈ A) :
    ZFSet.pair ({a} : ZFSet.{u}) a ∈ retractionGraph A a₀ :=
  (graph_pair_iff A a₀ _ _).mpr ⟨singleton_mem_power ha,ha,Or.inl rfl⟩

theorem nonsingleton_value (A a₀ S : ZFSet.{u}) (ha₀ : a₀ ∈ A) (hS : S ∈ powerset A)
    (h : ∀ b : ZFSet.{u}, S ≠ {b}) : ZFSet.pair S a₀ ∈ retractionGraph A a₀ :=
  (graph_pair_iff A a₀ S a₀).mpr ⟨hS,ha₀,Or.inr ⟨h,rfl⟩⟩

theorem retraction_isFunc (A a₀ : ZFSet.{u}) (ha₀ : a₀ ∈ A) :
    IsFunc (powerset A) A (retractionGraph A a₀) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨S,hS,a,ha,he,_⟩ := mem_pairSep.mp hz
    exact mem_prod.mpr ⟨S,hS,a,ha,he⟩
  · intro S hS
    by_cases h : ∃ a : ZFSet.{u}, S = {a}
    · obtain ⟨a,rfl⟩ := h
      have ha : a ∈ A := mem_powerset.mp hS (mem_singleton.mpr rfl)
      refine ⟨a,singleton_value A a₀ a ha,?_⟩
      intro y hy
      obtain ⟨_,_,hy⟩ := (graph_pair_iff A a₀ _ _).mp hy
      rcases hy with he | hnone
      · exact (singleton_inj.mp he).symm
      · exact False.elim (hnone.1 a rfl)
    · have hn : ∀ b : ZFSet.{u}, S ≠ {b} := by
        intro b hb; exact h ⟨b,hb⟩
      refine ⟨a₀,nonsingleton_value A a₀ S ha₀ hS hn,?_⟩
      intro y hy
      obtain ⟨_,_,hy⟩ := (graph_pair_iff A a₀ _ _).mp hy
      rcases hy with hsing | hd
      · exact False.elim (hn y hsing)
      · exact hd.2

def GraphSurjective (A B f : ZFSet.{u}) : Prop :=
  IsFunc A B f ∧ ∀ b ∈ B, ∃ a ∈ A, ZFSet.pair a b ∈ f

theorem retraction_onto (A a₀ : ZFSet.{u}) (ha₀ : a₀ ∈ A) :
    GraphSurjective (powerset A) A (retractionGraph A a₀) :=
  ⟨retraction_isFunc A a₀ ha₀,fun a ha =>
    ⟨{a},singleton_mem_power ha,singleton_value A a₀ a ha⟩⟩

theorem power_empty : powerset (∅ : ZFSet.{u}) = {∅} := by
  ext S
  rw [mem_powerset,mem_singleton]
  constructor
  · intro h
    exact (eq_empty S).mpr fun z hz => notMem_empty z (h hz)
  · rintro rfl
    exact empty_subset _

theorem no_empty_function : ¬ ∃ f : ZFSet.{u}, IsFunc (powerset ∅) ∅ f := by
  rintro ⟨f,hf⟩
  obtain ⟨a,ha,_⟩ := hf.2 ∅ (by rw [power_empty]; exact mem_singleton.mpr rfl)
  exact notMem_empty a ((pair_mem_prod.mp (hf.1 ha)).2)

theorem powerset_surjection_iff (A : ZFSet.{u}) :
    (∃ f : ZFSet.{u}, GraphSurjective (powerset A) A f) ↔ A.Nonempty := by
  constructor
  · rintro ⟨f,hf⟩
    by_contra! h
    have hA : A = ∅ := (eq_empty A).mpr (fun a ha => h ⟨a,ha⟩)
    exact no_empty_function ⟨f,hA ▸ hf.1⟩
  · rintro ⟨a₀,ha₀⟩
    exact ⟨retractionGraph A a₀,retraction_onto A a₀ ha₀⟩

/-- Convert an actual functional graph to an ordinary member-type map,
then directly invoke Mathlib's cardinal Cantor inequality. -/
theorem no_reverse_surjection (A : ZFSet.{u}) :
    ¬ ∃ f : ZFSet.{u}, GraphSurjective A (powerset A) f := by
  rintro ⟨f,hf⟩
  classical
  have hw (a : A) : ∃! b : ZFSet.{u}, ZFSet.pair a.1 b ∈ f := hf.1.2 _ a.2
  let v (a : A) : ZFSet.{u} := Classical.choose (hw a)
  have hv (a : A) : ZFSet.pair a.1 (v a) ∈ f := (Classical.choose_spec (hw a)).1
  let e (a : A) : powerset A := ⟨v a,(pair_mem_prod.mp (hf.1.1 (hv a))).2⟩
  have he : Function.Surjective e := by
    intro S
    obtain ⟨a,ha,has⟩ := hf.2 S.1 S.2
    refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
    exact ((Classical.choose_spec (hw ⟨a,ha⟩)).2 S.1 has).symm
  have hc := Cardinal.mk_le_of_surjective he
  rw [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,ZFSet.card_powerset] at hc
  exact (not_le_of_gt (Cardinal.cantor A.card)) (Cardinal.lift_le.mp hc)

/-- Math Workspace anchor: h-97068154dcfb9b3e
The source’s actual singleton/default powerset graph, its sharp emptiness
criterion and the opposite direction via the existing cardinal Cantor theorem. -/
theorem powerset_singleton_retraction_example :
    (∀ A : ZFSet.{u}, (∃ f : ZFSet.{u}, GraphSurjective (powerset A) A f) ↔ A.Nonempty) ∧
    (∀ A a₀ : ZFSet.{u}, a₀ ∈ A →
      GraphSurjective (powerset A) A (retractionGraph A a₀) ∧
      (∀ a ∈ A, ZFSet.pair ({a} : ZFSet.{u}) a ∈ retractionGraph A a₀) ∧
      (∀ S ∈ powerset A, (∀ b : ZFSet.{u}, S ≠ {b}) →
        ZFSet.pair S a₀ ∈ retractionGraph A a₀)) ∧
    powerset (∅ : ZFSet.{u}) = {∅} ∧
    (¬ ∃ f : ZFSet.{u}, IsFunc (powerset ∅) ∅ f) ∧
    (∀ A : ZFSet.{u}, ¬ ∃ f : ZFSet.{u}, GraphSurjective A (powerset A) f) :=
  ⟨powerset_surjection_iff,fun A a₀ ha₀ =>
    ⟨retraction_onto A a₀ ha₀,singleton_value A a₀,fun S => nonsingleton_value A a₀ S ha₀⟩,
    power_empty,no_empty_function,no_reverse_surjection⟩

end MathLibrary.Logic.PowersetSingletonRetraction
