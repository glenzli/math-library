import MathLibrary.Topology.RemainderQuotientCompactification
import MathLibrary.Topology.CompactificationComparison
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Classification of compactifications by closed relations on the Stone–Čech remainder
-/

open Set Filter Topology TopologicalSpace Function
open MathLibrary.Topology.CompactificationComparison
open MathLibrary.Topology.RemainderQuotientCompactification

namespace MathLibrary.Topology.StoneCechRemainderClassification

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- The actual Stone–Čech remainder, as a subtype. -/
abbrev Remainder (X : Type*) [TopologicalSpace X] :=
  ↥((range (stoneCechUnit : X → StoneCech X))ᶜ)

/-- The quotient relation is diagonal on the original source, and otherwise
the given equivalence on the actual remainder. -/
abbrev remainderRelation (r : Setoid (Remainder X)) : Setoid (StoneCech X) :=
  remainderSetoid (range (stoneCechUnit : X → StoneCech X)) r

private theorem stoneCech_denseEmbedding : IsDenseEmbedding (stoneCechUnit : X → StoneCech X) := by
  letI : T35Space X := (OnePoint.isOpenEmbedding_coe (X := X)).isEmbedding.t35Space
  exact isDenseEmbedding_stoneCechUnit

/-- Math Workspace anchor: h-0eec3158f3a73574
Every actual closed equivalence relation on the Stone–Čech remainder gives
a compact Hausdorff compactification. -/
theorem stoneCech_remainder_quotient_compactification {r : Setoid (Remainder X)}
    (hr : IsClosed {p : Remainder X × Remainder X | r.r p.1 p.2}) :
    T2Space (Quotient (remainderRelation r)) ∧
      CompactSpace (Quotient (remainderRelation r)) ∧
      IsOpenEmbedding ((Quotient.mk (remainderRelation r)) ∘ (stoneCechUnit : X → StoneCech X)) ∧
      IsDenseEmbedding ((Quotient.mk (remainderRelation r)) ∘ (stoneCechUnit : X → StoneCech X)) :=
  remainderQuotient_compactification stoneCech_denseEmbedding hr

/-- Math Workspace anchor: h-0eec3158f3a73574
Every compact Hausdorff compactification is equivalent, preserving the
source points, to the quotient of the Stone–Čech compactification by a
unique closed equivalence on its actual remainder. -/
theorem stoneCech_remainder_classification {L : Type*} [TopologicalSpace L] [CompactSpace L]
    [T2Space L] {j : X → L} (hj : IsDenseEmbedding j) :
    ∃! r : Setoid (Remainder X),
      IsClosed {p : Remainder X × Remainder X | r.r p.1 p.2} ∧
      ∃ h : Quotient (remainderRelation r) ≃ₜ L,
        ∀ x : X, h (Quotient.mk (remainderRelation r) (stoneCechUnit x)) = j x := by
  let i : X → StoneCech X := stoneCechUnit
  have hi : IsDenseEmbedding i := stoneCech_denseEmbedding
  let p : C(StoneCech X,L) := ⟨stoneCechExtend hj.continuous, continuous_stoneCechExtend hj.continuous⟩
  have hp : Continuous p := p.continuous
  have hcomp (x : X) : p (i x) = j x := stoneCechExtend_stoneCechUnit hj.continuous x
  have hsurj : Surjective p := comparison_surjective (i := i) hj hp hcomp
  let r : Setoid (Remainder X) := Setoid.ker (fun z : Remainder X => p z.val)
  have hrclosed : IsClosed {z : Remainder X × Remainder X | r.r z.1 z.2} :=
    isClosed_eq (hp.comp (continuous_subtype_val.comp continuous_fst))
      (hp.comp (continuous_subtype_val.comp continuous_snd))
  have hker : remainderRelation r = Setoid.ker p := by
    apply Setoid.ext
    intro a b
    change (a = b ∨ ∃ c d : Remainder X, c.val = a ∧ d.val = b ∧ p c.val = p d.val) ↔ p a = p b
    constructor
    · rintro (he | ⟨c,d,ha,hb,hcd⟩)
      · exact congrArg p he
      · rw [← ha, ← hb]
        exact hcd
    · intro hab
      by_cases ha : a ∈ range i
      · obtain ⟨x, rfl⟩ := ha
        have hb : b ∈ p ⁻¹' {j x} := hab.symm.trans (hcomp x)
        rw [comparison_fiber hi hj hp hcomp x] at hb
        exact Or.inl hb.symm
      · by_cases hb : b ∈ range i
        · obtain ⟨x, rfl⟩ := hb
          have ha' : a ∈ p ⁻¹' {j x} := hab.trans (hcomp x)
          rw [comparison_fiber hi hj hp hcomp x] at ha'
          exact Or.inl ha'
        · exact Or.inr ⟨⟨a,ha⟩, ⟨b,hb⟩, rfl, rfl, hab⟩
  refine ⟨r, ⟨hrclosed, ?_⟩, ?_⟩
  · rw [hker]
    let q := (IsQuotientMap.of_surjective_continuous hsurj hp).homeomorph
    exact ⟨q, fun x => hcomp x⟩
  · intro t ht
    obtain ⟨_, h, hh⟩ := ht
    have hEqual : h ∘ Quotient.mk (remainderRelation t) = p :=
      hi.dense.equalizer (h.continuous.comp continuous_quot_mk) hp (funext fun x => (hh x).trans (hcomp x).symm)
    apply Setoid.ext
    intro a b
    change t.r a b ↔ p a.val = p b.val
    constructor
    · intro hab
      have hQ := Quotient.sound ((remainderSetoid_restrict (r := t) a b).mpr hab)
      exact (congrFun hEqual a.val).symm.trans ((congrArg h hQ).trans (congrFun hEqual b.val))
    · intro hab
      have heq : h (Quotient.mk (remainderRelation t) a.val) =
          h (Quotient.mk (remainderRelation t) b.val) :=
        (congrFun hEqual a.val).trans (hab.trans (congrFun hEqual b.val).symm)
      exact (remainderSetoid_restrict (r := t) a b).mp (Quotient.exact (h.injective heq))

/-- Math Workspace anchor: h-0eec3158f3a73574
Closed remainder relations are identical exactly when their compactification
quotients are homeomorphic preserving every original point. -/
theorem stoneCech_remainder_homeomorph_iff {r t : Setoid (Remainder X)}
    (hr : IsClosed {p : Remainder X × Remainder X | r.r p.1 p.2})
    (ht : IsClosed {p : Remainder X × Remainder X | t.r p.1 p.2}) :
    (∃ h : Quotient (remainderRelation r) ≃ₜ Quotient (remainderRelation t),
        ∀ x : X, h (Quotient.mk (remainderRelation r) (stoneCechUnit x)) =
          Quotient.mk (remainderRelation t) (stoneCechUnit x)) ↔ r = t := by
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨ht2, hcomp, _, hj⟩ := stoneCech_remainder_quotient_compactification ht
    letI := ht2
    letI := hcomp
    obtain ⟨u, _, hu⟩ := stoneCech_remainder_classification hj
    have hru : r = u := hu r ⟨hr,h,hh⟩
    have htu : t = u := hu t ⟨ht,Homeomorph.refl _,fun _ => rfl⟩
    exact hru.trans htu.symm
  · rintro rfl
    exact ⟨Homeomorph.refl _, fun _ => rfl⟩

end MathLibrary.Topology.StoneCechRemainderClassification
