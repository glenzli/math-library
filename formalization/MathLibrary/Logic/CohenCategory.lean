import MathLibrary.Logic.CohenReal
import Mathlib.Topology.Order
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.Basic

namespace MathLibrary.Logic.CohenCategory

open Set
open MathLibrary.Logic.CohenReal (Condition Holds Fragment Meets Coordinate Generic Fragments cohen_real_correspondence)

/-- The actual cylinder of all complete sequences extending p. -/
def Cylinder (p : Condition) : Set (ℕ → Bool) := {c | Fragment p c}

/-- The union of the cylinders of conditions in D. -/
def RequirementOpen (D : Set Condition) : Set (ℕ → Bool) := {c | ∃ p ∈ D, Fragment p c}

private def complete (p : Condition) : ℕ → Bool :=
  fun n => if hn : n ∈ p.dom then p.value ⟨n,hn⟩ else false

private theorem complete_fragment (p : Condition) : Fragment p (complete p) := by
  intro n b hb
  obtain ⟨hn,hb⟩ := hb
  simpa [complete,hn] using hb

theorem cylinder_open (p : Condition) : IsOpen (Cylinder p) := by
  have h : Cylinder p = (p.dom : Set ℕ).pi (fun n => {b | ∀ a, Holds p n a → b = a}) := by
    ext c
    change Fragment p c ↔ c ∈ _
    rw [Set.mem_pi]
    constructor
    · intro hc n _ a ha
      exact hc n a ha
    · intro hc n a ha
      exact hc n ha.choose a ha
  rw [h]
  exact isOpen_set_pi p.dom.finite_toSet (fun _ _ => isOpen_discrete _)

theorem requirement_open (D : Set Condition) : IsOpen (RequirementOpen D) := by
  have h : RequirementOpen D = ⋃ p : D, Cylinder p.1 := by
    ext c
    simp only [RequirementOpen, Cylinder, Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun ⟨p,hp,hf⟩ => ⟨⟨p,hp⟩,hf⟩,fun ⟨p,hf⟩ => ⟨p.1,p.2,hf⟩⟩
  rw [h]
  exact isOpen_iUnion fun p => cylinder_open p.1

theorem requirement_dense (D : Set Condition)
    (hD : MathLibrary.Logic.CohenReal.Dense D) : Dense (RequirementOpen D) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨c,hc⟩
  obtain ⟨s,V,hV,hsub⟩ := isOpen_pi_iff.mp hU c hc
  let p : Condition := ⟨s,fun i => c i.1⟩
  obtain ⟨q,hq,hqp⟩ := hD p
  let d := complete q
  have hd : Fragment q d := complete_fragment q
  refine ⟨d, hsub (Set.mem_pi.mpr ?_), ⟨q,hq,hd⟩⟩
  intro n hn
  have he : d n = c n := hd n (c n) (hqp n (c n) ⟨hn,rfl⟩)
  exact he.symm ▸ (hV n hn).2

/-- Math Workspace anchor: h-6ff9a9e30b792294

For any externally countable collection of old sets, the actual sequences
whose finite fragments meet every dense member form a dense Gδ of Cantor space.
In particular, the set meets every finite partial-function cylinder. This
statement is external and involves no forcing extension or internal enumeration. -/
theorem cohen_sequences_dense_gdelta (𝒟 : Set (Set Condition)) (hcount : 𝒟.Countable) :
    Dense {c | Meets 𝒟 c} ∧ IsGδ {c | Meets 𝒟 c} ∧
      (∀ p : Condition, ∃ c, Fragment p c ∧ Meets 𝒟 c) ∧
      ((∀ n, Coordinate n ∈ 𝒟) →
        {c | Generic 𝒟 (Fragments c)} = {c | Meets 𝒟 c}) := by
  let F : Set (Set Condition) := {D ∈ 𝒟 | MathLibrary.Logic.CohenReal.Dense D}
  haveI : Countable F := (hcount.mono (show F ⊆ 𝒟 from fun _ h => h.1)).to_subtype
  have hEq : {c | Meets 𝒟 c} = ⋂ D : F, RequirementOpen D.1 := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hc D
      exact hc D.1 D.2.1 D.2.2
    · intro hc D hD hd
      exact hc ⟨D,hD,hd⟩
  have hdense : Dense {c | Meets 𝒟 c} := by
    rw [hEq]
    exact dense_iInter_of_isOpen (fun D => requirement_open D.1) (fun D => requirement_dense D.1 D.2.2)
  have hgdelta : IsGδ {c | Meets 𝒟 c} := by
    rw [hEq]
    exact IsGδ.iInter_of_isOpen fun D => requirement_open D.1
  refine ⟨hdense,hgdelta,?_,?_⟩
  · intro p
    obtain ⟨c,hp,hc⟩ := hdense.inter_open_nonempty (Cylinder p) (cylinder_open p) ⟨complete p,complete_fragment p⟩
    exact ⟨c,hp,hc⟩
  · intro hcoord
    ext c
    constructor
    · intro hg D hD hd
      obtain ⟨p,hp,hpD⟩ := hg.2 D hD hd
      exact ⟨p,hpD,hp⟩
    · exact (cohen_real_correspondence 𝒟 ∅ hcoord (by simp)).2 c

end MathLibrary.Logic.CohenCategory
