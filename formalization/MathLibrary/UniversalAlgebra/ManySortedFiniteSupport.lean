import MathLibrary.UniversalAlgebra.ManySortedFree
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

namespace MathLibrary.UniversalAlgebra.ManySorted
universe u v w z q
variable {S : Type u} {sig : Signature.{u,v} S}

/-- Math Workspace anchor: h-abc5c0b4a41e9086 derives_mono. -/
theorem derives_mono {E F : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (hEF : E ⊆ F) {s : S} {t r : Term sig X s} (h : Derives E X s t r) :
    Derives F X s t r := by
  induction h with
  | axiomInstance e he σ => exact Derives.axiomInstance e (hEF he) σ
  | refl s t => exact Derives.refl s t
  | symm _ ih => exact Derives.symm ih
  | trans _ _ ih₁ ih₂ => exact Derives.trans ih₁ ih₂
  | congr f a b _ ih => exact Derives.congr f a b ih

/-- Math Workspace anchor: h-abc5c0b4a41e9086 derivation_finite_axiom_support. -/
theorem derivation_finite_axiom_support {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    {s : S} {t r : Term sig X s} (h : Derives E X s t r) :
    ∃ F : Finset (Equation.{u,v,q} sig), (↑F : Set (Equation.{u,v,q} sig)) ⊆ E ∧
      Derives (↑F : Set (Equation.{u,v,q} sig)) X s t r := by
  classical
  induction h with
  | axiomInstance e he σ =>
    exact ⟨{e},by intro p hp; have hpe : p=e := Finset.mem_singleton.1 hp; exact hpe.symm ▸ he,
      Derives.axiomInstance e (Finset.mem_singleton_self _) σ⟩
  | refl s t =>
    exact ⟨∅,by simp,Derives.refl s t⟩
  | symm _ ih =>
    obtain ⟨F,hF,hd⟩ := ih
    exact ⟨F,hF,Derives.symm hd⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨F,hF,h₁⟩ := ih₁
    obtain ⟨G,hG,h₂⟩ := ih₂
    refine ⟨F ∪ G,?_,Derives.trans (derives_mono ?_ h₁) (derives_mono ?_ h₂)⟩
    · intro e he
      exact (Finset.mem_union.1 he).elim (fun h => hF h) (fun h => hG h)
    · intro e he; exact Finset.mem_union_left _ he
    · intro e he; exact Finset.mem_union_right _ he
  | congr f a b _ ih =>
    choose F hF hd using ih
    let G := Finset.univ.biUnion F
    refine ⟨G,?_,Derives.congr f a b ?_⟩
    · intro e he
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.1 he
      exact hF i hi
    · intro i
      apply derives_mono _ (hd i)
      intro e he
      exact Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,he⟩

/-- Math Workspace anchor: h-abc5c0b4a41e9086 derivation_finite_axiom_support_iff. -/
theorem derivation_finite_axiom_support_iff {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    {s : S} {t r : Term sig X s} :
    Derives E X s t r ↔ ∃ F : Finset (Equation.{u,v,q} sig),
      (↑F : Set (Equation.{u,v,q} sig)) ⊆ E ∧
        Derives (↑F : Set (Equation.{u,v,q} sig)) X s t r :=
  ⟨derivation_finite_axiom_support,fun ⟨_,hF,hd⟩ => derives_mono hF hd⟩

/-- Math Workspace anchor: h-abc5c0b4a41e9086 SemanticConsequence. -/
def SemanticConsequence (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    {s : S} (t r : Term sig X s) : Prop :=
  ∀ (A : Algebra.{u,v,max u v w} sig), Models A E →
    ∀ a : ∀ s, X s → A.Carrier s, eval A a t = eval A a r

/-- Math Workspace anchor: h-abc5c0b4a41e9086 semantic_consequence_finite_support. -/
theorem semantic_consequence_finite_support {E : Set (Equation.{u,v,q} sig)}
    {X : S → Type w} {s : S} {t r : Term sig X s}
    (h : SemanticConsequence E t r) :
    ∃ F : Finset (Equation.{u,v,q} sig), (↑F : Set (Equation.{u,v,q} sig)) ⊆ E ∧
      SemanticConsequence (↑F : Set (Equation.{u,v,q} sig)) t r := by
  obtain ⟨F,hF,hd⟩ := derivation_finite_axiom_support
    ((many_sorted_equational_completeness E t r).2 h)
  exact ⟨F,hF,(many_sorted_equational_completeness _ t r).1 hd⟩

/-- Math Workspace anchor: h-abc5c0b4a41e9086 semantic_consequence_finite_support_iff. -/
theorem semantic_consequence_finite_support_iff {E : Set (Equation.{u,v,q} sig)}
    {X : S → Type w} {s : S} (t r : Term sig X s) :
    SemanticConsequence E t r ↔
      ∃ F : Finset (Equation.{u,v,q} sig), (↑F : Set (Equation.{u,v,q} sig)) ⊆ E ∧
        SemanticConsequence (↑F : Set (Equation.{u,v,q} sig)) t r := by
  constructor
  · exact semantic_consequence_finite_support
  · rintro ⟨F,hF,h⟩ A hA a
    exact h A (fun e he => hA e (hF he)) a

end MathLibrary.UniversalAlgebra.ManySorted
