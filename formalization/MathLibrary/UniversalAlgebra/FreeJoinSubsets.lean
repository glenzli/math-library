import MathLibrary.UniversalAlgebra.BoolJoinIdentities
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

namespace MathLibrary.UniversalAlgebra.FreeJoinSubsets

open FirstOrder HSPPreservation BoolJoinIdentities
universe x u

attribute [local instance] joinStructure

variable {X : Type x} [DecidableEq X]

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_join. -/
theorem finite_subset_join (F G : Finset X) :
    actualJoin F G = F ∪ G := rfl

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_zero. -/
theorem finite_subset_zero : (actualZero : Finset X) = ∅ := rfl

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_models_bool_theory. -/
theorem finite_subset_models_bool_theory :
    SatisfiesEquations boolJoinTheory (Finset X) := by
  apply join_laws_models_bool_theory
  refine ⟨?_,?_,?_,?_⟩
  · intro F G H; change (F ∪ G) ∪ H = F ∪ (G ∪ H); exact Finset.union_assoc _ _ _
  · intro F G; change F ∪ G = G ∪ F; exact Finset.union_comm _ _
  · intro F; change F ∪ F = F; exact Finset.union_idempotent _
  · intro F; change ∅ ∪ F = F; exact Finset.empty_union _

/-- Math Workspace anchor: h-d5914ef6e855e4f1 singleton_generators_least. -/
theorem singleton_generators_least (S : joinLanguage.Substructure (Finset X))
    (h : ∀ i : X, ({i} : Finset X) ∈ S) : ∀ F : Finset X, F ∈ S := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    exact S.fun_mem JoinSymbol.zero Fin.elim0 (fun i => Fin.elim0 i)
  | @insert i F hi ih =>
    have he : insert i F = ({i} : Finset X) ∪ F := by simp
    rw [he]
    have hm := S.fun_mem JoinSymbol.join ![({i} : Finset X),F] (by
      intro j
      fin_cases j
      · exact h i
      · exact ih)
    exact hm

/-- Math Workspace anchor: h-d5914ef6e855e4f1 singleton_generators_generate. -/
theorem singleton_generators_generate :
    Language.Substructure.closure joinLanguage (Set.range fun i : X => ({i} : Finset X)) = ⊤ := by
  apply top_unique
  intro F _
  exact singleton_generators_least _
    (fun i => Language.Substructure.subset_closure (L:=joinLanguage)
      (show ({i} : Finset X) ∈ Set.range (fun j : X => ({j} : Finset X)) from ⟨i,rfl⟩)) F

/-- Math Workspace anchor: h-d5914ef6e855e4f1 map_join. -/
theorem map_join {A B : Type*} [joinLanguage.Structure A] [joinLanguage.Structure B]
    (f : A →[joinLanguage] B) (a b : A) :
    f (actualJoin a b) = actualJoin (f a) (f b) := by
  unfold actualJoin
  rw [f.map_fun]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Math Workspace anchor: h-d5914ef6e855e4f1 map_zero. -/
theorem map_zero {A B : Type*} [joinLanguage.Structure A] [joinLanguage.Structure B]
    (f : A →[joinLanguage] B) : f actualZero = actualZero := by
  unfold actualZero
  rw [f.map_fun]
  congr 1
  funext j
  exact Fin.elim0 j

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finiteSubsetExtension. -/
noncomputable def finiteSubsetExtension {A : Type u} [joinLanguage.Structure A]
    (hA : SatisfiesEquations boolJoinTheory A) (q : X → A) :
    Finset X →[joinLanguage] A := by
  let h := bool_theory_models_join_laws hA
  letI := lawSemilattice h
  letI := lawOrderBot h
  refine { toFun := fun F => F.sup q, map_fun' := ?_, map_rel' := ?_ }
  · intro n f v
    cases f with
    | zero =>
      change (∅ : Finset X).sup q = _
      rw [Finset.sup_empty]
      change actualZero = _
      unfold actualZero
      congr 1
      funext j
      exact Fin.elim0 j
    | join =>
      change (v 0 ∪ v 1).sup q = _
      rw [Finset.sup_union]
      change actualJoin ((v 0).sup q) ((v 1).sup q) = _
      unfold actualJoin
      congr 1
      funext j
      fin_cases j <;> rfl
  · intro n r
    exact Empty.elim r

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_extension_apply. -/
theorem finite_subset_extension_apply {A : Type u} [joinLanguage.Structure A]
    (hA : SatisfiesEquations boolJoinTheory A) (q : X → A) (F : Finset X) :
    let h := bool_theory_models_join_laws hA
    letI := lawSemilattice h
    letI := lawOrderBot h
    finiteSubsetExtension hA q F = F.sup q := rfl

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_extension_singleton. -/
theorem finite_subset_extension_singleton {A : Type u} [joinLanguage.Structure A]
    (hA : SatisfiesEquations boolJoinTheory A) (q : X → A) (i : X) :
    finiteSubsetExtension hA q {i} = q i := by
  let h := bool_theory_models_join_laws hA
  letI := lawSemilattice h
  letI := lawOrderBot h
  rw [finite_subset_extension_apply]
  exact Finset.sup_singleton

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_hom_ext. -/
theorem finite_subset_hom_ext {A : Type u} [joinLanguage.Structure A]
    (f g : Finset X →[joinLanguage] A)
    (h : ∀ i : X, f {i} = g {i}) : f = g := by
  ext F
  induction F using Finset.induction_on with
  | empty =>
    change f actualZero = g actualZero
    rw [map_zero,map_zero]
  | @insert i F hi ih =>
    have he : insert i F = actualJoin ({i} : Finset X) F := by
      rw [finite_subset_join]
      simp
    rw [he,map_join,map_join,h i,ih]

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_extension_unique. -/
theorem finite_subset_extension_unique {A : Type u} [joinLanguage.Structure A]
    (hA : SatisfiesEquations boolJoinTheory A) (q : X → A) (f : Finset X →[joinLanguage] A)
    (hf : ∀ i : X, f {i} = q i) : f = finiteSubsetExtension hA q :=
  finite_subset_hom_ext f _ (fun i => (hf i).trans (finite_subset_extension_singleton hA q i).symm)

/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_subset_free_universal. -/
theorem finite_subset_free_universal {A : Type u} [joinLanguage.Structure A]
    (hA : SatisfiesEquations boolJoinTheory A) (q : X → A) :
    ∃! f : Finset X →[joinLanguage] A, ∀ i : X, f {i} = q i :=
  ⟨finiteSubsetExtension hA q,finite_subset_extension_singleton hA q,
    fun f hf => finite_subset_extension_unique hA q f hf⟩

omit [DecidableEq X] in
/-- Math Workspace anchor: h-d5914ef6e855e4f1 finite_generator_card. -/
theorem finite_generator_card [Fintype X] : Fintype.card (Finset X) = 2 ^ Fintype.card X :=
  Fintype.card_finset

omit [DecidableEq X] in
/-- Math Workspace anchor: h-d5914ef6e855e4f1 infinite_generators_infinite. -/
theorem infinite_generators_infinite [Infinite X] : Infinite (Finset X) :=
  inferInstance

/-- Math Workspace anchor: h-d5914ef6e855e4f1 leftJoinDepth. -/
def leftJoinDepth {Y : Type x} : joinLanguage.Term Y → ℕ
  | .var _ => 0
  | .func f ts => match f with
    | .zero => 0
    | .join => leftJoinDepth (ts 0) + 1

/-- Math Workspace anchor: h-d5914ef6e855e4f1 iteratedJoin. -/
def iteratedJoin {Y : Type x} (i : Y) : ℕ → joinLanguage.Term Y
  | 0 => .var i
  | n+1 => joinTerm (iteratedJoin i n) (.var i)

/-- Math Workspace anchor: h-d5914ef6e855e4f1 iterated_join_depth. -/
theorem iterated_join_depth {Y : Type x} (i : Y) (n : ℕ) :
    leftJoinDepth (iteratedJoin i n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change leftJoinDepth (iteratedJoin i n) + 1 = n+1
    rw [ih]

/-- Math Workspace anchor: h-d5914ef6e855e4f1 raw_terms_infinite. -/
theorem raw_terms_infinite {Y : Type x} [Nonempty Y] :
    Infinite (joinLanguage.Term Y) := by
  classical
  let i := Classical.choice (inferInstance : Nonempty Y)
  apply Infinite.of_injective (iteratedJoin i)
  intro a b h
  have he := congrArg leftJoinDepth h
  simpa only [iterated_join_depth] using he

end MathLibrary.UniversalAlgebra.FreeJoinSubsets
