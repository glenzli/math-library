import MathLibrary.UniversalAlgebra.CompatibleQuotients
import MathLibrary.UniversalAlgebra.CongruenceFamilyJoins
import MathLibrary.UniversalAlgebra.BirkhoffSubdirect
import Mathlib.Data.Finset.Lattice.Fold

namespace MathLibrary.UniversalAlgebra
open FirstOrder
universe u v w z
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]
attribute [local instance] languageQuotientStructure coordinate_structure
local notation "Con(" M ")" => AlgebraCongruence (interpretedFinitaryOperations L M)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 congruence_inf_val. -/
theorem congruence_inf_val (C D : Con(A)) : (C ⊓ D).val = C.val ⊓ D.val := by
  let M : Con(A) := ⟨C.val ⊓ D.val,language_congruence_inf C.property D.property⟩
  have he : C ⊓ D = M := le_antisymm
    (show (C ⊓ D).val ≤ C.val ⊓ D.val from le_inf
      (show C ⊓ D ≤ C from inf_le_left)
      (show C ⊓ D ≤ D from inf_le_right))
    (le_inf (show M.val ≤ C.val from inf_le_left) (show M.val ≤ D.val from inf_le_right))
  exact congrArg Subtype.val he

/-- Math Workspace anchor: h-651b8d5bbd37aa68 congruence_sup_val. -/
theorem congruence_sup_val (C D : Con(A)) : (C ⊔ D).val = C.val ⊔ D.val := by
  let M : Con(A) := ⟨C.val ⊔ D.val,language_congruence_sup C.property D.property⟩
  have he : C ⊔ D = M := le_antisymm
    (sup_le (show C.val ≤ M.val from le_sup_left) (show D.val ≤ M.val from le_sup_right))
    (show M.val ≤ (C ⊔ D).val from sup_le
      (show C ≤ C ⊔ D from le_sup_left)
      (show D ≤ C ⊔ D from le_sup_right))
  exact congrArg Subtype.val he

/-- Math Workspace anchor: h-651b8d5bbd37aa68 congruence_finset_inf_rel_iff. -/
theorem congruence_finset_inf_rel_iff {I : Type z} (s : Finset I)
    (C : I → Con(A)) (a b : A) :
    (s.inf C).val.r a b ↔ ∀ i ∈ s, (C i).val.r a b := by
  have he : s.inf C = sInf (C '' (↑s : Set I)) := by
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨i,hi,rfl⟩
      exact Finset.inf_le hi
    · apply Finset.le_inf
      intro i hi
      exact sInf_le ⟨i,hi,rfl⟩
  rw [he,AlgebraCongruence.sInf_rel_iff]
  constructor
  · intro h i hi
    exact h _ ⟨i,hi,rfl⟩
  · intro h D hD
    obtain ⟨i,hi,rfl⟩ := hD
    exact h i hi

/-- Math Workspace anchor: h-651b8d5bbd37aa68 CongruenceDistributive. -/
def CongruenceDistributive (L : Language.{u,v}) (A : Type w) [L.Structure A] : Prop :=
  ∀ C D E : AlgebraCongruence (interpretedFinitaryOperations L A),
    (C ⊔ D) ⊓ (C ⊔ E) ≤ C ⊔ (D ⊓ E)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 congruenceDistribLattice. -/
@[reducible] def congruenceDistribLattice (h : CongruenceDistributive L A) : DistribLattice (Con(A)) :=
  { (inferInstance : Lattice (Con(A))) with le_sup_inf := h }

/-- Math Workspace anchor: h-651b8d5bbd37aa68 RepresentativeCompatibility. -/
def RepresentativeCompatibility {I : Type z} (C : I → Con(A)) (a : I → A) : Prop :=
  ∀ i j, (C i ⊔ C j).val.r (a i) (a j)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 RepresentativeGluing. -/
def RepresentativeGluing (L : Language.{u,v}) (A : Type w) [L.Structure A] (n : ℕ) : Prop :=
  ∀ (C : Fin n → AlgebraCongruence (interpretedFinitaryOperations L A)) (a : Fin n → A),
    RepresentativeCompatibility C a → ∃ u : A, ∀ i, (C i).val.r u (a i)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 congruence_permutable_from_three_gluing. -/
theorem congruence_permutable_from_three_gluing (h : RepresentativeGluing L A 3) :
    PairwiseLanguageCongruencePermutes L A := by
  intro r s hr hs
  let C : Con(A) := ⟨r,hr⟩
  let D : Con(A) := ⟨s,hs⟩
  apply (setoid_permutes_iff_comp_eq_sup r s).2
  funext a b
  apply propext
  refine ⟨setoid_comp_le_sup r s a b,?_⟩
  intro hab
  have hab' : (C ⊔ D).val.r a b := by rwa [congruence_sup_val]
  have hc : RepresentativeCompatibility ![C,D,⊤] ![a,b,a] := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact (C ⊔ C).val.refl' a
    · exact hab'
    · change (C ⊔ (⊤ : Con(A))).val.r a a
      rw [sup_top_eq]
    · change (D ⊔ C).val.r b a
      rw [sup_comm]
      exact (C ⊔ D).val.symm' hab'
    · exact (D ⊔ D).val.refl' b
    · change (D ⊔ (⊤ : Con(A))).val.r b a
      rw [sup_top_eq]
      exact congruence_top_rel (S:=interpretedFinitaryOperations L A) _ _
    · change ((⊤ : Con(A)) ⊔ C).val.r a a
      rw [top_sup_eq]
    · change ((⊤ : Con(A)) ⊔ D).val.r a b
      rw [top_sup_eq]
      exact congruence_top_rel (S:=interpretedFinitaryOperations L A) _ _
    · change ((⊤ : Con(A)) ⊔ ⊤).val.r a a
      rw [top_sup_eq]
  obtain ⟨u,hu⟩ := h _ _ hc
  exact ⟨u,r.symm' (hu 0),hu 1⟩

/-- Math Workspace anchor: h-651b8d5bbd37aa68 congruence_distributive_from_three_gluing. -/
theorem congruence_distributive_from_three_gluing (h : RepresentativeGluing L A 3) :
    CongruenceDistributive L A := by
  intro C D E
  apply (AlgebraCongruence.le_iff _).2
  intro a b hab
  rw [congruence_inf_val] at hab
  have habD : (C ⊔ D).val.r a b := hab.1
  have habE : (C ⊔ E).val.r a b := hab.2
  have hc : RepresentativeCompatibility ![D,E,C] ![b,b,a] := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact (D ⊔ D).val.refl' b
    · exact (D ⊔ E).val.refl' b
    · exact (show (D ⊔ C).val.r b a from by rw [sup_comm]; exact (C ⊔ D).val.symm' habD)
    · exact (E ⊔ D).val.refl' b
    · exact (E ⊔ E).val.refl' b
    · exact (show (E ⊔ C).val.r b a from by rw [sup_comm]; exact (C ⊔ E).val.symm' habE)
    · exact habD
    · exact habE
    · exact (C ⊔ C).val.refl' a
  obtain ⟨u,hu⟩ := h _ _ hc
  have hC : C.val.r a u := C.val.symm' (hu 2)
  have hDE : (D ⊓ E).val.r u b := by
    rw [congruence_inf_val]
    exact ⟨hu 0,hu 1⟩
  exact (C ⊔ (D ⊓ E)).val.trans'
    ((AlgebraCongruence.le_iff _).1 le_sup_left _ _ hC)
    ((AlgebraCongruence.le_iff _).1 le_sup_right _ _ hDE)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_representative_gluing. -/
theorem finite_representative_gluing [Nonempty A] {I : Type z}
    (hperm : PairwiseLanguageCongruencePermutes L A) (hdist : CongruenceDistributive L A)
    (C : I → Con(A)) (a : I → A) (h : RepresentativeCompatibility C a) (s : Finset I) :
    ∃ u : A, ∀ i ∈ s, (C i).val.r u (a i) := by
  classical
  letI : DistribLattice (Con(A)) := congruenceDistribLattice hdist
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.choice inferInstance,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := ih
    have hjoin : (s.inf C ⊔ C i).val.r b (a i) := by
      have he : s.inf C ⊔ C i = s.inf (fun j => C j ⊔ C i) :=
        Finset.inf_sup_distrib_right s C (C i)
      rw [he]
      apply (congruence_finset_inf_rel_iff s _ _ _).2
      intro j hj
      exact (C j ⊔ C i).val.trans'
        ((AlgebraCongruence.le_iff _).1 le_sup_left _ _ (hb j hj)) (h j i)
    rw [congruence_sup_val] at hjoin
    have he := (setoid_permutes_iff_comp_eq_sup (s.inf C).val (C i).val).1
      (hperm _ _ (s.inf C).property (C i).property)
    rw [← he] at hjoin
    obtain ⟨u,hu,hui⟩ := hjoin
    refine ⟨u,?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl|hj
    · exact hui
    · exact (C j).val.trans' ((C j).val.symm'
        ((congruence_finset_inf_rel_iff s C b u).1 hu j hj)) (hb j hj)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_congruence_gluing_criterion. -/
theorem finite_congruence_gluing_criterion [Nonempty A] :
    (∀ n, RepresentativeGluing L A n) ↔
      PairwiseLanguageCongruencePermutes L A ∧ CongruenceDistributive L A := by
  constructor
  · intro h
    exact ⟨congruence_permutable_from_three_gluing (h 3),congruence_distributive_from_three_gluing (h 3)⟩
  · rintro ⟨hp,hd⟩ n C a ha
    obtain ⟨u,hu⟩ := finite_representative_gluing hp hd C a ha Finset.univ
    exact ⟨u,fun i => hu i (Finset.mem_univ i)⟩

/-- Math Workspace anchor: h-651b8d5bbd37aa68 three_congruence_gluing_criterion. -/
theorem three_congruence_gluing_criterion [Nonempty A] :
    RepresentativeGluing L A 3 ↔
      PairwiseLanguageCongruencePermutes L A ∧ CongruenceDistributive L A :=
  ⟨fun h => ⟨congruence_permutable_from_three_gluing h,congruence_distributive_from_three_gluing h⟩,
    fun h => (finite_congruence_gluing_criterion.2 h) 3⟩

/-- Math Workspace anchor: h-651b8d5bbd37aa68 compatibleCongruenceSubstructure. -/
noncomputable def compatibleCongruenceSubstructure {I : Type z} (C : I → Con(A)) :
    L.Substructure (∀ i, Quotient (C i).val) where
  carrier := {q | ∀ i j,
    Setoid.map_of_le (show C i ≤ C i ⊔ C j from le_sup_left) (q i) =
    Setoid.map_of_le (show C j ≤ C i ⊔ C j from le_sup_right) (q j)}
  fun_mem f x hx := by
    intro i j
    change Setoid.map_of_le (show C i ≤ C i ⊔ C j from le_sup_left)
      (Language.Structure.funMap f (fun k => x k i)) =
      Setoid.map_of_le (show C j ≤ C i ⊔ C j from le_sup_right)
      (Language.Structure.funMap f (fun k => x k j))
    rw [quotient_coarsen_preserves (C i).property (C i ⊔ C j).property,
      quotient_coarsen_preserves (C j).property (C i ⊔ C j).property]
    congr 1
    funext k
    exact hx k i j

/-- Math Workspace anchor: h-651b8d5bbd37aa68 compatible_congruence_tuple_iff. -/
theorem compatible_congruence_tuple_iff {I : Type z} (C : I → Con(A)) (a : I → A) :
    (fun i => Quotient.mk (C i).val (a i)) ∈ compatibleCongruenceSubstructure C ↔
      RepresentativeCompatibility C a := by
  constructor
  · intro h i j
    exact Quotient.exact (h i j)
  · intro h i j
    exact Quotient.sound (h i j)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 QuotientGluing. -/
def QuotientGluing (L : Language.{u,v}) (A : Type w) [L.Structure A] (n : ℕ) : Prop :=
  ∀ (C : Fin n → AlgebraCongruence (interpretedFinitaryOperations L A))
    (q : ∀ i, Quotient (C i).val),
    q ∈ compatibleCongruenceSubstructure C →
    ∃ a : A, ∀ i, Quotient.mk (C i).val a = q i

/-- Math Workspace anchor: h-651b8d5bbd37aa68 quotient_gluing_iff_representative_gluing. -/
theorem quotient_gluing_iff_representative_gluing (n : ℕ) :
    QuotientGluing L A n ↔ RepresentativeGluing L A n := by
  constructor
  · intro h C a ha
    obtain ⟨u,hu⟩ := h C (fun i => Quotient.mk (C i).val (a i))
      ((compatible_congruence_tuple_iff C a).2 ha)
    exact ⟨u,fun i => Quotient.exact (hu i)⟩
  · intro h C q hq
    let a : Fin n → A := fun i => (q i).out
    have ha : (fun i => Quotient.mk (C i).val (a i)) = q :=
      funext fun i => Quotient.out_eq (q i)
    have hc := (compatible_congruence_tuple_iff C a).1 (ha.symm ▸ hq)
    obtain ⟨u,hu⟩ := h C a hc
    exact ⟨u,fun i => (Quotient.sound (hu i)).trans (Quotient.out_eq (q i))⟩

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_quotient_gluing_criterion. -/
theorem finite_quotient_gluing_criterion [Nonempty A] :
    (∀ n, QuotientGluing L A n) ↔
      PairwiseLanguageCongruencePermutes L A ∧ CongruenceDistributive L A := by
  constructor
  · intro h
    exact finite_congruence_gluing_criterion.1
      (fun n => (quotient_gluing_iff_representative_gluing n).1 (h n))
  · intro h n
    exact (quotient_gluing_iff_representative_gluing n).2
      (finite_congruence_gluing_criterion.2 h n)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 three_quotient_gluing_criterion. -/
theorem three_quotient_gluing_criterion [Nonempty A] :
    QuotientGluing L A 3 ↔
      PairwiseLanguageCongruencePermutes L A ∧ CongruenceDistributive L A :=
  (quotient_gluing_iff_representative_gluing 3).trans three_congruence_gluing_criterion

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finiteCongruenceMeet. -/
noncomputable def finiteCongruenceMeet {I : Type z} [Fintype I] (C : I → Con(A)) : Con(A) :=
  Finset.univ.inf C

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_congruence_meet_le. -/
theorem finite_congruence_meet_le {I : Type z} [Fintype I] (C : I → Con(A)) (i : I) :
    finiteCongruenceMeet C ≤ C i :=
  Finset.inf_le (Finset.mem_univ i)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finiteQuotientDiagonal. -/
noncomputable def finiteQuotientDiagonal {I : Type z} [Fintype I]
    (C : I → Con(A)) :
    Quotient (finiteCongruenceMeet C).val →[L] (∀ i, Quotient (C i).val) :=
  familyProductHom fun i => quotientCoarseningHom (finiteCongruenceMeet C).property
    (C i).property (finite_congruence_meet_le C i)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_quotient_diagonal_mk. -/
theorem finite_quotient_diagonal_mk {I : Type z} [Fintype I]
    (C : I → Con(A)) (a : A) :
    finiteQuotientDiagonal C (Quotient.mk (finiteCongruenceMeet C).val a) =
      fun i => Quotient.mk (C i).val a := rfl

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_quotient_diagonal_injective. -/
theorem finite_quotient_diagonal_injective {I : Type z} [Fintype I]
    (C : I → Con(A)) : Function.Injective (finiteQuotientDiagonal C) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  apply Quotient.sound
  apply (congruence_finset_inf_rel_iff Finset.univ C a b).2
  intro i hi
  exact Quotient.exact (congrFun h i)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_quotient_diagonal_mem_compatible. -/
theorem finite_quotient_diagonal_mem_compatible {I : Type z} [Fintype I]
    (C : I → Con(A)) (q : Quotient (finiteCongruenceMeet C).val) :
    finiteQuotientDiagonal C q ∈ compatibleCongruenceSubstructure C := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
  rw [finite_quotient_diagonal_mk,compatible_congruence_tuple_iff]
  intro i j
  exact (C i ⊔ C j).val.refl' a

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finiteCompatibleQuotientMap. -/
noncomputable def finiteCompatibleQuotientMap {I : Type z} [Fintype I]
    (C : I → Con(A)) :
    Quotient (finiteCongruenceMeet C).val →[L] compatibleCongruenceSubstructure C :=
  Language.Hom.codRestrict _ (finiteQuotientDiagonal C) (finite_quotient_diagonal_mem_compatible C)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_compatible_quotient_bijective. -/
theorem finite_compatible_quotient_bijective [Nonempty A] {I : Type z} [Fintype I]
    (hperm : PairwiseLanguageCongruencePermutes L A) (hdist : CongruenceDistributive L A)
    (C : I → Con(A)) : Function.Bijective (finiteCompatibleQuotientMap C) := by
  refine ⟨fun x y h => finite_quotient_diagonal_injective C (congrArg Subtype.val h),?_⟩
  intro q
  let a : I → A := fun i => (q.val i).out
  have ha : (fun i => Quotient.mk (C i).val (a i)) = q.val :=
    funext fun i => Quotient.out_eq (q.val i)
  have hc : RepresentativeCompatibility C a :=
    (compatible_congruence_tuple_iff C a).1 (ha.symm ▸ q.property)
  obtain ⟨u,hu⟩ := finite_representative_gluing hperm hdist C a hc Finset.univ
  refine ⟨Quotient.mk (finiteCongruenceMeet C).val u,Subtype.ext ?_⟩
  change finiteQuotientDiagonal C (Quotient.mk (finiteCongruenceMeet C).val u) = q.val
  rw [finite_quotient_diagonal_mk,← ha]
  exact funext fun i => Quotient.sound (hu i (Finset.mem_univ i))

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finiteCompatibleQuotientEquiv. -/
noncomputable def finiteCompatibleQuotientEquiv [Nonempty A] {I : Type z} [Fintype I]
    (hL : L.IsAlgebraic) (hperm : PairwiseLanguageCongruencePermutes L A)
    (hdist : CongruenceDistributive L A) (C : I → Con(A)) :
    Quotient (finiteCongruenceMeet C).val ≃[L] compatibleCongruenceSubstructure C :=
  algebraHomEquivOfBijective hL (finiteCompatibleQuotientMap C)
    (finite_compatible_quotient_bijective hperm hdist C)

/-- Math Workspace anchor: h-651b8d5bbd37aa68 finite_compatible_quotient_equiv_mk. -/
theorem finite_compatible_quotient_equiv_mk [Nonempty A] {I : Type z} [Fintype I]
    (hL : L.IsAlgebraic) (hperm : PairwiseLanguageCongruencePermutes L A)
    (hdist : CongruenceDistributive L A) (C : I → Con(A)) (a : A) :
    (finiteCompatibleQuotientEquiv hL hperm hdist C
      (Quotient.mk (finiteCongruenceMeet C).val a)).val =
      fun i => Quotient.mk (C i).val a := rfl

end MathLibrary.UniversalAlgebra
