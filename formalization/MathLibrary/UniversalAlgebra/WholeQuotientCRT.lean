import MathLibrary.UniversalAlgebra.CongruenceCRT
import MathLibrary.UniversalAlgebra.PrimePowerCongruences
import Mathlib.Data.Nat.Factorization.Basic

namespace MathLibrary.UniversalAlgebra.WholeQuotientCRT

open FirstOrder PrimePowerCongruences
attribute [local instance] languageQuotientStructure coordinate_structure additiveStructure

universe u v w z

section General
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]

local notation "ConA" => AlgebraCongruence (interpretedFinitaryOperations L A)

/-- Math Workspace anchor: h-e4c9c4d63542d741 pairwise_top_all_quotient_tuples_compatible. -/
theorem pairwise_top_all_quotient_tuples_compatible {I : Type z}
    (C : I → ConA) (h : ∀ i j, i ≠ j → C i ⊔ C j = ⊤)
    (q : ∀ i, Quotient (C i).val) : q ∈ compatibleCongruenceSubstructure C := by
  classical
  let a := fun i => (q i).out
  have he : (fun i => Quotient.mk (C i).val (a i)) = q :=
    funext fun i => Quotient.out_eq (q i)
  rw [← he,compatible_congruence_tuple_iff]
  intro i j
  by_cases hij : i=j
  · subst j
    exact (C i ⊔ C i).val.refl' _
  · rw [h i j hij]
    exact congruence_top_rel _ _

/-- Math Workspace anchor: h-e4c9c4d63542d741 pairwise_top_compatible_substructure_eq_top. -/
theorem pairwise_top_compatible_substructure_eq_top {I : Type z}
    (C : I → ConA) (h : ∀ i j, i ≠ j → C i ⊔ C j = ⊤) :
    compatibleCongruenceSubstructure C = ⊤ :=
  le_antisymm le_top (fun q _ => pairwise_top_all_quotient_tuples_compatible C h q)

/-- Math Workspace anchor: h-e4c9c4d63542d741 finite_whole_quotient_diagonal_bijective. -/
theorem finite_whole_quotient_diagonal_bijective [Nonempty A] {I : Type z} [Fintype I]
    (hperm : PairwiseLanguageCongruencePermutes L A) (hdist : CongruenceDistributive L A)
    (C : I → ConA) (h : ∀ i j, i ≠ j → C i ⊔ C j = ⊤) :
    Function.Bijective (finiteQuotientDiagonal C) := by
  refine ⟨finite_quotient_diagonal_injective C,?_⟩
  intro q
  let q' : compatibleCongruenceSubstructure C :=
    ⟨q,pairwise_top_all_quotient_tuples_compatible C h q⟩
  obtain ⟨x,hx⟩ := (finite_compatible_quotient_bijective hperm hdist C).2 q'
  exact ⟨x,congrArg Subtype.val hx⟩

/-- Math Workspace anchor: h-e4c9c4d63542d741 finiteWholeQuotientEquiv. -/
noncomputable def finiteWholeQuotientEquiv [Nonempty A] {I : Type z} [Fintype I]
    (hL : L.IsAlgebraic) (hperm : PairwiseLanguageCongruencePermutes L A)
    (hdist : CongruenceDistributive L A) (C : I → ConA)
    (h : ∀ i j, i ≠ j → C i ⊔ C j = ⊤) :
    Quotient (finiteCongruenceMeet C).val ≃[L] (∀ i, Quotient (C i).val) :=
  algebraHomEquivOfBijective hL (finiteQuotientDiagonal C)
    (finite_whole_quotient_diagonal_bijective hperm hdist C h)

/-- Math Workspace anchor: h-e4c9c4d63542d741 finite_whole_quotient_equiv_apply. -/
theorem finite_whole_quotient_equiv_apply [Nonempty A] {I : Type z} [Fintype I]
    (hL : L.IsAlgebraic) (hperm : PairwiseLanguageCongruencePermutes L A)
    (hdist : CongruenceDistributive L A) (C : I → ConA)
    (h : ∀ i j, i ≠ j → C i ⊔ C j = ⊤) (a : A) :
    finiteWholeQuotientEquiv hL hperm hdist C h
      (Quotient.mk (finiteCongruenceMeet C).val a) =
      fun i => Quotient.mk (C i).val a := rfl

end General

section Cyclic
local notation "Con" n => AlgebraCongruence (interpretedFinitaryOperations additiveLanguage (ZMod n))

/-- Math Workspace anchor: h-e4c9c4d63542d741 additiveMalcevTerm. -/
def additiveMalcevTerm : additiveLanguage.Term (Fin 3) :=
  Language.Term.func AdditiveSymbol.add ![
    Language.Term.func AdditiveSymbol.add ![Language.Term.var 0,
      Language.Term.func AdditiveSymbol.neg ![Language.Term.var 1] ], Language.Term.var 2]

/-- Math Workspace anchor: h-e4c9c4d63542d741 additive_malcev_identities. -/
theorem additive_malcev_identities (A : Type*) [AddCommGroup A] :
    MalcevIdentities (B:=A) additiveMalcevTerm := by
  constructor
  · intro x y
    change x + -y + y = x
    simp [add_assoc]
  · intro x y
    change x + -x + y = y
    simp

/-- Math Workspace anchor: h-e4c9c4d63542d741 additive_congruences_permute. -/
theorem additive_congruences_permute (A : Type*) [AddCommGroup A] :
    PairwiseLanguageCongruencePermutes additiveLanguage A :=
  malcev_term_congruences_permute additiveMalcevTerm (additive_malcev_identities A)

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclicSubgroup. -/
def cyclicSubgroup (n d : ℕ) : AddSubgroup (ZMod n) :=
  (AddSubgroup.zmultiples (d:ℤ)).map (Int.castAddHom _)

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_subgroup_all. -/
theorem cyclic_subgroup_all (n : ℕ) (N : AddSubgroup (ZMod n)) :
    ∃ d : ℕ, d ∣ n ∧ N = cyclicSubgroup n d := by
  let f := Int.castAddHom (ZMod n)
  let K := N.comap f
  obtain ⟨d,hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top K).1
    (AddSubgroup.isAddCyclic K)
  rw [← Int.zmultiples_natAbs] at hd
  have hker : f.ker ≤ K := by
    intro x hx
    change f x ∈ N
    rw [AddMonoidHom.mem_ker.1 hx]
    exact N.zero_mem
  have hmem : (n:ℤ) ∈ K := by
    apply hker
    change (n:ℤ) ∈ (Int.castAddHom (ZMod n)).ker
    rw [ZMod.ker_intCastAddHom]
    exact AddSubgroup.mem_zmultiples _
  rw [← hd,Int.mem_zmultiples_iff,Int.natCast_dvd_natCast] at hmem
  refine ⟨d.natAbs,hmem,?_⟩
  have hm : K.map f = N := AddSubgroup.map_comap_eq_self_of_surjective ZMod.intCast_surjective N
  rw [← hm,← hd]
  rfl

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_subgroup_mem_intCast. -/
theorem cyclic_subgroup_mem_intCast (n d : ℕ) (hd : d ∣ n) (a : ℤ) :
    (a:ZMod n) ∈ cyclicSubgroup n d ↔ (d:ℤ) ∣ a := by
  let f := Int.castAddHom (ZMod n)
  let K := AddSubgroup.zmultiples (d:ℤ)
  have hk : f.ker ≤ K := by
    change (Int.castAddHom (ZMod n)).ker ≤ K
    rw [ZMod.ker_intCastAddHom,AddSubgroup.zmultiples_le]
    exact Int.mem_zmultiples_iff.2 (Int.natCast_dvd_natCast.2 hd)
  change a ∈ (K.map f).comap f ↔ _
  rw [AddSubgroup.comap_map_eq_self hk]
  exact Int.mem_zmultiples_iff

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclicResidueHom. -/
def cyclicResidueHom (n d : ℕ) (hd : d ∣ n) : ZMod n →[additiveLanguage] ZMod d where
  toFun := ZMod.castHom hd (ZMod d)
  map_fun' := by
    intro k g x
    cases g with
    | zero => exact map_zero _
    | add => exact map_add _ _ _
    | neg => exact map_neg _ _
  map_rel' := fun r _ => Empty.elim r

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclicCongruence. -/
def cyclicCongruence (n d : ℕ) (hd : d ∣ n) : Con n :=
  languageHomKernel (cyclicResidueHom n d hd)

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_congruence_rel. -/
theorem cyclic_congruence_rel (n d : ℕ) (hd : d ∣ n) (a b : ℤ) :
    (cyclicCongruence n d hd).val.r (a:ZMod n) (b:ZMod n) ↔ (d:ℤ) ∣ a-b := by
  change ZMod.castHom hd (ZMod d) (a:ZMod n) = ZMod.castHom hd (ZMod d) (b:ZMod n) ↔ _
  rw [map_intCast,map_intCast,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_congruence_all. -/
theorem cyclic_congruence_all (n : ℕ) (C : Con n) :
    ∃ d : ℕ, ∃ hd : d ∣ n, C = cyclicCongruence n d hd := by
  obtain ⟨d,hd,hN⟩ := cyclic_subgroup_all n (languageCongruenceToAddCon C).addSubgroup
  refine ⟨d,hd,Subtype.ext ?_⟩
  ext x y
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  rw [additive_congruence_difference,hN,← Int.cast_sub,cyclic_subgroup_mem_intCast n d hd,
    cyclic_congruence_rel]

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_congruence_le_iff. -/
theorem cyclic_congruence_le_iff {n d e : ℕ} (hd : d ∣ n) (he : e ∣ n) :
    cyclicCongruence n d hd ≤ cyclicCongruence n e he ↔ e ∣ d := by
  rw [AlgebraCongruence.le_iff]
  constructor
  · intro h
    have hr := (cyclic_congruence_rel n d hd (d:ℤ) 0).2 (by simp)
    have he' := (cyclic_congruence_rel n e he (d:ℤ) 0).1 (h _ _ hr)
    simpa [Int.natCast_dvd_natCast] using he'
  · intro h x y hxy
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    rw [cyclic_congruence_rel] at hxy ⊢
    exact dvd_trans (Int.natCast_dvd_natCast.2 h) hxy

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_congruence_sup. -/
theorem cyclic_congruence_sup {n d e : ℕ} (hd : d ∣ n) (he : e ∣ n) :
    cyclicCongruence n d hd ⊔ cyclicCongruence n e he =
      cyclicCongruence n (Nat.gcd d e) ((Nat.gcd_dvd_left d e).trans hd) := by
  apply le_antisymm
  · exact sup_le ((cyclic_congruence_le_iff hd _).2 (Nat.gcd_dvd_left d e))
      ((cyclic_congruence_le_iff he _).2 (Nat.gcd_dvd_right d e))
  · obtain ⟨f,hf,hEq⟩ := cyclic_congruence_all n (cyclicCongruence n d hd ⊔ cyclicCongruence n e he)
    rw [hEq]
    apply (cyclic_congruence_le_iff _ hf).2
    apply Nat.dvd_gcd
    · apply (cyclic_congruence_le_iff hd hf).1
      rw [← hEq]
      exact le_sup_left
    · apply (cyclic_congruence_le_iff he hf).1
      rw [← hEq]
      exact le_sup_right

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_congruence_inf. -/
theorem cyclic_congruence_inf {n d e : ℕ} (hd : d ∣ n) (he : e ∣ n) :
    cyclicCongruence n d hd ⊓ cyclicCongruence n e he =
      cyclicCongruence n (Nat.lcm d e) (Nat.lcm_dvd hd he) := by
  apply le_antisymm
  · obtain ⟨f,hf,hEq⟩ := cyclic_congruence_all n (cyclicCongruence n d hd ⊓ cyclicCongruence n e he)
    rw [hEq]
    apply (cyclic_congruence_le_iff hf _).2
    apply Nat.lcm_dvd
    · apply (cyclic_congruence_le_iff hf hd).1
      rw [← hEq]
      exact inf_le_left
    · apply (cyclic_congruence_le_iff hf he).1
      rw [← hEq]
      exact inf_le_right
  · exact le_inf ((cyclic_congruence_le_iff _ hd).2 (Nat.dvd_lcm_left d e))
      ((cyclic_congruence_le_iff _ he).2 (Nat.dvd_lcm_right d e))

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_congruence_one. -/
theorem cyclic_congruence_one (n : ℕ) : cyclicCongruence n 1 (one_dvd n) = ⊤ := by
  apply le_antisymm le_top
  obtain ⟨d,hd,hEq⟩ := cyclic_congruence_all n (⊤ : Con n)
  rw [hEq]
  exact (cyclic_congruence_le_iff hd _).2 (one_dvd d)

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_congruence_modulus. -/
theorem cyclic_congruence_modulus (n : ℕ) : cyclicCongruence n n (dvd_refl n) = ⊥ := by
  apply le_antisymm _ bot_le
  obtain ⟨d,hd,hEq⟩ := cyclic_congruence_all n (⊥ : Con n)
  rw [hEq]
  exact (cyclic_congruence_le_iff _ hd).2 hd

/-- Math Workspace anchor: h-e4c9c4d63542d741 positive_divisor_gcd_lcm_distrib. -/
theorem positive_divisor_gcd_lcm_distrib {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.lcm (Nat.gcd a b) (Nat.gcd a c) = Nat.gcd a (Nat.lcm b c) := by
  have hab : Nat.gcd a b ≠ 0 := by exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha))
  have hac : Nat.gcd a c ≠ 0 := by exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha))
  have hbc : Nat.lcm b c ≠ 0 := Nat.lcm_ne_zero hb hc
  apply Nat.eq_of_factorization_eq' (Nat.lcm_ne_zero hab hac)
    (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)))
  rw [Nat.factorization_lcm hab hac,Nat.factorization_gcd ha hb,Nat.factorization_gcd ha hc,
    Nat.factorization_gcd ha hbc,Nat.factorization_lcm hb hc]
  ext p
  simp only [Finsupp.inf_apply,Finsupp.sup_apply]
  exact (inf_sup_left _ _ _).symm

/-- Math Workspace anchor: h-e4c9c4d63542d741 finite_cyclic_congruences_distributive. -/
theorem finite_cyclic_congruences_distributive (n : ℕ) (hn : n ≠ 0) :
    CongruenceDistributive additiveLanguage (ZMod n) := by
  intro C D E
  obtain ⟨a,ha,rfl⟩ := cyclic_congruence_all n C
  obtain ⟨b,hb,rfl⟩ := cyclic_congruence_all n D
  obtain ⟨c,hc,rfl⟩ := cyclic_congruence_all n E
  have ha0 : a ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.1 ha)
  have hb0 : b ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.1 hb)
  have hc0 : c ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.1 hc)
  rw [cyclic_congruence_sup,cyclic_congruence_sup,cyclic_congruence_inf,cyclic_congruence_inf,
    cyclic_congruence_sup]
  exact (cyclic_congruence_le_iff _ _).2 (positive_divisor_gcd_lcm_distrib ha0 hb0 hc0 ▸ dvd_refl _)

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixtyModuli. -/
def sixtyModuli : Fin 3 → ℕ := ![3,4,5]

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixty_moduli_dvd. -/
theorem sixty_moduli_dvd (i : Fin 3) : sixtyModuli i ∣ 60 := by
  fin_cases i <;> decide

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixtyCongruences. -/
def sixtyCongruences (i : Fin 3) : Con 60 :=
  cyclicCongruence 60 (sixtyModuli i) (sixty_moduli_dvd i)

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixty_congruences_pairwise_top. -/
theorem sixty_congruences_pairwise_top (i j : Fin 3) (hij : i ≠ j) :
    sixtyCongruences i ⊔ sixtyCongruences j = ⊤ := by
  unfold sixtyCongruences
  rw [cyclic_congruence_sup]
  have hh : (sixtyModuli i).gcd (sixtyModuli j) = 1 := by
    fin_cases i <;> fin_cases j <;> simp_all <;> decide
  simp only [hh]
  exact cyclic_congruence_one 60

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixty_congruence_meet_bottom. -/
theorem sixty_congruence_meet_bottom :
    finiteCongruenceMeet sixtyCongruences = (⊥ : Con 60) := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro x y hxy
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  have h3 := (cyclic_congruence_rel 60 3 (sixty_moduli_dvd 0) a b).1
    ((AlgebraCongruence.le_iff _).1 (finite_congruence_meet_le sixtyCongruences 0) _ _ hxy)
  have h4 := (cyclic_congruence_rel 60 4 (sixty_moduli_dvd 1) a b).1
    ((AlgebraCongruence.le_iff _).1 (finite_congruence_meet_le sixtyCongruences 1) _ _ hxy)
  have h5 := (cyclic_congruence_rel 60 5 (sixty_moduli_dvd 2) a b).1
    ((AlgebraCongruence.le_iff _).1 (finite_congruence_meet_le sixtyCongruences 2) _ _ hxy)
  have hd : (60:ℤ) ∣ a-b := by omega
  apply (AlgebraCongruence.bot_rel_iff _ _ _).2
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hd

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixtyWholeQuotientEquiv. -/
noncomputable def sixtyWholeQuotientEquiv :
    Quotient (finiteCongruenceMeet sixtyCongruences).val ≃[additiveLanguage]
      (∀ i : Fin 3, Quotient (sixtyCongruences i).val) :=
  finiteWholeQuotientEquiv additive_language_algebraic (additive_congruences_permute (ZMod 60))
    (finite_cyclic_congruences_distributive 60 (by decide)) sixtyCongruences sixty_congruences_pairwise_top

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixtyNaturalQuotientHom. -/
noncomputable def sixtyNaturalQuotientHom :
    ZMod 60 →[additiveLanguage] (∀ i : Fin 3, Quotient (sixtyCongruences i).val) :=
  familyProductHom fun i => languageQuotientProjection additive_language_algebraic
    (sixtyCongruences i).property

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixty_natural_quotient_hom_bijective. -/
theorem sixty_natural_quotient_hom_bijective :
    Function.Bijective sixtyNaturalQuotientHom := by
  constructor
  · intro a b hab
    have h : (finiteCongruenceMeet sixtyCongruences).val.r a b := by
      apply (congruence_finset_inf_rel_iff Finset.univ sixtyCongruences a b).2
      intro i _
      exact Quotient.exact (congrFun hab i)
    rw [sixty_congruence_meet_bottom,AlgebraCongruence.bot_rel_iff] at h
    exact h
  · intro q
    obtain ⟨r,hr⟩ := sixtyWholeQuotientEquiv.toEquiv.surjective q
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective r
    exact ⟨a,hr⟩

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixtyNaturalQuotientEquiv. -/
noncomputable def sixtyNaturalQuotientEquiv :
    ZMod 60 ≃[additiveLanguage] (∀ i : Fin 3, Quotient (sixtyCongruences i).val) :=
  algebraHomEquivOfBijective additive_language_algebraic sixtyNaturalQuotientHom
    sixty_natural_quotient_hom_bijective

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixty_natural_quotient_equiv_apply. -/
theorem sixty_natural_quotient_equiv_apply (a : ZMod 60) :
    sixtyNaturalQuotientEquiv a = fun i => Quotient.mk (sixtyCongruences i).val a := rfl

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_residue_surjective. -/
theorem cyclic_residue_surjective (n d : ℕ) (hd : d ∣ n) :
    Function.Surjective (cyclicResidueHom n d hd) := ZMod.castHom_surjective hd

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclicResidueQuotientEquiv. -/
noncomputable def cyclicResidueQuotientEquiv (n d : ℕ) (hd : d ∣ n) :
    Quotient (cyclicCongruence n d hd).val ≃[additiveLanguage] ZMod d where
  toEquiv := Setoid.quotientKerEquivOfSurjective (cyclicResidueHom n d hd)
    (cyclic_residue_surjective n d hd)
  map_fun' := by
    intro k g xs
    let f := cyclicResidueHom n d hd
    change f (Language.Structure.funMap (L:=additiveLanguage) g (fun i => (xs i).out)) =
      Language.Structure.funMap (L:=additiveLanguage) g (fun i => Setoid.kerLift f (xs i))
    have h := f.map_fun' g (fun i => (xs i).out)
    change f (Language.Structure.funMap (L:=additiveLanguage) g (fun i => (xs i).out)) =
      Language.Structure.funMap (L:=additiveLanguage) g (fun i => f (xs i).out) at h
    rw [h]
    congr 1
    funext i
    exact congrArg (Setoid.kerLift f) (Quotient.out_eq (xs i))
  map_rel' := fun r _ => Empty.elim r

/-- Math Workspace anchor: h-e4c9c4d63542d741 cyclic_residue_quotient_equiv_apply. -/
theorem cyclic_residue_quotient_equiv_apply (n d : ℕ) (hd : d ∣ n) (x : ZMod n) :
    cyclicResidueQuotientEquiv n d hd (Quotient.mk (cyclicCongruence n d hd).val x) =
      cyclicResidueHom n d hd x := rfl

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixtyRepresentatives. -/
def sixtyRepresentatives : Fin 3 → ZMod 60 := ![1,3,2]

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixtyQuotientData. -/
def sixtyQuotientData (i : Fin 3) : Quotient (sixtyCongruences i).val :=
  Quotient.mk _ (sixtyRepresentatives i)

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixty_seven_realizes. -/
theorem sixty_seven_realizes :
    ∀ i : Fin 3, Quotient.mk (sixtyCongruences i).val (7:ZMod 60) = sixtyQuotientData i := by
  intro i
  apply Quotient.sound
  fin_cases i
  · exact (cyclic_congruence_rel 60 3 (sixty_moduli_dvd 0) 7 1).2 (by decide)
  · exact (cyclic_congruence_rel 60 4 (sixty_moduli_dvd 1) 7 3).2 (by decide)
  · exact (cyclic_congruence_rel 60 5 (sixty_moduli_dvd 2) 7 2).2 (by decide)

/-- Math Workspace anchor: h-e4c9c4d63542d741 sixty_seven_unique. -/
theorem sixty_seven_unique :
    ∃! a : ZMod 60, ∀ i : Fin 3, Quotient.mk (sixtyCongruences i).val a = sixtyQuotientData i := by
  refine ⟨7,sixty_seven_realizes,?_⟩
  intro a ha
  have h : (finiteCongruenceMeet sixtyCongruences).val.r a 7 := by
    apply (congruence_finset_inf_rel_iff Finset.univ sixtyCongruences a 7).2
    intro i _
    exact Quotient.exact ((ha i).trans (sixty_seven_realizes i).symm)
  rwa [sixty_congruence_meet_bottom,AlgebraCongruence.bot_rel_iff] at h

end Cyclic
end MathLibrary.UniversalAlgebra.WholeQuotientCRT
