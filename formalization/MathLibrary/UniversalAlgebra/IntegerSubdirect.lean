import MathLibrary.UniversalAlgebra.PrimePowerCongruences
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace MathLibrary.UniversalAlgebra.IntegerSubdirect

open FirstOrder PrimePowerCongruences
open scoped BigOperators
attribute [local instance] additiveStructure coordinate_structure languageQuotientStructure

local instance (priority := 2000) binaryResidueProductStructure :
    additiveLanguage.Structure (∀ n : ℕ, ZMod (2^(n+1))) :=
  coordinate_structure (L:=additiveLanguage) (fun n : ℕ => ZMod (2^(n+1)))

local notation "ConZ" => AlgebraCongruence (interpretedFinitaryOperations additiveLanguage ℤ)

/-- Math Workspace anchor: h-18109e42dbcd9729 integer_nonzero_congruence_generator. -/
theorem integer_nonzero_congruence_generator (C : ConZ) (hC : ⊥ < C) :
    ∃ d : ℕ, 0 < d ∧ ∀ a b : ℤ, C.val.r a b ↔ (d : ℤ) ∣ a-b := by
  let K := (languageCongruenceToAddCon C).addSubgroup
  obtain ⟨g,hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top K).1
    (AddSubgroup.isAddCyclic K)
  rw [← Int.zmultiples_natAbs] at hg
  have hrel (a b : ℤ) : C.val.r a b ↔ (g.natAbs : ℤ) ∣ a-b := by
    rw [additive_congruence_difference]
    change a-b ∈ K ↔ _
    rw [← hg, Int.mem_zmultiples_iff]
  have hd : 0 < g.natAbs := by
    by_contra hn
    have hz : g.natAbs = 0 := by omega
    have he : C = ⊥ := by
      apply Subtype.ext
      ext a b
      rw [AlgebraCongruence.bot_rel_iff,hrel,hz]
      simp [sub_eq_zero]
    exact hC.ne' he
  exact ⟨g.natAbs,hd,hrel⟩

/-- Math Workspace anchor: h-18109e42dbcd9729 finite_nonzero_integer_congruences_common_pair. -/
theorem finite_nonzero_integer_congruences_common_pair {I : Type*} [Finite I]
    (C : I → ConZ) (hC : ∀ i, ⊥ < C i) :
    ∃ a : ℤ, a ≠ 0 ∧ ∀ i, (C i).val.r a 0 := by
  classical
  letI := Fintype.ofFinite I
  choose d hd hrel using fun i => integer_nonzero_congruence_generator (C i) (hC i)
  let w := ∏ i, d i
  have hw : 0 < w := Finset.prod_pos (fun i _ => hd i)
  refine ⟨(w : ℤ),by exact_mod_cast hw.ne',?_⟩
  intro i
  rw [hrel,sub_zero,Int.natCast_dvd_natCast]
  exact Finset.dvd_prod_of_mem d (Finset.mem_univ i)

/-- Math Workspace anchor: h-18109e42dbcd9729 finite_nonzero_integer_congruences_inf_positive. -/
theorem finite_nonzero_integer_congruences_inf_positive {I : Type*} [Finite I]
    (C : I → ConZ) (hC : ∀ i, ⊥ < C i) :
    (⊥ : ConZ) < sInf (Set.range C) := by
  obtain ⟨a,ha,hr⟩ := finite_nonzero_integer_congruences_common_pair C hC
  apply bot_lt_iff_ne_bot.2
  intro he
  have hh : (sInf (Set.range C)).val.r a 0 := by
    apply (AlgebraCongruence.sInf_rel_iff _ _ _ _).2
    rintro _ ⟨i,rfl⟩
    exact hr i
  rw [he, AlgebraCongruence.bot_rel_iff] at hh
  exact ha hh

/-- Math Workspace anchor: h-18109e42dbcd9729 integer_finite_subdirect_has_iso_coordinate. -/
theorem integer_finite_subdirect_has_iso_coordinate {I : Type*} [Finite I]
    (B : I → Type) [∀ i, additiveLanguage.Structure (B i)]
    (f : ℤ →[additiveLanguage] (∀ i, B i)) (hf : Function.Injective f)
    (hs : ∀ i, Function.Surjective (productCoordinateHom f i)) :
    ∃ i, ∃ e : ℤ ≃[additiveLanguage] B i, ∀ a, e a = f a i := by
  classical
  by_contra! hn
  let C := fun i => languageHomKernel (productCoordinateHom f i)
  have hC (i : I) : ⊥ < C i := by
    apply bot_lt_iff_ne_bot.2
    intro h
    have hi := (language_hom_kernel_bottom_iff_injective _).1 h
    let e := algebraHomEquivOfBijective additive_language_algebraic (productCoordinateHom f i)
      ⟨hi,hs i⟩
    obtain ⟨a,ha⟩ := hn i e
    exact ha rfl
  have hpos := finite_nonzero_integer_congruences_inf_positive C hC
  have hbot := (product_hom_kernel_inf_iff_injective f).2 hf
  change sInf (Set.range C) = ⊥ at hbot
  exact hpos.ne' hbot

/-- Math Workspace anchor: h-18109e42dbcd9729 integer_empty_product_not_injective. -/
theorem integer_empty_product_not_injective (B : Empty → Type)
    (f : ℤ → (∀ i, B i)) : ¬ Function.Injective f := by
  intro h
  have he : f 0 = f 1 := funext fun i => i.elim
  exact Int.zero_ne_one (h he)

/-- Math Workspace anchor: h-18109e42dbcd9729 binaryResidueHom. -/
def binaryResidueHom (n : ℕ) : ℤ →[additiveLanguage] ZMod (2^(n+1)) where
  toFun := Int.castAddHom _
  map_fun' := by
    intro k g x
    cases g with
    | zero => exact map_zero _
    | add => exact map_add _ _ _
    | neg => exact map_neg _ _
  map_rel' := fun r _ => Empty.elim r

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_hom_surjective. -/
theorem binary_residue_hom_surjective (n : ℕ) : Function.Surjective (binaryResidueHom n) :=
  ZMod.intCast_surjective

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_hom_kernel. -/
theorem binary_residue_hom_kernel (n : ℕ) (a b : ℤ) :
    (languageHomKernel (binaryResidueHom n)).val.r a b ↔
      ((2^(n+1) : ℕ) : ℤ) ∣ a-b := by
  change (a : ZMod (2^(n+1))) = (b : ZMod (2^(n+1))) ↔ _
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_hom_not_injective. -/
theorem binary_residue_hom_not_injective (n : ℕ) : ¬ Function.Injective (binaryResidueHom n) := by
  intro h
  have he : binaryResidueHom n ((2^(n+1) : ℕ) : ℤ) = binaryResidueHom n 0 :=
    (binary_residue_hom_kernel n _ _).2 (by simp)
  have hz := h he
  have hpos : (0 : ℕ) < 2^(n+1) := pow_pos (by decide) _
  exact (by exact_mod_cast hpos.ne' : ((2^(n+1) : ℕ) : ℤ) ≠ 0) hz

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_kernel_nonzero. -/
theorem binary_residue_kernel_nonzero (n : ℕ) :
    (⊥ : ConZ) < languageHomKernel (binaryResidueHom n) :=
  bot_lt_iff_ne_bot.2 (fun h => binary_residue_hom_not_injective n
    ((language_hom_kernel_bottom_iff_injective _).1 h))

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_zero_class. -/
theorem binary_residue_zero_class (n : ℕ) :
    (languageCongruenceToAddCon (languageHomKernel (binaryResidueHom n))).addSubgroup =
      AddSubgroup.zmultiples ((2^(n+1) : ℕ) : ℤ) := by
  ext a
  change (languageHomKernel (binaryResidueHom n)).val.r a 0 ↔ _
  rw [binary_residue_hom_kernel, sub_zero, Int.mem_zmultiples_iff]

/-- Math Workspace anchor: h-18109e42dbcd9729 integer_binary_divisibility_all_iff_zero. -/
theorem integer_binary_divisibility_all_iff_zero (a : ℤ) :
    (∀ n : ℕ, ((2^(n+1) : ℕ) : ℤ) ∣ a) ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    have hle := Int.natAbs_le_of_dvd_ne_zero (h a.natAbs) ha
    have hh : a.natAbs < 2^a.natAbs := Nat.lt_pow_self (by decide)
    have hlt : a.natAbs < 2^(a.natAbs+1) :=
      lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    simp at hle
    exact hlt.not_ge hle
  · rintro rfl n
    exact dvd_zero _

/-- Math Workspace anchor: h-18109e42dbcd9729 binaryResidueEmbedding. -/
def binaryResidueEmbedding : ℤ →[additiveLanguage] (∀ n : ℕ, ZMod (2^(n+1))) :=
  familyProductHom binaryResidueHom

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_embedding_injective. -/
theorem binary_residue_embedding_injective : Function.Injective binaryResidueEmbedding := by
  intro a b hab
  apply sub_eq_zero.1
  apply (integer_binary_divisibility_all_iff_zero _).1
  intro n
  exact (binary_residue_hom_kernel n a b).1 (congrFun hab n)

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_embedding_subdirect. -/
theorem binary_residue_embedding_subdirect :
    Function.Injective binaryResidueEmbedding ∧
      ∀ n, Function.Surjective (productCoordinateHom binaryResidueEmbedding n) :=
  ⟨binary_residue_embedding_injective,binary_residue_hom_surjective⟩

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_factor_not_isomorphic_coordinate. -/
theorem binary_residue_factor_not_isomorphic_coordinate (n : ℕ) :
    ¬ ∃ e : ℤ ≃[additiveLanguage] ZMod (2^(n+1)), ∀ a, e a = binaryResidueEmbedding a n := by
  rintro ⟨e,he⟩
  apply binary_residue_hom_not_injective n
  intro a b hab
  apply e.toEquiv.injective
  exact (he a).trans (hab.trans (he b).symm)

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_factor_subdirectly_irreducible. -/
theorem binary_residue_factor_subdirectly_irreducible (n : ℕ) :
    IsLanguageSubdirectlyIrreducible additiveLanguage (ZMod (2^(n+1))) :=
  prime_power_subdirectly_irreducible 2 _ (by decide) (Nat.succ_pos n)

/-- Math Workspace anchor: h-18109e42dbcd9729 binary_residue_kernel_inf_bottom. -/
theorem binary_residue_kernel_inf_bottom :
    sInf (Set.range fun n => languageHomKernel (binaryResidueHom n)) = (⊥ : ConZ) :=
  (product_hom_kernel_inf_iff_injective binaryResidueEmbedding).2 binary_residue_embedding_injective

/-- Math Workspace anchor: h-18109e42dbcd9729 integer_not_subdirectly_irreducible. -/
theorem integer_not_subdirectly_irreducible :
    ¬ IsLanguageSubdirectlyIrreducible additiveLanguage ℤ := by
  intro h
  obtain ⟨n,e,he⟩ := h.2 ℕ (fun n => ZMod (2^(n+1))) binaryResidueEmbedding
    binary_residue_embedding_injective binary_residue_hom_surjective
  exact binary_residue_factor_not_isomorphic_coordinate n ⟨e,he⟩

end MathLibrary.UniversalAlgebra.IntegerSubdirect
