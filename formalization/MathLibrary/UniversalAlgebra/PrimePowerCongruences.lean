import MathLibrary.UniversalAlgebra.SubdirectIrreducible
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.Nat.Prime.Basic

namespace MathLibrary.UniversalAlgebra.PrimePowerCongruences

open FirstOrder
universe u
/-- Math Workspace anchor: h-8bc740bc3ee00115 AdditiveSymbol. -/
inductive AdditiveSymbol : ℕ → Type
  | zero : AdditiveSymbol 0
  | add : AdditiveSymbol 2
  | neg : AdditiveSymbol 1

/-- Math Workspace anchor: h-8bc740bc3ee00115 additiveLanguage. -/
def additiveLanguage : Language where
  Functions := AdditiveSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-8bc740bc3ee00115 additiveStructure. -/
@[reducible] def additiveStructure (A : Type u) [AddCommGroup A] :
    additiveLanguage.Structure A where
  funMap := fun f => match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
    | .neg => fun x => -x 0
  RelMap := fun r => Empty.elim r

attribute [local instance] additiveStructure

/-- Math Workspace anchor: h-8bc740bc3ee00115 additive_language_algebraic. -/
theorem additive_language_algebraic : additiveLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

local notation "Con" A => AlgebraCongruence (interpretedFinitaryOperations additiveLanguage A)

/-- Math Workspace anchor: h-8bc740bc3ee00115 languageCongruenceToAddCon. -/
def languageCongruenceToAddCon {A : Type u} [AddCommGroup A] (C : Con A) : AddCon A where
  toSetoid := C.val
  add' := by
    intro w x y z hw hy
    exact C.property.compatible 2
      (Language.Structure.funMap (L:=additiveLanguage) AdditiveSymbol.add) ⟨AdditiveSymbol.add,rfl⟩
      ![w,y] ![x,z] (by
        intro i
        fin_cases i
        · exact hw
        · exact hy)

/-- Math Workspace anchor: h-8bc740bc3ee00115 addConToLanguageCongruence. -/
def addConToLanguageCongruence {A : Type u} [AddCommGroup A] (C : AddCon A) : Con A :=
  ⟨C.toSetoid,⟨C.toSetoid.iseqv,by
    rintro n f ⟨g,rfl⟩ a b h
    cases g with
    | zero => exact C.refl 0
    | add => exact C.add (h 0) (h 1)
    | neg => exact C.neg (h 0)⟩⟩

/-- Math Workspace anchor: h-8bc740bc3ee00115 additiveCongruenceOrderIso. -/
def additiveCongruenceOrderIso (A : Type u) [AddCommGroup A] : (Con A) ≃o AddCon A where
  toFun := languageCongruenceToAddCon
  invFun := addConToLanguageCongruence
  left_inv C := Subtype.ext rfl
  right_inv C := AddCon.ext fun _ _ => Iff.rfl
  map_rel_iff' := by
    intro C D
    rw [AddCon.le_def,AlgebraCongruence.le_iff]
    exact ⟨fun h _ _ => h,fun h => h _ _⟩

/-- Math Workspace anchor: h-8bc740bc3ee00115 additive_congruence_difference. -/
theorem additive_congruence_difference {A : Type u} [AddCommGroup A] (C : Con A) (x y : A) :
    C.val.r x y ↔ x-y ∈ (languageCongruenceToAddCon C).addSubgroup := by
  change languageCongruenceToAddCon C x y ↔ languageCongruenceToAddCon C (x-y) 0
  let c := languageCongruenceToAddCon C
  constructor
  · intro h
    simpa using c.sub h (c.refl y)
  · intro h
    simpa using c.add h (c.refl y)

/-- Math Workspace anchor: h-8bc740bc3ee00115 powerSubgroup. -/
def powerSubgroup (p m j : ℕ) : AddSubgroup (ZMod (p^m)) :=
  (AddSubgroup.zmultiples ((p^j : ℕ) : ℤ)).map (Int.castAddHom _)

/-- Math Workspace anchor: h-8bc740bc3ee00115 zmod_subgroup_eq_power. -/
theorem zmod_subgroup_eq_power (p m : ℕ) (hp : p.Prime) (N : AddSubgroup (ZMod (p^m))) :
    ∃ j ≤ m, N = powerSubgroup p m j := by
  let f := Int.castAddHom (ZMod (p^m))
  let K := N.comap f
  obtain ⟨d,hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top K).1
    (AddSubgroup.isAddCyclic K)
  rw [← Int.zmultiples_natAbs] at hd
  have hker : f.ker ≤ K := by
    intro x hx
    change f x ∈ N
    rw [AddMonoidHom.mem_ker.1 hx]
    exact N.zero_mem
  have hmem : ((p^m : ℕ) : ℤ) ∈ K := by
    apply hker
    change ((p^m : ℕ) : ℤ) ∈ (Int.castAddHom (ZMod (p^m))).ker
    rw [ZMod.ker_intCastAddHom]
    exact AddSubgroup.mem_zmultiples _
  rw [← hd,Int.mem_zmultiples_iff,Int.natCast_dvd_natCast] at hmem
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow hp).1 hmem
  refine ⟨j,hj,?_⟩
  have hm : K.map f = N := AddSubgroup.map_comap_eq_self_of_surjective ZMod.intCast_surjective N
  rw [← hm,← hd,hj']
  rfl

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_subgroup_mem_cast. -/
theorem power_subgroup_mem_cast (p m j : ℕ) (hj : j ≤ m) (a : ℤ) :
    (a : ZMod (p^m)) ∈ powerSubgroup p m j ↔ ((p^j : ℕ) : ℤ) ∣ a := by
  let f := Int.castAddHom (ZMod (p^m))
  let K := AddSubgroup.zmultiples ((p^j : ℕ) : ℤ)
  have hker : f.ker ≤ K := by
    change (Int.castAddHom (ZMod (p^m))).ker ≤ K
    rw [ZMod.ker_intCastAddHom,AddSubgroup.zmultiples_le]
    exact Int.mem_zmultiples_iff.2 (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow p hj))
  change a ∈ (K.map f).comap f ↔ _
  rw [AddSubgroup.comap_map_eq_self hker]
  exact Int.mem_zmultiples_iff

/-- Math Workspace anchor: h-8bc740bc3ee00115 powerCongruence. -/
def powerCongruence (p m j : ℕ) (hj : j ≤ m) : Con (ZMod (p^m)) :=
  languageHomKernel (L:=additiveLanguage) {
    toFun := ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p^j))
    map_fun' := by
      intro n g x
      cases g with
      | zero => exact map_zero _
      | add => exact map_add _ _ _
      | neg => exact map_neg _ _
    map_rel' := fun r _ => Empty.elim r }

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_congruence_relation. -/
theorem power_congruence_relation (p m j : ℕ) (hj : j ≤ m) (a b : ℤ) :
    (powerCongruence p m j hj).val.r (a : ZMod (p^m)) (b : ZMod (p^m)) ↔
      ((p^j : ℕ) : ℤ) ∣ a-b := by
  change ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p^j)) (a : ZMod (p^m)) =
    ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p^j)) (b : ZMod (p^m)) ↔ _
  rw [map_intCast,map_intCast,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_congruence_zero_class. -/
theorem power_congruence_zero_class (p m j : ℕ) (hj : j ≤ m) :
    (languageCongruenceToAddCon (powerCongruence p m j hj)).addSubgroup =
      powerSubgroup p m j := by
  ext x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [power_subgroup_mem_cast p m j hj]
  change (powerCongruence p m j hj).val.r (a : ZMod (p^m)) 0 ↔ _
  rw [← Int.cast_zero, power_congruence_relation]
  simp

/-- Math Workspace anchor: h-8bc740bc3ee00115 all_power_congruences. -/
theorem all_power_congruences (p m : ℕ) (hp : p.Prime) (C : Con (ZMod (p^m))) :
    ∃ j : ℕ, ∃ hj : j ≤ m, C = powerCongruence p m j hj := by
  obtain ⟨j,hj,hN⟩ := zmod_subgroup_eq_power p m hp (languageCongruenceToAddCon C).addSubgroup
  refine ⟨j,hj,Subtype.ext ?_⟩
  ext x y
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  rw [additive_congruence_difference,hN,← Int.cast_sub,power_subgroup_mem_cast p m j hj,
    power_congruence_relation]

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_congruence_le_iff. -/
theorem power_congruence_le_iff {p m j k : ℕ} (hp : p.Prime) (hj : j ≤ m) (hk : k ≤ m) :
    powerCongruence p m j hj ≤ powerCongruence p m k hk ↔ k ≤ j := by
  rw [AlgebraCongruence.le_iff]
  constructor
  · intro h
    have hr := (power_congruence_relation p m j hj ((p^j : ℕ):ℤ) 0).2
      (by simp)
    have hdiv := (power_congruence_relation p m k hk ((p^j : ℕ):ℤ) 0).1 (h _ _ hr)
    rw [sub_zero,Int.natCast_dvd_natCast] at hdiv
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdiv
  · intro h x y hxy
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    rw [power_congruence_relation] at hxy ⊢
    exact dvd_trans (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow p h)) hxy

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_subgroup_le_iff. -/
theorem power_subgroup_le_iff {p m j k : ℕ} (hp : p.Prime) (hj : j ≤ m) (hk : k ≤ m) :
    powerSubgroup p m j ≤ powerSubgroup p m k ↔ k ≤ j := by
  constructor
  · intro h
    have hmem := (power_subgroup_mem_cast p m j hj ((p^j : ℕ) : ℤ)).2 (dvd_refl _)
    have hdiv := (power_subgroup_mem_cast p m k hk ((p^j : ℕ) : ℤ)).1 (h hmem)
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (Int.natCast_dvd_natCast.1 hdiv)
  · intro h x hx
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    apply (power_subgroup_mem_cast p m k hk a).2
    exact dvd_trans (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow p h))
      ((power_subgroup_mem_cast p m j hj a).1 hx)

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_congruence_last. -/
theorem power_congruence_last (p m : ℕ) :
    powerCongruence p m m le_rfl = ⊥ := by
  apply Subtype.ext
  ext x y
  rw [AlgebraCongruence.bot_rel_iff]
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  rw [power_congruence_relation,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_congruence_first. -/
theorem power_congruence_first (p m : ℕ) :
    powerCongruence p m 0 (Nat.zero_le _) = ⊤ := by
  apply le_antisymm le_top
  apply (AlgebraCongruence.le_iff _).2
  intro x y _
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  rw [power_congruence_relation]
  simp

/-- Math Workspace anchor: h-8bc740bc3ee00115 prime_power_minimal_nonzero. -/
theorem prime_power_minimal_nonzero (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    let D := powerCongruence p m (m-1) (by omega)
    ⊥ < D ∧ ∀ C : Con (ZMod (p^m)), ⊥ < C → D ≤ C := by
  dsimp
  constructor
  · apply bot_lt_iff_ne_bot.2
    intro he
    have h' : powerCongruence p m (m-1) (by omega) ≤ powerCongruence p m m le_rfl := by
      rw [he,power_congruence_last]
    have hh' := (power_congruence_le_iff hp (show m-1 ≤ m by omega) le_rfl).1 h'
    omega
  · intro C hC
    obtain ⟨j,hj,rfl⟩ := all_power_congruences p m hp C
    have hj' : j < m := by
      by_contra hn
      have he : j=m := by omega
      subst j
      rw [power_congruence_last] at hC
      exact lt_irrefl _ hC
    exact (power_congruence_le_iff hp (show m-1 ≤ m by omega) hj).2 (by omega)

/-- Math Workspace anchor: h-8bc740bc3ee00115 power_subgroup_last. -/
theorem power_subgroup_last (p m : ℕ) : powerSubgroup p m m = ⊥ := by
  ext x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [power_subgroup_mem_cast p m m le_rfl,AddSubgroup.mem_bot,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Math Workspace anchor: h-8bc740bc3ee00115 prime_power_minimal_nonzero_subgroup. -/
theorem prime_power_minimal_nonzero_subgroup (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ⊥ < powerSubgroup p m (m-1) ∧ ∀ N : AddSubgroup (ZMod (p^m)), ⊥ < N →
      powerSubgroup p m (m-1) ≤ N := by
  constructor
  · apply bot_lt_iff_ne_bot.2
    intro he
    have h : powerSubgroup p m (m-1) ≤ powerSubgroup p m m := by
      rw [he,power_subgroup_last]
    have hh := (power_subgroup_le_iff hp (show m-1 ≤ m by omega) le_rfl).1 h
    omega
  · intro N hN
    obtain ⟨j,hj,rfl⟩ := zmod_subgroup_eq_power p m hp N
    have hj' : j < m := by
      by_contra hn
      have he : j=m := by omega
      subst j
      rw [power_subgroup_last] at hN
      exact lt_irrefl _ hN
    exact (power_subgroup_le_iff hp (show m-1 ≤ m by omega) hj).2 (by omega)

/-- Math Workspace anchor: h-8bc740bc3ee00115 prime_power_not_trivial. -/
theorem prime_power_not_trivial (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    Nontrivial (ZMod (p^m)) := by
  have hpow : 1 < p^m := by
    simpa using Nat.pow_lt_pow_right hp.one_lt hm
  haveI : Fact (1 < p^m) := ⟨hpow⟩
  infer_instance

/-- Math Workspace anchor: h-8bc740bc3ee00115 prime_power_subdirectly_irreducible. -/
theorem prime_power_subdirectly_irreducible (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    IsLanguageSubdirectlyIrreducible additiveLanguage (ZMod (p^m)) := by
  letI := prime_power_not_trivial p m hp hm
  exact (subdirect_irreducible_iff_has_least_congruence additive_language_algebraic).2
    ⟨powerCongruence p m (m-1) (by omega),prime_power_minimal_nonzero p m hp hm⟩

/-- Math Workspace anchor: h-8bc740bc3ee00115 prime_power_simple_iff. -/
theorem prime_power_simple_iff (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    (∀ C : Con (ZMod (p^m)), C = ⊥ ∨ C = ⊤) ↔ m = 1 := by
  constructor
  · intro h
    have hmin := (prime_power_minimal_nonzero p m hp hm).1
    rcases h (powerCongruence p m (m-1) (by omega)) with he|he
    · exact False.elim (hmin.ne' he)
    · have hh : powerCongruence p m 0 (Nat.zero_le _) ≤ powerCongruence p m (m-1) (by omega) := by
        rw [power_congruence_first,he]
      have hle := (power_congruence_le_iff hp (Nat.zero_le m) (show m-1 ≤ m by omega)).1 hh
      omega
  · rintro rfl C
    obtain ⟨j,hj,rfl⟩ := all_power_congruences p 1 hp C
    have hcases : j=0 ∨ j=1 := by omega
    rcases hcases with rfl|rfl
    · exact Or.inr (power_congruence_first p 1)
    · exact Or.inl (power_congruence_last p 1)

end MathLibrary.UniversalAlgebra.PrimePowerCongruences
