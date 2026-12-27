import MathLibrary.UniversalAlgebra.AffineLocalProduct
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Subdirect irreducibility and the one-dimensional local socle

For the finite-algebra criterion, subdirect irreducibility is stated as the
existence of a least nonzero actual congruence. The corresponding operator
submodule lattice is the real lattice, not a proxy for it.
-/

namespace MathLibrary.UniversalAlgebra
universe u v

section ModuleCriterion

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Math Workspace anchor: h-49e442bc1f11b32f The actual least-nonzero-element condition on the submodule lattice. -/
def HasLeastNonzeroSubmodule (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ W : Submodule R M, W ≠ ⊥ ∧ ∀ N : Submodule R M, N ≠ ⊥ → W ≤ N

/-- Math Workspace anchor: h-49e442bc1f11b32f A faithful module over a finite ring with a monolith forces the ring local. -/
theorem least_nonzero_submodule_forces_local [Finite R] [Nontrivial R]
    [FaithfulSMul R M] (h : HasLeastNonzeroSubmodule R M) : IsLocalRing R := by
  classical
  letI : Finite (MaximalSpectrum R) := finite_maximal_spectrum_finite R
  letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  letI : Nonempty (MaximalSpectrum R) := finite_maximal_spectrum_nonempty R
  obtain ⟨k,hk,hzero⟩ := finite_jacobson_power_zero R
  let E := maximal_power_product_equiv R k hzero
  let e := product_coordinate_idempotent E
  let he := product_coordinate_idempotents E
  obtain ⟨W,hW,hmin⟩ := h
  have hnonzero (i : MaximalSpectrum R) :
      (projected_submodule (A := M) (e i)) ≠ ⊥ := by
    letI : IsLocalRing (R ⧸ i.asIdeal ^ k) := maximal_power_quotient_local R i hk
    have hi := product_coordinate_idempotent_nonzero E i
    haveI := projected_submodule_nontrivial (A := M) (e i) (he.idem i) hi
    exact Submodule.nontrivial_iff_ne_bot.mp inferInstance
  haveI : Subsingleton (MaximalSpectrum R) := by
    constructor
    intro i j
    by_contra hij
    have hWi := hmin _ (hnonzero i)
    have hWj := hmin _ (hnonzero j)
    apply hW
    apply le_antisymm _ bot_le
    intro x hx
    have hi : e i • x = x := hWi hx
    have hz : e i • x = 0 :=
      projected_point_of_other he hij ⟨x, hWj hx⟩
    simpa using hi.symm.trans hz
  exact IsLocalRing.of_singleton_maximalSpectrum

section Local

variable [IsLocalRing R]

/-- Math Workspace anchor: h-49e442bc1f11b32f The socle candidate is exactly the submodule killed by the actual maximal ideal. -/
abbrev local_annihilator_space (R : Type u) (M : Type v) [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] : Submodule R M :=
  Submodule.torsionBySet R M (IsLocalRing.maximalIdeal R : Set R)

/-- Math Workspace anchor: h-49e442bc1f11b32f Membership in the actual socle candidate is precisely annihilation by every maximal-ideal element. -/
theorem mem_local_annihilator_space (x : M) :
    x ∈ local_annihilator_space R M ↔
      ∀ r ∈ IsLocalRing.maximalIdeal R, r • x = 0 := by
  rw [Submodule.mem_torsionBySet_iff]
  exact Subtype.forall

/-- Math Workspace anchor: h-49e442bc1f11b32f The actual residue-field action is the inherited quotient action. -/
theorem local_annihilator_residue_smul (r : R) (x : local_annihilator_space R M) :
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) • x = r • x :=
  Submodule.torsionBySet.mk_smul _ _ _

/-- Math Workspace anchor: h-49e442bc1f11b32f The actual local maximal ideal has a positive nilpotent exponent. -/
theorem finite_local_maximal_power_zero [Finite R] :
    ∃ k : ℕ, 0 < k ∧ (IsLocalRing.maximalIdeal R) ^ k = ⊥ := by
  obtain ⟨k,hk,hzero⟩ := finite_jacobson_power_zero R
  exact ⟨k,hk, (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top) ▸ hzero⟩

/-- Math Workspace anchor: h-49e442bc1f11b32f The final nonzero term in the maximal-ideal-power chain meets the annihilator space. -/
theorem local_annihilator_meets_nonzero [Finite R] (N : Submodule R M) (hN : N ≠ ⊥) :
    N ⊓ local_annihilator_space R M ≠ ⊥ := by
  classical
  let m := IsLocalRing.maximalIdeal R
  obtain ⟨k,hk,hzero⟩ := finite_local_maximal_power_zero (R := R)
  have hex : ∃ j : ℕ, m ^ j • N = ⊥ := by
    refine ⟨k, ?_⟩
    change m ^ k = ⊥ at hzero
    rw [hzero]
    simp
  let n := Nat.find hex
  have hz : m ^ n • N = ⊥ := Nat.find_spec hex
  have hn : n ≠ 0 := by
    intro hn
    rw [hn, pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hz
    exact hN hz
  let j := n - 1
  have hj : j < n := by dsimp [j]; omega
  have hstep : j + 1 = n := by dsimp [j]; omega
  have hjnonzero : m ^ j • N ≠ ⊥ := Nat.find_min hex hj
  have hkill : m • (m ^ j • N) = ⊥ := by
    rw [← Submodule.mul_smul, ← pow_succ', hstep, hz]
  have hsub : m ^ j • N ≤ N := Submodule.smul_le_right
  have hsoc : m ^ j • N ≤ local_annihilator_space R M := by
    intro x hx
    apply (mem_local_annihilator_space x).mpr
    intro r hr
    have hh := Submodule.smul_mem_smul hr hx
    change r • x ∈ m • (m ^ j • N) at hh
    rwa [hkill, Submodule.mem_bot] at hh
  intro h
  apply hjnonzero
  exact le_bot_iff.mp (h ▸ le_inf hsub hsoc)

/-- Math Workspace anchor: h-49e442bc1f11b32f On a nonzero finite local module the actual annihilator is nonzero. -/
theorem local_annihilator_nonzero [Finite R] [Nontrivial M] :
    local_annihilator_space R M ≠ ⊥ := by
  simpa only [top_inf_eq] using
    local_annihilator_meets_nonzero (⊤ : Submodule R M) top_ne_bot

/-- Math Workspace anchor: h-49e442bc1f11b32f The actual local annihilator is semisimple over the original scalar ring,
because its quotient action is over the residue field. -/
theorem local_annihilator_semisimple :
    IsSemisimpleModule R (local_annihilator_space R M) := by
  letI : Field (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  have h := Submodule.torsionBySet_isTorsionBySet (R := R) (M := M)
    (IsLocalRing.maximalIdeal R : Set R)
  exact (Module.IsTorsionBySet.isSemisimpleModule_iff h).mp inferInstance

/-- Math Workspace anchor: h-49e442bc1f11b32f Over the residue field, dimension one is exactly simplicity of the
original annihilator submodule. -/
theorem local_annihilator_simple_iff_one :
    IsSimpleModule R (local_annihilator_space R M) ↔
      Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) (local_annihilator_space R M) = 1 := by
  letI : Field (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  have h := Submodule.torsionBySet_isTorsionBySet (R := R) (M := M)
    (IsLocalRing.maximalIdeal R : Set R)
  exact (h.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).trans
    isSimpleModule_iff_finrank_eq_one

/-- Math Workspace anchor: h-49e442bc1f11b32f Every actual simple submodule lies in the annihilator. -/
theorem local_simple_submodule_le_annihilator [Finite R] {N : Submodule R M}
    (hN : IsSimpleModule R N) : N ≤ local_annihilator_space R M := by
  have ha : IsAtom N := isSimpleModule_iff_isAtom.mp hN
  have hm := local_annihilator_meets_nonzero N ha.ne_bot
  have hle : N ⊓ local_annihilator_space R M = N :=
    ha.le_iff_eq hm |>.mp inf_le_left
  exact hle ▸ inf_le_right

/-- Math Workspace anchor: h-49e442bc1f11b32f The annihilator is the actual socle: the sum of all simple submodules. -/
theorem local_annihilator_eq_socle [Finite R] :
    local_annihilator_space R M =
      sSup {N : Submodule R M | IsSimpleModule R N} := by
  let W := local_annihilator_space R M
  letI : IsSemisimpleModule R W := local_annihilator_semisimple
  apply le_antisymm _ (sSup_le fun N hN => local_simple_submodule_le_annihilator hN)
  have hmap : (⊤ : Submodule R W) ≤
      (sSup {N : Submodule R M | IsSimpleModule R N}).comap W.subtype := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top R W]
    refine sSup_le fun N hN => ?_
    apply Submodule.map_le_iff_le_comap.mp
    apply le_sSup
    letI : IsSimpleModule R N := hN
    exact IsSimpleModule.congr (N.equivMapOfInjective W.subtype W.subtype_injective).symm
  calc
    W = (⊤ : Submodule R W).map W.subtype := by rw [Submodule.map_top, Submodule.range_subtype]
    _ ≤ _ := Submodule.map_le_iff_le_comap.mpr hmap

/-- Math Workspace anchor: h-49e442bc1f11b32f In the local case the socle is the least nonzero submodule exactly when its
residue-field dimension is one. -/
theorem local_least_nonzero_submodule_iff [Finite R] [Nontrivial M] :
    HasLeastNonzeroSubmodule R M ↔
      Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) (local_annihilator_space R M) = 1 := by
  rw [← local_annihilator_simple_iff_one, isSimpleModule_iff_isAtom]
  constructor
  · rintro ⟨L,hL,hmin⟩
    have hAtom : IsAtom L := isAtom_iff_le_of_ge.mpr
      ⟨hL, fun N hN _ => hmin N hN⟩
    have heq : local_annihilator_space R M = L := by
      rw [local_annihilator_eq_socle]
      apply le_antisymm _ (le_sSup (show L ∈ {N : Submodule R M | IsSimpleModule R N} from isSimpleModule_iff_isAtom.mpr hAtom))
      apply sSup_le
      intro N hN
      have ha : IsAtom N := isSimpleModule_iff_isAtom.mp hN
      have hn : L = N := ha.le_iff_eq hL |>.mp (hmin N ha.ne_bot)
      exact hn.symm.le
    rw [heq]
    exact hAtom
  · intro hAtom
    refine ⟨local_annihilator_space R M,hAtom.ne_bot,?_⟩
    intro N hN
    have hmeet := local_annihilator_meets_nonzero N hN
    have he : N ⊓ local_annihilator_space R M = local_annihilator_space R M :=
      hAtom.le_iff_eq hmeet |>.mp inf_le_right
    exact he ▸ inf_le_left

/-- Math Workspace anchor: h-49e442bc1f11b32f The one-dimensional actual socle itself is the least nonzero submodule. -/
theorem local_one_dim_annihilator_least [Finite R] [Nontrivial M]
    (h : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) (local_annihilator_space R M) = 1) :
    (local_annihilator_space R M ≠ ⊥) ∧
      ∀ N : Submodule R M, N ≠ ⊥ → local_annihilator_space R M ≤ N := by
  have hAtom : IsAtom (local_annihilator_space R M) :=
    isSimpleModule_iff_isAtom.mp (local_annihilator_simple_iff_one.mpr h)
  refine ⟨hAtom.ne_bot, ?_⟩
  intro N hN
  have he : N ⊓ local_annihilator_space R M = local_annihilator_space R M :=
    hAtom.le_iff_eq (local_annihilator_meets_nonzero N hN) |>.mp inf_le_right
  exact he ▸ inf_le_left

/-- Math Workspace anchor: h-49e442bc1f11b32f The characteristic of the residue field supplies a prime-power bound on
the exponent, and hence the order, of the actual finite additive carrier. -/
theorem finite_local_module_prime_power [Finite R] [Finite M] [Nontrivial M] :
    ∃ p k n : ℕ, p.Prime ∧ 0 < k ∧ 0 < n ∧
      (∀ x : M, (p ^ k) • x = 0) ∧ Nat.card M = p ^ n := by
  let m := IsLocalRing.maximalIdeal R
  let K := R ⧸ m
  letI : Field K := Ideal.Quotient.field m
  letI : Finite K := Finite.of_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
  let p := ringChar K
  have hp : p.Prime := CharP.char_prime_of_ne_zero K (CharP.ringChar_ne_zero_of_finite K)
  letI : Fact p.Prime := ⟨hp⟩
  have hp_m : (p : R) ∈ m := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    change (ringChar K : K) = 0
    rw [ringChar.spec]
  obtain ⟨k,hk,hzero⟩ := finite_local_maximal_power_zero (R := R)
  have hpk : (p : R) ^ k = 0 := by
    have hh := Ideal.pow_mem_pow hp_m k
    change m ^ k = ⊥ at hzero
    rwa [hzero, Submodule.mem_bot] at hh
  have hkill (x : M) : (p ^ k) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, hpk, zero_smul]
  have hpgroup : IsPGroup p (Multiplicative M) := by
    intro x
    exact ⟨k, hkill x.toAdd⟩
  obtain ⟨n,hn⟩ := hpgroup.exists_card_eq
  change Nat.card M = p ^ n at hn
  have hnpos : 0 < n := by
    by_contra hx
    have hx0 : n = 0 := by omega
    have hc : 1 < Nat.card M := Finite.one_lt_card
    rw [hn,hx0,pow_zero] at hc
    omega
  exact ⟨p,k,n,hp,hk,hnpos,hkill,hn⟩

end Local

/-- Math Workspace anchor: h-49e442bc1f11b32f For a finite faithful module the exact monolith criterion is locality and residue dimension one. -/
theorem least_nonzero_submodule_iff_local_one_dim [Finite R] [Nontrivial R] [Nontrivial M]
    [FaithfulSMul R M] :
    HasLeastNonzeroSubmodule R M ↔
      ∃ hL : IsLocalRing R,
        letI := hL
        Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) (local_annihilator_space R M) = 1 := by
  constructor
  · intro h
    letI : IsLocalRing R := least_nonzero_submodule_forces_local h
    exact ⟨inferInstance, local_least_nonzero_submodule_iff.mp h⟩
  · rintro ⟨hL,hW⟩
    letI := hL
    exact local_least_nonzero_submodule_iff.mpr hW

end ModuleCriterion

section AffineCriterion

variable {A : Type v} [AddCommGroup A]

/-- Math Workspace anchor: h-49e442bc1f11b32f The finite-algebra monolith criterion: a least nonzero actual congruence.
Zero here means the equality setoid. -/
def IsSubdirectlyIrreducibleAffine (S T : A ≃+ A) (c : A) : Prop :=
  ∃ C : AffineCongruence S T c, C.val ≠ ⊥ ∧
    ∀ D : AffineCongruence S T c, D.val ≠ ⊥ → C ≤ D

/-- Math Workspace anchor: h-49e442bc1f11b32f Zero in the actual submodule lattice corresponds exactly to the equality congruence. -/
theorem affine_operator_congruence_eq_bot_iff [Finite A] {S T : A ≃+ A} {c : A}
    (C : AffineCongruence S T c) :
    affine_operator_congruence_order_iso S T c C = ⊥ ↔ C.val = ⊥ := by
  constructor
  · intro h
    ext x y
    change C.val.r x y ↔ x = y
    rw [affine_operator_congruence_rel_iff C x y, h]
    simp [sub_eq_zero]
  · intro h
    apply le_antisymm _ bot_le
    intro x hx
    have hr := (affine_operator_congruence_rel_iff C x 0).mpr (by simpa using hx)
    rw [h] at hr
    exact hr

/-- Math Workspace anchor: h-49e442bc1f11b32f The actual congruence least-element condition is transported by the
existing genuine operator congruence/submodule order isomorphism. -/
theorem affine_si_iff_least_nonzero_submodule [Finite A] (S T : A ≃+ A) (c : A)
    (hST : ∀ x, S (T x) = T (S x)) :
    letI : CommRing (finite_affine_operator_ring S T) := finite_affine_operator_comm_ring S T hST
    IsSubdirectlyIrreducibleAffine S T c ↔
      HasLeastNonzeroSubmodule (finite_affine_operator_ring S T) A := by
  letI : CommRing (finite_affine_operator_ring S T) := finite_affine_operator_comm_ring S T hST
  let E := affine_operator_congruence_order_iso S T c
  constructor
  · rintro ⟨C,hC,hmin⟩
    refine ⟨E C, ?_, ?_⟩
    · exact fun h => hC ((affine_operator_congruence_eq_bot_iff C).mp h)
    · intro N hN
      have hD : (E.symm N).val ≠ ⊥ := by
        intro h
        have hh := (affine_operator_congruence_eq_bot_iff (E.symm N)).mpr h
        change E (E.symm N) = ⊥ at hh
        rw [E.apply_symm_apply] at hh
        exact hN hh
      have hh := E.monotone (hmin (E.symm N) hD)
      rwa [E.apply_symm_apply] at hh
  · rintro ⟨W,hW,hmin⟩
    refine ⟨E.symm W, ?_, ?_⟩
    · intro h
      have hh := (affine_operator_congruence_eq_bot_iff (E.symm W)).mpr h
      change E (E.symm W) = ⊥ at hh
      rw [E.apply_symm_apply] at hh
      exact hW hh
    · intro C hC
      apply E.le_iff_le.mp
      rw [E.apply_symm_apply]
      exact hmin _ (fun h => hC ((affine_operator_congruence_eq_bot_iff C).mp h))

/-- Math Workspace anchor: h-49e442bc1f11b32f The actual finite medial affine quasigroup is subdirectly irreducible
exactly when its actual operator image is local with one-dimensional socle. -/
theorem finite_affine_si_iff_local_one_dim [Finite A] [Nontrivial A]
    (S T : A ≃+ A) (c : A) (hST : ∀ x, S (T x) = T (S x)) :
    let B := finite_affine_operator_ring S T
    letI : CommRing B := finite_affine_operator_comm_ring S T hST
    IsSubdirectlyIrreducibleAffine S T c ↔
      ∃ hL : IsLocalRing B,
        letI := hL
        Module.finrank (B ⧸ IsLocalRing.maximalIdeal B) (local_annihilator_space B A) = 1 := by
  let B := finite_affine_operator_ring S T
  letI : CommRing B := finite_affine_operator_comm_ring S T hST
  letI : Nontrivial B := finite_operator_ring_nontrivial S T
  letI : FaithfulSMul B A := finite_operator_ring_faithful S T
  exact (affine_si_iff_least_nonzero_submodule S T c hST).trans
    least_nonzero_submodule_iff_local_one_dim

/-- Math Workspace anchor: h-49e442bc1f11b32f The corresponding actual congruence of the one-dimensional local socle is
the unique least nonzero congruence, with explicit difference relation. -/
theorem finite_affine_local_socle_monolith [Finite A] [Nontrivial A]
    (S T : A ≃+ A) (c : A) (hST : ∀ x, S (T x) = T (S x)) :
    let B := finite_affine_operator_ring S T
    letI : CommRing B := finite_affine_operator_comm_ring S T hST
    ∀ hL : IsLocalRing B,
      letI := hL
      Module.finrank (B ⧸ IsLocalRing.maximalIdeal B) (local_annihilator_space B A) = 1 →
      let C := (affine_operator_congruence_order_iso S T c).symm (local_annihilator_space B A)
      C.val ≠ ⊥ ∧ (∀ D : AffineCongruence S T c, D.val ≠ ⊥ → C ≤ D) ∧
      (∀ x y, C.val.r x y ↔ x-y ∈ local_annihilator_space B A) ∧
      (∀ D : AffineCongruence S T c, D.val ≠ ⊥ →
        (∀ E : AffineCongruence S T c, E.val ≠ ⊥ → D ≤ E) → D = C) := by
  let B := finite_affine_operator_ring S T
  letI : CommRing B := finite_affine_operator_comm_ring S T hST
  dsimp only
  intro hL
  letI := hL
  intro hdim
  let iso := affine_operator_congruence_order_iso S T c
  let W := local_annihilator_space B A
  let C := iso.symm W
  have hW := local_one_dim_annihilator_least hdim
  have hC : C.val ≠ ⊥ := by
    intro h
    have hh := (affine_operator_congruence_eq_bot_iff C).mpr h
    change iso C = ⊥ at hh
    rw [show iso C = W from iso.apply_symm_apply W] at hh
    exact hW.1 hh
  have hleast (D : AffineCongruence S T c) (hD : D.val ≠ ⊥) : C ≤ D := by
    apply iso.le_iff_le.mp
    rw [show iso C = W from iso.apply_symm_apply W]
    exact hW.2 _ (fun hh => hD ((affine_operator_congruence_eq_bot_iff D).mp hh))
  refine ⟨hC,hleast, ?_, ?_⟩
  · intro x y
    rw [affine_operator_congruence_rel_iff C x y,
      show affine_operator_congruence_order_iso S T c C = W from iso.apply_symm_apply W]
  · intro D hD hmin
    exact le_antisymm (hmin C hC) (hleast D hD)

/-- Math Workspace anchor: h-49e442bc1f11b32f A subdirectly irreducible finite affine quasigroup has prime-power carrier order and exponent bound. -/
theorem finite_affine_si_prime_power [Finite A] [Nontrivial A]
    (S T : A ≃+ A) (c : A) (hST : ∀ x, S (T x) = T (S x))
    (h : IsSubdirectlyIrreducibleAffine S T c) :
    ∃ p k n : ℕ, p.Prime ∧ 0 < k ∧ 0 < n ∧ (∀ x : A, (p ^ k) • x = 0) ∧
      Nat.card A = p ^ n := by
  let B := finite_affine_operator_ring S T
  letI : CommRing B := finite_affine_operator_comm_ring S T hST
  obtain ⟨hL,_⟩ := (finite_affine_si_iff_local_one_dim S T c hST).mp h
  letI : IsLocalRing B := hL
  exact finite_local_module_prime_power (R := B)

end AffineCriterion

/-- Math Workspace anchor: h-49e442bc1f11b32f The final assertion that exponent p is not necessary is witnessed by
the actual addition quasigroup on ZMod 4. The finite-algebra monolith criterion is used. -/
theorem affine_zmod_four_si_not_exponent_two :
    IsSubdirectlyIrreducibleAffine (AddEquiv.refl (ZMod 4))
      (AddEquiv.refl (ZMod 4)) 0 ∧
      ¬ (∀ x : ZMod 4, (2 : ℕ) • x = 0) := by
  constructor
  · let U := AddEquiv.refl (ZMod 4)
    let N : invariant_subgroups U U :=
      ⟨AddSubgroup.zmultiples 2,
        (map_eq_iff_stable U _).mpr ⟨fun _ hx => hx,fun _ hx => hx⟩,
        (map_eq_iff_stable U _).mpr ⟨fun _ hx => hx,fun _ hx => hx⟩⟩
    let C := AffineCongruence.of_invariant_subgroup 0 N
    have hC : C.val ≠ ⊥ := by
      intro h
      have h2 : C.val.r 2 0 :=
        (AffineCongruence.of_invariant_subgroup_rel 0 N 2 0).mpr
          (by simp [N, AddSubgroup.mem_zmultiples])
      rw [h] at h2
      exact (by decide : (2 : ZMod 4) ≠ 0) h2
    refine ⟨C,hC,?_⟩
    intro D hD
    have hex : ∃ x : ZMod 4, x ∈ D.zero_class ∧ x ≠ 0 := by
      by_contra! hh
      apply hD
      ext x y
      change D.val.r x y ↔ x = y
      constructor
      · intro hr
        exact sub_eq_zero.mp (hh _ ((D.rel_iff_sub_mem x y).mp hr))
      · rintro rfl
        exact D.val.refl x
    obtain ⟨x,hx,hx0⟩ := hex
    have hxall : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have h2 : (2 : ZMod 4) ∈ D.zero_class := by
      rcases hxall with hh | hh | hh | hh
      · exact False.elim (hx0 hh)
      · subst x
        exact (by decide : (1+1 : ZMod 4) = 2) ▸ D.zero_class.add_mem hx hx
      · exact hh ▸ hx
      · subst x
        exact (by decide : (3+3 : ZMod 4) = 2) ▸ D.zero_class.add_mem hx hx
    intro a b hab
    apply (D.rel_iff_sub_mem a b).mpr
    have he := (AffineCongruence.of_invariant_subgroup_rel 0 N a b).mp hab
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp he
    exact hn ▸ D.zero_class.zsmul_mem h2 n
  · intro h
    exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) (h 1)

end MathLibrary.UniversalAlgebra
