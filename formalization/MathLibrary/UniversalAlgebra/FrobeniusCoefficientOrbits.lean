import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Frobenius orbits of ordered generating coefficient pairs

The two coefficients are ordered and both nonzero. The generation
condition forces the whole diagonal automorphism action to be free.
The sum-one pairs form an invariant subaction, not just a separate
numerical count.
-/

namespace MathLibrary.UniversalAlgebra

universe u v

/-- Ordered nonzero pairs generating the whole field as a subfield. -/
def GeneratingCoefficientPair (E : Type u) [Field E] :=
  {ab : E × E // ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ Subfield.closure ({ab.1, ab.2} : Set E) = ⊤}

instance {E : Type u} [Field E] [Finite E] : Finite (GeneratingCoefficientPair E) :=
  Finite.of_injective Subtype.val Subtype.val_injective

namespace GeneratingCoefficientPair

variable {K : Type v} {E : Type u} [Field K] [Field E] [Algebra K E]

/-- Math Workspace anchor: h-7268196d1e76feb0 域自同构的对角作用保持系数生成条件。 -/
theorem map_generating (σ : E ≃ₐ[K] E) (x : GeneratingCoefficientPair E) :
    Subfield.closure ({σ x.val.1, σ x.val.2} : Set E) = ⊤ := by
  let R := Subfield.closure ({σ x.val.1, σ x.val.2} : Set E)
  have hle : Subfield.closure ({x.val.1, x.val.2} : Set E) ≤
      R.comap σ.toRingEquiv.toRingHom := Subfield.closure_le.mpr (by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy
    · subst y
      exact Subfield.subset_closure (by simp)
    · subst y
      exact Subfield.subset_closure (by simp))
  rw [x.property.2.2] at hle
  apply top_unique
  intro a ha
  obtain ⟨y, rfl⟩ := σ.surjective a
  exact hle (Subfield.mem_top y)

instance diagonal_action : MulAction (E ≃ₐ[K] E) (GeneratingCoefficientPair E) where
  smul σ x := ⟨⟨σ x.val.1, σ x.val.2⟩,
    σ.map_ne_zero_iff.mpr x.property.1,
    σ.map_ne_zero_iff.mpr x.property.2.1,
    map_generating σ x⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

theorem smul_fst (σ : E ≃ₐ[K] E) (x : GeneratingCoefficientPair E) :
    (σ • x).val.1 = σ x.val.1 := rfl

theorem smul_snd (σ : E ≃ₐ[K] E) (x : GeneratingCoefficientPair E) :
    (σ • x).val.2 = σ x.val.2 := rfl

/-- Math Workspace anchor: h-7268196d1e76feb0 同一生成对的像相同就确定同一个自同构。 -/
theorem automorphism_eq_of_smul_eq (σ τ : E ≃ₐ[K] E)
    (x : GeneratingCoefficientPair E) (h : σ • x = τ • x) : σ = τ := by
  have h1 : σ x.val.1 = τ x.val.1 := congrArg (fun ab : GeneratingCoefficientPair E => ab.val.1) h
  have h2 : σ x.val.2 = τ x.val.2 := congrArg (fun ab : GeneratingCoefficientPair E => ab.val.2) h
  have he := RingHom.eq_of_eqOn_of_field_closure_eq_top
    (f := σ.toRingEquiv.toRingHom) (g := τ.toRingEquiv.toRingHom)
    x.property.2.2 (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with h | h
      · subst z; exact h1
      · subst z; exact h2)
  apply AlgEquiv.ext
  intro y
  exact DFunLike.congr_fun he y

/-- Math Workspace anchor: h-7268196d1e76feb0 生成系数对的实际对角作用是自由作用。 -/
instance diagonal_free : IsCancelSMul (E ≃ₐ[K] E) (GeneratingCoefficientPair E) where
  left_cancel' σ x y h := by
    apply Subtype.ext
    apply Prod.ext
    · exact σ.injective (congrArg (fun ab : GeneratingCoefficientPair E => ab.val.1) h)
    · exact σ.injective (congrArg (fun ab : GeneratingCoefficientPair E => ab.val.2) h)
  right_cancel' := automorphism_eq_of_smul_eq

/-- Math Workspace anchor: h-7268196d1e76feb0 系数和为一的特殊生成对构成不变子作用。 -/
def sum_one_pairs : SubMulAction (E ≃ₐ[K] E) (GeneratingCoefficientPair E) where
  carrier := {x | x.val.1 + x.val.2 = 1}
  smul_mem' σ x hx := by
    change σ x.val.1 + σ x.val.2 = 1
    rw [← map_add, hx, map_one]

end GeneratingCoefficientPair

section FreeAction

variable (G X : Type*) [Group G] [MulAction G X] [IsCancelSMul G X]

/-- Math Workspace anchor: h-7268196d1e76feb0 自由作用的每个轨道与群本身双射。 -/
noncomputable def free_action_orbit_equiv (x : X) : G ≃ MulAction.orbit G x :=
  Equiv.ofBijective (fun g => ⟨g • x, ⟨g, rfl⟩⟩)
    ⟨fun _ _ h => IsCancelSMul.right_cancel _ _ x (congrArg Subtype.val h),
      fun ⟨_, ⟨g, hg⟩⟩ => ⟨g, Subtype.ext hg⟩⟩

/-- Math Workspace anchor: h-7268196d1e76feb0 实际轨道分割给集合与轨道商乘群的双射。 -/
noncomputable def free_action_orbit_factorization :
    X ≃ MulAction.orbitRel.Quotient G X × G :=
  (MulAction.selfEquivSigmaOrbits G X).trans
    ((Equiv.sigmaCongrRight fun (q : MulAction.orbitRel.Quotient G X) => (free_action_orbit_equiv G X q.out).symm).trans
      (Equiv.sigmaEquivProd _ _))

theorem free_action_card_factorization :
    Nat.card X = Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G :=
  (Nat.card_congr (free_action_orbit_factorization G X)).trans (Nat.card_prod _ _)

end FreeAction

section FiniteField

variable (p n : ℕ) [Fact p.Prime]

/-- Math Workspace anchor: h-7268196d1e76feb0 素数域上任意域自同构均为素域线性域自同构。 -/
def prime_ring_to_alg_equiv {E : Type*} [Field E] [Algebra (ZMod p) E] :
    (E ≃+* E) ≃ (E ≃ₐ[ZMod p] E) where
  toFun σ :=
    { σ with
      commutes' := by
        intro r
        obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective r
        change σ (algebraMap (ZMod p) E (m : ZMod p)) = _
        simp }
  invFun σ := σ.toRingEquiv
  left_inv _ := rfl
  right_inv σ := AlgEquiv.ext fun _ => rfl

/-- The Frobenius automorphism over the prime field, on the concrete
finite field used for the coefficient counts. -/
noncomputable def coefficient_frobenius : GaloisField p n ≃ₐ[ZMod p] GaloisField p n :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p n)

theorem coefficient_frobenius_apply (x : GaloisField p n) :
    coefficient_frobenius p n x = x ^ p := by
  simp only [coefficient_frobenius, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

/-- There are n automorphisms, indexed by the n Frobenius powers. -/
theorem coefficient_gal_card (hn : n ≠ 0) :
    Nat.card (GaloisField p n ≃ₐ[ZMod p] GaloisField p n) = n := by
  have h := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (ZMod p) (GaloisField p n)
  have hc := Nat.card_congr (Equiv.ofBijective _ h)
  rw [Nat.card_fin, GaloisField.finrank p hn] at hc
  exact hc.symm

/-- Math Workspace anchor: h-7268196d1e76feb0 有限域全部域自同构共有 n 个。 -/
theorem coefficient_ring_aut_card (hn : n ≠ 0) :
    Nat.card (GaloisField p n ≃+* GaloisField p n) = n :=
  (Nat.card_congr (prime_ring_to_alg_equiv p)).trans (coefficient_gal_card p n hn)

/-- Math Workspace anchor: h-7268196d1e76feb0 全自同构轨道恰为从零到 n-1 的对角 Frobenius 幂轨道。 -/
theorem generating_pair_orbit_iff_frobenius (hn : n ≠ 0)
    (x y : GeneratingCoefficientPair (GaloisField p n)) :
    y ∈ MulAction.orbit (GaloisField p n ≃ₐ[ZMod p] GaloisField p n) x ↔
      ∃ j : Fin n, coefficient_frobenius p n ^ j.val • x = y := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (ZMod p) (GaloisField p n)).surjective σ
    refine ⟨Fin.cast (GaloisField.finrank p hn) j, ?_⟩
    change coefficient_frobenius p n ^ j.val • x = y
    change coefficient_frobenius p n ^ j.val = σ at hj
    rw [hj]
    exact hσ
  · rintro ⟨j, hj⟩
    exact ⟨coefficient_frobenius p n ^ j.val, hj⟩

/-- Math Workspace anchor: h-7268196d1e76feb0 Frobenius 整数幂固定生成对当且仅当 n 整除指数。 -/
theorem frobenius_pair_fixes_iff (hn : n ≠ 0) (j : ℤ)
    (x : GeneratingCoefficientPair (GaloisField p n)) :
    (coefficient_frobenius p n ^ j) • x = x ↔ (n : ℤ) ∣ j := by
  have hord : orderOf (coefficient_frobenius p n) = n := by
    rw [coefficient_frobenius, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      GaloisField.finrank p hn]
  constructor
  · intro h
    rw [← hord, orderOf_dvd_iff_zpow_eq_one]
    exact IsCancelSMul.eq_one_of_smul h
  · intro h
    rw [← hord, orderOf_dvd_iff_zpow_eq_one] at h
    rw [h, one_smul]

/-- Math Workspace anchor: h-7268196d1e76feb0 每条普通生成对轨道恰有 n 个元素。 -/
theorem generating_pair_orbit_card (hn : n ≠ 0)
    (x : GeneratingCoefficientPair (GaloisField p n)) :
    Nat.card (MulAction.orbit (GaloisField p n ≃ₐ[ZMod p] GaloisField p n) x) = n :=
  (Nat.card_congr (free_action_orbit_equiv _ _ x).symm).trans (coefficient_gal_card p n hn)

abbrev SpecialCoefficientPair :=
  ↥(GeneratingCoefficientPair.sum_one_pairs (K := ZMod p) (E := GaloisField p n))

/-- Math Workspace anchor: h-7268196d1e76feb0 每条特殊生成对轨道恰有 n 个元素。 -/
theorem special_pair_orbit_card (hn : n ≠ 0) (x : SpecialCoefficientPair p n) :
    Nat.card (MulAction.orbit (GaloisField p n ≃ₐ[ZMod p] GaloisField p n) x) = n :=
  (Nat.card_congr (free_action_orbit_equiv _ _ x).symm).trans (coefficient_gal_card p n hn)

/-- Math Workspace anchor: h-7268196d1e76feb0 实际生成对总数 G_p(n) 被 n 整除。 -/
theorem generating_pair_card_dvd (hn : n ≠ 0) :
    n ∣ Nat.card (GeneratingCoefficientPair (GaloisField p n)) := by
  have h := free_action_card_factorization (GaloisField p n ≃ₐ[ZMod p] GaloisField p n)
    (GeneratingCoefficientPair (GaloisField p n))
  rw [coefficient_gal_card p n hn] at h
  exact ⟨_, h.trans (Nat.mul_comm _ _)⟩

/-- Math Workspace anchor: h-7268196d1e76feb0 实际特殊生成对总数 H_p(n) 被 n 整除。 -/
theorem special_pair_card_dvd (hn : n ≠ 0) :
    n ∣ Nat.card (SpecialCoefficientPair p n) := by
  have h := free_action_card_factorization (GaloisField p n ≃ₐ[ZMod p] GaloisField p n)
    (SpecialCoefficientPair p n)
  rw [coefficient_gal_card p n hn] at h
  exact ⟨_, h.trans (Nat.mul_comm _ _)⟩

end FiniteField
end MathLibrary.UniversalAlgebra
