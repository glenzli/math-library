import MathLibrary.UniversalAlgebra.SimpleOperatorField
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Field.ZMod

/-!
# Prime-field carrier of a finite simple affine quasigroup

Simplicity is initially a condition on all three quasigroup operations of
an affine product over an arbitrary finite abelian group. No vector-space
structure is assumed. Cauchy's theorem and the characteristic subgroup
of multiples force elementary abelian torsion, from which the genuine
prime-field vector-space structure is obtained.
-/

namespace MathLibrary.UniversalAlgebra

universe u
variable {A : Type u} [AddCommGroup A]

/-- Simplicity before any field structure is available. -/
def IsSimpleAdditiveAffine (S T : A ≃+ A) (c : A) : Prop :=
  ∀ C : AffineCongruence S T c, C.val = ⊥ ∨ C.val = ⊤

/-- Math Workspace anchor: h-ddaab141362b228b 简单拟群排除非平凡共同不变加法子群。 -/
theorem simple_invariant_additive_subgroup {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) (N : invariant_subgroups S T) :
    N.val = ⊥ ∨ N.val = ⊤ := by
  let C := AffineCongruence.of_invariant_subgroup c N
  rcases hs C with h0 | h1
  · left
    apply le_antisymm _ bot_le
    intro x hx
    have hrel : C.val.r x 0 :=
      (AffineCongruence.of_invariant_subgroup_rel c N x 0).mpr (by simpa using hx)
    rw [h0] at hrel
    exact hrel
  · right
    apply top_unique
    intro x _
    have hrel : C.val.r x 0 := by rw [h1]; trivial
    exact (sub_zero x) ▸ (AffineCongruence.of_invariant_subgroup_rel c N x 0).mp hrel

/-- The image pA of multiplication by p in the original abelian group. -/
def multiples_subgroup (p : ℕ) : AddSubgroup A := (nsmulAddMonoidHom p).range

/-- Math Workspace anchor: h-ddaab141362b228b 乘自然数的像子群是特征子群。 -/
theorem multiples_characteristic (p : ℕ) (U : A ≃+ A) :
    (multiples_subgroup p).map U.toAddMonoidHom = multiples_subgroup p := by
  apply (map_eq_iff_stable U _).mpr
  constructor
  · rintro _ ⟨a, rfl⟩
    exact ⟨U a, (map_nsmul U p a).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨U.symm a, (map_nsmul U.symm p a).symm⟩

/-- Math Workspace anchor: h-ddaab141362b228b Cauchy 定理和有限性推出 pA 为真子群。 -/
theorem multiples_proper_of_prime_dvd [Finite A] (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) : multiples_subgroup p ≠ (⊤ : AddSubgroup A) := by
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hp
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    exact (Fact.out : Nat.Prime p).ne_one (by simpa only [addOrderOf_zero] using hx.symm)
  have hxkill : p • x = 0 := by rw [← hx, addOrderOf_nsmul_eq_zero]
  intro ht
  have hsurj : Function.Surjective (nsmulAddMonoidHom (α := A) p) :=
    AddMonoidHom.range_eq_top.mp ht
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  apply hx0
  apply hinj
  change p • x = p • (0 : A)
  rw [hxkill, nsmul_zero]

/-- Math Workspace anchor: h-ddaab141362b228b 每个整除载体阶的素数 p 都消去全部载体元素。 -/
theorem simple_prime_annihilates [Finite A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) (x : A) : p • x = 0 := by
  let N : invariant_subgroups S T :=
    ⟨multiples_subgroup p, multiples_characteristic p S, multiples_characteristic p T⟩
  have h0 : N.val = ⊥ :=
    (simple_invariant_additive_subgroup hs N).resolve_right (multiples_proper_of_prime_dvd p hp)
  have hx : p • x ∈ N.val := ⟨x, rfl⟩
  rw [h0] at hx
  exact hx

/-- Math Workspace anchor: h-ddaab141362b228b 在原加法群上实际构造素数域向量空间。 -/
@[implicit_reducible]
def simple_prime_module [Finite A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) : Module (ZMod p) A :=
  AddCommGroup.zmodModule (simple_prime_annihilates hs p hp)

/-- Math Workspace anchor: h-ddaab141362b228b 加法自同构成为该 ZMod 模的线性自同构。 -/
def zmod_linear_equiv (p : ℕ) [Module (ZMod p) A] (U : A ≃+ A) :
    A ≃ₗ[ZMod p] A where
  toAddEquiv := U
  map_smul' := ZMod.map_smul U

@[simp] theorem zmod_linear_equiv_apply (p : ℕ) [Module (ZMod p) A] (U : A ≃+ A) (x : A) :
    zmod_linear_equiv p U x = U x := rfl

/-- Math Workspace anchor: h-ddaab141362b228b 线性化不改变原仿射拟群的简单性。 -/
theorem simple_prime_linearized [Finite A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) :
    letI : Module (ZMod p) A := simple_prime_module hs p hp
    IsSimpleAffineQuasigroup (zmod_linear_equiv p S) (zmod_linear_equiv p T) c :=
  hs

/-- Math Workspace anchor: h-ddaab141362b228b 取得素数域上的实际有限维线性坐标同构。 -/
noncomputable def simple_prime_coordinates [Finite A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) :
    letI : Module (ZMod p) A := simple_prime_module hs p hp
    A ≃ₗ[ZMod p] (Fin (Module.finrank (ZMod p) A) → ZMod p) := by
  letI : Module (ZMod p) A := simple_prime_module hs p hp
  exact (Module.finBasis (ZMod p) A).equivFun

/-- Math Workspace anchor: h-ddaab141362b228b 非平凡载体的素数域维数正。 -/
theorem simple_prime_dimension_positive [Finite A] [Nontrivial A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) :
    letI : Module (ZMod p) A := simple_prime_module hs p hp
    0 < Module.finrank (ZMod p) A := by
  letI : Module (ZMod p) A := simple_prime_module hs p hp
  exact Module.finrank_pos

/-- Math Workspace anchor: h-ddaab141362b228b 精确 p 的维数次幂元素数。 -/
theorem simple_prime_card [Finite A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) :
    letI : Module (ZMod p) A := simple_prime_module hs p hp
    Nat.card A = p ^ Module.finrank (ZMod p) A := by
  letI : Module (ZMod p) A := simple_prime_module hs p hp
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- Math Workspace anchor: h-ddaab141362b228b 非平凡有限简单仿射拟群的阶必为素数幂。 -/
theorem simple_card_prime_power [Finite A] [Nontrivial A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) :
    ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ Nat.card A = p ^ n := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Finite.one_lt_card (α := A)))
  letI : Fact p.Prime := ⟨hp⟩
  letI : Module (ZMod p) A := simple_prime_module hs p hd
  exact ⟨p, Module.finrank (ZMod p) A, hp, simple_prime_dimension_positive hs p hd,
    simple_prime_card hs p hd⟩

/-- Math Workspace anchor: h-ddaab141362b228b 载体阶只可能存在一个素数因子。 -/
theorem simple_unique_prime_divisor [Finite A] {S T : A ≃+ A} {c : A}
    (hs : IsSimpleAdditiveAffine S T c) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdp : p ∣ Nat.card A) (hdq : q ∣ Nat.card A) : p = q := by
  letI : Fact p.Prime := ⟨hp⟩
  have he := simple_prime_card hs p hdp
  rw [he] at hdq
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdq)).symm

end MathLibrary.UniversalAlgebra
