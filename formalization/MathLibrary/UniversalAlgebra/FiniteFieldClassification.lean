import MathLibrary.UniversalAlgebra.SimplePrimeCarrier
import MathLibrary.UniversalAlgebra.FieldAffineIsomorphism
import MathLibrary.UniversalAlgebra.ToyodaBruck
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Generated field representations of finite simple affine quasigroups

Starting from the prime-field carrier and actual generated endomorphism
field already established, this proves the specified scalar generators,
the operation-preserving representation, the converse simplicity of every
generated finite field affine product, and all prime-power possible sizes.
-/

namespace MathLibrary.UniversalAlgebra

universe u v
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 两个指定生成元在实际算子代数内部确实生成整个代数。 -/
theorem operator_coefficients_generate (S T : V ≃ₗ[K] V) :
    Algebra.adjoin K ({operator_left S T, operator_right S T} : Set (operator_algebra S T)) =
      ⊤ := by
  let B := Algebra.adjoin K ({operator_left S T, operator_right S T} : Set (operator_algebra S T))
  apply top_unique
  intro r hr
  let P : (x : Module.End K V) → x ∈ operator_algebra S T → Prop :=
    fun x hx => (⟨x, hx⟩ : operator_algebra S T) ∈ B
  change P r.val r.property
  apply Algebra.adjoin_induction (p := P) _ _ _ _ r.property
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · subst x
      change operator_left S T ∈ B
      exact Algebra.subset_adjoin (by simp)
    · subst x
      change operator_right S T ∈ B
      exact Algebra.subset_adjoin (by simp)
  · intro k
    exact B.algebraMap_mem k
  · intro x y hx hy hpx hpy
    exact B.add_mem hpx hpy
  · intro x y hx hy hpx hpy
    exact B.mul_mem hpx hpy

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 两个可逆生成算子确是非零元素。 -/
theorem operator_coefficients_nonzero [Nontrivial V] (S T : V ≃ₗ[K] V) :
    operator_left S T ≠ 0 ∧ operator_right S T ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  constructor
  · intro h
    have hh : S v = 0 := congrArg (fun r : operator_algebra S T => r.val v) h
    exact hv (S.injective (hh.trans S.map_zero.symm))
  · intro h
    have hh : T v = 0 := congrArg (fun r : operator_algebra S T => r.val v) h
    exact hv (T.injective (hh.trans T.map_zero.symm))

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 素数域情形中，代数生成推出实际域生成。 -/
theorem prime_operator_coefficients_generate_field (p : ℕ) [Fact p.Prime]
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Finite W] [Nontrivial W]
    {S T : W ≃ₗ[ZMod p] W} {c : W}
    (hST : ∀ v, S (T v) = T (S v)) (hs : IsSimpleAffineQuasigroup S T c) :
    letI : Field (operator_algebra S T) := simple_operator_field hST hs
    Subfield.closure ({operator_left S T, operator_right S T} : Set (operator_algebra S T)) = ⊤ := by
  letI : Field (operator_algebra S T) := simple_operator_field hST hs
  let R := Subfield.closure ({operator_left S T, operator_right S T} : Set (operator_algebra S T))
  let B : Subalgebra (ZMod p) (operator_algebra S T) :=
    { R.toSubring with
      algebraMap_mem' := fun k => by
        obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
        rw [map_natCast]
        exact natCast_mem R n }
  have hle : Algebra.adjoin (ZMod p) ({operator_left S T, operator_right S T}
      : Set (operator_algebra S T)) ≤ B := Algebra.adjoin_le (fun x hx => Subfield.subset_closure hx)
  rw [operator_coefficients_generate] at hle
  exact top_unique (fun x hx => hle hx)

section Carrier

variable {A : Type u} [AddCommGroup A]

/-- A field representation includes a bijection on the carrier, generated
nonzero coefficients, and an exact product equality. It does not require
the original additive group to be a field in advance. -/
def HasGeneratedFiniteFieldRepresentation (S T : A ≃+ A) (c : A) : Prop :=
  ∃ (E : Type u) (G : Field E), letI : Field E := G
    Finite E ∧ ∃ (a b d : E) (η : E ≃+ A) (ha : a ≠ 0) (hb : b ≠ 0),
      Subfield.closure ({a, b} : Set E) = ⊤ ∧
        PreservesAffineQuasigroup (scale_equiv a ha) (scale_equiv b hb) d S T c η

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 任意有限简单仿射中项拟群的生成系数有限域标准表示。 -/
theorem simple_generated_field_representation [Finite A] [Nontrivial A]
    {S T : A ≃+ A} {c : A}
    (hST : ∀ x, S (T x) = T (S x)) (hs : IsSimpleAdditiveAffine S T c) :
    HasGeneratedFiniteFieldRepresentation S T c := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Finite.one_lt_card (α := A)))
  letI : Fact p.Prime := ⟨hp⟩
  letI : Module (ZMod p) A := simple_prime_module hs p hd
  let S' := zmod_linear_equiv p S
  let T' := zmod_linear_equiv p T
  have hST' : ∀ x, S' (T' x) = T' (S' x) := hST
  have hs' : IsSimpleAffineQuasigroup S' T' c := simple_prime_linearized hs p hd
  let E := operator_algebra S' T'
  letI : Field E := simple_operator_field hST' hs'
  have hfinite : Finite E := operator_algebra_finite hST' hs'
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  let η := operator_regular_equiv hST' hs' hv
  let a := operator_left S' T'
  let b := operator_right S' T'
  let d := η.symm c
  obtain ⟨ha, hb⟩ := operator_coefficients_nonzero S' T'
  have hMul : PreservesAffineProduct (scale_equiv a ha) (scale_equiv b hb) d S T c η.toAddEquiv := by
    intro x y
    change η (a * x + b * y + d) = S (η x) + T (η y) + c
    rw [map_add, map_add, show η d = c from η.apply_symm_apply c]
    rfl
  exact ⟨E, inferInstance, hfinite, a, b, d, η.toAddEquiv, ha, hb,
    prime_operator_coefficients_generate_field p hST' hs',
    hMul, affine_hom_preserves_left_div hMul, affine_hom_preserves_right_div hMul⟩

end Carrier

section FieldConverse

variable {E : Type u} [Field E]

private theorem subgroup_inverse_stable [Finite E] (N : AddSubgroup E) {a : E}
    (h : ∀ x ∈ N, a * x ∈ N) : ∀ x ∈ N, a⁻¹ * x ∈ N := by
  by_cases ha : a = 0
  · simp [ha]
  let f : N → N := fun x => ⟨a * x.val, h _ x.property⟩
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val hxy))
  intro x hx
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf ⟨x, hx⟩
  have he : a * y.val = x := congrArg Subtype.val hy
  rw [← he, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  exact y.property

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 有限域上加法子群的稳定乘数构成实际子域。 -/
def subgroup_stabilizing_field [Finite E] (N : AddSubgroup E) : Subfield E where
  carrier := {a | ∀ x ∈ N, a * x ∈ N}
  zero_mem' := by intro x hx; simp only [zero_mul, N.zero_mem]
  one_mem' := by intro x hx; simpa using hx
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact N.add_mem (ha x hx) (hb x hx)
  neg_mem' := by
    intro a ha x hx
    rw [neg_mul]
    exact N.neg_mem (ha x hx)
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha _ (hb x hx)
  inv_mem' := fun _ ha => subgroup_inverse_stable N ha

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 反向由非零且生成的系数证明同余格平凡。 -/
theorem generated_field_affine_simple [Finite E] {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤) :
    IsSimpleAdditiveAffine (scale_equiv a ha) (scale_equiv b hb) d := by
  intro C
  let N := C.to_invariant_subgroup
  have haN : ∀ x ∈ N.val, a * x ∈ N.val := (map_eq_iff_stable _ _).mp N.property.1 |>.1
  have hbN : ∀ x ∈ N.val, b * x ∈ N.val := (map_eq_iff_stable _ _).mp N.property.2 |>.1
  have hle : Subfield.closure ({a, b} : Set E) ≤ subgroup_stabilizing_field N.val :=
    Subfield.closure_le.mpr (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with h | h
      · subst s; exact haN
      · subst s; exact hbN)
  rw [hgen] at hle
  by_cases hN : N.val = ⊥
  · left
    ext x y
    rw [C.rel_iff_sub_mem]
    change x - y ∈ N.val ↔ x = y
    rw [hN, AddSubgroup.mem_bot, sub_eq_zero]
  · right
    have hNt : N.val = ⊤ := by
      obtain ⟨z, hz0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hN
      have hz0' : z.val ≠ 0 := fun h => hz0 (Subtype.ext h)
      apply top_unique
      intro x hx
      have hmul : x * z.val⁻¹ ∈ subgroup_stabilizing_field N.val := hle (Subfield.mem_top _)
      have hh : (x * z.val⁻¹) * z.val ∈ N.val := hmul z.val z.property
      simpa [mul_assoc, hz0'] using hh
    ext x y
    rw [C.rel_iff_sub_mem]
    change x - y ∈ N.val ↔ True
    rw [hNt]
    simp

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 生成系数有限域仿射积确是简单中项拟群。 -/
theorem generated_field_medial_simple [Finite E] {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤) :
    IsQuasigroup (fun x y => a * x + b * y + d) ∧
      IsMedial (fun x y => a * x + b * y + d) ∧
      IsSimpleAdditiveAffine (scale_equiv a ha) (scale_equiv b hb) d := by
  refine ⟨affine_product_quasigroup (scale_equiv a ha) (scale_equiv b hb) d,
    ?_, generated_field_affine_simple ha hb hgen⟩
  apply (affine_product_medial_iff (scale_equiv a ha) (scale_equiv b hb) d).mpr
  intro y
  simp only [scale_equiv_apply]
  ac_rfl

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 有限域单位群生成元也生成全域。 -/
theorem exists_nonzero_field_generator [Finite E] :
    ∃ a : E, a ≠ 0 ∧ Subfield.closure ({a, 1} : Set E) = ⊤ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  refine ⟨(g : E), g.ne_zero, ?_⟩
  let R := Subfield.closure ({(g : E), 1} : Set E)
  have hgR : (g : E) ∈ R := Subfield.subset_closure (by simp)
  apply top_unique
  intro x hx
  change x ∈ R
  by_cases hx0 : x = 0
  · rw [hx0]
    exact R.zero_mem
  · let u := Units.mk0 x hx0
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have he : (g : E) ^ m = x := by
      simpa [u] using congrArg (fun z : Eˣ => (z : E)) hm
    rw [← he]
    exact R.zpow_mem hgR m

end FieldConverse

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 任意素数幂阶有具体简单中项仿射拟群。 -/
theorem exists_simple_medial_prime_power (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    ∃ (a : GaloisField p n) (ha : a ≠ 0),
      IsQuasigroup (fun x y : GaloisField p n => a * x + 1 * y + 0) ∧
      IsMedial (fun x y : GaloisField p n => a * x + 1 * y + 0) ∧
      IsSimpleAdditiveAffine (scale_equiv a ha) (scale_equiv 1 one_ne_zero) 0 ∧
      Nat.card (GaloisField p n) = p ^ n := by
  obtain ⟨a, ha, hgen⟩ := exists_nonzero_field_generator (E := GaloisField p n)
  obtain ⟨hq, hm, hs⟩ := generated_field_medial_simple (d := 0) ha one_ne_zero hgen
  exact ⟨a, ha, hq, hm, hs, GaloisField.card p n (Nat.ne_of_gt hn)⟩

/-- Existence of a nontrivial finite simple medial affine quasigroup on
a carrier of the specified cardinality. -/
def HasSimpleMedialAffineOrder (m : ℕ) : Prop :=
  ∃ (A : Type) (G : AddCommGroup A), letI : AddCommGroup A := G
    Finite A ∧ Nontrivial A ∧ ∃ (S T : A ≃+ A) (c : A),
      (∀ x, S (T x) = T (S x)) ∧ IsSimpleAdditiveAffine S T c ∧ Nat.card A = m

/-- Math Workspace anchor: h-58b8f8f541ab9ac4 有限简单中项仿射拟群可能阶数的完整充要条件。 -/
theorem simple_medial_affine_order_iff (m : ℕ) :
    HasSimpleMedialAffineOrder m ↔ ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ m = p ^ n := by
  constructor
  · rintro ⟨A, G, hfin, hnon, S, T, c, _, hs, hc⟩
    letI : AddCommGroup A := G
    letI : Finite A := hfin
    letI : Nontrivial A := hnon
    obtain ⟨p, n, hp, hn, hPN⟩ := simple_card_prime_power hs
    exact ⟨p, n, hp, hn, hc.symm.trans hPN⟩
  · rintro ⟨p, n, hp, hn, hm⟩
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha, _, _, hs, hcard⟩ := exists_simple_medial_prime_power p n hn
    have hcomm : ∀ x, scale_equiv a ha (scale_equiv (1 : GaloisField p n) one_ne_zero x) =
      scale_equiv 1 one_ne_zero (scale_equiv a ha x) := by simp
    exact ⟨GaloisField p n, inferInstance, inferInstance, inferInstance,
      scale_equiv a ha, scale_equiv 1 one_ne_zero, 0, hcomm, hs, hcard.trans hm.symm⟩

end MathLibrary.UniversalAlgebra
