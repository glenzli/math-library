import MathLibrary.UniversalAlgebra.GeneratingPairMobius

/-!
# Counting generating coefficient pairs whose sum is one

Restrict the established actual subfield partition to the sum-one locus.
This preserves the shared generated-pair representation and does not assume
a separate counting recurrence.
-/

namespace MathLibrary.UniversalAlgebra

universe u
variable {E : Type u} [Field E]

abbrev SumOneNonzeroPair (E : Type u) [Field E] :=
  {x : NonzeroCoefficientPair E // x.val.1 + x.val.2 = 1}

/-- Math Workspace anchor: h-7a627e696d2b18cc The same sum-one subtype used by SpecialCoefficientPair, but for an
arbitrary field carrier. -/
abbrev SumOneGeneratingPair (E : Type u) [Field E] :=
  {x : GeneratingCoefficientPair E // x.val.1 + x.val.2 = 1}

/-- Math Workspace anchor: h-7a627e696d2b18cc All nonzero sum-one pairs correspond exactly to field elements other
than zero and one. -/
def sum_one_nonzero_pair_equiv :
    SumOneNonzeroPair E ≃ {x : E // x ≠ 0 ∧ x ≠ 1} where
  toFun x := ⟨x.val.val.1, x.val.property.1, by
    intro h
    have he := x.property
    rw [h] at he
    exact x.val.property.2 (add_left_cancel (he.trans (add_zero 1).symm))⟩
  invFun x :=
    ⟨⟨(x.val, 1 - x.val), x.property.1,
      fun h => x.property.2 (sub_eq_zero.mp h).symm⟩, by change x.val + (1 - x.val) = 1; ring⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (x.val.val.1, 1 - x.val.val.1) = x.val.val
    apply Prod.ext
    · rfl
    · change 1 - x.val.val.1 = x.val.val.2
      exact sub_eq_of_eq_add (by rw [add_comm]; exact x.property.symm)
  right_inv _ := rfl

/-- Math Workspace anchor: h-7a627e696d2b18cc The nonzero sum-one locus has exactly q-2 elements in a finite field. -/
theorem sum_one_nonzero_pair_card [Finite E] :
    Nat.card (SumOneNonzeroPair E) = Nat.card E - 2 := by
  rw [Nat.card_congr sum_one_nonzero_pair_equiv]
  let s := ({0, 1} : Set E)
  have hs : {x : E | x ≠ 0 ∧ x ≠ 1} = sᶜ := by
    ext x
    simp [s]
  have hc : Nat.card {x : E // x ≠ 0 ∧ x ≠ 1} = sᶜ.ncard := by
    change Nat.card ↥({x : E | x ≠ 0 ∧ x ≠ 1} : Set E) = _
    rw [hs, Nat.card_coe_set_eq]
  rw [hc, Set.ncard_compl, show s.ncard = 2 from Set.ncard_pair zero_ne_one]

/-- Math Workspace anchor: h-7a627e696d2b18cc The pair (a,1-a) and a alone generate exactly the same subfield. -/
theorem closure_sum_one_pair (a : E) :
    Subfield.closure ({a, 1 - a} : Set E) = Subfield.closure ({a} : Set E) := by
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Subfield.subset_closure (by simp)
    · exact Subfield.sub_mem _ (Subfield.one_mem _) (Subfield.subset_closure (by simp))
  · exact Subfield.closure_mono (by simp)

/-- Math Workspace anchor: h-7a627e696d2b18cc Restrict the established partition of all nonzero pairs by their
generated subfield to the sum-one locus. -/
noncomputable def sum_one_pair_partition :
    (Σ K : Subfield E, SumOneGeneratingPair K) ≃ SumOneNonzeroPair E := by
  let S := Σ K : Subfield E, GeneratingCoefficientPair K
  let q : S → Prop := fun x => x.2.val.1 + x.2.val.2 = 1
  let e₀ : (Σ K : Subfield E, SumOneGeneratingPair K) ≃ Subtype q :=
    { toFun := fun x => ⟨⟨x.1, x.2.val⟩, x.2.property⟩
      invFun := fun x => ⟨x.val.1, x.val.2, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e₀.trans (nonzero_pair_partition.subtypeEquiv ?_)
  rintro ⟨K, x⟩
  change x.val.1 + x.val.2 = 1 ↔ (x.val.1 : E) + (x.val.2 : E) = 1
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Math Workspace anchor: h-7a627e696d2b18cc Special generating pairs transport under the established field
isomorphism of each subfield with the canonical field of its degree. -/
noncomputable def finite_subfield_special_pair_equiv
    (p n : ℕ) [Fact p.Prime] (K : Subfield (GaloisField p n)) :
    SumOneGeneratingPair K ≃ SumOneGeneratingPair (GaloisField p (finite_subfield_degree p n K)) := by
  apply (finite_subfield_pair_equiv p n K).subtypeEquiv
  intro x
  let e := (GaloisField.algEquivGaloisField p _
      (K := prime_intermediate_field p n K) (finite_subfield_card p n K)).toRingEquiv
  change x.val.1 + x.val.2 = 1 ↔ e x.val.1 + e x.val.2 = 1
  rw [← map_add, ← map_one e, e.injective.eq_iff]
  rfl

section FiniteField
open Polynomial

variable (p n : ℕ) [Fact p.Prime]

/-- Math Workspace anchor: h-7a627e696d2b18cc H_p(n) is the actual cardinality of the same special generating-pair
set appearing in the Frobenius orbit theorem. -/
noncomputable def special_pair_count : ℕ :=
  Nat.card (SpecialCoefficientPair p n)

/-- Math Workspace anchor: h-7a627e696d2b18cc Actual sum-one pair count by generated subfield. -/
theorem special_pair_divisor_sum (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, special_pair_count p d = p ^ n - 2 := by
  classical
  let e := subfield_degree_equiv_divisors p n hn
  letI : Fintype (Subfield (GaloisField p n)) := Fintype.ofEquiv _ e.symm
  have hp := Nat.card_congr (sum_one_pair_partition (E := GaloisField p n))
  rw [Nat.card_sigma, sum_one_nonzero_pair_card, GaloisField.card p n hn] at hp
  calc
    ∑ d ∈ n.divisors, special_pair_count p d =
        ∑ d : {d : ℕ // d ∈ n.divisors}, special_pair_count p d :=
      Finset.sum_subtype n.divisors (fun _ => Iff.rfl) (fun d => special_pair_count p d)
    _ = ∑ K : Subfield (GaloisField p n), Nat.card (SumOneGeneratingPair K) := by
      symm
      apply Fintype.sum_equiv e
      intro K
      exact Nat.card_congr (finite_subfield_special_pair_equiv p n K)
    _ = p ^ n - 2 := hp

/-- Math Workspace anchor: h-7a627e696d2b18cc Möbius inversion gives the true special generating-pair count. -/
theorem special_pair_count_mobius (hn : n ≠ 0) :
    (special_pair_count p n : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * ((p ^ d - 2 : ℕ) : ℤ) := by
  let f : ℕ → ℤ := fun d => special_pair_count p d
  let g : ℕ → ℤ := fun d => ((p ^ d - 2 : ℕ) : ℤ)
  have hrec : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := by
    intro m hm
    change ∑ d ∈ m.divisors, (special_pair_count p d : ℤ) = ((p ^ m - 2 : ℕ) : ℤ)
    rw [← Nat.cast_sum, special_pair_divisor_sum p m hm.ne']
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hrec n
    (Nat.pos_of_ne_zero hn)
  exact hinv.symm.trans (Nat.sum_divisorsAntidiagonal' (fun i j =>
    ArithmeticFunction.moebius i * g j) (n := n))

/-- Math Workspace anchor: h-7a627e696d2b18cc In degree one the two excluded field elements must still be subtracted. -/
theorem special_pair_count_one : special_pair_count p 1 = p - 2 := by
  simpa [Nat.divisors_one] using special_pair_divisor_sum p 1 one_ne_zero

/-- Math Workspace anchor: h-7a627e696d2b18cc The constant term cancels in the Möbius formula for n>1, but not n=1. -/
theorem special_pair_count_mobius_of_one_lt (hn : 1 < n) :
    (special_pair_count p n : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (p : ℤ)^d := by
  have hmu : ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) = 0 := by
    have hz := congrArg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    change (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n at hz
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg (by omega : n ≠ 1)] at hz
    have he := Nat.sum_divisorsAntidiagonal' (fun i j =>
      ArithmeticFunction.moebius i * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) j) (n := n)
    rw [he] at hz
    rw [← hz]
    apply Finset.sum_congr rfl
    intro d hd
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (Nat.pos_of_mem_divisors hd).ne', Nat.cast_one, mul_one]
  rw [special_pair_count_mobius p n (by omega)]
  calc
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n/d) * ((p^d-2:ℕ):ℤ) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n/d) * (p:ℤ)^d -
          ArithmeticFunction.moebius (n/d) * 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.cast_sub (Nat.one_lt_pow (Nat.pos_of_mem_divisors hd).ne'
        (Fact.out : p.Prime).one_lt), Nat.cast_pow]
      norm_num [mul_sub]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmu, zero_mul, sub_zero]

/-- Math Workspace anchor: h-7a627e696d2b18cc The degree of the subfield generated by one element is its minimal
polynomial degree over the prime field. -/
theorem finite_subfield_singleton_degree (x : GaloisField p n) :
    finite_subfield_degree p n (Subfield.closure ({x} : Set (GaloisField p n))) =
      (minpoly (ZMod p) x).natDegree := by
  let K := Subfield.closure ({x} : Set (GaloisField p n))
  have hK : prime_intermediate_field p n K =
      IntermediateField.adjoin (ZMod p) ({x} : Set (GaloisField p n)) := by
    apply IntermediateField.toSubfield_injective
    change K = (IntermediateField.adjoin (ZMod p) ({x} : Set (GaloisField p n))).toSubfield
    rw [IntermediateField.adjoin_toSubfield]
    apply le_antisymm
    · exact Subfield.closure_mono (by intro y hy; exact Or.inr hy)
    · apply Subfield.closure_le.mpr
      rintro y (⟨z, rfl⟩ | hy)
      · obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective (n := p) z
        rw [map_natCast]
        exact natCast_mem K m
      · exact Subfield.subset_closure hy
  rw [finite_subfield_degree, hK]
  exact IntermediateField.adjoin.finrank (IsIntegral.of_finite _ x)

/-- Math Workspace anchor: h-7a627e696d2b18cc An element generates the whole finite field iff its degree is the full
field degree. -/
theorem generates_field_iff_full_degree (hn : n ≠ 0) (x : GaloisField p n) :
    Subfield.closure ({x} : Set (GaloisField p n)) = ⊤ ↔
      (minpoly (ZMod p) x).natDegree = n := by
  have htop : finite_subfield_degree p n (⊤ : Subfield (GaloisField p n)) = n := by
    have he : prime_intermediate_field p n (⊤ : Subfield (GaloisField p n)) = ⊤ := by
      ext y
      rfl
    rw [finite_subfield_degree, he, IntermediateField.finrank_top', GaloisField.finrank p hn]
  rw [← finite_subfield_singleton_degree p n x]
  constructor
  · intro h
    rw [h]
    exact htop
  · intro h
    exact finite_subfield_degree_injective p n (h.trans htop.symm)

/-- Math Workspace anchor: h-7a627e696d2b18cc In degree greater than one, every full-degree field element determines
one special generating pair and vice versa. -/
noncomputable def special_pair_full_degree_equiv (hn : 1 < n) :
    SpecialCoefficientPair p n ≃ {x : GaloisField p n // (minpoly (ZMod p) x).natDegree = n} where
  toFun x := ⟨x.val.val.1, (generates_field_iff_full_degree p n (by omega) _).mp (by
    have hb : x.val.val.2 = 1 - x.val.val.1 := by
      apply eq_sub_of_add_eq
      have h : x.val.val.1 + x.val.val.2 = 1 := x.property
      simpa [add_comm] using h
    have hg := x.val.property.2.2
    rw [hb, closure_sum_one_pair] at hg
    exact hg)⟩
  invFun x := by
    have h0 : x.val ≠ 0 := by
      intro hz
      have hd := x.property
      rw [hz, minpoly.zero, Polynomial.natDegree_X] at hd
      omega
    have h1 : x.val ≠ 1 := by
      intro hz
      have hd := x.property
      rw [hz, minpoly.one] at hd
      have hdeg : (Polynomial.X - 1 : (ZMod p)[X]).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_sub_C (1 : ZMod p)
      rw [hdeg] at hd
      omega
    have hg := (generates_field_iff_full_degree p n (by omega) x.val).mpr x.property
    exact ⟨⟨(x.val, 1 - x.val), h0, fun h => h1 (sub_eq_zero.mp h).symm,
      by rw [closure_sum_one_pair, hg]⟩, by change x.val + (1 - x.val) = 1; ring⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (x.val.val.1, 1 - x.val.val.1) = x.val.val
    apply Prod.ext
    · rfl
    · change 1 - x.val.val.1 = x.val.val.2
      exact sub_eq_of_eq_add (by rw [add_comm]; exact x.property.symm)
  right_inv _ := rfl

/-- Math Workspace anchor: h-7a627e696d2b18cc H_p(n) is the actual number of elements of degree n when n>1. -/
theorem special_pair_count_full_degree (hn : 1 < n) :
    special_pair_count p n =
      Nat.card {x : GaloisField p n // (minpoly (ZMod p) x).natDegree = n} :=
  Nat.card_congr (special_pair_full_degree_equiv p n hn)

/-- Math Workspace anchor: h-7a627e696d2b18cc Every element of the prime field has degree one, including zero and
one. Their exclusion is exactly the exceptional subtraction of two. -/
theorem prime_field_full_degree_card :
    Nat.card {x : GaloisField p 1 // (minpoly (ZMod p) x).natDegree = 1} = p := by
  have h (x : GaloisField p 1) : (minpoly (ZMod p) x).natDegree = 1 := by
    rw [← finite_subfield_singleton_degree p 1 x]
    exact Nat.dvd_one.mp (finite_subfield_degree_dvd p 1 one_ne_zero _)
  let e : {x : GaloisField p 1 // (minpoly (ZMod p) x).natDegree = 1} ≃ GaloisField p 1 :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, h x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, GaloisField.card p 1 one_ne_zero, pow_one]

end FiniteField

end MathLibrary.UniversalAlgebra
