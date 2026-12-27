import MathLibrary.UniversalAlgebra.SimpleMedialClassCount
import MathLibrary.UniversalAlgebra.FieldAffineAutomorphisms
import Mathlib.Data.Finite.Perm

/-!
# Counting actual labeled simple medial multiplication tables

The symmetric group genuinely acts on the previously constructed type of all
simple medial operations. Labeled tables are counted before quotienting by
isomorphism, with exact stabilizer sizes and an actual partition into fibers.
-/

namespace MathLibrary.UniversalAlgebra

universe u v
variable {Q : Type u} {R : Type v}

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Relabel a multiplication by simultaneous permutation of the inputs and
output. -/
def relabel_operation (e : Q ≃ R) (op : Q → Q → Q) : R → R → R :=
  fun x y => e (op (e.symm x) (e.symm y))

theorem relabel_operation_preserves (e : Q ≃ R) (op : Q → Q → Q) (x y : Q) :
    e (op x y) = relabel_operation e op (e x) (e y) := by
  simp [relabel_operation]

theorem relabel_quasigroup (e : Q ≃ R) {op : Q → Q → Q} (h : IsQuasigroup op) :
    IsQuasigroup (relabel_operation e op) := by
  constructor
  · intro a
    exact e.bijective.comp ((h.1 (e.symm a)).comp e.symm.bijective)
  · intro b
    exact e.bijective.comp ((h.2 (e.symm b)).comp e.symm.bijective)

theorem relabel_medial (e : Q ≃ R) {op : Q → Q → Q} (h : IsMedial op) :
    IsMedial (relabel_operation e op) := by
  intro x y z w
  simp only [relabel_operation, Equiv.symm_apply_apply]
  rw [h]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Simplicity of all three quasigroup operations survives relabeling:
pull back any alleged congruence along the relabeling equivalence. -/
theorem relabel_simple (e : Q ≃ R) {op : Q → Q → Q} (hq : IsQuasigroup op)
    (h : IsSimpleQuasigroup hq) : IsSimpleQuasigroup (relabel_quasigroup e hq) := by
  intro r hr
  let s := Setoid.comap e r
  have he := relabel_operation_preserves e op
  have hd := OperationIsomorphic.preserves_divisions hq (relabel_quasigroup e hq) e he
  have hcompat : QuasigroupCompatible hq s := by
    constructor
    · intro x x' y y' hx hy
      change r.r (e (op x y)) (e (op x' y'))
      rw [he, he]
      exact hr.1 hx hy
    · constructor
      · intro x x' y y' hx hy
        change r.r (e ((hq.left_translation x).symm y)) (e ((hq.left_translation x').symm y'))
        rw [hd.1, hd.1]
        exact hr.2.1 hx hy
      · intro x x' y y' hx hy
        change r.r (e ((hq.right_translation y).symm x)) (e ((hq.right_translation y').symm x'))
        rw [hd.2, hd.2]
        exact hr.2.2 hx hy
  have hsrel (x y : R) : r.r x y ↔ s.r (e.symm x) (e.symm y) := by
    change r.r x y ↔ r.r (e (e.symm x)) (e (e.symm y))
    simp
  rcases h s hcompat with hbot | htop
  · left
    ext x y
    rw [hsrel, hbot]
    change e.symm x = e.symm y ↔ x = y
    exact e.symm.injective.eq_iff
  · right
    ext x y
    rw [hsrel, htop]
    rfl

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Actual relabeling of a simple medial operation. -/
def simple_medial_relabel (e : Q ≃ R) (q : SimpleMedialOperation Q) :
    SimpleMedialOperation R :=
  ⟨relabel_operation e q.op, relabel_quasigroup e q.quasigroup,
    relabel_medial e q.medial, relabel_simple e q.quasigroup q.simple⟩

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 A bijection of label sets induces an actual bijection of their entire
simple medial operation families. -/
def simple_medial_relabel_equiv (e : Q ≃ R) :
    SimpleMedialOperation Q ≃ SimpleMedialOperation R where
  toFun := simple_medial_relabel e
  invFun := simple_medial_relabel e.symm
  left_inv q := by
    apply simple_medial_operation_injective
    funext x y
    simp [simple_medial_relabel, relabel_operation]
  right_inv q := by
    apply simple_medial_operation_injective
    funext x y
    simp [simple_medial_relabel, relabel_operation]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The symmetric group acts on the actual set of simple medial operations. -/
instance simple_medial_perm_action : MulAction (Equiv.Perm Q) (SimpleMedialOperation Q) where
  smul := simple_medial_relabel
  one_smul q := by
    apply simple_medial_operation_injective
    funext x y
    rfl
  mul_smul e f q := by
    apply simple_medial_operation_injective
    funext x y
    change relabel_operation (e * f) q.op x y =
      relabel_operation e (relabel_operation f q.op) x y
    simp only [relabel_operation, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Orbit equivalence is exactly actual multiplication isomorphism. -/
theorem simple_medial_mem_orbit_iff (q q' : SimpleMedialOperation Q) :
    q' ∈ MulAction.orbit (Equiv.Perm Q) q ↔ OperationIsomorphic q.op q'.op := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, relabel_operation_preserves e q.op⟩
  · rintro ⟨e, he⟩
    refine ⟨e, simple_medial_operation_injective ?_⟩
    funext x y
    change e (q.op (e.symm x) (e.symm y)) = q'.op x y
    rw [he, e.apply_symm_apply, e.apply_symm_apply]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The stabilizer is precisely the set of actual automorphism permutations,
for every simple medial operation. -/
theorem simple_medial_mem_stabilizer_iff (q : SimpleMedialOperation Q) (e : Equiv.Perm Q) :
    e ∈ MulAction.stabilizer (Equiv.Perm Q) q ↔
      ∀ x y, e (q.op x y) = q.op (e x) (e y) := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h x y
    have he := congrArg (fun q : SimpleMedialOperation Q => q.op (e x) (e y)) h
    change e (q.op (e.symm (e x)) (e.symm (e y))) = q.op (e x) (e y) at he
    simpa only [e.symm_apply_apply] using he
  · intro he
    apply simple_medial_operation_injective
    funext x y
    change e (q.op (e.symm x) (e.symm y)) = q.op x y
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 In the field-affine representative the stabilizer equals the previously
computed field-affine automorphism subgroup, not a numerical surrogate. -/
theorem generated_medial_stabilizer_eq {E : Type u} [Field E] [Finite E]
    (ab : GeneratingCoefficientPair E) (d : E) :
    MulAction.stabilizer (Equiv.Perm E) (generated_medial_operation ab d) =
      field_affine_aut_group ab.val.1 ab.val.2 d := by
  ext e
  rw [simple_medial_mem_stabilizer_iff]
  rfl

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The actual fiber of the isomorphism quotient, all labeled tables in one
isomorphism class. -/
abbrev MedialClassFiber (c : SimpleMedialClasses Q) :=
  {q : SimpleMedialOperation Q // Quotient.mk (simple_medial_setoid Q) q = c}

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The fiber of an actual class is exactly its relabeling orbit. -/
def medial_class_fiber_equiv_orbit (q : SimpleMedialOperation Q) :
    MedialClassFiber (Quotient.mk (simple_medial_setoid Q) q) ≃
      MulAction.orbit (Equiv.Perm Q) q := by
  apply Equiv.subtypeEquivRight
  intro q'
  change Quotient.mk (simple_medial_setoid Q) q' = Quotient.mk (simple_medial_setoid Q) q ↔
    q' ∈ MulAction.orbit (Equiv.Perm Q) q
  rw [simple_medial_mem_orbit_iff]
  exact ⟨fun h => (Quotient.exact h : OperationIsomorphic q'.op q.op).symm,
    fun h => Quotient.sound h.symm⟩

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The orbit-stabilizer formula computes the actual number of labeled
multiplications in each class. -/
theorem medial_class_fiber_card_mul_stabilizer [Finite Q] (q : SimpleMedialOperation Q) :
    Nat.card (MedialClassFiber (Quotient.mk (simple_medial_setoid Q) q)) *
      Nat.card (MulAction.stabilizer (Equiv.Perm Q) q) = Nat.factorial (Nat.card Q) := by
  rw [Nat.card_congr (medial_class_fiber_equiv_orbit q), ← Nat.card_perm]
  letI := Fintype.ofFinite (Equiv.Perm Q)
  letI := Fintype.ofFinite (MulAction.orbit (Equiv.Perm Q) q)
  letI := Fintype.ofFinite (MulAction.stabilizer (Equiv.Perm Q) q)
  simpa only [Nat.card_eq_fintype_card] using
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm Q) q

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 By the positive cardinality of the stabilizer, the class fiber cardinal
is the exact quotient of the symmetric group order. -/
theorem medial_class_fiber_card [Finite Q] (q : SimpleMedialOperation Q) :
    Nat.card (MedialClassFiber (Quotient.mk (simple_medial_setoid Q) q)) =
      Nat.factorial (Nat.card Q) / Nat.card (MulAction.stabilizer (Equiv.Perm Q) q) := by
  rw [← medial_class_fiber_card_mul_stabilizer q]
  exact (Nat.mul_div_cancel _ Nat.card_pos).symm

section FiniteField
variable (p n : ℕ) [Fact p.Prime]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 L_p(n) counts the actual multiplication tables on the fixed finite field
carrier, without quotienting by isomorphism. -/
noncomputable def labeled_medial_count : ℕ :=
  Nat.card (SimpleMedialOperation (GaloisField p n))

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The ordinary class has q!/(q-1) actual labeled multiplications. -/
theorem ordinary_medial_fiber_card (hn : n ≠ 0) (ab : CoeffPair p n) (d : GaloisField p n)
    (h : ab.val.1 + ab.val.2 ≠ 1) :
    Nat.card (MedialClassFiber (Quotient.mk (simple_medial_setoid _) (generated_medial_operation ab d))) =
      Nat.factorial (p ^ n) / (p ^ n - 1) := by
  rw [medial_class_fiber_card, generated_medial_stabilizer_eq,
    field_affine_ordinary_aut_card ab.property.1 ab.property.2.1 ab.property.2.2 h,
    GaloisField.card p n hn]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The special zero-constant class has q!/(q(q-1)) actual labeled tables. -/
theorem special_zero_medial_fiber_card (hn : n ≠ 0) (ab : CoeffPair p n)
    (h : ab.val.1 + ab.val.2 = 1) :
    Nat.card (MedialClassFiber (Quotient.mk (simple_medial_setoid _) (generated_medial_operation ab 0))) =
      Nat.factorial (p ^ n) / (p ^ n * (p ^ n - 1)) := by
  rw [medial_class_fiber_card, generated_medial_stabilizer_eq,
    field_affine_zero_exceptional_aut_card ab.property.1 ab.property.2.1 ab.property.2.2 h,
    GaloisField.card p n hn]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The special nonzero-constant class has q!/q actual labeled tables. -/
theorem special_nonzero_medial_fiber_card (hn : n ≠ 0) (ab : CoeffPair p n) (d : GaloisField p n)
    (h : ab.val.1 + ab.val.2 = 1) (hd : d ≠ 0) :
    Nat.card (MedialClassFiber (Quotient.mk (simple_medial_setoid _) (generated_medial_operation ab d))) =
      Nat.factorial (p ^ n) / p ^ n := by
  rw [medial_class_fiber_card, generated_medial_stabilizer_eq,
    field_affine_nonzero_exceptional_aut_card ab.property.1 ab.property.2.1 ab.property.2.2 h hd,
    GaloisField.card p n hn]

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Actual fiber weights on the first normalized orbit summand, restricted
to its ordinary locus. -/
theorem normalized_ordinary_fiber_card (hn : n ≠ 0) (o : CoeffOrbit p n)
    (h : ¬ coeff_orbit_special p n o) :
    Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inl o))) =
      Nat.factorial (p ^ n) / (p ^ n - 1) := by
  revert h
  refine Quotient.inductionOn o ?_
  intro ab hab
  exact ordinary_medial_fiber_card p n hn ab 0 hab

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Actual fiber weights on the first normalized orbit summand, restricted
to its special locus. -/
theorem normalized_special_zero_fiber_card (hn : n ≠ 0) (o : CoeffOrbit p n)
    (h : coeff_orbit_special p n o) :
    Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inl o))) =
      Nat.factorial (p ^ n) / (p ^ n * (p ^ n - 1)) := by
  revert h
  refine Quotient.inductionOn o ?_
  intro ab hab
  exact special_zero_medial_fiber_card p n hn ab hab

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Actual fiber weights on the second normalized orbit summand. -/
theorem normalized_special_nonzero_fiber_card (hn : n ≠ 0) (o : SpecialOrbit p n) :
    Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inr o))) =
      Nat.factorial (p ^ n) / p ^ n := by
  refine Quotient.inductionOn o ?_
  intro ab
  exact special_nonzero_medial_fiber_card p n hn ab.val 1 ab.property one_ne_zero

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Disjointly partition actual labeled operations by their actual class
quotient, then use the proved normalized-family bijection to sum the
three distinct stabilizer weights. -/
theorem labeled_medial_count_split (hn : n ≠ 0) :
    labeled_medial_count p n =
      (generating_pair_count p n - special_pair_count p n) / n *
          (Nat.factorial (p ^ n) / (p ^ n - 1)) +
      special_pair_count p n / n * (Nat.factorial (p ^ n) / (p ^ n * (p ^ n - 1))) +
      special_pair_count p n / n * (Nat.factorial (p ^ n) / p ^ n) := by
  classical
  let q := p ^ n
  let C := SimpleMedialClasses (GaloisField p n)
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype (CoeffOrbit p n) := Fintype.ofFinite _
  letI : Fintype (SpecialOrbit p n) := Fintype.ofFinite _
  letI : Fintype {o : CoeffOrbit p n // coeff_orbit_special p n o} := Fintype.ofFinite _
  letI : Fintype {o : CoeffOrbit p n // ¬ coeff_orbit_special p n o} := Fintype.ofFinite _
  let cfun : SimpleMedialOperation (GaloisField p n) → C :=
    Quotient.mk (simple_medial_setoid _)
  have hpart := (Nat.card_congr (Equiv.sigmaFiberEquiv cfun)).symm
  rw [Nat.card_sigma] at hpart
  change labeled_medial_count p n = ∑ c : C, Nat.card (MedialClassFiber c) at hpart
  let f₀ : CoeffOrbit p n → ℕ :=
    fun o => Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inl o)))
  let f₁ : SpecialOrbit p n → ℕ :=
    fun o => Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inr o)))
  have hfamily : (∑ c : C, Nat.card (MedialClassFiber c)) =
      ∑ z : CoeffOrbit p n ⊕ SpecialOrbit p n, Sum.elim f₀ f₁ z := by
    symm
    apply Fintype.sum_equiv (medial_class_family_equiv p n)
    intro z
    cases z <;> rfl
  rw [hpart, hfamily, Fintype.sum_sum_type]
  change (∑ o, f₀ o) + (∑ o, f₁ o) = _
  let e := Equiv.sumCompl (coeff_orbit_special p n)
  have hsplit : (∑ o, f₀ o) =
      (∑ o : {o : CoeffOrbit p n // coeff_orbit_special p n o}, f₀ o.val) +
      (∑ o : {o : CoeffOrbit p n // ¬ coeff_orbit_special p n o}, f₀ o.val) := by
    calc
      (∑ o, f₀ o) = ∑ z, f₀ (e z) :=
        (Fintype.sum_equiv e (fun z => f₀ (e z)) f₀ (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.sum_sum_type]; rfl
  rw [hsplit]
  have hs0 : (∑ o : {o : CoeffOrbit p n // coeff_orbit_special p n o}, f₀ o.val) =
      Nat.card (SpecialOrbit p n) * (Nat.factorial q / (q * (q - 1))) := by
    simp only [f₀, q]
    rw [show (∑ o : {o : CoeffOrbit p n // coeff_orbit_special p n o},
      Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inl o.val)))) =
      ∑ _ : {o : CoeffOrbit p n // coeff_orbit_special p n o},
        Nat.factorial (p ^ n) / (p ^ n * (p ^ n - 1)) from
          Finset.sum_congr rfl (fun o _ => normalized_special_zero_fiber_card p n hn o.val o.property)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (special_orbit_subtype_equiv p n)]
    rfl
  have ho : (∑ o : {o : CoeffOrbit p n // ¬ coeff_orbit_special p n o}, f₀ o.val) =
      ((generating_pair_count p n - special_pair_count p n) / n) * (Nat.factorial q / (q - 1)) := by
    simp only [f₀, q]
    rw [show (∑ o : {o : CoeffOrbit p n // ¬ coeff_orbit_special p n o},
      Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inl o.val)))) =
      ∑ _ : {o : CoeffOrbit p n // ¬ coeff_orbit_special p n o},
        Nat.factorial (p ^ n) / (p ^ n - 1) from
          Finset.sum_congr rfl (fun o _ => normalized_ordinary_fiber_card p n hn o.val o.property)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ordinary_orbit_count p n hn]
    rfl
  have hs1 : (∑ o, f₁ o) =
      Nat.card (SpecialOrbit p n) * (Nat.factorial q / q) := by
    simp only [f₁, q]
    rw [show (∑ o : SpecialOrbit p n,
      Nat.card (MedialClassFiber (medial_class_family_map p n (Sum.inr o)))) =
      ∑ _ : SpecialOrbit p n, Nat.factorial (p ^ n) / p ^ n from
          Finset.sum_congr rfl (fun o _ => normalized_special_nonzero_fiber_card p n hn o)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [hs0, ho, hs1, special_orbit_count p n hn]
  dsimp [q]
  ac_rfl

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Exact cancellation of the two special stabilizer weights. The proof
uses factorial divisibility and actual integral orbit counts, so the final
quotient has no rounding ambiguity. -/
theorem labeled_medial_count_formula (hn : n ≠ 0) :
    labeled_medial_count p n =
      Nat.factorial (p ^ n) * generating_pair_count p n / (n * (p ^ n - 1)) := by
  let q := p ^ n
  let r := Nat.factorial (q - 2)
  let G := generating_pair_count p n
  let H := special_pair_count p n
  have hq : 2 ≤ q := (Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt)
  have hq₁ : q = (q - 1) + 1 := by omega
  have hq₂ : q - 1 = (q - 2) + 1 := by omega
  have hfact : q.factorial = q * (q - 1) * r := by
    have hf₁ : q.factorial = q * (q - 1).factorial := by
      have hs := Nat.factorial_succ (q - 1)
      rw [← hq₁] at hs
      exact hs
    have hf₂ : (q - 1).factorial = (q - 1) * r := by
      have hs := Nat.factorial_succ (q - 2)
      rw [← hq₂] at hs
      exact hs
    rw [hf₁, hf₂, mul_assoc]
  have hdiv₁ : q.factorial / (q - 1) = q * r := by
    rw [hfact, show q * (q - 1) * r = q * r * (q - 1) by ring]
    exact Nat.mul_div_cancel _ (by omega)
  have hdiv₂ : q.factorial / (q * (q - 1)) = r := by
    rw [hfact]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))
  have hdiv₃ : q.factorial / q = (q - 1) * r := by
    rw [hfact, mul_assoc]
    exact Nat.mul_div_cancel_left _ (by omega)
  have hle : H ≤ G :=
    Nat.card_le_card_of_injective (Subtype.val : SpecialCoefficientPair p n → CoeffPair p n)
      Subtype.val_injective
  have hsum : H + (G - H) = G := Nat.add_sub_of_le hle
  have hdiv := Nat.add_div_of_dvd_right
    (a := H) (b := G - H) (special_pair_card_dvd p n hn)
  rw [hsum] at hdiv
  have hL : labeled_medial_count p n = (G / n) * (q * r) := by
    rw [labeled_medial_count_split p n hn]
    change (G-H)/n * (q.factorial/(q-1)) + H/n * (q.factorial/(q*(q-1))) +
      H/n * (q.factorial/q) = (G/n)*(q*r)
    rw [hdiv₁, hdiv₂, hdiv₃, hdiv]
    calc
      _ = (G - H) / n * (q * r) + H / n * (((q - 1) + 1) * r) := by ring
      _ = _ := by rw [← hq₁]; ring
  have hG : G / n * n = G := Nat.div_mul_cancel (generating_pair_card_dvd p n hn)
  rw [hL]
  change G/n * (q*r) = q.factorial * G / (n * (q-1))
  symm
  calc
    q.factorial * G / (n * (q - 1)) =
        (q * (q - 1) * r) * (G / n * n) / (n * (q - 1)) := by rw [hfact, hG]
    _ = (n * (q - 1)) * (G / n * (q * r)) / (n * (q - 1)) := by ring_nf
    _ = G / n * (q * r) := Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega))

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The formula counts operations on any fixed finite label set with exactly
the specified cardinality, independently of labels or field structure on the
set. -/
theorem labeled_medial_count_of_card [Finite Q] (hn : n ≠ 0)
    (hcard : Nat.card Q = p ^ n) :
    Nat.card (SimpleMedialOperation Q) =
      Nat.factorial (p ^ n) * generating_pair_count p n / (n * (p ^ n - 1)) := by
  letI := Fintype.ofFinite Q
  letI := Fintype.ofFinite (GaloisField p n)
  let e : Q ≃ GaloisField p n := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, GaloisField.card p n hn]
    exact hcard)
  exact (Nat.card_congr (simple_medial_relabel_equiv e)).trans (labeled_medial_count_formula p n hn)

end FiniteField

section FourElementExample

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Actual generated coefficient count for the four-element field, evaluated
by the proven Möbius formula. -/
theorem four_element_generating_pair_count : generating_pair_count 2 2 = 8 := by
  have h := generating_pair_count_mobius 2 2 (by decide)
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h
  exact_mod_cast h

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 Actual special generating coefficient count for the four-element field. -/
theorem four_element_special_pair_count : special_pair_count 2 2 = 2 := by
  have h := special_pair_count_mobius 2 2 (by decide)
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h
  exact_mod_cast h

/-- Math Workspace anchor: h-8883b1a0a35eb8c8 The four-element case has 32 genuinely distinct labeled multiplication
tables but only five isomorphism classes. -/
theorem four_element_labeled_vs_class_count :
    labeled_medial_count 2 2 = 32 ∧
      Nat.card (SimpleMedialClasses (GaloisField 2 2)) = 5 := by
  constructor
  · rw [labeled_medial_count_formula 2 2 (by decide), four_element_generating_pair_count]
    decide
  · rw [simple_medial_class_count 2 2 (by decide), four_element_generating_pair_count,
      four_element_special_pair_count]

end FourElementExample

end MathLibrary.UniversalAlgebra
