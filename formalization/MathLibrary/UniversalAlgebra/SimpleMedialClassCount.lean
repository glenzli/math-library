import MathLibrary.UniversalAlgebra.SpecialPairMobius
import MathLibrary.UniversalAlgebra.FieldAffineConstants
import MathLibrary.UniversalAlgebra.FiniteFieldClassification

/-!
# Counting actual isomorphism classes of finite simple medial quasigroups

Start from all binary operations on a fixed carrier satisfying the quasigroup,
medial and simplicity axioms. The two orbit-quotient families will classify
their actual isomorphism classes, rather than merely hypothetical coefficient
orbits.
-/

namespace MathLibrary.UniversalAlgebra

universe u v
variable {Q : Type u} {E : Type v} [Field E]

/-- Math Workspace anchor: h-066946581cfffa97 Compatibility with multiplication and both actual quasigroup divisions. -/
def QuasigroupCompatible {op : Q → Q → Q} (hq : IsQuasigroup op) (r : Setoid Q) : Prop :=
  (∀ {x x' y y'}, r.r x x' → r.r y y' → r.r (op x y) (op x' y')) ∧
  (∀ {x x' y y'}, r.r x x' → r.r y y' →
    r.r ((hq.left_translation x).symm y) ((hq.left_translation x').symm y')) ∧
  (∀ {x x' y y'}, r.r x x' → r.r y y' →
    r.r ((hq.right_translation y).symm x) ((hq.right_translation y').symm x'))

/-- Math Workspace anchor: h-066946581cfffa97 Simplicity refers to all congruences of the actual quasigroup. -/
def IsSimpleQuasigroup {op : Q → Q → Q} (hq : IsQuasigroup op) : Prop :=
  ∀ r : Setoid Q, QuasigroupCompatible hq r → r = ⊥ ∨ r = ⊤

/-- Math Workspace anchor: h-066946581cfffa97 A multiplication on the fixed carrier with genuine quasigroup, medial,
and simple-congruence properties. -/
structure SimpleMedialOperation (Q : Type u) where
  op : Q → Q → Q
  quasigroup : IsQuasigroup op
  medial : IsMedial op
  simple : IsSimpleQuasigroup quasigroup

theorem simple_medial_operation_injective :
    Function.Injective (SimpleMedialOperation.op (Q := Q)) := by
  rintro ⟨f, hf, hmf, hsf⟩ ⟨g, hg, hmg, hsg⟩ h
  change f = g at h

  subst g
  rfl

instance [Finite Q] : Finite (SimpleMedialOperation Q) :=
  Finite.of_injective SimpleMedialOperation.op simple_medial_operation_injective

/-- Math Workspace anchor: h-066946581cfffa97 Isomorphism of binary operations via an actual carrier bijection.
For quasigroups it also preserves their unique division operations. -/
def OperationIsomorphic {A : Type u} {B : Type v}
    (f : A → A → A) (g : B → B → B) : Prop :=
  ∃ e : A ≃ B, ∀ x y, e (f x y) = g (e x) (e y)

namespace OperationIsomorphic

theorem refl (f : Q → Q → Q) : OperationIsomorphic f f :=
  ⟨Equiv.refl Q, fun _ _ => rfl⟩

theorem symm {A : Type u} {B : Type v} {f : A → A → A} {g : B → B → B}
    (h : OperationIsomorphic f g) : OperationIsomorphic g f := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y => e.injective ?_⟩
  rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply]

theorem trans {A B C : Type*} {f : A → A → A} {g : B → B → B} {h : C → C → C}
    (hfg : OperationIsomorphic f g) (hgh : OperationIsomorphic g h) : OperationIsomorphic f h := by
  obtain ⟨e, he⟩ := hfg
  obtain ⟨d, hd⟩ := hgh
  refine ⟨e.trans d, fun x y => ?_⟩
  change d (e (f x y)) = h (d (e x)) (d (e y))
  rw [he, hd]

/-- Math Workspace anchor: h-066946581cfffa97 A product-preserving bijection of quasigroups also preserves the actual
left and right divisions defined by inverse translations. -/
theorem preserves_divisions {A : Type u} {B : Type v}
    {f : A → A → A} {g : B → B → B} (hf : IsQuasigroup f) (hg : IsQuasigroup g)
    (e : A ≃ B) (he : ∀ x y, e (f x y) = g (e x) (e y)) :
    (∀ x y, e ((hf.left_translation x).symm y) = (hg.left_translation (e x)).symm (e y)) ∧
      (∀ x y, e ((hf.right_translation y).symm x) = (hg.right_translation (e y)).symm (e x)) := by
  constructor
  · intro x y
    apply (hg.left_translation (e x)).injective
    rw [Equiv.apply_symm_apply, IsQuasigroup.left_translation_apply, ← he,
      ← IsQuasigroup.left_translation_apply hf, Equiv.apply_symm_apply]
  · intro x y
    apply (hg.right_translation (e y)).injective
    rw [Equiv.apply_symm_apply, IsQuasigroup.right_translation_apply, ← he,
      ← IsQuasigroup.right_translation_apply hf, Equiv.apply_symm_apply]

end OperationIsomorphic

/-- Math Workspace anchor: h-066946581cfffa97 Actual isomorphism setoid on all simple medial operations. -/
def simple_medial_setoid (Q : Type u) : Setoid (SimpleMedialOperation Q) where
  r f g := OperationIsomorphic f.op g.op
  iseqv := ⟨fun f => OperationIsomorphic.refl f.op,
    fun h => h.symm, fun h k => h.trans k⟩

abbrev SimpleMedialClasses (Q : Type u) := Quotient (simple_medial_setoid Q)

section AffineTransfer
variable [AddCommGroup Q]

theorem affine_left_div_eq_actual (S T : Q ≃+ Q) (c x y : Q)
    (hq : IsQuasigroup (affine_product S T c)) :
    (hq.left_translation x).symm y = affine_left_div S T c x y := by
  apply (hq.left_translation x).injective
  rw [Equiv.apply_symm_apply, IsQuasigroup.left_translation_apply, affine_product_left_div]

theorem affine_right_div_eq_actual (S T : Q ≃+ Q) (c x y : Q)
    (hq : IsQuasigroup (affine_product S T c)) :
    (hq.right_translation y).symm x = affine_right_div S T c x y := by
  apply (hq.right_translation y).injective
  rw [Equiv.apply_symm_apply, IsQuasigroup.right_translation_apply, affine_product_right_div]

/-- Math Workspace anchor: h-066946581cfffa97 The general notion of congruence is exactly the existing three-operation
affine congruence in a field/additive representation. -/
theorem quasigroup_compatible_iff_affine (S T : Q ≃+ Q) (c : Q)
    (hq : IsQuasigroup (affine_product S T c)) (r : Setoid Q) :
    QuasigroupCompatible hq r ↔ AffineCompatible S T c r := by
  simp only [QuasigroupCompatible, affine_left_div_eq_actual, affine_right_div_eq_actual,
    AffineCompatible]

theorem simple_quasigroup_iff_affine (S T : Q ≃+ Q) (c : Q)
    (hq : IsQuasigroup (affine_product S T c)) :
    IsSimpleQuasigroup hq ↔ IsSimpleAdditiveAffine S T c := by
  constructor
  · intro h C
    exact h C.val ((quasigroup_compatible_iff_affine S T c hq _).mpr C.property)
  · intro h r hr
    exact h ⟨r, (quasigroup_compatible_iff_affine S T c hq r).mp hr⟩

end AffineTransfer

/-- Math Workspace anchor: h-066946581cfffa97 The actual simple medial multiplication associated with each generated
pair and arbitrary constant. -/
def generated_medial_operation [Finite E] (ab : GeneratingCoefficientPair E) (d : E) :
    SimpleMedialOperation E := by
  let a := ab.val.1
  let b := ab.val.2
  let ha := ab.property.1
  let hb := ab.property.2.1
  let h := generated_field_medial_simple (d := d) ha hb ab.property.2.2
  have hq : IsQuasigroup (affine_product (scale_equiv a ha) (scale_equiv b hb) d) := h.1
  exact ⟨fun x y => a * x + b * y + d, h.1, h.2.1,
    (simple_quasigroup_iff_affine _ _ _ hq).mpr h.2.2⟩

theorem generated_medial_operation_apply [Finite E] (ab : GeneratingCoefficientPair E) (d x y : E) :
    (generated_medial_operation ab d).op x y = ab.val.1 * x + ab.val.2 * y + d := rfl

/-- Math Workspace anchor: h-066946581cfffa97 Every simple medial quasigroup on a nontrivial finite carrier is
isomorphic to an operation in the generated-field family on any finite
field of the same cardinality. In particular this is a surjectivity
statement about actual quasigroup isomorphism classes. -/
theorem all_simple_medial_represented [Finite Q] [Nonempty Q] [Nontrivial Q] [Finite E]
    (hcard : Nat.card Q = Nat.card E) (q : SimpleMedialOperation Q) :
    ∃ ab : GeneratingCoefficientPair E, ∃ d : E,
      OperationIsomorphic (generated_medial_operation ab d).op q.op := by
  obtain ⟨G, hrep⟩ := (toyoda_bruck q.op).mp ⟨q.quasigroup, q.medial⟩
  letI : AddCommGroup Q := G
  obtain ⟨S, T, c, hc, heq⟩ := hrep
  have hEq : q.op = affine_product S T c := funext (fun x => funext (heq x))
  have hs : IsSimpleAdditiveAffine S T c := by
    rcases q with ⟨op, hq, hm, hs⟩
    change op = affine_product S T c at hEq
    subst op
    exact (simple_quasigroup_iff_affine _ _ _ _).mp hs
  obtain ⟨F, Ffield, hF, a, b, d, η, ha, hb, hab, hpres⟩ :=
    simple_generated_field_representation hc hs
  letI : Field F := Ffield
  letI : Finite F := hF
  have hfcard : Nat.card F = Nat.card E := (Nat.card_congr η.toEquiv).trans hcard
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite E
  let σ : F ≃+* E := FiniteField.ringEquivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hfcard)
  let ab : GeneratingCoefficientPair E := generating_pair_equiv σ ⟨(a, b), ha, hb, hab⟩
  refine ⟨ab, σ d, σ.symm.toEquiv.trans η.toEquiv, fun x y => ?_⟩
  change η (σ.symm ((σ a) * x + (σ b) * y + σ d)) = q.op (η (σ.symm x)) (η (σ.symm y))
  simp only [map_add σ.symm, map_mul σ.symm, RingEquiv.symm_apply_apply, hEq]
  exact hpres.1 _ _

section GeneratedIso

variable [Finite E]

/-- Math Workspace anchor: h-066946581cfffa97 For generated affine products, the genuine isomorphism condition is the
complete scalar-and-field-isomorphism condition already established. -/
theorem generated_operation_iso_iff {ab ab' : GeneratingCoefficientPair E} {d d' : E} :
    OperationIsomorphic (generated_medial_operation ab d).op (generated_medial_operation ab' d').op ↔
      ∃ σ : E ≃+* E, ∃ r t : E, r ≠ 0 ∧ σ ab.val.1 = ab'.val.1 ∧
        σ ab.val.2 = ab'.val.2 ∧ (1 - ab'.val.1 - ab'.val.2) * t = d' - r * σ d := by
  rw [← field_affine_isomorphic_iff ab.property.1 ab.property.2.1
    ab'.property.1 ab'.property.2.1 ab.property.2.2]
  constructor
  · rintro ⟨e, he⟩
    have hp : PreservesAffineProduct (scale_equiv _ ab.property.1) (scale_equiv _ ab.property.2.1) d
        (scale_equiv _ ab'.property.1) (scale_equiv _ ab'.property.2.1) d' e := he
    exact ⟨e, e.bijective, hp, affine_hom_preserves_left_div hp, affine_hom_preserves_right_div hp⟩
  · rintro ⟨f, hf, hq⟩
    exact ⟨Equiv.ofBijective f hf, hq.1⟩

/-- Math Workspace anchor: h-066946581cfffa97 The second copy of a special coefficient orbit is exactly its nonzero
constant class. -/
def ExceptionalNonzero (ab : GeneratingCoefficientPair E) (d : E) : Prop :=
  ab.val.1 + ab.val.2 = 1 ∧ d ≠ 0

variable (p n : ℕ) [Fact p.Prime]

abbrev CoeffPair := GeneratingCoefficientPair (GaloisField p n)
abbrev CoeffAut := GaloisField p n ≃ₐ[ZMod p] GaloisField p n
abbrev CoeffOrbit := MulAction.orbitRel.Quotient (CoeffAut p n) (CoeffPair p n)
abbrev SpecialOrbit := MulAction.orbitRel.Quotient (CoeffAut p n) (SpecialCoefficientPair p n)

/-- Math Workspace anchor: h-066946581cfffa97 The simultaneous action on coefficients preserves and reflects sum-one. -/
theorem coefficient_smul_sum_one (σ : CoeffAut p n) (ab : CoeffPair p n) :
    ((σ • ab).val.1 + (σ • ab).val.2 = 1) ↔ ab.val.1 + ab.val.2 = 1 := by
  change σ ab.val.1 + σ ab.val.2 = 1 ↔ ab.val.1 + ab.val.2 = 1
  rw [← map_add, ← map_one σ, σ.injective.eq_iff]
  simp

/-- Math Workspace anchor: h-066946581cfffa97 Exact classification of two generated operations: common coefficient
orbit, and agreement on the exceptional nonzero-constant distinction. -/
theorem generated_operation_iso_iff_orbit_flag (ab ab' : CoeffPair p n) (d d' : GaloisField p n) :
    OperationIsomorphic (generated_medial_operation ab d).op (generated_medial_operation ab' d').op ↔
      (∃ σ : CoeffAut p n, σ • ab = ab') ∧
        (ExceptionalNonzero ab d ↔ ExceptionalNonzero ab' d') := by
  rw [generated_operation_iso_iff]
  constructor
  · rintro ⟨σ, r, t, hr, ha, hb, hconst⟩
    let s := prime_ring_to_alg_equiv p σ
    have hs : s • ab = ab' := Subtype.ext (Prod.ext ha hb)
    have hsum : ab.val.1 + ab.val.2 = 1 ↔ ab'.val.1 + ab'.val.2 = 1 := by
      rw [← hs]
      exact (coefficient_smul_sum_one p n s ab).symm
    refine ⟨⟨s, hs⟩, ?_⟩
    by_cases h : ab'.val.1 + ab'.val.2 = 1
    · have hD : 1 - ab'.val.1 - ab'.val.2 = 0 := by rw [sub_sub, h, sub_self]
      rw [hD, zero_mul, eq_comm, sub_eq_zero] at hconst
      have hzero : d' = 0 ↔ d = 0 := by rw [hconst, mul_eq_zero]; simp [hr]
      simp [ExceptionalNonzero, h, hsum.mpr h, hzero]
    · have hneg : ab.val.1 + ab.val.2 ≠ 1 := fun hp => h (hsum.mp hp)
      simp [ExceptionalNonzero, h, hneg]
  · rintro ⟨⟨σ, hs⟩, hflag⟩
    let s := σ.toRingEquiv
    have ha : s ab.val.1 = ab'.val.1 := congrArg (fun x : CoeffPair p n => x.val.1) hs
    have hb : s ab.val.2 = ab'.val.2 := congrArg (fun x : CoeffPair p n => x.val.2) hs
    have hsum : ab.val.1 + ab.val.2 = 1 ↔ ab'.val.1 + ab'.val.2 = 1 := by
      rw [← hs]
      exact (coefficient_smul_sum_one p n σ ab).symm
    by_cases h : ab'.val.1 + ab'.val.2 = 1
    · have hzero : d ≠ 0 ↔ d' ≠ 0 := by
        simpa [ExceptionalNonzero, h, hsum.mpr h] using hflag
      by_cases hd : d = 0
      · have hd' : d' = 0 := by
          by_contra hn
          exact (hzero.mpr hn) hd
        exact ⟨s, 1, 0, one_ne_zero, ha, hb, by simp [hd, hd']⟩
      · have hd' := hzero.mp hd
        have hsd : s d ≠ 0 := s.map_ne_zero_iff.mpr hd
        refine ⟨s, d' / s d, 0, div_ne_zero hd' hsd, ha, hb, ?_⟩
        rw [mul_zero, div_mul_cancel₀ _ hsd, sub_self]
    · obtain ⟨t, ht, _⟩ := field_affine_unique_translation (d := s d) (d' := d') (r := 1) h
      exact ⟨s, 1, t, one_ne_zero, ha, hb, ht⟩

/-- Math Workspace anchor: h-066946581cfffa97 Equality in the coefficient orbit quotient is exactly simultaneous
transport of the ordered coefficient pair by one automorphism. -/
theorem coeff_orbit_eq_iff (a b : CoeffPair p n) :
    (Quotient.mk (MulAction.orbitRel (CoeffAut p n) (CoeffPair p n)) a : CoeffOrbit p n) =
      Quotient.mk _ b ↔ ∃ σ : CoeffAut p n, σ • a = b := by
  constructor
  · intro h
    exact (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
  · intro h
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr h)).symm

/-- Math Workspace anchor: h-066946581cfffa97 Equality of special orbits is equivalent to one common automorphism
transporting the two underlying pairs. -/
theorem special_orbit_eq_iff (a b : SpecialCoefficientPair p n) :
    (Quotient.mk (MulAction.orbitRel (CoeffAut p n) (SpecialCoefficientPair p n)) a : SpecialOrbit p n) =
      Quotient.mk _ b ↔ ∃ σ : CoeffAut p n, σ • a.val = b.val := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h.symm)
    exact ⟨σ, congrArg Subtype.val hσ⟩
  · rintro ⟨σ, hσ⟩
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨σ, Subtype.ext hσ⟩)).symm

end GeneratedIso

section CountClasses
variable (p n : ℕ) [Fact p.Prime]

/-- Math Workspace anchor: h-066946581cfffa97 Each coefficient orbit gives its zero-constant class, plus one more class
for each sum-one orbit. The map lands in the actual isomorphism quotient. -/
noncomputable def medial_class_family_map :
    CoeffOrbit p n ⊕ SpecialOrbit p n → SimpleMedialClasses (GaloisField p n) :=
  Sum.elim
    (Quotient.lift (fun ab : CoeffPair p n =>
      Quotient.mk (simple_medial_setoid _) (generated_medial_operation ab 0))
      (by
        intro a b hab
        apply Quotient.sound
        apply (generated_operation_iso_iff_orbit_flag p n a b 0 0).mpr
        exact ⟨MulAction.orbitRel_apply.mp ((MulAction.orbitRel (CoeffAut p n) (CoeffPair p n)).symm hab), by simp [ExceptionalNonzero]⟩))
    (Quotient.lift (fun ab : SpecialCoefficientPair p n =>
      Quotient.mk (simple_medial_setoid _) (generated_medial_operation ab.val 1))
      (by
        intro a b hab
        obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp ((MulAction.orbitRel (CoeffAut p n) (SpecialCoefficientPair p n)).symm hab)
        apply Quotient.sound
        apply (generated_operation_iso_iff_orbit_flag p n a.val b.val 1 1).mpr
        have ha : a.val.val.1 + a.val.val.2 = 1 := a.property
        have hb : b.val.val.1 + b.val.val.2 = 1 := b.property
        exact ⟨⟨σ, congrArg Subtype.val hσ⟩, by simp [ExceptionalNonzero, ha, hb]⟩))

/-- Math Workspace anchor: h-066946581cfffa97 Distinct members of the normalized orbit family cannot become
isomorphic, including across the two summands. -/
theorem medial_class_family_map_injective : Function.Injective (medial_class_family_map p n) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      revert h
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      have he : OperationIsomorphic (generated_medial_operation a 0).op
          (generated_medial_operation b 0).op := Quotient.exact h
      exact congrArg Sum.inl ((coeff_orbit_eq_iff p n a b).mpr
        ((generated_operation_iso_iff_orbit_flag p n a b 0 0).mp he).1)
    | inr y =>
      revert h
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      have he : OperationIsomorphic (generated_medial_operation a 0).op
          (generated_medial_operation b.val 1).op := Quotient.exact h
      have hflag := ((generated_operation_iso_iff_orbit_flag p n a b.val 0 1).mp he).2
      have hb : b.val.val.1 + b.val.val.2 = 1 := b.property
      simp [ExceptionalNonzero, hb] at hflag
  | inr x =>
    cases y with
    | inl y =>
      revert h
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      have he : OperationIsomorphic (generated_medial_operation a.val 1).op
          (generated_medial_operation b 0).op := Quotient.exact h
      have hflag := ((generated_operation_iso_iff_orbit_flag p n a.val b 1 0).mp he).2
      have ha : a.val.val.1 + a.val.val.2 = 1 := a.property
      simp [ExceptionalNonzero, ha] at hflag
    | inr y =>
      revert h
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      have he : OperationIsomorphic (generated_medial_operation a.val 1).op
          (generated_medial_operation b.val 1).op := Quotient.exact h
      exact congrArg Sum.inr ((special_orbit_eq_iff p n a b).mpr
        ((generated_operation_iso_iff_orbit_flag p n a.val b.val 1 1).mp he).1)

/-- Math Workspace anchor: h-066946581cfffa97 Every actual simple medial operation is represented in the normalized
family: use its field-affine representation and normalize the constant. -/
theorem medial_class_family_map_surjective : Function.Surjective (medial_class_family_map p n) := by
  classical
  intro q
  refine Quotient.inductionOn q ?_
  intro op
  obtain ⟨ab, d, hiso⟩ := all_simple_medial_represented (E := GaloisField p n) rfl op
  by_cases h : ExceptionalNonzero ab d
  · let ab' : SpecialCoefficientPair p n := ⟨ab, h.1⟩
    refine ⟨Sum.inr (Quotient.mk _ ab'), Quotient.sound ?_⟩
    change OperationIsomorphic (generated_medial_operation ab 1).op op.op
    apply OperationIsomorphic.trans _ hiso
    apply (generated_operation_iso_iff_orbit_flag p n ab ab 1 d).mpr
    exact ⟨⟨1, one_smul _ _⟩, by simp [ExceptionalNonzero, h.1, h.2]⟩
  · refine ⟨Sum.inl (Quotient.mk _ ab), Quotient.sound ?_⟩
    change OperationIsomorphic (generated_medial_operation ab 0).op op.op
    apply OperationIsomorphic.trans _ hiso
    apply (generated_operation_iso_iff_orbit_flag p n ab ab 0 d).mpr
    exact ⟨⟨1, one_smul _ _⟩, iff_of_false (by simp [ExceptionalNonzero]) h⟩

/-- Math Workspace anchor: h-066946581cfffa97 Genuine bijection between the normalized orbit family and all actual
simple medial quasigroup isomorphism classes. -/
noncomputable def medial_class_family_equiv :
    CoeffOrbit p n ⊕ SpecialOrbit p n ≃ SimpleMedialClasses (GaloisField p n) :=
  Equiv.ofBijective (medial_class_family_map p n)
    ⟨medial_class_family_map_injective p n, medial_class_family_map_surjective p n⟩

/-- Math Workspace anchor: h-066946581cfffa97 The number of all generating coefficient orbits. -/
theorem coefficient_orbit_count (hn : n ≠ 0) :
    Nat.card (CoeffOrbit p n) = generating_pair_count p n / n := by
  have hc := free_action_card_factorization (CoeffAut p n) (CoeffPair p n)
  rw [coefficient_gal_card p n hn] at hc
  change generating_pair_count p n = _ at hc
  rw [hc, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]

/-- Math Workspace anchor: h-066946581cfffa97 The number of special generating coefficient orbits. -/
theorem special_orbit_count (hn : n ≠ 0) :
    Nat.card (SpecialOrbit p n) = special_pair_count p n / n := by
  have hc := free_action_card_factorization (CoeffAut p n) (SpecialCoefficientPair p n)
  rw [coefficient_gal_card p n hn] at hc
  change special_pair_count p n = _ at hc
  rw [hc, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]

/-- Math Workspace anchor: h-066946581cfffa97 The actual class count C_p(n), including the extra class for each
exceptional coefficient orbit. -/
theorem simple_medial_class_count (hn : n ≠ 0) :
    Nat.card (SimpleMedialClasses (GaloisField p n)) =
      (generating_pair_count p n + special_pair_count p n) / n := by
  rw [← Nat.card_congr (medial_class_family_equiv p n), Nat.card_sum,
    coefficient_orbit_count p n hn, special_orbit_count p n hn]
  exact (Nat.add_div_of_dvd_right (generating_pair_card_dvd p n hn)).symm

end CountClasses

/-- Math Workspace anchor: h-066946581cfffa97 The special condition is an actual predicate on the coefficient orbit
quotient, since it is invariant under simultaneous field automorphisms. -/
def coeff_orbit_special (p n : ℕ) [Fact p.Prime] : CoeffOrbit p n → Prop :=
  Quotient.lift (fun ab : CoeffPair p n => ab.val.1 + ab.val.2 = 1)
    (by
      intro a b hab
      obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp hab
      apply propext
      rw [← hσ]
      exact coefficient_smul_sum_one p n σ b)

/-- Math Workspace anchor: h-066946581cfffa97 Special orbit quotient is the special subset of the entire coefficient
orbit quotient (not just a separate set of the same cardinal). -/
noncomputable def special_orbit_subtype_equiv (p n : ℕ) [Fact p.Prime] :
    SpecialOrbit p n ≃ {q : CoeffOrbit p n // coeff_orbit_special p n q} := by
  let f : SpecialOrbit p n → {q : CoeffOrbit p n // coeff_orbit_special p n q} :=
    Quotient.lift (fun ab : SpecialCoefficientPair p n =>
      ⟨Quotient.mk (MulAction.orbitRel (CoeffAut p n) (CoeffPair p n)) ab.val, ab.property⟩)
      (by
        intro a b hab
        obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp
          ((MulAction.orbitRel (CoeffAut p n) (SpecialCoefficientPair p n)).symm hab)
        exact Subtype.ext ((coeff_orbit_eq_iff p n a.val b.val).mpr ⟨σ, congrArg Subtype.val hσ⟩))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact (special_orbit_eq_iff p n a b).mpr
      ((coeff_orbit_eq_iff p n a.val b.val).mp (congrArg Subtype.val h))
  · rintro ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro ab h
    exact ⟨Quotient.mk _ (⟨ab, h⟩ : SpecialCoefficientPair p n), rfl⟩

/-- Math Workspace anchor: h-066946581cfffa97 Actual ordinary orbits are exactly the complement of the special ones. -/
theorem ordinary_orbit_count (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    Nat.card {q : CoeffOrbit p n // ¬ coeff_orbit_special p n q} =
      (generating_pair_count p n - special_pair_count p n) / n := by
  let s : Set (CoeffOrbit p n) := {q | coeff_orbit_special p n q}
  have hs : s.ncard = special_pair_count p n / n := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (special_orbit_subtype_equiv p n).symm).trans (special_orbit_count p n hn)
  change Nat.card ↥sᶜ = _
  rw [Nat.card_coe_set_eq, Set.ncard_compl, hs, coefficient_orbit_count p n hn]
  have hle : special_pair_count p n ≤ generating_pair_count p n :=
    Nat.card_le_card_of_injective (Subtype.val : SpecialCoefficientPair p n → CoeffPair p n)
      Subtype.val_injective
  have hsum : special_pair_count p n + (generating_pair_count p n - special_pair_count p n) =
      generating_pair_count p n := Nat.add_sub_of_le hle
  have hdiv := Nat.add_div_of_dvd_right
    (a := special_pair_count p n) (b := generating_pair_count p n - special_pair_count p n)
    (special_pair_card_dvd p n hn)
  rw [hsum] at hdiv
  rw [hdiv, Nat.add_sub_cancel_left]

/-- Math Workspace anchor: h-066946581cfffa97 The weighted ordinary/special formula for the same actual class count. -/
theorem simple_medial_class_count_split (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    Nat.card (SimpleMedialClasses (GaloisField p n)) =
      (generating_pair_count p n - special_pair_count p n) / n + 2 * (special_pair_count p n / n) := by
  rw [← Nat.card_congr (medial_class_family_equiv p n), Nat.card_sum,
    coefficient_orbit_count p n hn, special_orbit_count p n hn]
  have hle : special_pair_count p n ≤ generating_pair_count p n :=
    Nat.card_le_card_of_injective (Subtype.val : SpecialCoefficientPair p n → CoeffPair p n)
      Subtype.val_injective
  have hsum : special_pair_count p n + (generating_pair_count p n - special_pair_count p n) =
      generating_pair_count p n := Nat.add_sub_of_le hle
  have hdiv := Nat.add_div_of_dvd_right
    (a := special_pair_count p n) (b := generating_pair_count p n - special_pair_count p n)
    (special_pair_card_dvd p n hn)
  rw [hsum] at hdiv
  omega


/-- Math Workspace anchor: h-066946581cfffa97 Idempotence is preserved and reflected by actual multiplication
isomorphisms. -/
theorem OperationIsomorphic.idempotent_iff {A : Type u} {B : Type v}
    {f : A → A → A} {g : B → B → B} (h : OperationIsomorphic f g) :
    (∀ x, f x x = x) ↔ (∀ y, g y y = y) := by
  obtain ⟨e, he⟩ := h
  constructor
  · intro hf y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he, hf]
  · intro hg x
    apply e.injective
    rw [he, hg]

/-- Math Workspace anchor: h-066946581cfffa97 The idempotent subset of the actual isomorphism quotient, defined by
lifting the idempotent identity along isomorphism. -/
def simple_medial_class_idempotent {Q : Type u} : SimpleMedialClasses Q → Prop :=
  Quotient.lift (fun q : SimpleMedialOperation Q => ∀ x, q.op x x = x)
    (fun _ _ h => propext (OperationIsomorphic.idempotent_iff h))

section Idempotents

variable (p n : ℕ) [Fact p.Prime]

theorem generated_medial_idempotent_iff (ab : CoeffPair p n) (d : GaloisField p n) :
    (∀ x, (generated_medial_operation ab d).op x x = x) ↔
      ab.val.1 + ab.val.2 = 1 ∧ d = 0 :=
  field_affine_idempotent_iff ab.property.1 ab.property.2.1

/-- Math Workspace anchor: h-066946581cfffa97 In an ordinary orbit there is exactly one idempotent element, despite
failure of the global idempotence identity. -/
theorem ordinary_generated_unique_idempotent (ab : CoeffPair p n) (d : GaloisField p n)
    (h : ab.val.1 + ab.val.2 ≠ 1) :
    ∃! x, (generated_medial_operation ab d).op x x = x := by
  obtain ⟨x, hx, hu⟩ := field_affine_unique_translation (d := 0) (d' := d) (r := 1) h
  have he (y : GaloisField p n) :
      (generated_medial_operation ab d).op y y = y ↔
        (1 - ab.val.1 - ab.val.2) * y = d - 1 * 0 := by
    change ab.val.1 * y + ab.val.2 * y + d = y ↔ _
    constructor
    · intro hy
      linear_combination -hy
    · intro hy
      linear_combination -hy
  exact ⟨x, (he x).mpr hx, fun y hy => hu y ((he y).mp hy)⟩

/-- Math Workspace anchor: h-066946581cfffa97 In the exceptional nonzero constant class no individual element is
idempotent. -/
theorem exceptional_generated_no_idempotent (ab : CoeffPair p n) (d : GaloisField p n)
    (h : ab.val.1 + ab.val.2 = 1) (hd : d ≠ 0) (x : GaloisField p n) :
    (generated_medial_operation ab d).op x x ≠ x := by
  change ab.val.1 * x + ab.val.2 * x + d ≠ x
  rw [← add_mul, h, one_mul]
  exact fun h => hd (add_left_cancel (h.trans (add_zero x).symm))

/-- Math Workspace anchor: h-066946581cfffa97 The special zero-constant orbit family lands exactly in the idempotent
part of the actual class quotient. -/
noncomputable def medial_idempotent_class_map :
    SpecialOrbit p n →
      {q : SimpleMedialClasses (GaloisField p n) // simple_medial_class_idempotent q} :=
  Quotient.lift (fun ab : SpecialCoefficientPair p n =>
    ⟨Quotient.mk (simple_medial_setoid _) (generated_medial_operation ab.val 0),
      (generated_medial_idempotent_iff p n ab.val 0).mpr ⟨ab.property, rfl⟩⟩)
    (by
      intro a b hab
      obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp
        ((MulAction.orbitRel (CoeffAut p n) (SpecialCoefficientPair p n)).symm hab)
      apply Subtype.ext
      apply Quotient.sound
      apply (generated_operation_iso_iff_orbit_flag p n a.val b.val 0 0).mpr
      exact ⟨⟨σ, congrArg Subtype.val hσ⟩, by simp [ExceptionalNonzero]⟩)

/-- Math Workspace anchor: h-066946581cfffa97 Actual bijection of the special orbit quotient with idempotent simple
medial isomorphism classes, not with a mere count of parameters. -/
noncomputable def medial_idempotent_class_equiv :
    SpecialOrbit p n ≃
      {q : SimpleMedialClasses (GaloisField p n) // simple_medial_class_idempotent q} := by
  refine Equiv.ofBijective (medial_idempotent_class_map p n) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    have he : OperationIsomorphic (generated_medial_operation a.val 0).op
        (generated_medial_operation b.val 0).op := Quotient.exact (congrArg Subtype.val h)
    exact (special_orbit_eq_iff p n a b).mpr
      ((generated_operation_iso_iff_orbit_flag p n a.val b.val 0 0).mp he).1
  · rintro ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro op hidem
    obtain ⟨ab, d, hiso⟩ := all_simple_medial_represented (E := GaloisField p n) rfl op
    obtain ⟨hsum, hd⟩ := (generated_medial_idempotent_iff p n ab d).mp
      (hiso.idempotent_iff.mpr hidem)
    subst d
    let a : SpecialCoefficientPair p n := ⟨ab, hsum⟩
    exact ⟨Quotient.mk _ a, Subtype.ext (Quotient.sound hiso)⟩

/-- Math Workspace anchor: h-066946581cfffa97 The actual idempotent simple medial class count is H_p(n)/n. -/
theorem simple_medial_idempotent_class_count (hn : n ≠ 0) :
    Nat.card {q : SimpleMedialClasses (GaloisField p n) // simple_medial_class_idempotent q} =
      special_pair_count p n / n := by
  rw [← Nat.card_congr (medial_idempotent_class_equiv p n), special_orbit_count p n hn]

end Idempotents

end MathLibrary.UniversalAlgebra
