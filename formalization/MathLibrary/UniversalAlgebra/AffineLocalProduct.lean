import MathLibrary.UniversalAlgebra.FiniteAffineOperatorImage
import MathLibrary.UniversalAlgebra.FiniteLocalRingProduct
import MathLibrary.UniversalAlgebra.ToyodaBruck
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Algebra.Module.RingHom

/-!
# Actual local direct products of finite affine quasigroups

The local factors of the actual operator image act faithfully on its idempotent
images in the original carrier. The coordinate map is an additive bijection
and preserves all three quasigroup operations.
-/

namespace MathLibrary.UniversalAlgebra

open scoped BigOperators
universe u v w z

section RingProduct

variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [DecidableEq I]
  {K : I → Type w} [∀ i, CommRing (K i)]

/-- Math Workspace anchor: h-4ae867242b180dff The actual coordinates, pulled back through the ring product isomorphism. -/
def product_coordinate_idempotent (E : R ≃+* ∀ i, K i) (i : I) : R :=
  E.symm (Pi.single i 1)

/-- Math Workspace anchor: h-4ae867242b180dff The pulled-back coordinate units form a complete orthogonal idempotent family. -/
theorem product_coordinate_idempotents (E : R ≃+* ∀ i, K i) :
    CompleteOrthogonalIdempotents (product_coordinate_idempotent E) :=
  (CompleteOrthogonalIdempotents.single K).map E.symm.toRingHom

omit [Fintype I] in
/-- Math Workspace anchor: h-4ae867242b180dff The coordinate of each pulled-back idempotent is the corresponding single-coordinate unit. -/
theorem product_coordinate_idempotent_eq (E : R ≃+* ∀ i, K i) (i : I) :
    E (product_coordinate_idempotent E i) = Pi.single i 1 :=
  E.apply_symm_apply _

omit [Fintype I] in
/-- Math Workspace anchor: h-4ae867242b180dff Every nonzero factor yields a nonzero pulled-back idempotent. -/
theorem product_coordinate_idempotent_nonzero (E : R ≃+* ∀ i, K i)
    (i : I) [Nontrivial (K i)] : product_coordinate_idempotent E i ≠ 0 := by
  intro h
  have hh := congrArg (fun r : R => E r i) h
  change E (product_coordinate_idempotent E i) i = E 0 i at hh
  rw [product_coordinate_idempotent_eq, map_zero, Pi.single_eq_same, Pi.zero_apply] at hh
  exact one_ne_zero hh

/-- Math Workspace anchor: h-4ae867242b180dff The actual coordinate inclusion into the original ring via the CRT inverse. -/
def product_coordinate_embedding (E : R ≃+* ∀ i, K i) (i : I) (x : K i) : R :=
  E.symm (Pi.single i x)

omit [Fintype I] in
/-- Math Workspace anchor: h-4ae867242b180dff The inclusion is exactly the single coordinate function in the product. -/
theorem product_coordinate_embedding_eq (E : R ≃+* ∀ i, K i) (i : I) (x : K i) :
    E (product_coordinate_embedding E i x) = Pi.single i x :=
  E.apply_symm_apply _

omit [Fintype I] in
/-- Math Workspace anchor: h-4ae867242b180dff Multiplication by the idempotent is exactly the coordinate inclusion. -/
theorem coordinate_idempotent_mul (E : R ≃+* ∀ i, K i) (i : I) (r : R) :
    product_coordinate_idempotent E i * r = product_coordinate_embedding E i (E r i) := by
  apply E.injective
  rw [map_mul, product_coordinate_idempotent_eq, product_coordinate_embedding_eq]
  ext j
  by_cases hij : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hij]

/-- Math Workspace anchor: h-4ae867242b180dff Each actual local corner is the corresponding factor ring of the CRT. -/
def product_coordinate_corner_equiv (E : R ≃+* ∀ i, K i) (i : I) :
    K i ≃+* ((product_coordinate_idempotents E).idem i).Corner where
  toFun x := ⟨product_coordinate_embedding E i x,
    ⟨product_coordinate_embedding E i x, by
      have hh : product_coordinate_idempotent E i * product_coordinate_embedding E i x =
          product_coordinate_embedding E i x := by
        rw [coordinate_idempotent_mul, product_coordinate_embedding_eq, Pi.single_eq_same]
      change product_coordinate_idempotent E i * product_coordinate_embedding E i x *
        product_coordinate_idempotent E i = product_coordinate_embedding E i x
      rw [hh]
      exact (mul_comm _ _).trans hh⟩⟩
  invFun r := E r.val i
  left_inv x := by simp [product_coordinate_embedding]
  right_inv r := by
    apply Subtype.ext
    have hr := (Subsemigroup.mem_corner_iff ((product_coordinate_idempotents E).idem i)).mp r.property
    exact (coordinate_idempotent_mul E i r.val).symm.trans hr.1
  map_mul' x y := by
    apply Subtype.ext
    apply E.injective
    change E (product_coordinate_embedding E i (x*y)) =
      E (product_coordinate_embedding E i x * product_coordinate_embedding E i y)
    rw [map_mul, product_coordinate_embedding_eq, product_coordinate_embedding_eq,
      product_coordinate_embedding_eq, Pi.single_mul]
  map_add' x y := by
    apply Subtype.ext
    apply E.injective
    change E (product_coordinate_embedding E i (x+y)) =
      E (product_coordinate_embedding E i x + product_coordinate_embedding E i y)
    rw [map_add, product_coordinate_embedding_eq, product_coordinate_embedding_eq,
      product_coordinate_embedding_eq, Pi.single_add]

/-- Math Workspace anchor: h-4ae867242b180dff The actual corner has underlying set exactly eR. -/
theorem product_corner_actual_range (E : R ≃+* ∀ i, K i) (i : I) :
    Set.range (fun b : ((product_coordinate_idempotents E).idem i).Corner => b.val) =
      Set.range (fun r : R => product_coordinate_idempotent E i * r) := by
  ext r
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.val, (Subsemigroup.mem_corner_iff ((product_coordinate_idempotents E).idem i)).mp
      b.property |>.1⟩
  · rintro ⟨b, rfl⟩
    exact ⟨product_coordinate_corner_equiv E i (E b i), (coordinate_idempotent_mul E i b).symm⟩

/-- Math Workspace anchor: h-4ae867242b180dff Transport locality to the actual corner ring. -/
theorem product_corner_local (E : R ≃+* ∀ i, K i) (i : I) [IsLocalRing (K i)] :
    IsLocalRing ((product_coordinate_idempotents E).idem i).Corner :=
  (product_coordinate_corner_equiv E i).isLocalRing

end RingProduct

section ModuleComponents

variable {R : Type u} [CommRing R] {A : Type z} [AddCommGroup A] [Module R A]

/-- Math Workspace anchor: h-4ae867242b180dff The fixed module of the idempotent equals its image eA. -/
def projected_submodule (e : R) : Submodule R A where
  carrier := {x | e • x = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change e • x = x at hx
    change e • y = y at hy
    change e • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' r x hx := by
    change e • x = x at hx
    change e • (r • x) = r • x
    rw [← mul_smul, mul_comm, mul_smul, hx]

/-- Math Workspace anchor: h-4ae867242b180dff Projection onto the actual fixed submodule eA. -/
def projected_point (e : R) (he : IsIdempotentElem e) (x : A) :
    projected_submodule (A := A) e := ⟨e • x, by
  change e • (e • x) = e • x
  rw [← mul_smul, he.eq]⟩

/-- Math Workspace anchor: h-4ae867242b180dff The projected value is exactly multiplication by e. -/
theorem projected_point_val (e : R) (he : IsIdempotentElem e) (x : A) :
    (projected_point e he x).val = e • x := rfl

/-- Math Workspace anchor: h-4ae867242b180dff The fixed submodule is exactly the actual image eA. -/
theorem projected_submodule_eq_range (e : R) (he : IsIdempotentElem e) :
    (projected_submodule (A := A) e : Set A) = Set.range (fun x : A => e • x) := by
  ext x
  constructor
  · intro hx
    exact ⟨x, hx⟩
  · rintro ⟨a, rfl⟩
    exact (projected_point e he a).property

/-- Math Workspace anchor: h-4ae867242b180dff The actual submodule is nonzero under a faithful action of the nonzero idempotent. -/
theorem projected_submodule_nontrivial [FaithfulSMul R A] (e : R) (he : IsIdempotentElem e)
    (hne : e ≠ 0) : Nontrivial (projected_submodule (A := A) e : Type z) := by
  have h : ∃ x : A, e • x ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hne (eq_of_smul_eq_smul fun x : A => (hh x).trans (zero_smul R x).symm)
  obtain ⟨x,hx⟩ := h
  exact ⟨⟨projected_point e he x, 0, fun hh => hx (congrArg Subtype.val hh)⟩⟩

/-- Math Workspace anchor: h-4ae867242b180dff The corner acts by its actual endomorphism on the fixed submodule. -/
def projected_corner_end {e : R} (he : IsIdempotentElem e) :
    he.Corner →+* AddMonoid.End (projected_submodule (A := A) e : Type z) where
  toFun r :=
    { toFun := fun x => r.val • x
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact x.property
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    exact zero_smul R x
  map_add' r s := by
    apply AddMonoidHom.ext
    intro x
    exact add_smul r.val s.val x
  map_mul' r s := by
    apply AddMonoidHom.ext
    intro x
    exact mul_smul r.val s.val x

/-- Math Workspace anchor: h-4ae867242b180dff The actual corner ring eR has identity e, and therefore acts unitally on eA. -/
abbrev projected_corner_module {e : R} (he : IsIdempotentElem e) :
    Module he.Corner (projected_submodule (A := A) e) :=
  Module.compHom _ (projected_corner_end (A := A) he)

/-- Math Workspace anchor: h-4ae867242b180dff Corner scalar action is literally original scalar evaluation. -/
theorem projected_corner_smul_val {e : R} (he : IsIdempotentElem e)
    (r : he.Corner) (x : projected_submodule (A := A) e) :
    letI := projected_corner_module (A := A) he
    (r • x).val = r.val • x.val := rfl

/-- Math Workspace anchor: h-4ae867242b180dff Faithfulness is inherited on the nonzero idempotent part, not assumed. -/
theorem projected_corner_faithful [FaithfulSMul R A] {e : R}
    (he : IsIdempotentElem e) :
    letI := projected_corner_module (A := A) he
    FaithfulSMul he.Corner (projected_submodule (A := A) e) := by
  letI := projected_corner_module (A := A) he
  constructor
  intro r s hrs
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
  intro x
  have h := congrArg Subtype.val (hrs (projected_point e he x))
  change r.val • (e • x) = s.val • (e • x) at h
  rw [← mul_smul, ← mul_smul, (Subsemigroup.mem_corner_iff he).mp r.property |>.2,
    (Subsemigroup.mem_corner_iff he).mp s.property |>.2] at h
  exact h

variable {I : Type v} [Fintype I] {e : I → R}

/-- Math Workspace anchor: h-4ae867242b180dff An orthogonal idempotent annihilates every element of a different component. -/
theorem projected_point_of_other (he : CompleteOrthogonalIdempotents e)
    {i j : I} (hij : i ≠ j) (x : projected_submodule (A := A) (e j)) :
    e i • x.val = 0 := by
  calc
    e i • x.val = e i • (e j • x.val) := congrArg (e i • ·) x.property.symm
    _ = (e i * e j) • x.val := (mul_smul _ _ _).symm
    _ = 0 := by rw [he.ortho hij, zero_smul]

/-- Math Workspace anchor: h-4ae867242b180dff The actual decomposition of the carrier into idempotent images, with inverse sum. -/
noncomputable def projected_product_equiv (he : CompleteOrthogonalIdempotents e) :
    A ≃+ ∀ i, projected_submodule (A := A) (e i) where
  toFun x i := projected_point (e i) (he.idem i) x
  invFun x := ∑ i, (x i).val
  left_inv x := by
    change (∑ i, e i • x) = x
    rw [← Finset.sum_smul, he.complete, one_smul]
  right_inv x := by
    classical
    funext i
    apply Subtype.ext
    change e i • (∑ j, (x j).val) = (x i).val
    rw [Finset.smul_sum, Finset.sum_eq_single i]
    · exact (x i).property
    · intro j _ hj
      exact projected_point_of_other he hj.symm (x j)
    · simp
  map_add' x y := by
    funext i
    apply Subtype.ext
    exact smul_add _ _ _

/-- Math Workspace anchor: h-4ae867242b180dff The additive bijection is exactly the coordinate projection. -/
theorem projected_product_equiv_val (he : CompleteOrthogonalIdempotents e) (x : A) (i : I) :
    (projected_product_equiv he x i).val = e i • x := rfl

/-- Math Workspace anchor: h-4ae867242b180dff The inverse bijection is the sum of the components. -/
theorem projected_product_equiv_symm (he : CompleteOrthogonalIdempotents e)
    (x : ∀ i, projected_submodule (A := A) (e i)) :
    (projected_product_equiv he).symm x = ∑ i, (x i).val := rfl

/-- Math Workspace anchor: h-4ae867242b180dff An additive automorphism commuting with the idempotent restricts to eA,
and its actual inverse is the restriction of the original inverse. -/
def projected_restrict_equiv (e : R) (U : A ≃+ A)
    (hU : ∀ x, e • U x = U (e • x)) :
    projected_submodule (A := A) e ≃+ projected_submodule (A := A) e where
  toFun x := ⟨U x.val, (hU x.val).trans (congrArg U x.property)⟩
  invFun x := ⟨U.symm x.val, by
    change e • U.symm x.val = U.symm x.val
    apply U.injective
    rw [← hU, U.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (U.symm_apply_apply x.val)
  right_inv x := Subtype.ext (U.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (U.map_add x.val y.val)

/-- Math Workspace anchor: h-4ae867242b180dff The component automorphism is the actual restriction. -/
theorem projected_restrict_equiv_val (e : R) (U : A ≃+ A)
    (hU : ∀ x, e • U x = U (e • x)) (x : projected_submodule (A := A) e) :
    (projected_restrict_equiv e U hU x).val = U x.val := rfl

/-- Math Workspace anchor: h-4ae867242b180dff The inverse component automorphism is the actual restriction of the inverse. -/
theorem projected_restrict_equiv_symm_val (e : R) (U : A ≃+ A)
    (hU : ∀ x, e • U x = U (e • x)) (x : projected_submodule (A := A) e) :
    ((projected_restrict_equiv e U hU).symm x).val = U.symm x.val := rfl

/-- Math Workspace anchor: h-4ae867242b180dff The product of the actual restrictions of an automorphism. -/
def projected_operator_product (U : A ≃+ A) (hU : ∀ i x, e i • U x = U (e i • x)) :
    (∀ i, projected_submodule (A := A) (e i)) ≃+
      ∀ i, projected_submodule (A := A) (e i) :=
  AddEquiv.piCongrRight (fun i => projected_restrict_equiv (e i) U (hU i))

/-- Math Workspace anchor: h-4ae867242b180dff The additive projection intertwines the original operator and the product of restrictions. -/
theorem projected_product_intertwines (he : CompleteOrthogonalIdempotents e) (U : A ≃+ A)
    (hU : ∀ i x, e i • U x = U (e i • x)) (x : A) :
    projected_product_equiv he (U x) =
      projected_operator_product U hU (projected_product_equiv he x) := by
  funext i
  apply Subtype.ext
  exact hU i x

/-- Math Workspace anchor: h-4ae867242b180dff The explicit additive product equivalence preserves multiplication and both
divisions, with the actual coordinate restrictions and projected constant. -/
theorem projected_affine_product_isomorphism (he : CompleteOrthogonalIdempotents e)
    (S T : A ≃+ A) (c : A)
    (hS : ∀ i x, e i • S x = S (e i • x))
    (hT : ∀ i x, e i • T x = T (e i • x)) :
    PreservesAffineQuasigroup S T c (projected_operator_product S hS)
      (projected_operator_product T hT) (projected_product_equiv he c)
      (projected_product_equiv he) := by
  apply affine_quasigroup_hom_iff.mpr
  refine ⟨(projected_product_equiv he).toAddMonoidHom, 0, ?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · exact projected_product_intertwines he S hS
  · exact projected_product_intertwines he T hT
  · simp

/-- Math Workspace anchor: h-4ae867242b180dff Every component is the actual medial quasigroup on the restricted operators. -/
theorem projected_affine_component_medial (he : CompleteOrthogonalIdempotents e)
    (S T : A ≃+ A) (c : A) (hST : ∀ x, S (T x) = T (S x))
    (hS : ∀ i x, e i • S x = S (e i • x))
    (hT : ∀ i x, e i • T x = T (e i • x)) (i : I) :
    IsQuasigroup (affine_product (projected_restrict_equiv (e i) S (hS i))
      (projected_restrict_equiv (e i) T (hT i)) (projected_product_equiv he c i)) ∧
    IsMedial (affine_product (projected_restrict_equiv (e i) S (hS i))
      (projected_restrict_equiv (e i) T (hT i)) (projected_product_equiv he c i)) := by
  refine ⟨affine_product_quasigroup _ _ _, (affine_product_medial_iff _ _ _).mpr ?_⟩
  intro x
  exact Subtype.ext (hST x.val)

/-- Math Workspace anchor: h-4ae867242b180dff The actual affine product on the direct product of all projected components. -/
noncomputable def projected_product_operation (he : CompleteOrthogonalIdempotents e)
    (S T : A ≃+ A) (c : A) (hS : ∀ i x, e i • S x = S (e i • x))
    (hT : ∀ i x, e i • T x = T (e i • x)) :
    (∀ i, projected_submodule (A := A) (e i)) →
      (∀ i, projected_submodule (A := A) (e i)) →
      ∀ i, projected_submodule (A := A) (e i) :=
  affine_product (projected_operator_product S hS)
    (projected_operator_product T hT) (projected_product_equiv he c)

/-- Math Workspace anchor: h-4ae867242b180dff The product operation is literally pointwise multiplication in the factors. -/
theorem projected_product_operation_apply (he : CompleteOrthogonalIdempotents e)
    (S T : A ≃+ A) (c : A) (hS : ∀ i x, e i • S x = S (e i • x))
    (hT : ∀ i x, e i • T x = T (e i • x))
    (x y : ∀ i, projected_submodule (A := A) (e i)) (i : I) :
    projected_product_operation he S T c hS hT x y i =
      affine_product (projected_restrict_equiv (e i) S (hS i))
        (projected_restrict_equiv (e i) T (hT i)) (projected_product_equiv he c i)
        (x i) (y i) := rfl

end ModuleComponents

section ActualAffine

variable {A : Type z} [AddCommGroup A] [Finite A] [Nontrivial A]

omit [Finite A] [Nontrivial A] in
/-- Math Workspace anchor: h-4ae867242b180dff In the actual commutative integral operator image, each scalar commutes
with both original automorphisms. -/
theorem affine_operator_scalar_commutes (S T : A ≃+ A)
    (hST : ∀ x, S (T x) = T (S x)) (r : finite_affine_operator_ring S T) (x : A) :
    (r • S x = S (r • x)) ∧ (r • T x = T (r • x)) := by
  letI : CommRing (finite_affine_operator_ring S T) := finite_affine_operator_comm_ring S T hST
  constructor
  · change r • ((finite_operator_left S T) • x) = (finite_operator_left S T) • (r • x)
    rw [← mul_smul, mul_comm, mul_smul]
  · change r • ((finite_operator_right S T) • x) = (finite_operator_right S T) • (r • x)
    rw [← mul_smul, mul_comm, mul_smul]

/-- Math Workspace anchor: h-4ae867242b180dff Apply the actual maximal-ideal-power CRT to the actual generated operator
ring. All components are nonzero, their actual corner rings are local, their
corner modules are faithful, and the explicit projection is a genuine
quasigroup direct product equivalence. -/
theorem finite_affine_local_product (S T : A ≃+ A) (c : A)
    (hST : ∀ x, S (T x) = T (S x)) :
    let B := finite_affine_operator_ring S T
    letI : CommRing B := finite_affine_operator_comm_ring S T hST
    letI : Finite (MaximalSpectrum B) := finite_maximal_spectrum_finite B
    letI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
    letI : DecidableEq (MaximalSpectrum B) := Classical.decEq _
    Nonempty (MaximalSpectrum B) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ hzero : (Ideal.jacobson (⊥ : Ideal B)) ^ k = ⊥,
      let E := maximal_power_product_equiv B k hzero
      let e := product_coordinate_idempotent E
      let he := product_coordinate_idempotents E
      (∀ i, e i ≠ 0 ∧ Nontrivial (projected_submodule (A := A) (e i)) ∧
        IsLocalRing ((he.idem i).Corner) ∧
        (letI := projected_corner_module (A := A) (he.idem i)
         FaithfulSMul ((he.idem i).Corner) (projected_submodule (A := A) (e i)))) ∧
      ∃ hS : ∀ i x, e i • S x = S (e i • x),
      ∃ hT : ∀ i x, e i • T x = T (e i • x),
      (∀ i, IsQuasigroup (affine_product (projected_restrict_equiv (e i) S (hS i))
          (projected_restrict_equiv (e i) T (hT i)) (projected_product_equiv he c i)) ∧
        IsMedial (affine_product (projected_restrict_equiv (e i) S (hS i))
          (projected_restrict_equiv (e i) T (hT i)) (projected_product_equiv he c i))) ∧
      PreservesAffineQuasigroup S T c (projected_operator_product S hS)
        (projected_operator_product T hT) (projected_product_equiv he c)
        (projected_product_equiv he) := by
  let B := finite_affine_operator_ring S T
  letI : CommRing B := finite_affine_operator_comm_ring S T hST
  letI : Finite (MaximalSpectrum B) := finite_maximal_spectrum_finite B
  letI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  letI : DecidableEq (MaximalSpectrum B) := Classical.decEq _
  letI : FaithfulSMul B A := finite_operator_ring_faithful S T
  letI : Nontrivial B := finite_operator_ring_nontrivial S T
  refine ⟨finite_maximal_spectrum_nonempty B, ?_⟩
  obtain ⟨k,hk,hzero⟩ := finite_jacobson_power_zero B
  let E := maximal_power_product_equiv B k hzero
  let e := product_coordinate_idempotent E
  let he := product_coordinate_idempotents E
  refine ⟨k,hk,hzero, ?_, ?_⟩
  · intro i
    letI : IsLocalRing (B ⧸ i.asIdeal ^ k) := maximal_power_quotient_local B i hk
    have hne : e i ≠ 0 := product_coordinate_idempotent_nonzero E i
    exact ⟨hne, projected_submodule_nontrivial (e i) (he.idem i) hne,
      product_corner_local E i, projected_corner_faithful (A := A) (he.idem i)⟩
  · have hS : ∀ i x, e i • S x = S (e i • x) :=
      fun i x => (affine_operator_scalar_commutes S T hST (e i) x).1
    have hT : ∀ i x, e i • T x = T (e i • x) :=
      fun i x => (affine_operator_scalar_commutes S T hST (e i) x).2
    exact ⟨hS,hT,projected_affine_component_medial he S T c hST hS hT,
      projected_affine_product_isomorphism he S T c hS hT⟩

end ActualAffine

end MathLibrary.UniversalAlgebra
