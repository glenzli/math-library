import MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildZero
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Degree-one Hochschild bar homology and marked-letter reduction

The normalized degree-two bar differential is induced from its actual
three-tensor formula. For a free word basis we compare its degree-one
homology to the small marked-letter complex without presuming a bar/Tor
comparison theorem.
-/

set_option autoImplicit false
open Module Finsupp
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildOne
open TensorAlgebraHochschildZero

section Normalized
variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

abbrev C1 := A ⊗[k] Reduced k A
abbrev C2 := A ⊗[k] (Reduced k A ⊗[k] Reduced k A)
noncomputable def reduce : A →ₗ[k] Reduced k A := (k ∙ (1 : A)).mkQ

@[simp] lemma reduce_one : reduce k A (1 : A) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self 1)

lemma reduce_surjective : Function.Surjective (reduce k A) :=
  (k ∙ (1 : A)).mkQ_surjective

noncomputable def one_chain (a c : A) : C1 k A :=
  a ⊗ₜ[k] reduce k A c

noncomputable def raw_boundary_two : A ⊗[k] (A ⊗[k] A) →ₗ[k] C1 k A :=
  (TensorProduct.map (LinearMap.mul' k A) (reduce k A)).comp
      (TensorProduct.assoc k A A A).symm.toLinearMap -
    TensorProduct.map LinearMap.id ((reduce k A).comp (LinearMap.mul' k A)) +
    (TensorProduct.map (LinearMap.mul' k A) (reduce k A)).comp
      ((TensorProduct.comm k A (A ⊗[k] A)).trans
        ((TensorProduct.assoc k A A A).trans
          (TensorProduct.comm k A (A ⊗[k] A)))).toLinearMap

@[simp] theorem raw_boundary_two_tmul (a c d : A) :
    raw_boundary_two k A (a ⊗ₜ[k] (c ⊗ₜ[k] d)) =
      one_chain k A (a*c) d - one_chain k A a (c*d) + one_chain k A (d*a) c := by
  simp [raw_boundary_two, one_chain, TensorProduct.map_tmul, LinearMap.mul'_apply]

noncomputable def raw_bilinear (a : A) : A →ₗ[k] A →ₗ[k] C1 k A :=
  TensorProduct.curry ((TensorProduct.curry (raw_boundary_two k A)) a)

@[simp] lemma raw_bilinear_apply (a c d : A) :
    raw_bilinear k A a c d =
      one_chain k A (a*c) d - one_chain k A a (c*d) + one_chain k A (d*a) c :=
  raw_boundary_two_tmul k A a c d

noncomputable def last_reduced (a c : A) : Reduced k A →ₗ[k] C1 k A :=
  Submodule.liftQSpanSingleton (1 : A) (raw_bilinear k A a c) (by
    simp [one_chain])

@[simp] lemma last_reduced_mk (a c d : A) :
    last_reduced k A a c (reduce k A d) =
      one_chain k A (a*c) d - one_chain k A a (c*d) + one_chain k A (d*a) c :=
  raw_bilinear_apply k A a c d

noncomputable def last_reduced_bilinear (a : A) : A →ₗ[k] Reduced k A →ₗ[k] C1 k A where
  toFun := last_reduced k A a
  map_add' c d := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := reduce_surjective k A x
    change raw_bilinear k A a (c+d) y =
      raw_bilinear k A a c y + raw_bilinear k A a d y
    exact LinearMap.congr_fun (map_add (raw_bilinear k A a) c d) y
  map_smul' r c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := reduce_surjective k A x
    change raw_bilinear k A a (r • c) y = r • raw_bilinear k A a c y
    exact LinearMap.congr_fun (map_smul (raw_bilinear k A a) r c) y

noncomputable def both_reduced (a : A) : Reduced k A →ₗ[k] Reduced k A →ₗ[k] C1 k A := by
  have h : last_reduced_bilinear k A a 1 = (0 : Reduced k A →ₗ[k] C1 k A) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := reduce_surjective k A x
    change raw_bilinear k A a 1 y = 0
    simp [one_chain]
  exact Submodule.liftQSpanSingleton (R := k) (R₂ := k) (M₂ := Reduced k A →ₗ[k] C1 k A)
    (τ₁₂ := RingHom.id k) (1 : A) (last_reduced_bilinear k A a) h

@[simp] lemma both_reduced_mk (a c d : A) :
    both_reduced k A a (reduce k A c) (reduce k A d) =
      one_chain k A (a*c) d - one_chain k A a (c*d) + one_chain k A (d*a) c :=
  raw_bilinear_apply k A a c d

noncomputable def normalized_two_bilinear :
    A →ₗ[k] (Reduced k A ⊗[k] Reduced k A) →ₗ[k] C1 k A where
  toFun a := TensorProduct.lift (both_reduced k A a)
  map_add' a b := by
    apply TensorProduct.ext'
    intro c d
    obtain ⟨c, rfl⟩ := reduce_surjective k A c
    obtain ⟨d, rfl⟩ := reduce_surjective k A d
    change raw_boundary_two k A ((a+b) ⊗ₜ[k] (c ⊗ₜ[k] d)) =
      raw_boundary_two k A (a ⊗ₜ[k] (c ⊗ₜ[k] d)) +
      raw_boundary_two k A (b ⊗ₜ[k] (c ⊗ₜ[k] d))
    rw [TensorProduct.add_tmul, map_add]
  map_smul' r a := by
    apply TensorProduct.ext'
    intro c d
    obtain ⟨c, rfl⟩ := reduce_surjective k A c
    obtain ⟨d, rfl⟩ := reduce_surjective k A d
    change raw_boundary_two k A ((r • a) ⊗ₜ[k] (c ⊗ₜ[k] d)) =
      r • raw_boundary_two k A (a ⊗ₜ[k] (c ⊗ₜ[k] d))
    rw [← TensorProduct.smul_tmul', map_smul]

/-- The actual normalized degree-two Hochschild bar differential. -/
noncomputable def normalized_boundary_two : C2 k A →ₗ[k] C1 k A :=
  TensorProduct.lift (normalized_two_bilinear k A)

@[simp] theorem normalized_boundary_two_tmul (a c d : A) :
    normalized_boundary_two k A (a ⊗ₜ[k] (reduce k A c ⊗ₜ[k] reduce k A d)) =
      one_chain k A (a*c) d - one_chain k A a (c*d) + one_chain k A (d*a) c :=
  raw_boundary_two_tmul k A a c d

@[simp] lemma normalized_boundary_one_chain (a c : A) :
    normalized_boundary k A (one_chain k A a c) = a*c-c*a :=
  normalized_boundary_tmul k A a c

/-- Degree-two boundaries are cycles in the actual normalized bar complex. -/
theorem normalized_boundary_squared :
    (normalized_boundary k A).comp (normalized_boundary_two k A) = 0 := by
  apply TensorProduct.ext'
  intro a z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    obtain ⟨c, rfl⟩ := reduce_surjective k A c
    obtain ⟨d, rfl⟩ := reduce_surjective k A d
    simp [normalized_boundary_two_tmul, mul_assoc]
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- The degree-one quotient by two-boundaries; the remaining differential
is well-defined because the bar boundaries compose to zero. -/
abbrev Q1 := C1 k A ⧸ LinearMap.range (normalized_boundary_two k A)

noncomputable def class_one : C1 k A →ₗ[k] Q1 k A :=
  (LinearMap.range (normalized_boundary_two k A)).mkQ

lemma normalized_two_range_le_ker :
    LinearMap.range (normalized_boundary_two k A) ≤ LinearMap.ker (normalized_boundary k A) := by
  rintro x ⟨t, rfl⟩
  exact LinearMap.congr_fun (normalized_boundary_squared k A) t

noncomputable def quotient_boundary : Q1 k A →ₗ[k] A :=
  (LinearMap.range (normalized_boundary_two k A)).liftQ (normalized_boundary k A)
    (normalized_two_range_le_ker k A)

/-- Degree-one homology as cycles in the quotient by boundaries. -/
noncomputable abbrev HH1 := LinearMap.ker (quotient_boundary k A)

/-- Usual definition ker(b₁)/im(b₂), with the boundary submodule restricted
to cycles. The map to the kernel in the quotient is canonical. -/
noncomputable def boundaries_in_cycles :
    Submodule k (LinearMap.ker (normalized_boundary k A)) :=
  (LinearMap.range (normalized_boundary_two k A)).comap
    (LinearMap.ker (normalized_boundary k A)).subtype

noncomputable def cycle_class_one : LinearMap.ker (normalized_boundary k A) →ₗ[k] HH1 k A :=
  LinearMap.codRestrict (HH1 k A)
    ((class_one k A).comp (LinearMap.ker (normalized_boundary k A)).subtype)
    (fun x => x.2)

lemma cycle_class_one_surjective : Function.Surjective (cycle_class_one k A) := by
  intro x
  obtain ⟨q,hq⟩ := x
  obtain ⟨t,rfl⟩ := (LinearMap.range (normalized_boundary_two k A)).mkQ_surjective q
  exact ⟨⟨t,hq⟩,rfl⟩

lemma cycle_class_one_kernel :
    LinearMap.ker (cycle_class_one k A) = boundaries_in_cycles k A := by
  ext x
  change cycle_class_one k A x = 0 ↔ x.1 ∈ LinearMap.range (normalized_boundary_two k A)
  constructor
  · intro h
    have h' : class_one k A x.1 = 0 := congrArg Subtype.val h
    exact (Submodule.Quotient.mk_eq_zero _).mp h'
  · intro h
    apply Subtype.ext
    change class_one k A x.1 = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr h

-- By Mathlib's LinearMap.quotKerEquivOfSurjective, the preceding
-- surjectivity and exact kernel equation identify the usual cycle
-- quotient with HH1, the kernel of the boundary on the quotient.

end Normalized

section Words
variable (k : Type*) [Field k] (α : Type*)
abbrev Marked := (List α × α) →₀ k

noncomputable def marked (l : List α) (a : α) : Marked k α := single (l,a) 1

/-- Mark each letter of the second word; the suffix moves to the front. -/
noncomputable def marks (l : List α) (w : List α) : Marked k α :=
  (List.recOn (motive := fun _ => List α → Marked k α) w
    (fun _ => 0) (fun a w ih u => marked k α (w++u) a + ih (u++[a]))) l

@[simp] lemma marks_nil (l : List α) : marks k α l [] = 0 := rfl

@[simp] lemma marks_cons (l w : List α) (a : α) :
    marks k α l (a::w) = marked k α (w++l) a + marks k α (l++[a]) w := rfl

@[simp] lemma marks_singleton (l : List α) (a : α) :
    marks k α l [a] = marked k α l a := by
  simp

/-- Leibniz rule after closing the two outer ends of a word. -/
theorem marks_append (l w z : List α) :
    marks k α l (w++z) = marks k α (l++w) z + marks k α (z++l) w := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    simp only [List.cons_append, marks_cons, ih, List.append_assoc, List.nil_append]
    abel

end Words

section Based
variable (k : Type*) [Field k] (α A : Type*) [Ring A] [Algebra k A]
variable (B : Basis (List α) k A)
variable (hB : ∀ l r : List α, B l * B r = B (l++r))
variable (h0 : B [] = 1)

noncomputable def mark_boundary : Marked k α →ₗ[k] A :=
  Finsupp.linearCombination k fun w => B (w.1 ++ [w.2]) - B (w.2::w.1)

@[simp] lemma mark_boundary_basis (l : List α) (a : α) :
    mark_boundary k α A B (marked k α l a) = B (l++[a])-B (a::l) := by
  simp [mark_boundary, marked]

lemma mark_boundary_marks (l w : List α) :
    mark_boundary k α A B (marks k α l w) = B (l++w)-B (w++l) := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    rw [marks_cons, map_add, mark_boundary_basis, ih]
    simp only [List.append_assoc, List.cons_append]
    abel

noncomputable def raw_compress : A ⊗[k] A →ₗ[k] Marked k α :=
  (B.tensorProduct B).constr k fun p => marks k α p.1 p.2

@[simp] lemma raw_compress_basis (l w : List α) :
    raw_compress k α A B (B l ⊗ₜ[k] B w) = marks k α l w := by
  rw [← Basis.tensorProduct_apply B B l w]
  exact Basis.constr_basis (B.tensorProduct B) k _ (l,w)

include h0 in
lemma raw_compress_right_one (a : A) :
    raw_compress k α A B (a ⊗ₜ[k] (1 : A)) = 0 := by
  have h : (TensorProduct.curry (raw_compress k α A B)).flip (1 : A) = 0 := by
    apply B.ext
    intro l
    change raw_compress k α A B (B l ⊗ₜ[k] (1 : A)) = 0
    rw [← h0, raw_compress_basis, marks_nil]
  exact LinearMap.congr_fun h a

/-- The marked-letter compression descends through the normalized second
bar slot. -/
noncomputable def compressed_bilinear : A →ₗ[k] Reduced k A →ₗ[k] Marked k α where
  toFun a := Submodule.liftQSpanSingleton (1 : A)
    ((TensorProduct.curry (raw_compress k α A B)) a)
    (raw_compress_right_one k α A B h0 a)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ := reduce_surjective k A x
    change raw_compress k α A B ((a+b) ⊗ₜ[k] c) =
      raw_compress k α A B (a ⊗ₜ[k] c) + raw_compress k α A B (b ⊗ₜ[k] c)
    rw [TensorProduct.add_tmul, map_add]
  map_smul' r a := by
    apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ := reduce_surjective k A x
    change raw_compress k α A B ((r • a) ⊗ₜ[k] c) =
      r • raw_compress k α A B (a ⊗ₜ[k] c)
    rw [← TensorProduct.smul_tmul', map_smul]

noncomputable def compress : C1 k A →ₗ[k] Marked k α :=
  TensorProduct.lift (compressed_bilinear k α A B h0)

@[simp] lemma compress_word (l w : List α) :
    compress k α A B h0 (one_chain k A (B l) (B w)) = marks k α l w :=
  raw_compress_basis k α A B l w

noncomputable def mark_section : Marked k α →ₗ[k] C1 k A :=
  Finsupp.linearCombination k fun p => one_chain k A (B p.1) (B [p.2])

@[simp] lemma mark_section_basis (l : List α) (a : α) :
    mark_section k α A B (marked k α l a) = one_chain k A (B l) (B [a]) := by
  simp [mark_section, marked]

/-- Letter insertion is a section of the chain compression. -/
theorem compress_section :
    (compress k α A B h0).comp (mark_section k α A B) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  rintro ⟨l,a⟩
  apply LinearMap.ext_ring
  change compress k α A B h0 (mark_section k α A B (marked k α l a)) = _
  rw [mark_section_basis, compress_word, marks_singleton]
  rfl

/-- Bridge exact equalities on the raw tensor word basis to all elements
of the normalized first bar chain group. -/
lemma c1_ext {M : Type*} [AddCommGroup M] [Module k M]
    (f g : C1 k A →ₗ[k] M)
    (h : ∀ l w : List α, f (one_chain k A (B l) (B w)) =
      g (one_chain k A (B l) (B w))) : f = g := by
  let e : A ⊗[k] A →ₗ[k] C1 k A := TensorProduct.map LinearMap.id (reduce k A)
  have he : Function.Surjective e := TensorProduct.map_surjective
    (fun x => ⟨x, rfl⟩) (reduce_surjective k A)
  have heq : f.comp e = g.comp e := by
    apply (B.tensorProduct B).ext
    rintro ⟨l,w⟩
    rw [Basis.tensorProduct_apply]
    simpa [e, one_chain] using h l w
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := he x
  exact LinearMap.congr_fun heq y

/-- Bridge equalities on the raw triple word basis to the normalized
degree-two chain group. -/
lemma c2_ext {M : Type*} [AddCommGroup M] [Module k M]
    (f g : C2 k A →ₗ[k] M)
    (h : ∀ l w z : List α,
      f (B l ⊗ₜ[k] (reduce k A (B w) ⊗ₜ[k] reduce k A (B z))) =
      g (B l ⊗ₜ[k] (reduce k A (B w) ⊗ₜ[k] reduce k A (B z)))) : f = g := by
  let e : A ⊗[k] (A ⊗[k] A) →ₗ[k] C2 k A :=
    TensorProduct.map LinearMap.id (TensorProduct.map (reduce k A) (reduce k A))
  have he : Function.Surjective e := TensorProduct.map_surjective
    (fun x => ⟨x, rfl⟩) (TensorProduct.map_surjective
      (reduce_surjective k A) (reduce_surjective k A))
  have heq : f.comp e = g.comp e := by
    apply (B.tensorProduct (B.tensorProduct B)).ext
    rintro ⟨l,w,z⟩
    rw [Basis.tensorProduct_apply, Basis.tensorProduct_apply]
    simpa [e] using h l w z
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := he x
  exact LinearMap.congr_fun heq y

include hB in
theorem mark_boundary_compress :
    (mark_boundary k α A B).comp (compress k α A B h0) =
      normalized_boundary k A := by
  apply c1_ext k α A B
  intro l w
  simp [mark_boundary_marks, hB]

include hB in
theorem compress_annihilates_boundaries :
    (compress k α A B h0).comp (normalized_boundary_two k A) = 0 := by
  apply c2_ext k α A B
  intro l w z
  simp only [LinearMap.comp_apply, normalized_boundary_two_tmul, hB, map_add,
    map_sub, compress_word, LinearMap.zero_apply, marks_append]
  abel

include hB in
lemma compress_ker_contains_boundaries :
    LinearMap.range (normalized_boundary_two k A) ≤ LinearMap.ker (compress k α A B h0) := by
  rintro x ⟨t,rfl⟩
  exact LinearMap.congr_fun (compress_annihilates_boundaries k α A B hB h0) t

noncomputable def compress_quotient : Q1 k A →ₗ[k] Marked k α :=
  (LinearMap.range (normalized_boundary_two k A)).liftQ
    (compress k α A B h0) (compress_ker_contains_boundaries k α A B hB h0)

noncomputable def section_quotient : Marked k α →ₗ[k] Q1 k A :=
  (class_one k A).comp (mark_section k α A B)

@[simp] theorem compress_quotient_class (x : C1 k A) :
    compress_quotient k α A B hB h0 (class_one k A x) = compress k α A B h0 x := rfl

theorem compress_quotient_section :
    (compress_quotient k α A B hB h0).comp (section_quotient k α A B) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun (compress_section k α A B h0) x

lemma class_boundary_two_zero (x : C2 k A) :
    class_one k A (normalized_boundary_two k A x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨x,rfl⟩

include hB in
/-- The bar degree-two relation moves an initial letter of the marked word
into either outer factor. This identity is in the actual boundary
quotient, and follows from a specific degree-two chain. -/
lemma class_one_cons (l w : List α) (a : α) :
    class_one k A (one_chain k A (B l) (B (a::w))) =
      class_one k A (one_chain k A (B (w++l)) (B [a])) +
        class_one k A (one_chain k A (B (l++[a])) (B w)) := by
  have h := class_boundary_two_zero k A
    (B l ⊗ₜ[k] (reduce k A (B [a]) ⊗ₜ[k] reduce k A (B w)))
  simp only [normalized_boundary_two_tmul, hB, List.singleton_append,
    map_add, map_sub] at h
  calc
    class_one k A (one_chain k A (B l) (B (a::w))) =
      (class_one k A (one_chain k A (B (w++l)) (B [a])) +
        class_one k A (one_chain k A (B (l++[a])) (B w))) -
        (class_one k A (one_chain k A (B (l++[a])) (B w)) -
          class_one k A (one_chain k A (B l) (B (a::w))) +
            class_one k A (one_chain k A (B (w++l)) (B [a]))) := by abel
    _ = _ := by rw [h, sub_zero]

include hB h0 in
lemma section_marks_class (l w : List α) :
    class_one k A (mark_section k α A B (marks k α l w)) =
      class_one k A (one_chain k A (B l) (B w)) := by
  induction w generalizing l with
  | nil =>
    simp [h0, one_chain]
  | cons a w ih =>
    rw [marks_cons, map_add, map_add, mark_section_basis, ih]
    exact (class_one_cons k α A B hB l w a).symm

theorem section_compress_class :
    ((section_quotient k α A B).comp (compress_quotient k α A B hB h0)).comp
      (class_one k A) = class_one k A := by
  apply c1_ext k α A B
  intro l w
  simp only [LinearMap.comp_apply, compress_quotient_class, compress_word, section_quotient]
  exact section_marks_class k α A B hB h0 l w

theorem section_compress_quotient :
    (section_quotient k α A B).comp (compress_quotient k α A B hB h0) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (LinearMap.range (normalized_boundary_two k A)).mkQ_surjective x
  exact LinearMap.congr_fun (section_compress_class k α A B hB h0) a

/-- Reduction of actual normalized bar one-chains modulo two-boundaries
to the marked-letter space. -/
noncomputable def quotient_mark_equiv : Q1 k A ≃ₗ[k] Marked k α :=
  LinearEquiv.ofLinear (compress_quotient k α A B hB h0) (section_quotient k α A B)
    (compress_quotient_section k α A B hB h0) (section_compress_quotient k α A B hB h0)

theorem quotient_boundary_factor :
    (mark_boundary k α A B).comp (quotient_mark_equiv k α A B hB h0).toLinearMap =
      quotient_boundary k A := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (LinearMap.range (normalized_boundary_two k A)).mkQ_surjective x
  exact LinearMap.congr_fun (mark_boundary_compress k α A B hB h0) a

lemma quotient_mark_equiv_cycles :
    (HH1 k A).map (quotient_mark_equiv k α A B hB h0).toLinearMap =
      LinearMap.ker (mark_boundary k α A B) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h := LinearMap.congr_fun (quotient_boundary_factor k α A B hB h0) y
    exact h.trans hy
  · intro hx
    let e := quotient_mark_equiv k α A B hB h0
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change quotient_boundary k A (e.symm x) = 0
    have h := LinearMap.congr_fun (quotient_boundary_factor k α A B hB h0) (e.symm x)
    change mark_boundary k α A B (e (e.symm x)) = _ at h
    rw [e.apply_symm_apply] at h
    exact h.symm.trans hx

/-- The actual degree-one bar homology, as cycles in the quotient by
two-boundaries, is the kernel of the marked-letter differential. -/
noncomputable def hh1_mark_equiv :
    HH1 k A ≃ₗ[k] LinearMap.ker (mark_boundary k α A B) :=
  ((quotient_mark_equiv k α A B hB h0).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (quotient_mark_equiv_cycles k α A B hB h0))

end Based

section Orbits
variable (α : Type*)

abbrev PositiveCycle := {c : Cycle α // c ≠ Cycle.nil}
def first_word (p : List α × α) : List α := p.2 :: p.1
def last_word (p : List α × α) : List α := p.1 ++ [p.2]

lemma first_word_injective : Function.Injective (first_word α) := by
  rintro ⟨l,a⟩ ⟨w,b⟩ h
  change a::l = b::w at h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  rfl

lemma last_word_injective : Function.Injective (last_word α) := by
  rintro ⟨l,a⟩ ⟨w,b⟩ h
  change l++[a] = w++[b] at h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
  obtain ⟨hab,hrev⟩ := List.cons.inj hr
  exact Prod.ext (List.reverse_injective hrev) hab

lemma first_word_nonempty (p : List α × α) : first_word α p ≠ [] := List.cons_ne_nil _ _
lemma last_word_nonempty (p : List α × α) : last_word α p ≠ [] :=
  List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

lemma first_word_of_nonempty (w : List α) (h : w ≠ []) :
    ∃ p, first_word α p = w := by
  cases w with
  | nil => contradiction
  | cons a l => exact ⟨(l,a),rfl⟩

lemma last_word_of_nonempty (w : List α) (h : w ≠ []) :
    ∃ p, last_word α p = w :=
  ⟨(w.dropLast, w.getLast h), List.dropLast_append_getLast h⟩

lemma rotate_first_word (p : List α × α) (n : ℕ) :
    (first_word α p).rotate (n+1) = (last_word α p).rotate n :=
  List.rotate_cons_succ _ _ _

/-- The orbit of a marked letter, with the marked letter at the last or
first place; the word is necessarily nonempty. -/
def mark_orbit (p : List α × α) : PositiveCycle α :=
  ⟨(first_word α p : Cycle α), by
    intro hp
    exact first_word_nonempty α p ((Cycle.coe_eq_nil _).mp hp)⟩

@[simp] lemma mark_orbit_length (p : List α × α) :
    (mark_orbit α p).1.length = (first_word α p).length := rfl

lemma mark_orbit_eq_last_word (p : List α × α) :
    (mark_orbit α p).1 = (last_word α p : Cycle α) := by
  apply Cycle.coe_eq_coe.mpr
  exact ⟨1, by rw [show (1 : ℕ) = 0+1 by rfl,
    rotate_first_word, List.rotate_zero]⟩

lemma mark_orbit_surjective : Function.Surjective (mark_orbit α) := by
  intro c
  obtain ⟨c,hc⟩ := c
  obtain ⟨w⟩ := c
  obtain ⟨p,hp⟩ := first_word_of_nonempty α w (by
    intro hn
    apply hc
    exact (Cycle.coe_eq_nil w).mpr hn)
  exact ⟨p,Subtype.ext (congrArg Cycle.ofList hp)⟩

lemma orbit_adjacent {p q : List α × α} (h : last_word α p = first_word α q) :
    mark_orbit α p = mark_orbit α q := by
  apply Subtype.ext
  apply Cycle.coe_eq_coe.mpr
  exact ⟨1,by rw [show (1 : ℕ) = 0+1 by rfl, rotate_first_word, List.rotate_zero, h]⟩

/-- Equality of cyclic classes is generated by the adjacent moves, so
coefficients invariant under those moves are constant on each orbit. -/
lemma adjacent_const_on_orbits {k : Type*} (x : (List α × α) → k)
    (hstep : ∀ p q, last_word α p = first_word α q → x p = x q)
    {p q : List α × α} (h : mark_orbit α p = mark_orbit α q) : x p = x q := by
  have hr : List.IsRotated (first_word α p) (first_word α q) :=
    Cycle.coe_eq_coe.mp (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ := hr
  clear h
  induction n generalizing p with
  | zero =>
    rw [List.rotate_zero] at hn
    rw [first_word_injective α hn]
  | succ n ih =>
    obtain ⟨t, ht⟩ := first_word_of_nonempty α (last_word α p) (last_word_nonempty α p)
    have htn : (first_word α t).rotate n = first_word α q := by
      rw [ht, ← rotate_first_word, hn]
    exact (hstep p t ht.symm).trans (ih htn)

lemma mark_orbit_finite_fiber (c : PositiveCycle α) :
    {p | mark_orbit α p = c}.Finite := by
  obtain ⟨c,hc⟩ := c
  obtain ⟨w⟩ := c
  have hf : {p : List α × α | first_word α p ∈ w.cyclicPermutations}.Finite :=
    (List.finite_toSet w.cyclicPermutations).preimage (first_word_injective α).injOn
  apply hf.subset
  intro p hp
  apply List.mem_cyclicPermutations_iff.mpr
  exact Cycle.coe_eq_coe.mp (congrArg Subtype.val hp)

end Orbits

section Kernel
variable (k : Type*) [Field k] (α A : Type*) [Ring A] [Algebra k A]
variable (B : Basis (List α) k A)

lemma mark_boundary_repr :
    B.repr.toLinearMap.comp (mark_boundary k α A B) =
      Finsupp.lmapDomain k k (last_word α) - Finsupp.lmapDomain k k (first_word α) := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  rcases p with ⟨l,a⟩
  change B.repr (mark_boundary k α A B (marked k α l a)) = _
  rw [mark_boundary_basis, map_sub, Basis.repr_self, Basis.repr_self]
  change single (l++[a]) (1 : k) - single (a::l) 1 =
    mapDomain (last_word α) (single (l,a) 1) - mapDomain (first_word α) (single (l,a) 1)
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

lemma mark_boundary_zero_iff_maps (x : Marked k α) :
    mark_boundary k α A B x = 0 ↔
      mapDomain (last_word α) x = mapDomain (first_word α) x := by
  have h := LinearMap.congr_fun (mark_boundary_repr k α A B) x
  change B.repr (mark_boundary k α A B x) =
    mapDomain (last_word α) x - mapDomain (first_word α) x at h
  constructor
  · intro hx
    rw [hx,map_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro hx
    apply B.repr.injective
    rw [map_zero, h, hx, sub_self]

lemma mark_kernel_adjacent (x : Marked k α)
    (hx : x ∈ LinearMap.ker (mark_boundary k α A B))
    (p q : List α × α) (h : last_word α p = first_word α q) :
    x p = x q := by
  have hm := (mark_boundary_zero_iff_maps k α A B x).mp hx
  have hm' := congrArg (fun f : List α →₀ k => f (last_word α p)) hm
  change mapDomain (last_word α) x (last_word α p) =
    mapDomain (first_word α) x (last_word α p) at hm'
  rw [Finsupp.mapDomain_apply (last_word_injective α), h,
    Finsupp.mapDomain_apply (first_word_injective α)] at hm'
  exact hm'

lemma mark_kernel_const_on_orbits (x : LinearMap.ker (mark_boundary k α A B))
    {p q : List α × α} (h : mark_orbit α p = mark_orbit α q) :
    x.1 p = x.1 q :=
  adjacent_const_on_orbits α x.1
    (fun p q hp => mark_kernel_adjacent k α A B x.1 x.2 p q hp) h

lemma mark_kernel_of_orbit_const (x : Marked k α)
    (h : ∀ p q, mark_orbit α p = mark_orbit α q → x p = x q) :
    x ∈ LinearMap.ker (mark_boundary k α A B) := by
  apply (mark_boundary_zero_iff_maps k α A B x).mpr
  ext w
  by_cases hw : w = []
  · subst w
    rw [Finsupp.mapDomain_notin_range, Finsupp.mapDomain_notin_range]
    · rintro ⟨p,hp⟩; exact first_word_nonempty α p hp
    · rintro ⟨p,hp⟩; exact last_word_nonempty α p hp
  · obtain ⟨p,hp⟩ := last_word_of_nonempty α w hw
    obtain ⟨q,hq⟩ := first_word_of_nonempty α w hw
    have hrot := orbit_adjacent α (hp.trans hq.symm)
    calc
      mapDomain (last_word α) x w = x p := by
        rw [← hp, Finsupp.mapDomain_apply (last_word_injective α)]
      _ = x q := h p q hrot
      _ = mapDomain (first_word α) x w := by
        rw [← hq, Finsupp.mapDomain_apply (first_word_injective α)]

/-- Pulling back orbit coefficients has finite support: each orbit is
finite, even if the alphabet itself is infinite. -/
noncomputable def pull_orbits (f : PositiveCycle α →₀ k) : Marked k α :=
  Finsupp.ofSupportFinite (fun p => f (mark_orbit α p)) (by
    apply (f.support.finite_toSet.biUnion fun c _ => mark_orbit_finite_fiber α c).subset
    intro p hp
    exact Set.mem_iUnion.mpr ⟨mark_orbit α p, Set.mem_iUnion.mpr
      ⟨Finsupp.mem_support_iff.mpr hp, rfl⟩⟩)

@[simp] lemma pull_orbits_apply (f : PositiveCycle α →₀ k) (p : List α × α) :
    pull_orbits k α f p = f (mark_orbit α p) := rfl

/-- Every assignment of finitely many cyclic-orbit coefficients yields a
marked-letter cycle. -/
noncomputable def orbits_to_kernel :
    (PositiveCycle α →₀ k) →ₗ[k] LinearMap.ker (mark_boundary k α A B) where
  toFun f := ⟨pull_orbits k α f, mark_kernel_of_orbit_const k α A B _ fun p q hp => by
    rw [pull_orbits_apply, pull_orbits_apply, hp]⟩
  map_add' f g := by
    apply Subtype.ext
    ext p
    rfl
  map_smul' c f := by
    apply Subtype.ext
    ext p
    rfl

noncomputable def orbit_representative : PositiveCycle α → List α × α :=
  Function.surjInv (mark_orbit_surjective α)

@[simp] lemma orbit_representative_orbit (c : PositiveCycle α) :
    mark_orbit α (orbit_representative α c) = c :=
  Function.rightInverse_surjInv (mark_orbit_surjective α) c

noncomputable def kernel_orbit_coeffs (x : LinearMap.ker (mark_boundary k α A B)) :
    PositiveCycle α →₀ k :=
  Finsupp.ofSupportFinite (fun c => x.1 (orbit_representative α c)) (by
    apply (x.1.support.finite_toSet.image (mark_orbit α)).subset
    intro c hc
    exact ⟨orbit_representative α c, Finsupp.mem_support_iff.mpr hc,
      orbit_representative_orbit α c⟩)

@[simp] lemma kernel_orbit_coeffs_apply (x : LinearMap.ker (mark_boundary k α A B))
    (c : PositiveCycle α) :
    kernel_orbit_coeffs k α A B x c = x.1 (orbit_representative α c) := rfl

noncomputable def kernel_to_orbits :
    LinearMap.ker (mark_boundary k α A B) →ₗ[k] (PositiveCycle α →₀ k) where
  toFun := kernel_orbit_coeffs k α A B
  map_add' x y := by ext c; rfl
  map_smul' r x := by ext c; rfl

/-- The marked-letter kernel is freely generated by orbit sums without
any division by the orbit size. -/
noncomputable def kernel_orbit_equiv :
    LinearMap.ker (mark_boundary k α A B) ≃ₗ[k] (PositiveCycle α →₀ k) :=
  LinearEquiv.ofLinear (kernel_to_orbits k α A B) (orbits_to_kernel k α A B)
    (by
      apply LinearMap.ext
      intro f
      ext c
      change f (mark_orbit α (orbit_representative α c)) = f c
      rw [orbit_representative_orbit])
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      ext p
      change x.1 (orbit_representative α (mark_orbit α p)) = x.1 p
      exact mark_kernel_const_on_orbits k α A B x
        (orbit_representative_orbit α (mark_orbit α p)))

noncomputable def kernel_orbit_basis :
    Basis (PositiveCycle α) k (LinearMap.ker (mark_boundary k α A B)) :=
  Finsupp.basisSingleOne.map (kernel_orbit_equiv k α A B).symm

/-- Coefficient 1 on each word of the orbit, zero on every other word:
this is the sum of the *distinct* words, not a sum over repeated rotation
positions. It is valid in positive characteristic as well. -/
theorem kernel_orbit_basis_coeff (c : PositiveCycle α) (p : List α × α) :
    (kernel_orbit_basis k α A B c).1 p =
      (single c (1 : k)) (mark_orbit α p) := rfl

end Kernel

section TensorAlgebra
variable (k : Type*) [Field k] (α V : Type*) [AddCommGroup V] [Module k V]
variable (b : Basis α k V)

local notation "A" => TensorAlgebra k V

/-- Actual normalized bar HH1 is computed by the explicit differential
mark(l,a) ↦ word(l++[a])-word(a::l) in the tensor algebra. -/
noncomputable def tensor_hh1_mark_equiv :
    HH1 k A ≃ₗ[k] LinearMap.ker
      (mark_boundary k α A (tensor_word_basis k α V b)) :=
  hh1_mark_equiv k α A (tensor_word_basis k α V b)
    (tensor_word_basis_mul k α V b) (tensor_word_basis_nil k α V b)

/-- The global orbit basis of the actual normalized HH1. The index excludes
the empty cycle. -/
noncomputable def tensor_hh1_orbit_equiv :
    HH1 k A ≃ₗ[k] (PositiveCycle α →₀ k) :=
  (tensor_hh1_mark_equiv k α V b).trans
    (kernel_orbit_equiv k α A (tensor_word_basis k α V b))

noncomputable def tensor_hh1_orbit_basis :
    Basis (PositiveCycle α) k (HH1 k A) :=
  Finsupp.basisSingleOne.map (tensor_hh1_orbit_equiv k α V b).symm

theorem tensor_hh1_basis_coeff (c : PositiveCycle α) (p : List α × α) :
    (tensor_hh1_mark_equiv k α V b (tensor_hh1_orbit_basis k α V b c)).1 p =
      (single c (1 : k)) (mark_orbit α p) := by
  change ((tensor_hh1_mark_equiv k α V b)
    ((tensor_hh1_mark_equiv k α V b).symm
      ((kernel_orbit_equiv k α A (tensor_word_basis k α V b)).symm
        (Finsupp.single c 1)))).1 p = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Define the length-m part by support of the actual marked-letter chain
coordinates, not by assuming an orbit basis. -/
noncomputable def tensor_hh1_degree (m : ℕ) : Submodule k (HH1 k A) :=
  (Finsupp.supported k k {p : List α × α | (first_word α p).length = m}).comap
    ((LinearMap.ker (mark_boundary k α A (tensor_word_basis k α V b))).subtype.comp
      (tensor_hh1_mark_equiv k α V b).toLinearMap)

/-- The full orbit equivalence respects the word-length decomposition. -/
theorem tensor_hh1_orbit_equiv_degree (m : ℕ) :
    (tensor_hh1_degree k α V b m).map (tensor_hh1_orbit_equiv k α V b).toLinearMap =
      Finsupp.supported k k {c : PositiveCycle α | c.1.length = m} := by
  ext f
  let e := tensor_hh1_orbit_equiv k α V b
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (tensor_hh1_mark_equiv k α V b x).1 ∈
      Finsupp.supported k k {p : List α × α | (first_word α p).length = m} at hx
    apply (Finsupp.mem_supported' k _).mpr
    intro c hc
    change (tensor_hh1_mark_equiv k α V b x).1 (orbit_representative α c) = 0
    apply (Finsupp.mem_supported' k _).mp hx
    intro hrep
    apply hc
    change c.1.length = m
    rw [← orbit_representative_orbit α c, mark_orbit_length]
    exact hrep
  · intro hf
    refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
    change (tensor_hh1_mark_equiv k α V b (e.symm f)).1 ∈
      Finsupp.supported k k {p : List α × α | (first_word α p).length = m}
    apply (Finsupp.mem_supported' k _).mpr
    intro p hp
    change ((tensor_hh1_mark_equiv k α V b)
      ((tensor_hh1_mark_equiv k α V b).symm
        ((kernel_orbit_equiv k α A (tensor_word_basis k α V b)).symm f))).1 p = 0
    rw [LinearEquiv.apply_symm_apply]
    change f (mark_orbit α p) = 0
    apply (Finsupp.mem_supported' k _).mp hf
    exact hp

noncomputable def tensor_hh1_degree_equiv (m : ℕ) :
    tensor_hh1_degree k α V b m ≃ₗ[k]
      ({c : PositiveCycle α // c.1.length = m} →₀ k) :=
  ((tensor_hh1_orbit_equiv k α V b).submoduleMap _).trans
    ((LinearEquiv.ofEq _ _ (tensor_hh1_orbit_equiv_degree k α V b m)).trans
      (Finsupp.supportedEquivFinsupp {c : PositiveCycle α | c.1.length = m}))

/-- Each positive-length component has a basis indexed by precisely the
distinct cyclic word orbits of that length. -/
noncomputable def tensor_hh1_degree_basis (m : ℕ) :
    Basis {c : PositiveCycle α // c.1.length = m} k (tensor_hh1_degree k α V b m) :=
  Finsupp.basisSingleOne.map (tensor_hh1_degree_equiv k α V b m).symm

/-- The same coefficient formula holds in each individual graded piece. -/
theorem tensor_hh1_degree_basis_coeff (m : ℕ)
    (c : {c : PositiveCycle α // c.1.length = m}) (p : List α × α) :
    (tensor_hh1_mark_equiv k α V b (tensor_hh1_degree_basis k α V b m c).1).1 p =
      (single c.1 (1 : k)) (mark_orbit α p) := by
  classical
  let e := tensor_hh1_orbit_equiv k α V b
  let x := tensor_hh1_degree_basis k α V b m c
  have hx : e x.1 = single c.1 1 := by
    have he := (tensor_hh1_degree_equiv k α V b m).apply_symm_apply
      (single c (1 : k))
    change Finsupp.supportedEquivFinsupp (R := k) (M := k)
      {c : PositiveCycle α | c.1.length = m}
      ((LinearEquiv.ofEq _ _ (tensor_hh1_orbit_equiv_degree k α V b m))
        (e.submoduleMap _ x)) = single c 1 at he
    have he' := congrArg (fun y =>
      ((Finsupp.supportedEquivFinsupp (R := k) (M := k)
        {c : PositiveCycle α | c.1.length = m}).symm y : PositiveCycle α →₀ k)) he
    simp only [LinearEquiv.symm_apply_apply] at he'
    exact he'.trans (Finsupp.supportedEquivFinsupp_symm_single (R := k)
      {c : PositiveCycle α | c.1.length = m} c (1 : k))
  have hx' : x.1 = tensor_hh1_orbit_basis k α V b c.1 := by
    apply e.injective
    rw [hx]
    change single c.1 1 = e (e.symm (single c.1 1))
    exact (e.apply_symm_apply _).symm
  change (tensor_hh1_mark_equiv k α V b x.1).1 p = _
  rw [hx']
  exact tensor_hh1_basis_coeff k α V b c.1 p

/-- There is no length-zero degree-one homology class. -/
theorem tensor_hh1_degree_zero :
    tensor_hh1_degree k α V b 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change (tensor_hh1_mark_equiv k α V b x).1 ∈
    Finsupp.supported k k {p : List α × α | (first_word α p).length = 0} at hx
  have hz : (tensor_hh1_mark_equiv k α V b x).1 = 0 := by
    ext p
    apply (Finsupp.mem_supported' k _).mp hx
    intro hp
    exact first_word_nonempty α p (List.length_eq_zero_iff.mp hp)
  have hz' : tensor_hh1_mark_equiv k α V b x = 0 := Subtype.ext hz
  exact (tensor_hh1_mark_equiv k α V b).injective
    (hz'.trans (map_zero _).symm)


end TensorAlgebra
end MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildOne
