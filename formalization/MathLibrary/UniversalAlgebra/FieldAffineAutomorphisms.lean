import MathLibrary.UniversalAlgebra.FieldAffineConstants
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Automorphism groups of field-affine quasigroups with generated coefficients

The automorphism group is a subgroup of actual permutations preserving the
product (and therefore both division operations). Its classification gives
group isomorphisms in the ordinary and nonzero exceptional cases and equality
with the concrete one-dimensional affine group in the zero exceptional case.
-/

namespace MathLibrary.UniversalAlgebra

universe u
variable {E : Type u} [Field E]

/-- Math Workspace anchor: h-5887f596e172cf12 Actual permutation with nonzero linear coefficient and translation. -/
def field_affine_perm (r : Eˣ) (t : E) : Equiv.Perm E :=
  (Equiv.mulLeft₀ (r : E) r.ne_zero).trans (Equiv.addRight t)

@[simp] theorem field_affine_perm_apply (r : Eˣ) (t x : E) :
    field_affine_perm r t x = (r : E) * x + t := rfl

@[simp] theorem field_affine_perm_one : field_affine_perm (1 : Eˣ) 0 = 1 := by
  ext x
  simp

theorem field_affine_perm_mul (r s : Eˣ) (t v : E) :
    field_affine_perm r t * field_affine_perm s v =
      field_affine_perm (r * s) ((r : E) * v + t) := by
  ext x
  simp only [Equiv.Perm.mul_apply, field_affine_perm_apply, Units.val_mul]
  ring

theorem field_affine_perm_inv (r : Eˣ) (t : E) :
    (field_affine_perm r t)⁻¹ = field_affine_perm r⁻¹ (-(↑r⁻¹ : E) * t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [field_affine_perm_mul, mul_inv_cancel]
  have hunit : (r : E) * (↑r⁻¹ : E) = 1 := by simp
  rw [← mul_assoc, mul_neg, hunit, neg_one_mul, neg_add_cancel, field_affine_perm_one]

/-- Math Workspace anchor: h-5887f596e172cf12 Affine parameters are unique, by evaluating the permutation at zero and
one. -/
theorem field_affine_perm_injective {r s : Eˣ} {t v : E}
    (h : field_affine_perm r t = field_affine_perm s v) : r = s ∧ t = v := by
  have ht : t = v := by
    simpa using Equiv.congr_fun h 0
  refine ⟨Units.ext ?_, ht⟩
  have h1 := Equiv.congr_fun h 1
  simp only [field_affine_perm_apply, mul_one, ht] at h1
  exact add_right_cancel h1

/-- Math Workspace anchor: h-5887f596e172cf12 The concrete group AGL(1,E) of affine permutations of the field line. -/
def field_affine_group (E : Type u) [Field E] : Subgroup (Equiv.Perm E) where
  carrier := {f | ∃ r : Eˣ, ∃ t : E, f = field_affine_perm r t}
  one_mem' := ⟨1, 0, field_affine_perm_one.symm⟩
  mul_mem' := by
    rintro f g ⟨r, t, rfl⟩ ⟨s, v, rfl⟩
    exact ⟨r * s, (r : E) * v + t, field_affine_perm_mul r s t v⟩
  inv_mem' := by
    rintro f ⟨r, t, rfl⟩
    exact ⟨r⁻¹, -(↑r⁻¹ : E) * t, field_affine_perm_inv r t⟩

/-- Math Workspace anchor: h-5887f596e172cf12 Actual subgroup of permutations preserving the field-affine product. -/
def field_affine_aut_group (a b d : E) : Subgroup (Equiv.Perm E) where
  carrier := {f | ∀ x y, f (a * x + b * y + d) = a * f x + b * f y + d}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro f g hf hg x y
    change f (g (a * x + b * y + d)) = a * f (g x) + b * f (g y) + d
    rw [show g (a * x + b * y + d) = a * g x + b * g y + d from hg x y, hf]
  inv_mem' := by
    intro f hf x y
    change f.symm (a * x + b * y + d) = a * f.symm x + b * f.symm y + d
    apply f.injective
    rw [f.apply_symm_apply, hf, f.apply_symm_apply, f.apply_symm_apply]

/-- Math Workspace anchor: h-5887f596e172cf12 With nonzero coefficients, preservation as a permutation is equivalent
to a genuine quasigroup isomorphism including both divisions. -/
theorem field_affine_aut_mem_iff_isomorphism {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (f : Equiv.Perm E) :
    f ∈ field_affine_aut_group a b d ↔ IsFieldAffineIsomorphism a b d a b d ha hb ha hb f := by
  constructor
  · intro hf
    have hp : PreservesAffineProduct (scale_equiv a ha) (scale_equiv b hb) d
        (scale_equiv a ha) (scale_equiv b hb) d f := by
      intro x y
      simpa only [affine_product, scale_equiv_apply] using hf x y
    exact ⟨f.bijective, hp, affine_hom_preserves_left_div hp, affine_hom_preserves_right_div hp⟩
  · intro hf x y
    simpa only [affine_product, scale_equiv_apply] using hf.2.1 x y

/-- Math Workspace anchor: h-5887f596e172cf12 Exact formula for membership in the actual automorphism group. -/
theorem field_affine_aut_mem_iff {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (f : Equiv.Perm E) :
    f ∈ field_affine_aut_group a b d ↔
      ∃ r : Eˣ, ∃ t : E, (1 - a - b) * t = (1 - (r : E)) * d ∧
        f = field_affine_perm r t := by
  rw [field_affine_aut_mem_iff_isomorphism ha hb, fixed_field_affine_isomorphism_iff ha hb hgen]
  constructor
  · rintro ⟨r, t, hr, hc, hf⟩
    refine ⟨Units.mk0 r hr, t, ?_, ?_⟩
    · change (1 - a - b) * t = (1 - r) * d
      rw [hc]; ring
    · ext x
      exact hf x
  · rintro ⟨r, t, hc, hf⟩
    refine ⟨r, t, r.ne_zero, ?_, ?_⟩
    · rw [hc]; ring
    · rw [hf]
      exact field_affine_perm_apply r t

/-- Math Workspace anchor: h-5887f596e172cf12 The concrete affine group is in bijection with its actual parameters. -/
noncomputable def field_affine_group_param_equiv :
    Eˣ × E ≃ field_affine_group E := by
  let f : Eˣ × E → field_affine_group E := fun p =>
    ⟨field_affine_perm p.1 p.2, ⟨p.1, p.2, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    obtain ⟨hr, ht⟩ := field_affine_perm_injective (congrArg Subtype.val h)
    exact Prod.ext hr ht
  · rintro ⟨g, hg⟩
    obtain ⟨r, t, ht⟩ := hg
    exact ⟨(r, t), Subtype.ext ht.symm⟩

/-- Math Workspace anchor: h-5887f596e172cf12 When the sum is not one, choosing the scalar determines the translation,
so the induced map from the multiplicative field group to automorphisms is
a group isomorphism. -/
noncomputable def field_affine_ordinary_aut_equiv {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b ≠ 1) : Eˣ ≃* field_affine_aut_group a b d := by
  let D := 1 - a - b
  have hD : D ≠ 0 := by
    intro hz
    exact h (sub_eq_zero.mp (by simpa [D, sub_sub] using hz)).symm
  let t (r : Eˣ) := (1 - (r : E)) * d / D
  have ht (r : Eˣ) : D * t r = (1 - (r : E)) * d := by
    change D * (((1 - (r : E)) * d) / D) = _
    rw [mul_comm D, div_mul_cancel₀ _ hD]
  have huniq (r : Eˣ) (v : E) (hv : D * v = (1 - (r : E)) * d) : v = t r :=
    mul_left_cancel₀ hD (hv.trans (ht r).symm)
  let f : Eˣ →* field_affine_aut_group a b d :=
    { toFun := fun r => ⟨field_affine_perm r (t r),
        (field_affine_aut_mem_iff ha hb hgen _).mpr ⟨r, t r, ht r, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        change field_affine_perm 1 (t 1) = 1
        have hzero : (0 : E) = t 1 := huniq 1 0 (by simp)
        rw [← hzero, field_affine_perm_one]
      map_mul' r s := by
        apply Subtype.ext
        change field_affine_perm (r * s) (t (r * s)) =
          field_affine_perm r (t r) * field_affine_perm s (t s)
        rw [field_affine_perm_mul]
        have hv : D * ((r : E) * t s + t r) = (1 - (↑(r * s) : E)) * d := by
          calc
            D * ((r : E) * t s + t r) = (r : E) * (D * t s) + D * t r := by ring
            _ = _ := by rw [ht, ht, Units.val_mul]; ring
        rw [huniq _ _ hv] }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro r s hrs
    exact (field_affine_perm_injective (congrArg Subtype.val hrs)).1
  · rintro ⟨g, hg⟩
    obtain ⟨r, v, hv, heq⟩ := (field_affine_aut_mem_iff ha hb hgen g).mp hg
    refine ⟨r, Subtype.ext ?_⟩
    change field_affine_perm r (t r) = g
    rw [← huniq r v hv, ← heq]

/-- Math Workspace anchor: h-5887f596e172cf12 The ordinary isomorphism sends each scalar to precisely the unique
allowable affine permutation. -/
theorem field_affine_ordinary_aut_equiv_apply {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b ≠ 1) (r : Eˣ) (x : E) :
    (field_affine_ordinary_aut_equiv (d := d) ha hb hgen h r).val x =
      (r : E) * x + (1 - (r : E)) * d / (1 - a - b) := rfl

/-- Math Workspace anchor: h-5887f596e172cf12 Taking the inverse group isomorphism extracts the unique linear
coefficient from an automorphism by its values at one and zero. -/
theorem field_affine_ordinary_aut_scalar {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b ≠ 1) (f : field_affine_aut_group a b d) :
    (↑((field_affine_ordinary_aut_equiv ha hb hgen h).symm f) : E) =
      f.val 1 - f.val 0 := by
  let e := field_affine_ordinary_aut_equiv (d := d) ha hb hgen h
  have h1 := field_affine_ordinary_aut_equiv_apply (d := d) ha hb hgen h (e.symm f) 1
  have h0 := field_affine_ordinary_aut_equiv_apply (d := d) ha hb hgen h (e.symm f) 0
  change (e (e.symm f)).val 1 = _ at h1
  change (e (e.symm f)).val 0 = _ at h0
  rw [e.apply_symm_apply] at h1 h0
  rw [h1, h0]
  ring

/-- Math Workspace anchor: h-5887f596e172cf12 In the zero exceptional case the actual automorphism subgroup equals the
whole one-dimensional affine group. -/
theorem field_affine_zero_exceptional_aut_group {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) : field_affine_aut_group a b 0 = field_affine_group E := by
  ext f
  rw [field_affine_aut_mem_iff ha hb hgen]
  have hD : 1 - a - b = 0 := by rw [sub_sub, h, sub_self]
  change (∃ r : Eˣ, ∃ t : E, (1-a-b)*t = (1-(r:E))*0 ∧ f = field_affine_perm r t) ↔
    ∃ r : Eˣ, ∃ t : E, f = field_affine_perm r t
  simp [hD]

/-- Math Workspace anchor: h-5887f596e172cf12 In the nonzero exceptional case all automorphisms are exactly the
translations; this is a group isomorphism from the additive field group
(written multiplicatively via a type tag). -/
noncomputable def field_affine_nonzero_exceptional_aut_equiv {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) (hd : d ≠ 0) :
    Multiplicative E ≃* field_affine_aut_group a b d := by
  have hD : 1 - a - b = 0 := by rw [sub_sub, h, sub_self]
  let f : Multiplicative E →* field_affine_aut_group a b d :=
    { toFun := fun t => ⟨field_affine_perm 1 (Multiplicative.toAdd t),
        (field_affine_aut_mem_iff ha hb hgen _).mpr ⟨1, _, by simp [hD], rfl⟩⟩
      map_one' := Subtype.ext field_affine_perm_one
      map_mul' t v := by
        apply Subtype.ext
        change field_affine_perm 1 (Multiplicative.toAdd t + Multiplicative.toAdd v) =
          field_affine_perm 1 (Multiplicative.toAdd t) * field_affine_perm 1 (Multiplicative.toAdd v)
        rw [field_affine_perm_mul]
        simp [add_comm] }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro t v htv
    exact Multiplicative.toAdd.injective
      (field_affine_perm_injective (congrArg Subtype.val htv)).2
  · rintro ⟨g, hg⟩
    obtain ⟨r, t, ht, hgt⟩ := (field_affine_aut_mem_iff ha hb hgen g).mp hg
    have hr : r = 1 := by
      apply Units.ext
      change (r : E) = 1
      rw [hD, zero_mul, eq_comm, mul_eq_zero] at ht
      exact (sub_eq_zero.mp (ht.resolve_right hd)).symm
    refine ⟨Multiplicative.ofAdd t, Subtype.ext ?_⟩
    change field_affine_perm 1 t = g
    simpa [hr] using hgt.symm

/-- Math Workspace anchor: h-5887f596e172cf12 The nonzero exceptional isomorphism acts by translation itself, not
just by a cardinality-preserving correspondence. -/
theorem field_affine_nonzero_exceptional_aut_equiv_apply {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) (hd : d ≠ 0) (t : Multiplicative E) (x : E) :
    (field_affine_nonzero_exceptional_aut_equiv ha hb hgen h hd t).val x =
      x + Multiplicative.toAdd t := by
  change (1 : E) * x + Multiplicative.toAdd t = _
  rw [one_mul]

/-- Math Workspace anchor: h-5887f596e172cf12 Order of the ordinary automorphism group. -/
theorem field_affine_ordinary_aut_card {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b ≠ 1) :
    Nat.card (field_affine_aut_group a b d) = Nat.card E - 1 := by
  rw [← Nat.card_congr (field_affine_ordinary_aut_equiv ha hb hgen h).toEquiv, Nat.card_units]

/-- Math Workspace anchor: h-5887f596e172cf12 Order of the whole affine group, and hence of the zero exceptional
automorphism group. -/
theorem field_affine_zero_exceptional_aut_card {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) :
    Nat.card (field_affine_aut_group a b 0) = Nat.card E * (Nat.card E - 1) := by
  rw [field_affine_zero_exceptional_aut_group ha hb hgen h,
    ← Nat.card_congr (field_affine_group_param_equiv (E := E)), Nat.card_prod, Nat.card_units, mul_comm]

/-- Math Workspace anchor: h-5887f596e172cf12 Order of the nonzero exceptional automorphism group. -/
theorem field_affine_nonzero_exceptional_aut_card {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) (hd : d ≠ 0) :
    Nat.card (field_affine_aut_group a b d) = Nat.card E := by
  rw [← Nat.card_congr (field_affine_nonzero_exceptional_aut_equiv ha hb hgen h hd).toEquiv]
  exact Nat.card_congr Multiplicative.toAdd

end MathLibrary.UniversalAlgebra
