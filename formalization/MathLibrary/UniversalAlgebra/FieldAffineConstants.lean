import MathLibrary.UniversalAlgebra.FieldAffineIsomorphism
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Constant classes for field-affine quasigroups with fixed generated coefficients

The domain of the classification is all constants on a fixed coefficient pair.
The equivalence relation is the existence of an actual isomorphism, rather than
an assumed comparison of two constant invariants. The two-class phenomenon
can be recognized by idempotence.
-/

namespace MathLibrary.UniversalAlgebra

universe u
variable {E : Type u} [Field E]

/-- Math Workspace anchor: h-53c3c0acc21b3323 A field automorphism fixing two field generators is the identity. -/
theorem field_aut_eq_refl_of_generates {a b : E}
    (hgen : Subfield.closure ({a, b} : Set E) = ⊤) (σ : E ≃+* E)
    (ha : σ a = a) (hb : σ b = b) : σ = RingEquiv.refl E := by
  have h : σ.toRingHom = RingHom.id E :=
    RingHom.eq_of_eqOn_of_field_closure_eq_top hgen (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
  ext x
  exact DFunLike.congr_fun h x

/-- Math Workspace anchor: h-53c3c0acc21b3323 In a fixed generated coefficient pair, no nontrivial field automorphism
can occur in the isomorphism formula. -/
theorem fixed_field_affine_isomorphism_iff {a b d d' : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (f : E → E) :
    IsFieldAffineIsomorphism a b d a b d' ha hb ha hb f ↔
      ∃ r t : E, r ≠ 0 ∧ (1 - a - b) * t = d' - r * d ∧ ∀ x, f x = r * x + t := by
  rw [field_affine_isomorphism_iff ha hb ha hb hgen]
  constructor
  · rintro ⟨σ, r, t, hr, hσa, hσb, hc, hf⟩
    rw [field_aut_eq_refl_of_generates hgen σ hσa hσb] at hc hf
    exact ⟨r, t, hr, hc, hf⟩
  · rintro ⟨r, t, hr, hc, hf⟩
    exact ⟨RingEquiv.refl E, r, t, hr, rfl, rfl, hc, hf⟩

/-- Math Workspace anchor: h-53c3c0acc21b3323 A prescribed nonzero linear coefficient has a unique allowable
translation when the sum of the product coefficients is not one. -/
theorem field_affine_unique_translation {a b d d' r : E}
    (h : a + b ≠ 1) :
    ∃! t : E, (1 - a - b) * t = d' - r * d := by
  have hn : 1 - a - b ≠ 0 := by
    intro hz
    apply h
    exact (sub_eq_zero.mp (by simpa [sub_sub] using hz)).symm
  refine ⟨(d' - r * d) / (1 - a - b), ?_, ?_⟩
  · change (1 - a - b) * ((d' - r * d) / (1 - a - b)) = d' - r * d
    rw [mul_comm (1 - a - b), div_mul_cancel₀ _ hn]
  · intro t ht
    exact (eq_div_iff hn).mpr (by rwa [mul_comm])

/-- Math Workspace anchor: h-53c3c0acc21b3323 Constants are isomorphic precisely in the ordinary case or when their
zero/nonzero status agrees in the exceptional case. -/
theorem field_affine_constants_isomorphic_iff {a b d d' : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤) :
    (∃ f, IsFieldAffineIsomorphism a b d a b d' ha hb ha hb f) ↔
      a + b ≠ 1 ∨ (d = 0 ↔ d' = 0) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨r, t, hr, hc, _⟩ := (fixed_field_affine_isomorphism_iff ha hb hgen f).mp hf
    by_cases h : a + b = 1
    · right
      have hz : 1 - a - b = 0 := by rw [sub_sub, h, sub_self]
      rw [hz, zero_mul, eq_comm, sub_eq_zero] at hc
      rw [hc, mul_eq_zero]
      simp [hr]
    · exact Or.inl h
  · intro h
    have make (r t : E) (hr : r ≠ 0) (hc : (1 - a - b) * t = d' - r * d) :
        ∃ f, IsFieldAffineIsomorphism a b d a b d' ha hb ha hb f :=
      ⟨fun x => r * x + t, (fixed_field_affine_isomorphism_iff ha hb hgen _).mpr
        ⟨r, t, hr, hc, fun _ => rfl⟩⟩
    rcases h with h | h
    · obtain ⟨t, ht, _⟩ := field_affine_unique_translation (d := d) (d' := d') (r := 1) h
      exact make 1 t one_ne_zero ht
    · by_cases hd : d = 0
      · exact make 1 0 one_ne_zero (by simp [hd, h.mp hd])
      · have hd' : d' ≠ 0 := fun hz => hd (h.mpr hz)
        apply make (d' / d) 0 (div_ne_zero hd' hd)
        rw [mul_zero, div_mul_cancel₀ _ hd, sub_self]

/-- Math Workspace anchor: h-53c3c0acc21b3323 In the exceptional case, the zero class is represented by zero and the
nonzero class by one; these are genuinely nonisomorphic. -/
theorem field_affine_exceptional_representatives {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) :
    ((∃ f, IsFieldAffineIsomorphism a b d a b 0 ha hb ha hb f) ↔ d = 0) ∧
      ((∃ f, IsFieldAffineIsomorphism a b d a b 1 ha hb ha hb f) ↔ d ≠ 0) := by
  constructor <;> rw [field_affine_constants_isomorphic_iff ha hb hgen] <;> simp [h]

/-- Math Workspace anchor: h-53c3c0acc21b3323 Idempotence of the entire quasigroup is equivalent to the exceptional
coefficient condition with zero constant. -/
theorem field_affine_idempotent_iff {a b d : E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ x, affine_product (scale_equiv a ha) (scale_equiv b hb) d x x = x) ↔
      a + b = 1 ∧ d = 0 := by
  simp only [affine_product, scale_equiv_apply]
  constructor
  · intro h
    have hd : d = 0 := by simpa using h 0
    exact ⟨by simpa [hd] using h 1, hd⟩
  · rintro ⟨h, rfl⟩ x
    rw [add_zero, ← add_mul, h, one_mul]

/-- Math Workspace anchor: h-53c3c0acc21b3323 For an exceptional coefficient pair, the diagonal is a translation by
the constant. This is the identity for the zero representative and the
translation by one for the other representative. -/
theorem field_affine_diagonal_exceptional {a b d : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = 1) (x : E) :
    affine_product (scale_equiv a ha) (scale_equiv b hb) d x x = x + d := by
  simp only [affine_product, scale_equiv_apply]
  rw [← add_mul, h, one_mul]

/-- Math Workspace anchor: h-53c3c0acc21b3323 Over the two-element field all allowable coefficient pairs are ordinary,
so every pair of constants is isomorphic. -/
theorem field_affine_zmod_two_constants {a b d d' : ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set (ZMod 2)) = ⊤) :
    ∃ f, IsFieldAffineIsomorphism a b d a b d' ha hb ha hb f :=
  (field_affine_constants_isomorphic_iff ha hb hgen).mpr (Or.inl (by
    have ha1 : a = 1 := by
      fin_cases a
      · exact (ha rfl).elim
      · rfl
    have hb1 : b = 1 := by
      fin_cases b
      · exact (hb rfl).elim
      · rfl
    rw [ha1, hb1]
    decide))

/-- Math Workspace anchor: h-53c3c0acc21b3323 The actual isomorphism relation on constants of the fixed coefficient pair. -/
def field_affine_constant_setoid {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤) :
    Setoid E where
  r d d' := ∃ f, IsFieldAffineIsomorphism a b d a b d' ha hb ha hb f
  iseqv := by
    constructor
    · intro d
      exact (field_affine_constants_isomorphic_iff ha hb hgen).mpr (Or.inr Iff.rfl)
    · intro d d' h
      apply (field_affine_constants_isomorphic_iff ha hb hgen).mpr
      rcases (field_affine_constants_isomorphic_iff ha hb hgen).mp h with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · intro d d' d'' h h'
      apply (field_affine_constants_isomorphic_iff ha hb hgen).mpr
      rcases (field_affine_constants_isomorphic_iff ha hb hgen).mp h with h | h
      · exact Or.inl h
      · rcases (field_affine_constants_isomorphic_iff ha hb hgen).mp h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h.trans h')

/-- Math Workspace anchor: h-53c3c0acc21b3323 The actual quotient of constants by isomorphism has cardinal one for an
ordinary coefficient pair. -/
theorem field_affine_ordinary_class_count {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b ≠ 1) :
    Nat.card (Quotient (field_affine_constant_setoid ha hb hgen)) = 1 := by
  let s := field_affine_constant_setoid ha hb hgen
  letI : Unique (Quotient s) :=
    { default := Quotient.mk s 0
      uniq := fun x => Quotient.inductionOn x fun d =>
        Quotient.sound ((field_affine_constants_isomorphic_iff ha hb hgen).mpr (Or.inl h)) }
  exact Nat.card_unique

/-- Math Workspace anchor: h-53c3c0acc21b3323 The actual quotient of constants by isomorphism is in bijection with
Bool for an exceptional coefficient pair (true denotes the zero class). -/
noncomputable def field_affine_exceptional_class_equiv {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) :
    Quotient (field_affine_constant_setoid ha hb hgen) ≃ Bool := by
  classical
  let s := field_affine_constant_setoid ha hb hgen
  have hs (x y : E) : s.r x y ↔ (x = 0 ↔ y = 0) := by
    change (∃ f, IsFieldAffineIsomorphism a b x a b y ha hb ha hb f) ↔ _
    rw [field_affine_constants_isomorphic_iff ha hb hgen]
    simp [h]
  let f : Quotient s → Bool := Quotient.lift (fun d => decide (d = 0)) (fun x y hxy =>
    decide_eq_decide.mpr ((hs x y).mp hxy))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro hxy
        apply Quotient.sound
        apply (hs x y).mpr
        change decide (x = 0) = decide (y = 0) at hxy
        exact decide_eq_decide.mp hxy
  · intro b
    cases b
    · exact ⟨Quotient.mk s 1, by simp [f]⟩
    · exact ⟨Quotient.mk s 0, by simp [f]⟩

/-- Math Workspace anchor: h-53c3c0acc21b3323 The exceptional constant family has exactly two isomorphism classes. -/
theorem field_affine_exceptional_class_count {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : Subfield.closure ({a, b} : Set E) = ⊤)
    (h : a + b = 1) :
    Nat.card (Quotient (field_affine_constant_setoid ha hb hgen)) = 2 := by
  rw [Nat.card_congr (field_affine_exceptional_class_equiv ha hb hgen h)]
  simp [Nat.card_eq_fintype_card]

end MathLibrary.UniversalAlgebra
