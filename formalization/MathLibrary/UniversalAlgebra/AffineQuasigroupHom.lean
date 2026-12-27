import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel

/-!
# Homomorphisms of affine quasigroups

An affine product over an additive commutative group is given by two automorphisms
and a constant. For the normal-form theorem the automorphisms need not commute;
the commuting case in particular supplies the medial quasigroups of the textbook.
-/

namespace MathLibrary.UniversalAlgebra

universe u v

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

def affine_product (S T : A ≃+ A) (c : A) (x y : A) : A :=
  S x + T y + c

def PreservesAffineProduct (S T : A ≃+ A) (c : A)
    (S' T' : B ≃+ B) (c' : B) (f : A → B) : Prop :=
  ∀ x y, f (affine_product S T c x y) = affine_product S' T' c' (f x) (f y)

/-- The additive linear part, two intertwining equations and translation condition. -/
def IsAffineHomData (S T : A ≃+ A) (c : A)
    (S' T' : B ≃+ B) (c' : B) (f : A → B) (L : A →+ B) (b : B) : Prop :=
  (∀ x, f x = L x + b) ∧
  (∀ x, L (S x) = S' (L x)) ∧
  (∀ x, L (T x) = T' (L x)) ∧
  b - S' b - T' b = c' - L c

theorem exists_affine_hom_data {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B}
    (hf : PreservesAffineProduct S T c S' T' c' f) :
    ∃ L : A →+ B, ∃ b : B, IsAffineHomData S T c S' T' c' f L b := by
  let b : B := f 0
  let F : A → B := fun x => f x - b
  have hF0 : F 0 = 0 := by simp [F, b]
  have hzero : f c = S' b + T' b + c' := by
    simpa [affine_product, b] using hf 0 0
  have hF (x y : A) : F (S x + T y + c) =
      S' (F x) + T' (F y) + F c := by
    have hxy := hf x y
    change f (S x + T y + c) = S' (f x) + T' (f y) + c' at hxy
    simp only [F, map_sub, hxy, hzero]
    abel
  have hS (x : A) : F (S x + c) = S' (F x) + F c := by
    simpa [hF0] using hF x 0
  have hT (y : A) : F (T y + c) = T' (F y) + F c := by
    simpa [hF0] using hF 0 y
  have hshift (r s : A) : F (r + s + c) = F (r + c) + F (s + c) - F c := by
    obtain ⟨x, rfl⟩ := S.surjective r
    obtain ⟨y, rfl⟩ := T.surjective s
    rw [hF, hS, hT]
    abel
  let H : A →+ B :=
    { toFun r := F (r + c) - F c
      map_zero' := by simp
      map_add' r s := by
        change F (r + s + c) - F c =
          (F (r + c) - F c) + (F (s + c) - F c)
        rw [hshift]
        abel }
  have hHneg : H (-c) = -F c := by
    change F (-c + c) - F c = _
    simp [hF0]
  have hHc : H c = F c := by
    simpa only [map_neg, neg_neg] using congrArg Neg.neg hHneg
  have hFH (x : A) : F x = H x := by
    have hh : H (x - c) = F x - F c := by
      change F (x - c + c) - F c = _
      rw [sub_add_cancel]
    rw [map_sub, hHc] at hh
    exact sub_left_inj.mp hh.symm
  have hrepr (x : A) : f x = H x + b := by
    exact sub_eq_iff_eq_add.mp (hFH x)
  refine ⟨H, b, hrepr, ?_, ?_, ?_⟩
  · intro x
    have hh := hS x
    simp only [hFH, map_add] at hh
    exact add_right_cancel hh
  · intro x
    have hh := hT x
    simp only [hFH, map_add] at hh
    exact add_right_cancel hh
  · calc
      b - S' b - T' b = (H c + b) - S' b - T' b - H c := by abel
      _ = c' - H c := by rw [← hrepr c, hzero]; abel

theorem affine_hom_data_preserves_product {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B} {L : A →+ B} {b : B}
    (h : IsAffineHomData S T c S' T' c' f L b) :
    PreservesAffineProduct S T c S' T' c' f := by
  obtain ⟨hrepr, hS, hT, hc⟩ := h
  have hc' : L c + b = S' b + T' b + c' := by
    calc
      L c + b = (b - S' b - T' b) + S' b + T' b + L c := by abel
      _ = _ := by rw [hc]; abel
  intro x y
  simp only [affine_product, hrepr, map_add]
  rw [hS, hT]
  calc
    S' (L x) + T' (L y) + L c + b = S' (L x) + T' (L y) + (L c + b) := by abel
    _ = S' (L x) + S' b + (T' (L y) + T' b) + c' := by rw [hc']; abel

theorem affine_product_hom_iff {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B} :
    PreservesAffineProduct S T c S' T' c' f ↔
      ∃ L : A →+ B, ∃ b : B, IsAffineHomData S T c S' T' c' f L b := by
  constructor
  · exact exists_affine_hom_data
  · rintro ⟨L, b, h⟩
    exact affine_hom_data_preserves_product h

theorem affine_hom_data_origin {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B} {L : A →+ B} {b : B}
    (h : IsAffineHomData S T c S' T' c' f L b) : b = f 0 := by
  simpa using (h.1 0).symm

theorem affine_hom_data_unique {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B} {L M : A →+ B} {b d : B}
    (h : IsAffineHomData S T c S' T' c' f L b)
    (h' : IsAffineHomData S T c S' T' c' f M d) : L = M ∧ b = d := by
  have hb : b = d := (affine_hom_data_origin h).trans (affine_hom_data_origin h').symm
  refine ⟨?_, hb⟩
  ext x
  have hh := (h.1 x).symm.trans (h'.1 x)
  rw [hb] at hh
  exact add_right_cancel hh

def affine_left_div (S T : A ≃+ A) (c : A) (x y : A) : A :=
  T.symm (y - S x - c)

def affine_right_div (S T : A ≃+ A) (c : A) (x y : A) : A :=
  S.symm (x - T y - c)

theorem affine_product_left_div (S T : A ≃+ A) (c x y : A) :
    affine_product S T c x (affine_left_div S T c x y) = y := by
  simp only [affine_product, affine_left_div, AddEquiv.apply_symm_apply]
  abel

theorem affine_left_div_product (S T : A ≃+ A) (c x y : A) :
    affine_left_div S T c x (affine_product S T c x y) = y := by
  simp only [affine_left_div, affine_product]
  rw [show S x + T y + c - S x - c = T y by abel, AddEquiv.symm_apply_apply]

theorem affine_product_right_div (S T : A ≃+ A) (c x y : A) :
    affine_product S T c (affine_right_div S T c x y) y = x := by
  simp only [affine_product, affine_right_div, AddEquiv.apply_symm_apply]
  abel

theorem affine_right_div_product (S T : A ≃+ A) (c x y : A) :
    affine_right_div S T c (affine_product S T c x y) y = x := by
  simp only [affine_right_div, affine_product]
  rw [show S x + T y + c - T y - c = S x by abel, AddEquiv.symm_apply_apply]

theorem affine_hom_preserves_left_div {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B}
    (h : PreservesAffineProduct S T c S' T' c' f) (x y : A) :
    f (affine_left_div S T c x y) = affine_left_div S' T' c' (f x) (f y) := by
  calc
    f (affine_left_div S T c x y) =
      affine_left_div S' T' c' (f x)
        (affine_product S' T' c' (f x) (f (affine_left_div S T c x y))) :=
      (affine_left_div_product S' T' c' _ _).symm
    _ = affine_left_div S' T' c' (f x) (f y) := by
      rw [← h, affine_product_left_div]

theorem affine_hom_preserves_right_div {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B}
    (h : PreservesAffineProduct S T c S' T' c' f) (x y : A) :
    f (affine_right_div S T c x y) = affine_right_div S' T' c' (f x) (f y) := by
  calc
    f (affine_right_div S T c x y) =
      affine_right_div S' T' c'
        (affine_product S' T' c' (f (affine_right_div S T c x y)) (f y)) (f y) :=
      (affine_right_div_product S' T' c' _ _).symm
    _ = affine_right_div S' T' c' (f x) (f y) := by
      rw [← h, affine_product_right_div]

def PreservesAffineQuasigroup (S T : A ≃+ A) (c : A)
    (S' T' : B ≃+ B) (c' : B) (f : A → B) : Prop :=
  PreservesAffineProduct S T c S' T' c' f ∧
    (∀ x y, f (affine_left_div S T c x y) = affine_left_div S' T' c' (f x) (f y)) ∧
    (∀ x y, f (affine_right_div S T c x y) = affine_right_div S' T' c' (f x) (f y))

/-- Math Workspace anchor: h-c9f738fa398312d3 仿射拟群同态的刻画。 -/
theorem affine_quasigroup_hom_iff {S T : A ≃+ A} {c : A}
    {S' T' : B ≃+ B} {c' : B} {f : A → B} :
    PreservesAffineQuasigroup S T c S' T' c' f ↔
      ∃ L : A →+ B, ∃ b : B, IsAffineHomData S T c S' T' c' f L b := by
  constructor
  · intro h
    exact affine_product_hom_iff.mp h.1
  · intro h
    have hMul := affine_product_hom_iff.mpr h
    exact ⟨hMul, affine_hom_preserves_left_div hMul, affine_hom_preserves_right_div hMul⟩

end MathLibrary.UniversalAlgebra
