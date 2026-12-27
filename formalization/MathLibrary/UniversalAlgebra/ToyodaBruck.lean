import MathLibrary.UniversalAlgebra.AffineQuasigroupHom
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The Toyoda–Bruck representation theorem

A quasigroup whose multiplication is medial admits an affine representation
over an additive commutative group on the very same carrier. The group law is
constructed by an explicit isotope, rather than assumed.
-/

namespace MathLibrary.UniversalAlgebra

universe u

variable {Q : Type u}

/-- Both translations are bijective, without any associativity or identity assumption. -/
def IsQuasigroup (op : Q → Q → Q) : Prop :=
  (∀ a, Function.Bijective (op a)) ∧ (∀ b, Function.Bijective (fun a => op a b))

def IsMedial (op : Q → Q → Q) : Prop :=
  ∀ x y z w, op (op x y) (op z w) = op (op x z) (op y w)

namespace IsQuasigroup

variable {op : Q → Q → Q} (h : IsQuasigroup op)

noncomputable def left_translation (a : Q) : Q ≃ Q :=
  Equiv.ofBijective (op a) (h.1 a)

noncomputable def right_translation (b : Q) : Q ≃ Q :=
  Equiv.ofBijective (fun a => op a b) (h.2 b)

@[simp] theorem left_translation_apply (a x : Q) : h.left_translation a x = op a x := rfl
@[simp] theorem right_translation_apply (b x : Q) : h.right_translation b x = op x b := rfl

/-- The principal isotope with unit op a b, obtained by undoing two translations. -/
noncomputable def isotope (a b x y : Q) : Q :=
  op ((h.right_translation b).symm x) ((h.left_translation a).symm y)

/-- Math Workspace anchor: h-068f7a02e55840aa 主同位运算仍为拟群。 -/
theorem isotope_quasigroup (a b : Q) : IsQuasigroup (h.isotope a b) := by
  constructor
  · intro x
    exact (h.1 ((h.right_translation b).symm x)).comp (h.left_translation a).symm.bijective
  · intro y
    exact (h.2 ((h.left_translation a).symm y)).comp (h.right_translation b).symm.bijective

theorem isotope_zero_left (a b y : Q) : h.isotope a b (op a b) y = y := by
  unfold isotope
  rw [← h.right_translation_apply b a, Equiv.symm_apply_apply]
  change h.left_translation a ((h.left_translation a).symm y) = y
  exact Equiv.apply_symm_apply _ _

theorem isotope_zero_right (a b x : Q) : h.isotope a b x (op a b) = x := by
  unfold isotope
  rw [← h.left_translation_apply a b, Equiv.symm_apply_apply]
  change h.right_translation b ((h.right_translation b).symm x) = x
  exact Equiv.apply_symm_apply _ _

/-- Math Workspace anchor: h-068f7a02e55840aa 原运算由同位加法合成两个指定平移。 -/
theorem original_in_isotope (a b x y : Q) :
    op x y = h.isotope a b (h.right_translation b x) (h.left_translation a y) := by
  simp only [isotope, Equiv.symm_apply_apply]

/-- Math Workspace anchor: h-068f7a02e55840aa 平衡两个逆平移后，中项律传到同位运算。 -/
theorem isotope_medial (hm : IsMedial op) (a b : Q) :
    IsMedial (h.isotope a b) := by
  let d := a
  let c := (h.right_translation d).symm b
  let e := (h.right_translation c).symm a
  have hcd : op c d = b := by
    exact Equiv.apply_symm_apply (h.right_translation d) b
  have hec : op e c = a := by
    exact Equiv.apply_symm_apply (h.right_translation c) a
  have hr (r s : Q) : (h.right_translation b).symm (op r s) =
      op ((h.right_translation c).symm r) ((h.right_translation d).symm s) := by
    apply (h.right_translation b).injective
    rw [Equiv.apply_symm_apply]
    change op r s = op (op ((h.right_translation c).symm r)
      ((h.right_translation d).symm s)) b
    rw [← hcd]
    rw [hm]
    change op r s = op (h.right_translation c ((h.right_translation c).symm r))
      (h.right_translation d ((h.right_translation d).symm s))
    simp
  have hl (r s : Q) : (h.left_translation a).symm (op r s) =
      op ((h.left_translation e).symm r) ((h.left_translation c).symm s) := by
    apply (h.left_translation a).injective
    rw [Equiv.apply_symm_apply]
    change op r s = op a (op ((h.left_translation e).symm r) ((h.left_translation c).symm s))
    rw [← hec, hm]
    change op r s = op (h.left_translation e ((h.left_translation e).symm r))
      (h.left_translation c ((h.left_translation c).symm s))
    simp
  have balance (t : Q) : (h.right_translation d).symm ((h.left_translation a).symm t) =
      (h.left_translation e).symm ((h.right_translation b).symm t) := by
    apply (h.right_translation d).injective
    apply (h.left_translation a).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let q := (h.left_translation e).symm ((h.right_translation b).symm t)
    change t = op a (op q d)
    rw [← hec, hm, hcd]
    change t = h.right_translation b (h.left_translation e q)
    simp [q]
  intro x y z w
  simp only [isotope, hr, hl, ← balance]
  exact hm _ _ _ _

theorem isotope_comm (hm : IsMedial op) (a b x y : Q) :
    h.isotope a b x y = h.isotope a b y x := by
  have hm' := h.isotope_medial hm a b (op a b) x y (op a b)
  simpa only [h.isotope_zero_left, h.isotope_zero_right] using hm'

theorem isotope_assoc (hm : IsMedial op) (a b x y z : Q) :
    h.isotope a b (h.isotope a b x y) z =
      h.isotope a b x (h.isotope a b y z) := by
  have hm' := h.isotope_medial hm a b x y (op a b) z
  simpa only [h.isotope_zero_left, h.isotope_zero_right] using hm'

/-- Math Workspace anchor: h-068f7a02e55840aa 在原底集合上实际构造交换群。 -/
@[implicit_reducible]
noncomputable def isotope_group (hm : IsMedial op) (a b : Q) : AddCommGroup Q :=
  letI : Add Q := ⟨h.isotope a b⟩
  letI : Zero Q := ⟨op a b⟩
  letI : Neg Q := ⟨fun x => ((h.isotope_quasigroup a b).right_translation x).symm (op a b)⟩
  let G : AddGroup Q := AddGroup.ofLeftAxioms (h.isotope_assoc hm a b)
    (h.isotope_zero_left a b)
    (fun x => (Equiv.apply_symm_apply ((h.isotope_quasigroup a b).right_translation x) (op a b)))
  { G with add_comm := h.isotope_comm hm a b }

end IsQuasigroup

section Additive

variable [AddCommGroup Q]

/-- Math Workspace anchor: h-068f7a02e55840aa 仿射公式的左右平移均可逆。 -/
theorem affine_product_quasigroup (S T : Q ≃+ Q) (c : Q) :
    IsQuasigroup (affine_product S T c) := by
  constructor
  · intro a
    exact ⟨fun x y hxy => by
      have := congrArg (affine_left_div S T c a) hxy
      simpa only [affine_left_div_product] using this,
      fun z => ⟨affine_left_div S T c a z, affine_product_left_div S T c a z⟩⟩
  · intro b
    exact ⟨fun x y hxy => by
      have := congrArg (fun z => affine_right_div S T c z b) hxy
      simpa only [affine_right_div_product] using this,
      fun z => ⟨affine_right_div S T c z b, affine_product_right_div S T c z b⟩⟩

/-- Math Workspace anchor: h-068f7a02e55840aa 仿射公式的中项律等价于两自同构交换。 -/
theorem affine_product_medial_iff (S T : Q ≃+ Q) (c : Q) :
    IsMedial (affine_product S T c) ↔ ∀ y, S (T y) = T (S y) := by
  constructor
  · intro h y
    have hh := h 0 y 0 0
    simp only [affine_product, map_add, map_zero, zero_add, add_zero] at hh
    have h' : S (T y) + (S c + T c + c) = T (S y) + (S c + T c + c) := by
      calc
        S (T y) + (S c + T c + c) = S (T y) + S c + T c + c := by abel
        _ = S c + (T (S y) + T c) + c := hh
        _ = T (S y) + (S c + T c + c) := by abel
    exact add_right_cancel h'
  · intro h x y z w
    simp only [affine_product, map_add, h]
    abel

/-- A bijection with translation-independent increments is a translated
additive equivalence. -/
noncomputable def normalize_translation (f : Q ≃ Q)
    (hd : ∀ t u, f (t + u) - f t = f u - f 0) : Q ≃+ Q where
  toFun x := f x - f 0
  invFun y := f.symm (y + f 0)
  left_inv x := by simp
  right_inv y := by simp
  map_add' t u := by
    calc
      f (t + u) - f 0 = (f (t + u) - f t) + (f t - f 0) := by abel
      _ = (f t - f 0) + (f u - f 0) := by rw [hd]; abel

/-- Math Workspace anchor: h-068f7a02e55840aa 两个平移归一化前的差值与基点无关。 -/
theorem medial_translation_increments (α β : Q ≃ Q)
    (hm : IsMedial (fun x y => α x + β y)) :
    (∀ t u, α (t + u) - α t = α u - α 0) ∧
    (∀ t u, β (t + u) - β t = β u - β 0) := by
  have hd (x y z w : Q) :
      α (α x + β y) - α (α x + β z) =
        β (α y + β w) - β (α z + β w) := by
    have hh := hm x y z w
    change α (α x + β y) + β (α z + β w) =
      α (α x + β z) + β (α y + β w) at hh
    calc
      α (α x + β y) - α (α x + β z) =
        (α (α x + β y) + β (α z + β w)) -
          (α (α x + β z) + β (α z + β w)) := by abel
      _ = (α (α x + β z) + β (α y + β w)) -
          (α (α x + β z) + β (α z + β w)) := by rw [hh]
      _ = β (α y + β w) - β (α z + β w) := by abel
  constructor
  · intro t u
    have h1 := hd (α.symm t) (β.symm u) (β.symm 0) 0
    have h0 := hd (α.symm 0) (β.symm u) (β.symm 0) 0
    simp only [Equiv.apply_symm_apply, zero_add, add_zero] at h1 h0
    exact h1.trans h0.symm
  · intro t u
    have h1 := hd 0 (α.symm u) (α.symm 0) (β.symm t)
    have h0 := hd 0 (α.symm u) (α.symm 0) (β.symm 0)
    simp only [Equiv.apply_symm_apply, zero_add, add_zero] at h1 h0
    rw [add_comm]
    exact h1.symm.trans h0

/-- Math Workspace anchor: h-068f7a02e55840aa 由平移归一化取得真正交换的加法自同构。 -/
theorem medial_sum_bijections_affine (α β : Q ≃ Q)
    (hm : IsMedial (fun x y => α x + β y)) :
    ∃ S T : Q ≃+ Q, ∃ c : Q, (∀ y, S (T y) = T (S y)) ∧
      (∀ x y, α x + β y = affine_product S T c x y) := by
  have d := medial_translation_increments α β hm
  let S := normalize_translation α d.1
  let T := normalize_translation β d.2
  let c := α 0 + β 0
  have heq (x y : Q) : α x + β y = affine_product S T c x y := by
    change α x + β y = (α x - α 0) + (β y - β 0) + (α 0 + β 0)
    abel
  have hm' : IsMedial (affine_product S T c) := by
    intro x y z w
    simp_rw [← heq]
    exact hm x y z w
  exact ⟨S, T, c, (affine_product_medial_iff S T c).mp hm', heq⟩

end Additive

/-- Representation data: the additive commutative group is quantified on
the original type, and the coefficients are genuine commuting additive
automorphisms for that group. -/
def HasMedialAffineRepresentation (op : Q → Q → Q) : Prop :=
  ∃ G : AddCommGroup Q, letI := G
    ∃ S T : Q ≃+ Q, ∃ c : Q, (∀ y, S (T y) = T (S y)) ∧
      (∀ x y, op x y = affine_product S T c x y)

/-- Math Workspace anchor: h-068f7a02e55840aa 由任意两个基点构造原拟群的仿射表示。 -/
theorem IsQuasigroup.medial_affine_representation_of_base {op : Q → Q → Q}
    (h : IsQuasigroup op) (hm : IsMedial op) (a b : Q) :
    HasMedialAffineRepresentation op := by
  let G := h.isotope_group hm a b
  letI : AddCommGroup Q := G
  let α := h.right_translation b
  let β := h.left_translation a
  have heq (x y : Q) : op x y = α x + β y := h.original_in_isotope a b x y
  have hm' : IsMedial (fun x y => α x + β y) := by
    intro x y z w
    simp_rw [← heq]
    exact hm x y z w
  obtain ⟨S, T, c, hST, heq'⟩ := medial_sum_bijections_affine α β hm'
  exact ⟨G, S, T, c, hST, fun x y => (heq x y).trans (heq' x y)⟩

/-- Math Workspace anchor: h-068f7a02e55840aa 任意非空载体上的 Toyoda–Bruck 表示完整充要条件。 -/
theorem toyoda_bruck [Nonempty Q] (op : Q → Q → Q) :
    IsQuasigroup op ∧ IsMedial op ↔ HasMedialAffineRepresentation op := by
  constructor
  · intro h
    let a := Classical.choice (inferInstance : Nonempty Q)
    exact h.1.medial_affine_representation_of_base h.2 a a
  · rintro ⟨G, h⟩
    letI : AddCommGroup Q := G
    obtain ⟨S, T, c, hST, heq⟩ := h
    have heq' : op = affine_product S T c := funext (fun x => funext (heq x))
    rw [heq']
    exact ⟨affine_product_quasigroup S T c, (affine_product_medial_iff S T c).mpr hST⟩

end MathLibrary.UniversalAlgebra
