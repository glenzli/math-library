import MathLibrary.UniversalAlgebra.AffineQuasigroupHom
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Sublattice

/-!
# The congruence lattice of an affine quasigroup

Congruences preserve all three quasigroup operations. Recovering addition and
negation with fixed parameters gives the zero-class subgroup, which is stable
under both coefficients and their inverses. Conversely the difference relation
of every such subgroup is a congruence.
-/

namespace MathLibrary.UniversalAlgebra

universe u
variable {A : Type u} [AddCommGroup A]

/-- Math Workspace anchor: h-41a80ffaeb8ba936 使用原拟群运算及固定参数恢复群加法。 -/
theorem affine_recover_add (S T : A ≃+ A) (c a b : A)
    (h : affine_product S T c a b = 0) (x y : A) :
    affine_product S T c (affine_right_div S T c x b)
      (affine_left_div S T c a y) = x + y := by
  simp only [affine_product, affine_right_div, affine_left_div, AddEquiv.apply_symm_apply]
  have he : S a + T b + c = 0 := h
  calc
    x - T b - c + (y - S a - c) + c = x + y - (S a + T b + c) := by abel
    _ = x + y := by rw [he, sub_zero]

/-- Math Workspace anchor: h-41a80ffaeb8ba936 使用原拟群运算及固定参数恢复负元。 -/
theorem affine_recover_neg (S T : A ≃+ A) (c a b : A)
    (h : affine_product S T c a b = 0) (x : A) :
    affine_product S T c a
      (affine_left_div S T c (affine_right_div S T c x b) 0) = -x := by
  have hh := affine_recover_add S T c a b h x
    (affine_product S T c a (affine_left_div S T c (affine_right_div S T c x b) 0))
  rw [affine_left_div_product, affine_product_left_div] at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

/-- Compatibility means preservation by multiplication and both division
operations, not only by the binary product. -/
def AffineCompatible (S T : A ≃+ A) (c : A) (r : Setoid A) : Prop :=
  (∀ {x x' y y'}, r.r x x' → r.r y y' →
    r.r (affine_product S T c x y) (affine_product S T c x' y')) ∧
  (∀ {x x' y y'}, r.r x x' → r.r y y' →
    r.r (affine_left_div S T c x y) (affine_left_div S T c x' y')) ∧
  (∀ {x x' y y'}, r.r x x' → r.r y y' →
    r.r (affine_right_div S T c x y) (affine_right_div S T c x' y'))

def AffineCongruence (S T : A ≃+ A) (c : A) :=
  {r : Setoid A // AffineCompatible S T c r}

instance affine_congruence_order (S T : A ≃+ A) (c : A) :
    PartialOrder (AffineCongruence S T c) :=
  inferInstanceAs (PartialOrder {r : Setoid A // AffineCompatible S T c r})

namespace AffineCongruence

variable {S T : A ≃+ A} {c : A} (C : AffineCongruence S T c)

private theorem exists_zero_parameters : ∃ a b, affine_product S T c a b = 0 :=
  ⟨0, affine_left_div S T c 0 0, affine_product_left_div S T c 0 0⟩

theorem rel_add {x x' y y' : A} (hx : C.val.r x x') (hy : C.val.r y y') :
    C.val.r (x + y) (x' + y') := by
  obtain ⟨a, b, hab⟩ := exists_zero_parameters (S := S) (T := T) (c := c)
  have hh := C.property.1 (C.property.2.2 hx (C.val.refl b))
    (C.property.2.1 (C.val.refl a) hy)
  rw [affine_recover_add S T c a b hab, affine_recover_add S T c a b hab] at hh
  exact hh

theorem rel_neg {x y : A} (hxy : C.val.r x y) : C.val.r (-x) (-y) := by
  obtain ⟨a, b, hab⟩ := exists_zero_parameters (S := S) (T := T) (c := c)
  have hh := C.property.1 (C.val.refl a)
    (C.property.2.1 (C.property.2.2 hxy (C.val.refl b)) (C.val.refl 0))
  rw [affine_recover_neg S T c a b hab, affine_recover_neg S T c a b hab] at hh
  exact hh

/-- Math Workspace anchor: h-41a80ffaeb8ba936 由同余的零类构造真实 AddSubgroup。 -/
def zero_class : AddSubgroup A where
  carrier := {x | C.val.r x 0}
  zero_mem' := C.val.refl 0
  add_mem' hx hy := by simpa only [add_zero] using C.rel_add hx hy
  neg_mem' hx := by simpa only [neg_zero] using C.rel_neg hx

/-- Math Workspace anchor: h-41a80ffaeb8ba936 同余恰由两元素之差是否属于零类判定。 -/
theorem rel_iff_sub_mem (x y : A) : C.val.r x y ↔ x - y ∈ C.zero_class := by
  change C.val.r x y ↔ C.val.r (x - y) 0
  constructor
  · intro hxy
    simpa only [sub_eq_add_neg, add_neg_cancel] using C.rel_add hxy (C.val.refl (-y))
  · intro hxy
    simpa only [sub_add_cancel, zero_add] using C.rel_add hxy (C.val.refl y)

theorem zero_class_S {x : A} (hx : x ∈ C.zero_class) : S x ∈ C.zero_class := by
  have hh := C.property.1 hx (C.val.refl 0)
  change C.val.r (affine_product S T c x 0) (affine_product S T c 0 0) at hh
  simp only [affine_product, map_zero, add_zero, zero_add] at hh
  have hh' := (C.rel_iff_sub_mem _ _).mp hh
  simpa only [add_sub_cancel_right] using hh'

theorem zero_class_T {x : A} (hx : x ∈ C.zero_class) : T x ∈ C.zero_class := by
  have hh := C.property.1 (C.val.refl 0) hx
  change C.val.r (affine_product S T c 0 x) (affine_product S T c 0 0) at hh
  simp only [affine_product, map_zero, zero_add] at hh
  have hh' := (C.rel_iff_sub_mem _ _).mp hh
  simpa only [add_sub_cancel_right] using hh'

theorem zero_class_S_symm {x : A} (hx : x ∈ C.zero_class) : S.symm x ∈ C.zero_class := by
  have hh := C.property.2.2 (C.rel_add hx (C.val.refl c)) (C.val.refl 0)
  change C.val.r (affine_right_div S T c (x + c) 0) (affine_right_div S T c (0 + c) 0) at hh
  simpa [affine_right_div] using hh

theorem zero_class_T_symm {x : A} (hx : x ∈ C.zero_class) : T.symm x ∈ C.zero_class := by
  have hh := C.property.2.1 (C.val.refl 0) (C.rel_add hx (C.val.refl c))
  change C.val.r (affine_left_div S T c 0 (x + c)) (affine_left_div S T c 0 (0 + c)) at hh
  simpa [affine_left_div] using hh

end AffineCongruence

/-- Math Workspace anchor: h-41a80ffaeb8ba936 像子群相等恰为正逆自同构双向稳定。 -/
theorem map_eq_iff_stable (U : A ≃+ A) (N : AddSubgroup A) :
    N.map U.toAddMonoidHom = N ↔
      (∀ x ∈ N, U x ∈ N) ∧ (∀ x ∈ N, U.symm x ∈ N) := by
  constructor
  · intro h
    constructor
    · intro x hx
      rw [← h]
      exact ⟨x, hx, rfl⟩
    · intro x hx
      have hx' : x ∈ N.map U.toAddMonoidHom := h.symm ▸ hx
      obtain ⟨a, ha, he⟩ := hx'
      change U a = x at he
      rw [← he, U.symm_apply_apply]
      exact ha
  · rintro ⟨h, h'⟩
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact h a ha
    · intro hx
      exact ⟨U.symm x, h' x hx, U.apply_symm_apply x⟩

/-- Math Workspace anchor: h-41a80ffaeb8ba936 两个像不变的子群构成实际子群格的子格。 -/
def invariant_subgroups (S T : A ≃+ A) : Sublattice (AddSubgroup A) where
  carrier := {N | N.map S.toAddMonoidHom = N ∧ N.map T.toAddMonoidHom = N}
  supClosed' := by
    intro N hN M hM
    exact ⟨by rw [AddSubgroup.map_sup, hN.1, hM.1],
      by rw [AddSubgroup.map_sup, hN.2, hM.2]⟩
  infClosed' := by
    intro N hN M hM
    exact ⟨by rw [AddSubgroup.map_inf _ _ _ S.injective, hN.1, hM.1],
      by rw [AddSubgroup.map_inf _ _ _ T.injective, hN.2, hM.2]⟩

namespace AffineCongruence
variable {S T : A ≃+ A} {c : A}

/-- Math Workspace anchor: h-41a80ffaeb8ba936 从拟群同余构造共同不变子群。 -/
def to_invariant_subgroup (C : AffineCongruence S T c) : invariant_subgroups S T :=
  ⟨C.zero_class,
    (map_eq_iff_stable S _).mpr ⟨fun _ hx => C.zero_class_S hx, fun _ hx => C.zero_class_S_symm hx⟩,
    (map_eq_iff_stable T _).mpr ⟨fun _ hx => C.zero_class_T hx, fun _ hx => C.zero_class_T_symm hx⟩⟩

/-- Math Workspace anchor: h-41a80ffaeb8ba936 从共同不变子群构造保持全部三种运算的同余。 -/
def of_invariant_subgroup (c : A) (N : invariant_subgroups S T) :
    AffineCongruence S T c := by
  let r : Setoid A :=
    { r := fun x y => x - y ∈ N.val
      iseqv := {
        refl := fun x => by simpa only [sub_self] using N.val.zero_mem
        symm := fun {x y} h => by
          rw [← neg_sub]
          exact N.val.neg_mem h
        trans := fun {x y z} h k => by
          rw [← sub_add_sub_cancel x y z]
          exact N.val.add_mem h k } }
  have hS := (map_eq_iff_stable S N.val).mp N.property.1
  have hT := (map_eq_iff_stable T N.val).mp N.property.2
  refine ⟨r, ?_, ?_, ?_⟩
  · intro x x' y y' hx hy
    change affine_product S T c x y - affine_product S T c x' y' ∈ N.val
    rw [show affine_product S T c x y - affine_product S T c x' y' =
      S (x - x') + T (y - y') by simp only [affine_product, map_sub]; abel]
    exact N.val.add_mem (hS.1 _ hx) (hT.1 _ hy)
  · intro x x' y y' hx hy
    change affine_left_div S T c x y - affine_left_div S T c x' y' ∈ N.val
    rw [show affine_left_div S T c x y - affine_left_div S T c x' y' =
      T.symm ((y - y') - S (x - x')) by simp only [affine_left_div, map_sub]; abel]
    exact hT.2 _ (N.val.sub_mem hy (hS.1 _ hx))
  · intro x x' y y' hx hy
    change affine_right_div S T c x y - affine_right_div S T c x' y' ∈ N.val
    rw [show affine_right_div S T c x y - affine_right_div S T c x' y' =
      S.symm ((x - x') - T (y - y')) by simp only [affine_right_div, map_sub]; abel]
    exact hS.2 _ (N.val.sub_mem hx (hT.1 _ hy))

/-- Math Workspace anchor: h-41a80ffaeb8ba936 从子群构造的同余是明确的差关系。 -/
theorem of_invariant_subgroup_rel (c : A) (N : invariant_subgroups S T) (x y : A) :
    (of_invariant_subgroup c N).val.r x y ↔ x - y ∈ N.val := Iff.rfl

theorem to_of_invariant_subgroup (c : A) (N : invariant_subgroups S T) :
    (of_invariant_subgroup c N).to_invariant_subgroup = N := by
  apply Subtype.ext
  ext x
  change (of_invariant_subgroup c N).val.r x 0 ↔ x ∈ N.val
  rw [of_invariant_subgroup_rel, sub_zero]

theorem of_to_invariant_subgroup (C : AffineCongruence S T c) :
    of_invariant_subgroup c C.to_invariant_subgroup = C := by
  apply Subtype.ext
  ext x y
  exact (C.rel_iff_sub_mem x y).symm

/-- Math Workspace anchor: h-41a80ffaeb8ba936 零类与差关系给真正包含序同构。 -/
def invariant_subgroup_order_iso (S T : A ≃+ A) (c : A) :
    AffineCongruence S T c ≃o invariant_subgroups S T where
  toFun := to_invariant_subgroup
  invFun := of_invariant_subgroup c
  left_inv := of_to_invariant_subgroup
  right_inv := to_of_invariant_subgroup c
  map_rel_iff' := by
    intro C D
    change C.zero_class ≤ D.zero_class ↔ C.val ≤ D.val
    constructor
    · intro h x y hxy
      exact (D.rel_iff_sub_mem x y).mpr (h ((C.rel_iff_sub_mem x y).mp hxy))
    · intro h x hx
      exact h hx

/-- Math Workspace anchor: h-41a80ffaeb8ba936 从子群格经序同构取得实际同余格。 -/
instance congruence_lattice (S T : A ≃+ A) (c : A) :
    Lattice (AffineCongruence S T c) :=
  let e := invariant_subgroup_order_iso S T c
  { sup := fun C D => e.symm (e C ⊔ e D)
    inf := fun C D => e.symm (e C ⊓ e D)
    le_sup_left := fun C D => e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact le_sup_left)
    le_sup_right := fun C D => e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact le_sup_right)
    sup_le := fun C D E h k => e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact sup_le (e.monotone h) (e.monotone k))
    inf_le_left := fun C D => e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact inf_le_left)
    inf_le_right := fun C D => e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact inf_le_right)
    le_inf := fun C D E h k => e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact le_inf (e.monotone h) (e.monotone k))
    toPartialOrder := affine_congruence_order S T c }

/-- Math Workspace anchor: h-41a80ffaeb8ba936 交对应两子群交。 -/
theorem zero_class_inf (C D : AffineCongruence S T c) :
    (C ⊓ D).zero_class = C.zero_class ⊓ D.zero_class :=
  congrArg Subtype.val ((invariant_subgroup_order_iso S T c).map_inf C D)

/-- Math Workspace anchor: h-41a80ffaeb8ba936 并对应两子群和。 -/
theorem zero_class_sup (C D : AffineCongruence S T c) :
    (C ⊔ D).zero_class = C.zero_class ⊔ D.zero_class :=
  congrArg Subtype.val ((invariant_subgroup_order_iso S T c).map_sup C D)

theorem inf_rel_iff (C D : AffineCongruence S T c) (x y : A) :
    (C ⊓ D).val.r x y ↔ C.val.r x y ∧ D.val.r x y := by
  rw [(C ⊓ D).rel_iff_sub_mem, zero_class_inf]
  exact and_congr (C.rel_iff_sub_mem x y).symm (D.rel_iff_sub_mem x y).symm

/-- Math Workspace anchor: h-41a80ffaeb8ba936 同余并的差分属于子群和的逐点条件。 -/
theorem sup_rel_iff (C D : AffineCongruence S T c) (x y : A) :
    (C ⊔ D).val.r x y ↔
      ∃ a ∈ C.zero_class, ∃ b ∈ D.zero_class, a + b = x - y := by
  rw [(C ⊔ D).rel_iff_sub_mem, zero_class_sup, AddSubgroup.mem_sup]

/-- The congruence lattice is independent of the affine constant. -/
def change_constant_order_iso (S T : A ≃+ A) (c c' : A) :
    AffineCongruence S T c ≃o AffineCongruence S T c' :=
  (invariant_subgroup_order_iso S T c).trans (invariant_subgroup_order_iso S T c').symm

/-- Math Workspace anchor: h-41a80ffaeb8ba936 更换仿射常量不改变对应的同余关系。 -/
theorem change_constant_rel (S T : A ≃+ A) (c c' : A)
    (C : AffineCongruence S T c) (x y : A) :
    (change_constant_order_iso S T c c' C).val.r x y ↔ C.val.r x y :=
  (C.rel_iff_sub_mem x y).symm

end AffineCongruence
end MathLibrary.UniversalAlgebra
