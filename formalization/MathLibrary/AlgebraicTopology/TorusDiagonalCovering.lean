import Mathlib.SetTheory.Cardinal.Finite
import MathLibrary.AlgebraicTopology.CirclePowerCovering
import MathLibrary.AlgebraicTopology.CoveringFundamentalGroup

namespace MathLibrary.AlgebraicTopology

open Set unitInterval

noncomputable section

private def product_univ_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (U : Set A) : ↥(U ×ˢ (univ : Set B)) ≃ₜ U × B :=
  (Homeomorph.Set.prod U univ).trans (Homeomorph.prodCongr (.refl U) (Homeomorph.Set.univ B))

/-- Taking the product with an identity map preserves the sheets of an evenly covered point. -/
private theorem evenly_covered_prod_id {E X Y F : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F] {f : E → X} {x : X}
    (h : IsEvenlyCovered f x F) (y : Y) :
    IsEvenlyCovered (fun z : E × Y => (f z.1, z.2)) (x, y) F := by
  obtain ⟨hF, U, hx, hU, hpre, H, hH⟩ := h
  let reorder : (U × F) × Y ≃ₜ (U × Y) × F :=
    (Homeomorph.prodAssoc U F Y).trans
      ((Homeomorph.prodCongr (.refl U) (Homeomorph.prodComm F Y)).trans
        (Homeomorph.prodAssoc U Y F).symm)
  let trivialize : ↥((fun z : E × Y => (f z.1, z.2)) ⁻¹' (U ×ˢ univ)) ≃ₜ
      ↥(U ×ˢ (univ : Set Y)) × F :=
    (product_univ_homeomorph (f ⁻¹' U)).trans
      ((Homeomorph.prodCongr H (.refl Y)).trans
        (reorder.trans (Homeomorph.prodCongr (product_univ_homeomorph U).symm (.refl F))))
  refine ⟨hF, U ×ˢ univ, ⟨hx, mem_univ y⟩, hU.prod isOpen_univ, hpre.prod isOpen_univ,
    trivialize, ?_⟩
  intro e
  exact Prod.ext (hH ⟨e.1.1, e.2.1⟩) rfl

/-- Changing the second coordinate by multiplication by the first is a homeomorphism. -/
private def torus_shear : Circle × Circle ≃ₜ Circle × Circle where
  toFun z := (z.1, z.1 * z.2)
  invFun z := (z.1, z.2 / z.1)
  left_inv z := Prod.ext rfl (by simp)
  right_inv z := Prod.ext rfl (by simp [div_eq_mul_inv])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The torus map in Exercise 3.2, given by `(z, w) ↦ (z², zw)`. -/
def torus_diagonal_cover : C(Circle × Circle, Circle × Circle) :=
  ⟨fun z => (z.1 ^ 2, z.1 * z.2), by fun_prop⟩

private theorem torus_diagonal_evenly_covered (z : Circle × Circle) :
    IsEvenlyCovered torus_diagonal_cover z ↥((fun w : Circle => w ^ 2) ⁻¹' {z.1}) :=
  (evenly_covered_prod_id (circle_power_cover 2 z.1) z.2).comp_homeomorph torus_shear

/-- The torus map is locally the square cover with an unchanged second target coordinate. -/
theorem torus_diagonal_is_covering_map : IsCoveringMap torus_diagonal_cover :=
  fun z => (torus_diagonal_evenly_covered z).to_isEvenlyCovered_preimage

/-- The cover is surjective, with second-coordinate inverse `v / z` over a chosen square root. -/
theorem torus_diagonal_cover_surjective : Function.Surjective torus_diagonal_cover := by
  intro z
  obtain ⟨a, ha⟩ := (Circle.isQuotientCoveringMap_npow 2).surjective z.1
  refine ⟨(a, z.2 / a), Prod.ext ha ?_⟩
  change a * (z.2 / a) = z.2
  simp [div_eq_mul_inv]

/-- Each point of the torus has exactly two preimages. -/
theorem torus_diagonal_fibre_card (z : Circle × Circle) :
    Nat.card ↥(torus_diagonal_cover ⁻¹' {z}) = 2 := by
  let approach : Path (1 : Circle) z.1 :=
    ((Path.segment 0 (Complex.arg z.1)).map Circle.exp.continuous).cast
      Circle.exp_zero.symm (Circle.exp_arg z.1).symm
  let transport := Equiv.ofBijective ((circle_power_cover 2).monodromy (.mk approach))
    ((circle_power_cover 2).monodromy_bijective (.mk approach))
  let labels := (circle_power_fibre_equiv 2).trans
    (transport.trans (torus_diagonal_evenly_covered z).fiberHomeomorph.toEquiv)
  exact (Nat.card_congr labels.symm).trans (Nat.card_zmod 2)

private theorem torus_diagonal_basepoint :
    torus_diagonal_cover ((1 : Circle), (1 : Circle)) = (1, 1) := by
  simp [torus_diagonal_cover]

/-- The actual fundamental group homomorphism of the torus cover. -/
def torus_diagonal_induced :
    (FundamentalGroup (Circle × Circle) ((1 : Circle), 1))ᵐᵒᵖ →*
      (FundamentalGroup (Circle × Circle) ((1 : Circle), 1))ᵐᵒᵖ :=
  (FundamentalGroup.mapOfEq torus_diagonal_cover torus_diagonal_basepoint).op

/-- The cover identifies the source fundamental group with its image subgroup. -/
theorem torus_diagonal_induced_injective : Function.Injective torus_diagonal_induced := by
  intro a b h
  apply MulOpposite.unop_injective
  apply covering_fundamental_group_injective torus_diagonal_is_covering_map ((1 : Circle), 1)
  have h' := congrArg MulOpposite.unop h
  change FundamentalGroup.mapOfEq torus_diagonal_cover torus_diagonal_basepoint a.unop =
    FundamentalGroup.mapOfEq torus_diagonal_cover torus_diagonal_basepoint b.unop at h'
  exact (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk
    torus_diagonal_basepoint)).conj.injective h'

/-- The two integer coordinates of a torus loop, with counterclockwise degrees as in Chapter 3. -/
def torus_counterclockwise_coordinates :
    (FundamentalGroup (Circle × Circle) ((1 : Circle), 1))ᵐᵒᵖ ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  torus_fundamental_group.trans
    (MulEquiv.prodCongr (MulEquiv.inv (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ)))

/-- A torus loop of given coordinate degrees, using the standard circle loops. -/
def torus_standard_loop (a b : ℤ) : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
  (circle_standard_loop a).prod (circle_standard_loop b)

theorem torus_standard_loop_coordinates (a b : ℤ) :
    torus_counterclockwise_coordinates (based_loop_class (torus_standard_loop a b)) =
      (Multiplicative.ofAdd a, Multiplicative.ofAdd b) := by
  let productIso := fundamental_group_product (1 : Circle) (1 : Circle)
  have h_coordinates : productIso (based_loop_class (torus_standard_loop a b)) =
      (based_loop_class (circle_standard_loop a), based_loop_class (circle_standard_loop b)) := by
    dsimp only [productIso, torus_standard_loop]
    rw [← fundamental_group_product_symm_path, MulEquiv.apply_symm_apply]
  change (MulEquiv.prodCongr (MulEquiv.inv (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ)))
    (MulEquiv.prodCongr circle_fundamental_group circle_fundamental_group
      (productIso (based_loop_class (torus_standard_loop a b)))) = _
  rw [h_coordinates]
  exact Prod.ext (congrArg Multiplicative.ofAdd (circle_standard_loop_degree a))
    (congrArg Multiplicative.ofAdd (circle_standard_loop_degree b))

theorem torus_diagonal_induced_standard (a b : ℤ) :
    torus_diagonal_induced (based_loop_class (torus_standard_loop a b)) =
      based_loop_class (torus_standard_loop (2 * a) (a + b)) := by
  have projected : ((torus_standard_loop a b).map torus_diagonal_cover.continuous).cast
      torus_diagonal_basepoint.symm torus_diagonal_basepoint.symm =
      torus_standard_loop (2 * a) (a + b) := by
    apply Path.ext
    funext t
    apply Prod.ext
    · change (circle_standard_loop a t) ^ 2 = circle_standard_loop (2 * a) t
      simp only [circle_standard_loop_apply, ← Circle.exp_natCast_mul, Int.cast_mul, Int.cast_ofNat]
      congr 1
      push_cast
      ring
    · change circle_standard_loop a t * circle_standard_loop b t = circle_standard_loop (a + b) t
      simp only [circle_standard_loop_apply, ← Circle.exp_add, Int.cast_add]
      congr 1
      ring
  change MulOpposite.op (FundamentalGroup.mapOfEq torus_diagonal_cover torus_diagonal_basepoint
    (FundamentalGroup.fromPath (.mk (torus_standard_loop a b)))) = _
  rw [FundamentalGroup.mapOfEq_apply, projected]
  rfl

/-- The induced homomorphism expressed in the two integer coordinates. -/
def torus_diagonal_integer_map :
    Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ :=
  torus_counterclockwise_coordinates.toMonoidHom.comp
    (torus_diagonal_induced.comp torus_counterclockwise_coordinates.symm.toMonoidHom)

theorem torus_diagonal_integer_map_apply (a b : ℤ) :
    torus_diagonal_integer_map (Multiplicative.ofAdd a, Multiplicative.ofAdd b) =
      (Multiplicative.ofAdd (2 * a), Multiplicative.ofAdd (a + b)) := by
  simp only [torus_diagonal_integer_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← torus_standard_loop_coordinates a b, MulEquiv.symm_apply_apply,
    torus_diagonal_induced_standard, torus_standard_loop_coordinates]

/-- Math Workspace anchor: h-2e5f2be0ab0b24b1. The image subgroup is `2ℤ × ℤ`. -/
theorem torus_diagonal_integer_range_iff (a b : ℤ) :
    (Multiplicative.ofAdd a, Multiplicative.ofAdd b) ∈ torus_diagonal_integer_map.range ↔
      (2 : ℤ) ∣ a := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    rw [show (x, y) = (Multiplicative.ofAdd x.toAdd, Multiplicative.ofAdd y.toAdd) from rfl,
      torus_diagonal_integer_map_apply] at h
    exact ⟨x.toAdd, (congrArg (fun v => v.1.toAdd) h).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(Multiplicative.ofAdd k, Multiplicative.ofAdd (b - k)), ?_⟩
    rw [torus_diagonal_integer_map_apply]
    congr 2
    omega

/-- The image is generated by the two vectors obtained from the coordinate loops. -/
theorem torus_diagonal_integer_range_generators :
    torus_diagonal_integer_map.range = Subgroup.closure
      ({(Multiplicative.ofAdd 2, Multiplicative.ofAdd 1),
        (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)} : Set (Multiplicative ℤ × Multiplicative ℤ)) := by
  let first := (Multiplicative.ofAdd (2 : ℤ), Multiplicative.ofAdd (1 : ℤ))
  let second := (Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ))
  let generators := ({first, second} : Set (Multiplicative ℤ × Multiplicative ℤ))
  change _ = Subgroup.closure generators
  apply le_antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    have h_first : first ∈ Subgroup.closure generators :=
      Subgroup.subset_closure (by simp [generators])
    have h_second : second ∈ Subgroup.closure generators :=
      Subgroup.subset_closure (by simp [generators])
    have h := (Subgroup.closure generators).mul_mem
      ((Subgroup.closure generators).zpow_mem h_first a.toAdd)
      ((Subgroup.closure generators).zpow_mem h_second b.toAdd)
    change (Multiplicative.ofAdd (a.toAdd * 2 + b.toAdd * 0),
      Multiplicative.ofAdd (a.toAdd * 1 + b.toAdd * 1)) ∈ _ at h
    change torus_diagonal_integer_map (Multiplicative.ofAdd a.toAdd, Multiplicative.ofAdd b.toAdd) ∈ _
    rw [torus_diagonal_integer_map_apply]
    simpa only [mul_comm a.toAdd 2, mul_zero, add_zero, mul_one] using h
  · apply (Subgroup.closure_le torus_diagonal_integer_map.range).mpr
    intro z hz
    rcases (show z = first ∨ z = second from by simpa [generators] using hz) with rfl | rfl
    · exact (torus_diagonal_integer_range_iff 2 1).mpr dvd_rfl
    · exact (torus_diagonal_integer_range_iff 0 1).mpr (dvd_zero 2)

end

end MathLibrary.AlgebraicTopology
