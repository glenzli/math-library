import Mathlib.ModelTheory.Substructures
import Mathlib.Data.Fintype.EquivFin

/-! Near-unanimity operations and finite subproduct interpolation.
The common term and actual substructures use Mathlib first-order syntax,
semantics and substructure closure (the function-symbol part is the algebra). -/

namespace MathLibrary.UniversalAlgebra

universe u v w z

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 IsNearUnanimity. -/
def IsNearUnanimity {B : Type u} {k : ℕ} (p : (Fin (k+1) → B) → B) : Prop :=
  ∀ x y : B, ∀ j : Fin (k+1), p (fun i => if i = j then y else x) = x

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 near_unanimity_almost_equal. -/
theorem near_unanimity_almost_equal {B : Type u} {k : ℕ}
    {p : (Fin (k+1) → B) → B} (hp : IsNearUnanimity p)
    (x : B) (r : Fin (k+1) → B) (j : Fin (k+1))
    (h : ∀ i ≠ j, r i = x) : p r = x := by
  have heq : r = fun i => if i = j then r j else x := by
    funext i
    by_cases hi : i = j
    · simp [hi]
    · simp [hi, h i hi]
  rw [heq]
  exact hp x (r j) j

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 near_unanimity_constant. -/
theorem near_unanimity_constant {B : Type u} {k : ℕ}
    {p : (Fin (k+1) → B) → B} (hp : IsNearUnanimity p) (x : B) :
    p (fun _ => x) = x :=
  near_unanimity_almost_equal hp x _ 0 (fun _ _ => rfl)

variable {I : Type w} {A : I → Type z}

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 HasCoordinateMatch. -/
def HasCoordinateMatch (R : Set (∀ i, A i)) (a : ∀ i, A i) (D : Finset I) : Prop :=
  ∃ r ∈ R, ∀ i ∈ D, r i = a i

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 coordinate_restriction. -/
def coordinate_restriction (D : Finset I) (x : ∀ i, A i) : ∀ i : ↥D, A i.val :=
  fun i => x i.val

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 has_coordinate_match_iff_projection_image. -/
theorem has_coordinate_match_iff_projection_image (R : Set (∀ i, A i))
    (a : ∀ i, A i) (D : Finset I) :
    HasCoordinateMatch R a D ↔ coordinate_restriction D a ∈ coordinate_restriction D '' R := by
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,funext fun i => h i.val i.property⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,fun i hi => congrFun h ⟨i,hi⟩⟩

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 CoordinateClosed. -/
def CoordinateClosed {k : ℕ} (p : ∀ i, (Fin (k+1) → A i) → A i)
    (R : Set (∀ i, A i)) : Prop :=
  ∀ r : Fin (k+1) → (∀ i, A i), (∀ j, r j ∈ R) →
    (fun i => p i (fun j => r j i)) ∈ R

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 near_unanimity_match_finset. -/
theorem near_unanimity_match_finset {k : ℕ} (p : ∀ i, (Fin (k+1) → A i) → A i)
    (hp : ∀ i, IsNearUnanimity (p i)) (R : Set (∀ i, A i))
    (hR : CoordinateClosed p R) (a : ∀ i, A i)
    (hlocal : ∀ D : Finset I, D.card ≤ k → HasCoordinateMatch R a D) (D : Finset I) :
    HasCoordinateMatch R a D := by
  classical
  refine Finset.strongInductionOn D ?_
  intro D ih
  by_cases hD : D.card ≤ k
  · exact hlocal D hD
  · obtain ⟨J,hJD,hcard⟩ := Finset.exists_subset_card_eq (s := D) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hD))
    let e : Fin (k+1) ≃ ↥J :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hcard)).symm
    have hmatches (j : Fin (k+1)) :
        HasCoordinateMatch R a (D.erase ((e j).val)) :=
      ih _ (Finset.erase_ssubset (hJD (e j).property))
    choose r hr hmatch using hmatches
    refine ⟨(fun i => p i (fun j => r j i)), hR r hr, ?_⟩
    intro i hi
    by_cases hiJ : i ∈ J
    · obtain ⟨j,hj⟩ := e.surjective ⟨i,hiJ⟩
      apply near_unanimity_almost_equal (hp i) (a i) _ j
      intro l hl
      apply hmatch l i
      refine Finset.mem_erase.mpr ⟨?_,hi⟩
      intro heq
      apply hl
      apply e.injective
      exact Subtype.ext (heq.symm.trans (congrArg Subtype.val hj).symm)
    · apply near_unanimity_almost_equal (hp i) (a i) _ 0
      intro l _
      apply hmatch l i
      refine Finset.mem_erase.mpr ⟨?_,hi⟩
      intro heq
      exact hiJ (heq.symm ▸ (e l).property)

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 near_unanimity_subproduct_membership. -/
theorem near_unanimity_subproduct_membership [Fintype I] {k : ℕ}
    (p : ∀ i, (Fin (k+1) → A i) → A i) (hp : ∀ i, IsNearUnanimity (p i))
    (R : Set (∀ i, A i)) (hR : CoordinateClosed p R) (a : ∀ i, A i) :
    a ∈ R ↔ ∀ D : Finset I, D.card ≤ k → HasCoordinateMatch R a D := by
  constructor
  · intro ha D _
    exact ⟨a,ha,fun _ _ => rfl⟩
  · intro h
    obtain ⟨r,hr,heq⟩ := near_unanimity_match_finset p hp R hR a h Finset.univ
    have hra : r = a := funext fun i => heq i (Finset.mem_univ _)
    simpa [hra] using hr

open FirstOrder
variable (L : Language.{u,v}) (A) [∀ i, L.Structure (A i)]

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 coordinate_structure. -/
@[reducible] def coordinate_structure : L.Structure (∀ i, A i) where
  funMap f x i := Language.Structure.funMap f (fun j => x j i)
  RelMap r x := ∀ i, Language.Structure.RelMap r (fun j => x j i)

attribute [local instance] coordinate_structure

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 coordinate_term_realize. -/
theorem coordinate_term_realize {V : Type*} (t : L.Term V) (x : V → (∀ i, A i)) (i : I) :
    (t.realize x) i = t.realize (fun j => x j i) := by
  induction t with
  | var j => rfl
  | func f ts ih =>
    simp only [Language.Term.realize_func]
    change Language.Structure.funMap f (fun j => (ts j).realize x i) = _
    rw [show (fun j => (ts j).realize x i) =
        (fun j => (ts j).realize (fun k => x k i)) from funext ih]

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 substructure_coordinate_term_closed. -/
theorem substructure_coordinate_term_closed {k : ℕ} (t : L.Term (Fin (k+1)))
    (R : L.Substructure (∀ i, A i)) :
    CoordinateClosed (fun _ x => t.realize x) (R : Set (∀ i, A i)) := by
  intro r hr
  have ht : t.realize r ∈ R := t.realize_mem r hr
  have heq : t.realize r = fun i => t.realize (fun j => r j i) :=
    funext fun i => coordinate_term_realize (L := L) A t r i
  rw [heq] at ht
  exact ht

/-- Math Workspace anchor: h-9b3a799cb16f0ef8 common_near_unanimity_substructure_membership. -/
theorem common_near_unanimity_substructure_membership [Fintype I] {k : ℕ}
    (t : L.Term (Fin (k+1))) (ht : ∀ i, IsNearUnanimity (fun x : Fin (k+1) → A i => t.realize x))
    (R : L.Substructure (∀ i, A i)) (a : ∀ i, A i) :
    a ∈ R ↔ ∀ D : Finset I, D.card ≤ k → HasCoordinateMatch (R : Set (∀ i, A i)) a D :=
  near_unanimity_subproduct_membership (fun _ x => t.realize x) ht (R : Set (∀ i, A i))
    (substructure_coordinate_term_closed (L := L) A t R) a


section RowInterpolation

variable {L : Language.{u,v}} {B : Type z} [L.Structure B]

/-- Math Workspace anchor: h-a3c8cc3677f50d31 term_evaluation_substructure. -/
def term_evaluation_substructure {m : ℕ} (rows : I → Fin (m+1) → B) :
    @Language.Substructure L (I → B) (coordinate_structure (L := L) (fun _ : I => B)) where
  carrier := {y | ∃ t : L.Term (Fin (m+1)), y = fun i => t.realize (rows i)}
  fun_mem f x hx := by
    classical
    choose t ht using hx
    refine ⟨Language.func f t, ?_⟩
    funext i
    change Language.Structure.funMap f (fun j => x j i) = (Language.func f t).realize (rows i)
    rw [Language.Term.realize_func]
    congr 1
    funext j
    exact congrFun (ht j) i

/-- Math Workspace anchor: h-a3c8cc3677f50d31 evaluation_projection_mem. -/
theorem evaluation_projection_mem {m : ℕ} (rows : I → Fin (m+1) → B) (j : Fin (m+1)) :
    (fun i => rows i j) ∈ term_evaluation_substructure (L := L) rows :=
  ⟨Language.Term.var j, rfl⟩

/-- Math Workspace anchor: h-a3c8cc3677f50d31 evaluation_substructure_eq_generated. -/
theorem evaluation_substructure_eq_generated {m : ℕ} (rows : I → Fin (m+1) → B) :
    letI : L.Structure (I → B) := coordinate_structure (L := L) (fun _ : I => B)
    term_evaluation_substructure (L := L) rows =
      Language.Substructure.closure L (Set.range fun j : Fin (m+1) => fun i => rows i j) := by
  letI : L.Structure (I → B) := coordinate_structure (L := L) (fun _ : I => B)
  apply le_antisymm
  · intro y hy
    obtain ⟨t,rfl⟩ := hy
    let R := Language.Substructure.closure L (Set.range fun j : Fin (m+1) => fun i => rows i j)
    have hR (j : Fin (m+1)) : (fun i => rows i j) ∈ R :=
      Language.Substructure.subset_closure ⟨j,rfl⟩
    have ht : t.realize (fun j i => rows i j) ∈ R := t.realize_mem _ hR
    have heq : t.realize (fun j i => rows i j) = fun i => t.realize (rows i) :=
      funext fun i => coordinate_term_realize (L := L) (fun _ => B) t (fun j i => rows i j) i
    rw [heq] at ht
    exact ht
  · apply Language.Substructure.closure_le.mpr
    rintro _ ⟨j,rfl⟩
    exact evaluation_projection_mem (L := L) rows j

/-- Math Workspace anchor: h-a3c8cc3677f50d31 near_unanimity_finite_row_interpolation. -/
theorem near_unanimity_finite_row_interpolation [Fintype I] {k m : ℕ}
    (p : L.Term (Fin (k+1))) (hp : IsNearUnanimity (fun x : Fin (k+1) → B => p.realize x))
    (rows : I → Fin (m+1) → B) (f : I → B) :
    (∃ t : L.Term (Fin (m+1)), ∀ i, t.realize (rows i) = f i) ↔
      ∀ D : Finset I, D.card ≤ k →
        ∃ t : L.Term (Fin (m+1)), ∀ i ∈ D, t.realize (rows i) = f i := by
  constructor
  · rintro ⟨t,ht⟩ D hD
    exact ⟨t,fun i _ => ht i⟩
  · intro h
    let R := term_evaluation_substructure (L := L) rows
    have hmem : f ∈ R := (common_near_unanimity_substructure_membership (L := L)
      (fun _ : I => B) p (fun _ => hp) R f).2 (by
        intro D hD
        obtain ⟨t,ht⟩ := h D hD
        exact ⟨fun i => t.realize (rows i),⟨t,rfl⟩,ht⟩)
    obtain ⟨t,ht⟩ := hmem
    exact ⟨t,fun i => (congrFun ht i).symm⟩

/-- Math Workspace anchor: h-a3c8cc3677f50d31 near_unanimity_finite_input_interpolation. -/
theorem near_unanimity_finite_input_interpolation {k m : ℕ}
    (p : L.Term (Fin (k+1))) (hp : IsNearUnanimity (fun x : Fin (k+1) → B => p.realize x))
    (D : Finset (Fin (m+1) → B)) (f : ↥D → B) :
    (∃ t : L.Term (Fin (m+1)), ∀ x : ↥D, t.realize x.val = f x) ↔
      ∀ J : Finset (↥D), J.card ≤ k →
        ∃ t : L.Term (Fin (m+1)), ∀ x ∈ J, t.realize x.val = f x :=
  near_unanimity_finite_row_interpolation p hp Subtype.val f

end RowInterpolation

end MathLibrary.UniversalAlgebra

