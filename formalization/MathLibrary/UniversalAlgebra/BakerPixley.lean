import MathLibrary.UniversalAlgebra.NearUnanimitySubproducts

namespace MathLibrary.UniversalAlgebra

open FirstOrder

universe u v z

variable {L : Language.{u,v}} {B : Type z} [L.Structure B]

attribute [local instance] coordinate_structure

/-- Math Workspace anchor: h-453dd69fe2329d0b PreservesSmallSubstructures. -/
def PreservesSmallSubstructures {m : ℕ} (k : ℕ) (g : (Fin (m+1) → B) → B) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ k →
    ∀ R : L.Substructure (Fin r → B),
    ∀ x : Fin (m+1) → Fin r → B, (∀ j, x j ∈ R) →
      (fun i => g (fun j => x j i)) ∈ R

/-- Math Workspace anchor: h-453dd69fe2329d0b term_operation_preserves_small. -/
theorem term_operation_preserves_small {m k : ℕ}
    (t : L.Term (Fin (m+1))) :
    PreservesSmallSubstructures (L := L) k (fun x : Fin (m+1) → B => t.realize x) := by
  intro r _ _ R x hx
  exact substructure_coordinate_term_closed (L := L) (fun _ : Fin r => B) t R x hx

/-- Math Workspace anchor: h-453dd69fe2329d0b baker_pixley_term_operation_iff. -/
theorem baker_pixley_term_operation_iff [Fintype B] {k m : ℕ}
    (p : L.Term (Fin (k+1))) (hp : IsNearUnanimity (fun x : Fin (k+1) → B => p.realize x))
    (g : (Fin (m+1) → B) → B) :
    (∃ t : L.Term (Fin (m+1)), ∀ x, t.realize x = g x) ↔
      PreservesSmallSubstructures (L := L) k g := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    have heq : g = fun x => t.realize x := funext fun x => (ht x).symm
    rw [heq]
    exact term_operation_preserves_small t
  · intro hg
    refine (near_unanimity_finite_row_interpolation p hp
      (fun x : Fin (m+1) → B => x) g).2 ?_
    intro D hD
    by_cases h0 : D.card = 0
    · exact ⟨Language.Term.var 0, fun x hx => False.elim
          (Finset.notMem_empty x (Finset.card_eq_zero.mp h0 ▸ hx))⟩
    · let e : Fin D.card ≃ ↥D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
      let rows : Fin D.card → Fin (m+1) → B := fun i => (e i).val
      let R := term_evaluation_substructure (L := L) rows
      have hx : ∀ j : Fin (m+1), (fun i => rows i j) ∈ R :=
        evaluation_projection_mem rows
      have hmem : (fun i => g (rows i)) ∈ R :=
        hg D.card (Nat.pos_of_ne_zero h0) hD R (fun j i => rows i j) hx
      obtain ⟨t, ht⟩ := hmem
      refine ⟨t, ?_⟩
      intro x hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      have hrow : rows i = x := congrArg Subtype.val hi
      simpa only [hrow] using (congrFun ht i).symm

/-- Math Workspace anchor: h-672cb248bd02b569 ExceptionalRow. -/
def ExceptionalRow {k : ℕ} (x y : B) (j : Fin (k+1)) : Fin (k+1) → B :=
  fun i => if i = j then y else x

/-- Math Workspace anchor: h-672cb248bd02b569 SmallProjectionProperty. -/
def SmallProjectionProperty (k : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ (R : L.Substructure (Fin r → B)) (a : Fin r → B),
    (∀ D : Finset (Fin r), D.card ≤ k → HasCoordinateMatch (R : Set (Fin r → B)) a D) →
      a ∈ R

/-- Math Workspace anchor: h-672cb248bd02b569 small_projection_property_iff_nonempty. -/
theorem small_projection_property_iff_nonempty {k : ℕ} :
    SmallProjectionProperty (L := L) (B := B) k ↔
      ∀ r : ℕ, 0 < r → ∀ (R : L.Substructure (Fin r → B)) (a : Fin r → B),
        (R : Set (Fin r → B)).Nonempty →
        (∀ D : Finset (Fin r), D.card ≤ k →
          HasCoordinateMatch (R : Set (Fin r → B)) a D) → a ∈ R := by
  constructor
  · intro h r hr R a _ ha
    exact h r hr R a ha
  · intro h r hr R a ha
    obtain ⟨x,hx,_⟩ := ha ∅ (by simp)
    exact h r hr R a ⟨x,hx⟩ ha

/-- Math Workspace anchor: h-672cb248bd02b569 near_unanimity_implies_small_projections. -/
theorem near_unanimity_implies_small_projections {k : ℕ}
    (p : L.Term (Fin (k+1))) (hp : IsNearUnanimity (fun x : Fin (k+1) → B => p.realize x)) :
    SmallProjectionProperty (L := L) (B := B) k := by
  intro r _ R a h
  exact (common_near_unanimity_substructure_membership (L := L)
    (fun _ : Fin r => B) p (fun _ => hp) R a).2 h

/-- Math Workspace anchor: h-672cb248bd02b569 small_projections_implies_near_unanimity. -/
theorem small_projections_implies_near_unanimity [Fintype B] {k : ℕ}
    (h : SmallProjectionProperty (L := L) (B := B) k) :
    ∃ p : L.Term (Fin (k+1)), IsNearUnanimity (fun x : Fin (k+1) → B => p.realize x) := by
  classical
  by_cases hB : Nonempty B
  · let E := B × B × Fin (k+1)
    letI : Nonempty B := hB
    letI : Fintype E := inferInstanceAs (Fintype (B × B × Fin (k+1)))
    letI : Nonempty E := inferInstanceAs (Nonempty (B × B × Fin (k+1)))
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    let rows : Fin (Fintype.card E) → Fin (k+1) → B :=
      fun i => ExceptionalRow (e i).1 (e i).2.1 (e i).2.2
    let f : Fin (Fintype.card E) → B := fun i => (e i).1
    let R := term_evaluation_substructure (L := L) rows
    have hmem : f ∈ R := by
      apply h (Fintype.card E) Fintype.card_pos R f
      intro D hD
      let bad : Finset (Fin (k+1)) := D.image (fun i => (e i).2.2)
      have hbad : bad.card ≤ k := (Finset.card_image_le).trans hD
      have hex : ∃ j : Fin (k+1), j ∉ bad := by
        by_contra! hn
        have heq : bad = Finset.univ := Finset.eq_univ_of_forall hn
        rw [heq, Finset.card_univ, Fintype.card_fin] at hbad
        omega
      obtain ⟨j,hj⟩ := hex
      refine ⟨fun i => rows i j, evaluation_projection_mem rows j, ?_⟩
      intro i hi
      have hne : j ≠ (e i).2.2 := fun he => hj (Finset.mem_image.mpr ⟨i,hi,he.symm⟩)
      exact if_neg hne
    obtain ⟨p,hp⟩ := hmem
    refine ⟨p, ?_⟩
    intro x y j
    obtain ⟨i,hi⟩ := e.surjective (x,y,j)
    have hrow : rows i = ExceptionalRow x y j := by simp only [rows, hi]
    have hf : f i = x := by simp only [f,hi]
    have hb := (congrFun hp i).symm
    simpa only [hrow,hf,ExceptionalRow] using hb
  · exact ⟨Language.Term.var 0, fun x _ _ => False.elim (hB ⟨x⟩)⟩

/-- Math Workspace anchor: h-672cb248bd02b569 near_unanimity_iff_small_projections. -/
theorem near_unanimity_iff_small_projections [Fintype B] {k : ℕ} :
    (∃ p : L.Term (Fin (k+1)), IsNearUnanimity (fun x : Fin (k+1) → B => p.realize x)) ↔
      SmallProjectionProperty (L := L) (B := B) k :=
  ⟨fun ⟨p,hp⟩ => near_unanimity_implies_small_projections p hp, small_projections_implies_near_unanimity⟩

end MathLibrary.UniversalAlgebra
