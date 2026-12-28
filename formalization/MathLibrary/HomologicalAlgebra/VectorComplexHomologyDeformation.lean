import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.VectorComplexHomologyDeformation

noncomputable section
universe u v
variable (F : Type u) [Field F]
variable (C : ChainComplex (ModuleCat.{max u v} F) ℤ)

abbrev row (n : ℤ) := C.sc' (n+1) n (n-1)
abbrev Z (n : ℤ) := LinearMap.ker ((C.d n (n-1)).hom)
abbrev B (n : ℤ) : Submodule F (Z F C n) :=
  LinearMap.range (row F C n).moduleCatToCycles

/-- Choose precisely the two linear complements in the source. -/
structure Complements where
  U : ∀ n : ℤ, Submodule F (C.X n)
  uCompl : ∀ n : ℤ, IsCompl (Z F C n) (U n)
  L : ∀ n : ℤ, Submodule F (Z F C n)
  lCompl : ∀ n : ℤ, IsCompl (B F C n) (L n)

noncomputable def chooseComplements : Complements F C where
  U n := Classical.choose (Submodule.exists_isCompl (Z F C n))
  uCompl n := Classical.choose_spec (Submodule.exists_isCompl (Z F C n))
  L n := Classical.choose (Submodule.exists_isCompl (B F C n))
  lCompl n := Classical.choose_spec (Submodule.exists_isCompl (B F C n))

variable (s : Complements F C)

def zProj (n : ℤ) : C.X n →ₗ[F] Z F C n :=
  (Z F C n).linearProjOfIsCompl (s.U n) (s.uCompl n)

def uProj (n : ℤ) : C.X n →ₗ[F] s.U n :=
  (s.U n).linearProjOfIsCompl (Z F C n) (s.uCompl n).symm

def bProj (n : ℤ) : Z F C n →ₗ[F] B F C n :=
  (B F C n).linearProjOfIsCompl (s.L n) (s.lCompl n)

def lProj (n : ℤ) : Z F C n →ₗ[F] s.L n :=
  (s.L n).linearProjOfIsCompl (B F C n) (s.lCompl n).symm

theorem split_first (n : ℤ) (x : C.X n) :
    (zProj F C s n x).val + (uProj F C s n x).val = x := by
  let e := (Z F C n).prodEquivOfIsCompl (s.U n) (s.uCompl n)
  have h := e.apply_symm_apply x
  rw [Submodule.coe_prodEquivOfIsCompl',Submodule.prodEquivOfIsCompl_symm_apply] at h
  exact h

theorem split_second (n : ℤ) (z : Z F C n) :
    (bProj F C s n z).val + (lProj F C s n z).val = z := by
  let e := (B F C n).prodEquivOfIsCompl (s.L n) (s.lCompl n)
  have h := e.apply_symm_apply z
  rw [Submodule.coe_prodEquivOfIsCompl',Submodule.prodEquivOfIsCompl_symm_apply] at h
  exact h

theorem zProj_cycle (n : ℤ) (z : Z F C n) : zProj F C s n z.val = z :=
  Submodule.linearProjOfIsCompl_apply_left (s.uCompl n) z

theorem lProj_complement (n : ℤ) (z : s.L n) : lProj F C s n z = z :=
  Submodule.linearProjOfIsCompl_apply_left (s.lCompl n).symm z

theorem bProj_boundary (n : ℤ) (z : B F C n) : bProj F C s n z = z :=
  Submodule.linearProjOfIsCompl_apply_left (s.lCompl n) z

theorem lProj_boundary (n : ℤ) (z : B F C n) : lProj F C s n z = 0 :=
  Submodule.linearProjOfIsCompl_apply_right (s.lCompl n).symm z

/-- The actual incoming differential, with codomain restricted to
the genuine boundary submodule inside the actual cycles. -/
def boundary (n : ℤ) : C.X (n+1) →ₗ[F] B F C n :=
  (row F C n).moduleCatToCycles.rangeRestrict

theorem boundary_val (n : ℤ) (x : C.X (n+1)) :
    (boundary F C n x).val.val = (C.d (n+1) n).hom x := rfl

theorem boundary_surj (n : ℤ) : Function.Surjective (boundary F C n) := by
  intro z
  obtain ⟨x,hx⟩ := z.2
  exact ⟨x,Subtype.ext hx⟩

theorem boundary_zero_iff (n : ℤ) (x : C.X (n+1)) :
    boundary F C n x = 0 ↔ x ∈ Z F C (n+1) := by
  have h₁ : boundary F C n x = 0 ↔ (C.d (n+1) n).hom x = 0 := by
    constructor
    · intro h
      exact congrArg (fun z : B F C n => z.val.val) h
    · intro h
      apply Subtype.ext
      apply Subtype.ext
      exact h
  rw [h₁]
  change (C.d (n+1) n).hom x = 0 ↔ (C.d (n+1) (n+1-1)).hom x = 0
  rw [show n+1-1=n by omega]

/-- Differential restricted to the chosen U_{n+1} truly is bijective
onto B_n. This is the inverse used in the explicit homotopy. -/
def outgoingComplement (n : ℤ) : s.U (n+1) ≃ₗ[F] B F C n := by
  let f := (boundary F C n).comp (s.U (n+1)).subtype
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · apply (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    intro z hz
    have h : (z : C.X (n+1)) ∈ Z F C (n+1) :=
      (boundary_zero_iff F C n _).1 hz
    have hinf : (z : C.X (n+1)) ∈ Z F C (n+1) ⊓ s.U (n+1) := ⟨h,z.2⟩
    rw [(s.uCompl (n+1)).inf_eq_bot] at hinf
    exact Subtype.ext (by simpa using hinf)
  · intro z
    obtain ⟨x,rfl⟩ := boundary_surj F C n z
    refine ⟨uProj F C s (n+1) x,?_⟩
    have hz := (boundary_zero_iff F C n (zProj F C s (n+1) x).val).2
      (zProj F C s (n+1) x).2
    have hh := congrArg (boundary F C n) (split_first F C s (n+1) x)
    rw [map_add,hz,zero_add] at hh
    exact hh

theorem outgoingComplement_apply (n : ℤ) (x : s.U (n+1)) :
    outgoingComplement F C s n x = boundary F C n x := rfl

theorem outgoingComplement_split (n : ℤ) (x : C.X (n+1)) :
    outgoingComplement F C s n (uProj F C s (n+1) x) = boundary F C n x := by
  rw [outgoingComplement_apply]
  have hz := (boundary_zero_iff F C n (zProj F C s (n+1) x).val).2
    (zProj F C s (n+1) x).2
  have hh := congrArg (boundary F C n) (split_first F C s (n+1) x)
  rw [map_add,hz,zero_add] at hh
  exact hh

/-- The complex formed by the L_n complements has the zero differential. -/
def complementComplex : ChainComplex (ModuleCat.{max u v} F) ℤ where
  X n := ModuleCat.of F (s.L n)
  d _ _ := 0
  shape _ _ _ := rfl

def inclusion : complementComplex F C s ⟶ C where
  f n := ModuleCat.ofHom ((Z F C n).subtype.comp (s.L n).subtype)
  comm' i j h := by
    change (ModuleCat.ofHom ((Z F C i).subtype.comp (s.L i).subtype)) ≫ C.d i j = 0 ≫ _
    rw [zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hj : j = i-1 := by simp at h; omega
    subst j
    exact (x.val).2

def projection : C ⟶ complementComplex F C s where
  f n := ModuleCat.ofHom ((lProj F C s n).comp (zProj F C s n))
  comm' i j h := by
    change _ ≫ 0 = C.d i j ≫ ModuleCat.ofHom ((lProj F C s j).comp (zProj F C s j))
    rw [comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hi : i = j+1 := by simpa using h.symm
    subst i
    change 0 = lProj F C s j (zProj F C s j ((C.d (j+1) j).hom x))
    rw [← boundary_val F C j x,zProj_cycle]
    exact (lProj_boundary F C s j (boundary F C j x)).symm

theorem inclusion_projection : inclusion F C s ≫ projection F C s = 𝟙 (complementComplex F C s) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change lProj F C s n (zProj F C s n x.val.val) = x
  rw [zProj_cycle,lProj_complement]

/-- The actual homotopy h_n lifts the boundary component, and is zero on
the L_n and U_n components. -/
def hStep (n : ℤ) : C.X n ⟶ C.X (n+1) :=
  ModuleCat.ofHom ((s.U (n+1)).subtype.comp ((outgoingComplement F C s n).symm.toLinearMap.comp
    ((bProj F C s n).comp (zProj F C s n))))

theorem hStep_on_boundary (n : ℤ) (x : B F C n) :
    hStep F C s n x.val.val = ((outgoingComplement F C s n).symm x).val := by
  change ((outgoingComplement F C s n).symm
    (bProj F C s n (zProj F C s n x.val.val))).val = _
  rw [zProj_cycle,bProj_boundary]

theorem hStep_on_L_zero (n : ℤ) (x : s.L n) :
    hStep F C s n x.val.val = 0 := by
  change ((outgoingComplement F C s n).symm
    (bProj F C s n (zProj F C s n x.val.val))).val = 0
  rw [zProj_cycle,show bProj F C s n x.val = 0 from
    Submodule.linearProjOfIsCompl_apply_right (s.lCompl n) x,map_zero]
  rfl

theorem hStep_on_U_zero (n : ℤ) (x : s.U n) :
    hStep F C s n x.val = 0 := by
  change ((outgoingComplement F C s n).symm
    (bProj F C s n (zProj F C s n x.val))).val = 0
  rw [show zProj F C s n x.val = 0 from
    Submodule.linearProjOfIsCompl_apply_right (s.uCompl n) x,map_zero,map_zero]
  rfl

theorem dhStep (n : ℤ) (x : C.X n) :
    (C.d (n+1) n).hom (hStep F C s n x) =
      (bProj F C s n (zProj F C s n x)).val.val := by
  let b := bProj F C s n (zProj F C s n x)
  let u := (outgoingComplement F C s n).symm b
  have h := (outgoingComplement F C s n).apply_symm_apply b
  change boundary F C n u = b at h
  exact congrArg (fun b : B F C n => b.val.val) h

theorem hdStep (n : ℤ) (x : C.X (n+1)) :
    hStep F C s n ((C.d (n+1) n).hom x) = (uProj F C s (n+1) x).val := by
  change ((outgoingComplement F C s n).symm
    (bProj F C s n (zProj F C s n ((C.d (n+1) n).hom x))) : C.X (n+1)) = _
  rw [← boundary_val F C n x,zProj_cycle,bProj_boundary,
    ← outgoingComplement_split F C s n x,LinearEquiv.symm_apply_apply]

/-- The actual homotopy components are zero away from the homotopy shape. -/
def hComponent (i j : ℤ) : C.X i ⟶ C.X j :=
  if h : j = i+1 then hStep F C s i ≫ eqToHom (congrArg C.X h.symm) else 0

theorem hComponent_step (n : ℤ) : hComponent F C s n (n+1) = hStep F C s n := by
  simp [hComponent]

theorem hComponent_zero (i j : ℤ) (h : ¬(ComplexShape.down ℤ).Rel j i) :
    hComponent F C s i j = 0 := by
  simp [hComponent,show j ≠ i+1 from by intro he; apply h; simpa using he.symm]

/-- The genuine degreewise identity id-ip=dh+hd. -/
theorem contractionIdentity (n : ℤ) :
    𝟙 (C.X n) = C.d n (n-1) ≫ hComponent F C s (n-1) n +
      hComponent F C s n (n+1) ≫ C.d (n+1) n +
      (projection F C s ≫ inclusion F C s).f n := by
  rw [hComponent_step]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hh : (hComponent F C s (n-1) n).hom ((C.d n (n-1)).hom x) =
      (uProj F C s n x).val := by
    -- Match the dependent degree n with the successor of n-1.
    have aux (j : ℤ) (x' : C.X (j+1)) :
        (hComponent F C s j (j+1)).hom ((C.d (j+1) j).hom x') =
          (uProj F C s (j+1) x').val := by
      rw [hComponent_step]
      exact hdStep F C s j x'
    generalize hj : n-1 = j
    have hn : n = j+1 := by omega
    subst n
    exact aux j x
  change x = (hComponent F C s (n-1) n).hom ((C.d n (n-1)).hom x) +
    (C.d (n+1) n).hom (hStep F C s n x) +
      (lProj F C s n (zProj F C s n x)).val.val
  rw [hh,dhStep]
  have h₂ := congrArg (fun z : Z F C n => z.val) (split_second F C s n (zProj F C s n x))
  change (bProj F C s n (zProj F C s n x)).val.val +
      (lProj F C s n (zProj F C s n x)).val.val =
      (zProj F C s n x).val at h₂
  rw [add_assoc,h₂,add_comm,split_first]

def contraction : Homotopy (𝟙 C) (projection F C s ≫ inclusion F C s) where
  hom := hComponent F C s
  zero := hComponent_zero F C s
  comm n := by
    change 𝟙 (C.X n) = dNext n (hComponent F C s) + prevD n (hComponent F C s) +
      (projection F C s ≫ inclusion F C s).f n
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n-1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (n+1) n by simp)]
    exact contractionIdentity F C s n

/-- The explicit complement complex is genuinely chain homotopy
equivalent to the original. -/
def complementEquivalence : HomotopyEquiv C (complementComplex F C s) where
  hom := projection F C s
  inv := inclusion F C s
  homotopyHomInvId := (contraction F C s).symm
  homotopyInvHomId := Homotopy.ofEq (inclusion_projection F C s)

/-- The actual homology object is isomorphic to the chosen cycle complement,
through the canonical cycle quotient, not a numerical dimensional argument. -/
def complementHomologyIso (n : ℤ) : C.homology n ≅ ModuleCat.of F (s.L n) :=
  C.homologyIsoSc' (n+1) n (n-1) (by simp) (by simp) ≪≫
  (row F C n).moduleCatHomologyIso ≪≫
  ((B F C n).quotientEquivOfIsCompl (s.L n) (s.lCompl n)).toModuleIso

def homologyComplex : ChainComplex (ModuleCat.{max u v} F) ℤ where
  X n := C.homology n
  d _ _ := 0
  shape _ _ _ := rfl

def actualHomologyIso : homologyComplex F C ≅ complementComplex F C s :=
  Hom.isoOfComponents (complementHomologyIso F C s) (by simp [homologyComplex,complementComplex])

/-- The literal desired equivalence with the zero-differential complex of
the genuine Mathlib homology objects, for arbitrary chosen complements. -/
def homologyEquivalence : HomotopyEquiv C (homologyComplex F C) :=
  (complementEquivalence F C s).trans (HomotopyEquiv.ofIso (actualHomologyIso F C s).symm)

/-- In particular such a homotopy equivalence exists for every vector
space chain complex, hence for the bounded finite-dimensional source. -/
def chosenHomologyEquivalence : HomotopyEquiv C (homologyComplex F C) :=
  homologyEquivalence F C (chooseComplements F C)

end
end MathLibrary.HomologicalAlgebra.VectorComplexHomologyDeformation
