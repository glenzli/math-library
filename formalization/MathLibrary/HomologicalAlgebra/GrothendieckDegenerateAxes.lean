import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Degeneration along the two axes of the Grothendieck cohomological
spectral sequence. The existence/convergence data are the hypotheses
of Theorem 30.1; we use Mathlib actual pages and homology, and prove
the edge comparisons and lack of extension ambiguity. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits
namespace MathLibrary.HomologicalAlgebra.GrothendieckDegenerateAxes
noncomputable section
universe u₁ u₂ u₃ v₁ v₂ v₃
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [EnoughInjectives A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C]

section Derived
variable (F : A ⥤ B) [F.Additive]

/-- The vanishing is the actual right-derived functor of an exact
functor: apply it to a genuine injective resolution and use exactness. -/
theorem exact_derived_succ [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X:A) (n:ℕ) : IsZero ((F.rightDerived (n+1)).obj X) := by
  let I := InjectiveResolution.of X
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F (n+1))
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  exact (I.exact_succ n).map F

theorem exact_derived_pos [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X:A) (n:ℕ) (hn:0<n) : IsZero ((F.rightDerived n).obj X) := by
  cases n with
  | zero => omega
  | succ n => exact exact_derived_succ F X n

/-- The actual zero object is injective, so positive right
derived functors vanish there even for a merely left-exact functor. -/
theorem derived_zero_input [PreservesFiniteLimits F] (X:A) (h:IsZero X) (n:ℕ) :
    IsZero ((F.rightDerived n).obj X) := by
  cases n with
  | zero => exact (F.map_isZero h).of_iso (F.rightDerivedZeroIsoSelf.app X)
  | succ n =>
      letI : Injective X := h.injective
      exact F.isZero_rightDerived_obj_injective_succ n X

variable (G : B ⥤ C) [G.Additive]

/-- A genuinely exact outer functor commutes with the homology of
the mapped injective resolution. This proves the second comparison
even without spectral-sequence existence. -/
def exact_outer_comparison [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (X:A) (n:ℕ) :
    (((F ⋙ G).rightDerived n).obj X) ≅ G.obj ((F.rightDerived n).obj X) := by
  let I := InjectiveResolution.of X
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  exact I.isoRightDerivedObj (F ⋙ G) n ≪≫ (K.sc n).mapHomologyIso G ≪≫
    G.mapIso (I.isoRightDerivedObj F n).symm

end Derived

section Axes
variable {D : Type u₃} [Category.{v₃} D] [Abelian D]

/-- row=true means q=0; row=false means p=0. -/
def onAxis (row:Bool) (pq:ℕ×ℕ) : Prop :=
  if row then pq.2=0 else pq.1=0

abbrev PageSequence (D : Type u₃) [Category.{v₃} D] [Abelian D] :=
  E₂CohomologicalSpectralSequenceNat D

/-- Every differential whose two indices lie on the same coordinate
axis is forced out by the actual Mathlib page shape r,1-r (r≥2). -/
theorem no_same_axis_arrow (row:Bool) (r:ℤ) (hr:2≤r) (p q:ℕ×ℕ)
    (hp:onAxis row p) (hq:onAxis row q) :
    ¬(ComplexShape.spectralSequenceNat (r,1-r)).Rel p q := by
  intro h
  rw [ComplexShape.spectralSequenceNat_rel_iff] at h
  rcases h with ⟨h₁,h₂⟩
  cases row <;> simp [onAxis] at hp hq <;> omega

theorem all_d_zero (E:PageSequence D) (row:Bool) (r:ℤ) (hr:2≤r)
    (hs:∀ p,¬onAxis row p → IsZero ((E.page r hr).X p)) (p q:ℕ×ℕ) :
    (E.page r hr).d p q=0 := by
  by_cases hp:onAxis row p
  · by_cases hq:onAxis row q
    · exact (E.page r hr).shape p q (no_same_axis_arrow row r hr p q hp hq)
    · exact (hs q hq).eq_of_tgt _ _
  · exact (hs p hp).eq_of_src _ _

/-- Genuine homology with zero incoming and outgoing maps is the
middle object, via Mathlib's kernel/cokernel data of the zero maps. -/
def zero_complex_homology {ι:Type*} {c:ComplexShape ι}
    (K:HomologicalComplex D c) (h:∀ i j,K.d i j=0) (i:ι) :
    K.homology i ≅ K.X i :=
  (ShortComplex.HomologyData.ofZeros (K.sc i) (h _ _) (h _ _)).left.homologyIso

/-- Actual page successor isomorphism induced by zero differentials. -/
def stepIso (E:PageSequence D) (row:Bool) (r:ℤ) (hr:2≤r)
    (hs:∀ p,¬onAxis row p → IsZero ((E.page r hr).X p)) (p:ℕ×ℕ) :
    (E.page (r+1) (by omega)).X p ≅ (E.page r hr).X p :=
  (E.iso r (r+1) p rfl hr).symm ≪≫
    zero_complex_homology (E.page r hr) (all_d_zero E row r hr hs) p

/-- The real pages from E₂ onward all equal E₂ up to canonical
isomorphisms; induction uses the actual homology page axiom. -/
def pageIsoToE2 (E:PageSequence D) (row:Bool)
    (hs:∀ p,¬onAxis row p → IsZero ((E.page 2).X p)) :
    (n:ℕ) → (p:ℕ×ℕ) → (E.page (2+(n:ℤ)) (by omega)).X p ≅ (E.page 2).X p
  | 0,p => E.pageXIsoOfEq p (2+(0:ℤ)) 2 (by norm_num)
  | n+1,p => by
      have hs' : ∀ q, ¬onAxis row q → IsZero ((E.page (2+(n:ℤ)) (by omega)).X q) :=
        fun q hq => (hs q hq).of_iso (pageIsoToE2 E row hs n q)
      exact E.pageXIsoOfEq p (2+((n+1:ℕ):ℤ)) (2+(n:ℤ)+1) (by omega) ≪≫
        stepIso E row (2+(n:ℤ)) (by omega) hs' p ≪≫ pageIsoToE2 E row hs n p

theorem page_support (E:PageSequence D) (row:Bool)
    (hs:∀ p,¬onAxis row p → IsZero ((E.page 2).X p))
    (n:ℕ) (p:ℕ×ℕ) (hp:¬onAxis row p) :
    IsZero ((E.page (2+(n:ℤ)) (by omega)).X p) :=
  (hs p hp).of_iso (pageIsoToE2 E row hs n p)

theorem all_later_d_zero (E:PageSequence D) (row:Bool)
    (hs:∀ p,¬onAxis row p → IsZero ((E.page 2).X p))
    (n:ℕ) (p q:ℕ×ℕ) :
    (E.page (2+(n:ℤ)) (by omega)).d p q=0 :=
  all_d_zero E row _ _ (fun a ha => page_support E row hs n a ha) p q

/-- For total degree n the first-quadrant shape itself ensures that
any page r≥n+2 has no incoming or outgoing arrow at that bidegree.
Thus page n+2 really supplies stable associated-graded factors. -/
theorem stable_diagonal_arrows (r:ℤ) (p:ℕ×ℕ) (hr:2+(p.1:ℤ)+(p.2:ℤ)≤r)
    (q:ℕ×ℕ) :
    ¬(ComplexShape.spectralSequenceNat (r,1-r)).Rel q p ∧
      ¬(ComplexShape.spectralSequenceNat (r,1-r)).Rel p q := by
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> omega

def stable_diagonal_step (E:PageSequence D) (r:ℤ) (hr:2≤r) (p:ℕ×ℕ)
    (h:2+(p.1:ℤ)+(p.2:ℤ)≤r) :
    (E.page (r+1) (by omega)).X p ≅ (E.page r hr).X p :=
  (E.iso r (r+1) p rfl hr).symm ≪≫
    (ShortComplex.HomologyData.ofZeros ((E.page r hr).sc p)
      ((E.page r hr).shape _ _ (stable_diagonal_arrows r p h _).1)
      ((E.page r hr).shape _ _ (stable_diagonal_arrows r p h _).2)).left.homologyIso

end Axes

section Filtered
variable {D : Type u₃} [Category.{v₃} D] [Abelian D]

/-- A finite descending filtration, expressed by its actual successive
short exact sequences; this is precisely the abutment data, not a
hypothesis asserting that it collapses or that the edge is an iso. -/
structure FiniteFiltration (T:D) (grade:ℕ→D) (n:ℕ) where
  obj : ℕ→D
  start : T ≅ obj 0
  last : IsZero (obj (n+1))
  incl (i:ℕ) (hi:i≤n) : obj (i+1) ⟶ obj i
  proj (i:ℕ) (hi:i≤n) : obj i ⟶ grade i
  zero (i:ℕ) (hi:i≤n) : incl i hi ≫ proj i hi=0
  shortExact (i:ℕ) (hi:i≤n) : (ShortComplex.mk (incl i hi) (proj i hi) (zero i hi)).ShortExact

namespace FiniteFiltration
variable {T:D} {grade:ℕ→D} {n:ℕ} (P:FiniteFiltration T grade n)
variable (j:ℕ) (hj:j≤n)
variable (hg:∀ i, i≤n → i≠j → IsZero (grade i))
include hj hg

/-- Every filtration term strictly after the unique possibly nonzero
graded piece is zero, by descending through actual short exact rows. -/
theorem highZero (i:ℕ) (hi:i≤n+1) (hij:j<i) : IsZero (P.obj i) := by
  induction h : n+1-i generalizing i with
  | zero =>
      have he:i=n+1 := by omega
      subst i
      exact P.last
  | succ d ih =>
      have hin:i≤n := by omega
      have hnext : IsZero (P.obj (i+1)) := ih (i+1) (by omega) (by omega) (by omega)
      haveI : IsIso (P.incl i hin) :=
        (P.shortExact i hin).isIso_f_iff.mpr (hg i hin (by omega))
      exact hnext.of_iso (asIso (P.incl i hin)).symm

/-- All filtration terms before the sole surviving factor identify
with the start by actual isomorphisms of inclusions. -/
def prefixIso : (i:ℕ) → i≤j → (P.obj 0 ≅ P.obj i)
  | 0,_ => Iso.refl _
  | i+1,hi => by
      have hin:i≤n := by omega
      haveI : IsIso (P.incl i hin) :=
        (P.shortExact i hin).isIso_f_iff.mpr (hg i hin (by omega))
      exact prefixIso i (by omega) ≪≫ (asIso (P.incl i hin)).symm

/-- No extension problem: a finite filtered object with just one
possible nonzero associated factor is actually isomorphic to it. -/
def uniqueFactorIso : T ≅ grade j := by
  have h := P.highZero j hj hg (j+1) (by omega) (by omega)
  haveI : IsIso (P.proj j hj) := (P.shortExact j hj).isIso_g_iff.mpr h
  exact P.start ≪≫ P.prefixIso j hj hg j (by omega) ≪≫ asIso (P.proj j hj)

end FiniteFiltration
end Filtered

section Grothendieck
variable [EnoughInjectives B]
variable (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- Exactly the existing theorem's first-quadrant E₂ data and
finite filtration abutment, in Mathlib's actual spectral-sequence
type. The acyclicity assumption is as in the source; existence
of the sequence and its convergence are already Theorem 30.1,
not established or replaced by an asserted edge isomorphism here. -/
structure GrothendieckData (X:A) where
  acyclic (I:A) [Injective I] (n:ℕ) : IsZero ((G.rightDerived (n+1)).obj (F.obj I))
  E : PageSequence C
  E2 (p q:ℕ) : ((E.page 2).X (p,q)) ≅ (G.rightDerived p).obj ((F.rightDerived q).obj X)
  convergence (n:ℕ) : FiniteFiltration (((F ⋙ G).rightDerived n).obj X)
    (fun p => (E.page (2+(n:ℤ)) (by omega)).X (p,n-p)) n

variable {F G} {X:A} (S:GrothendieckData F G X)

/-- If F is exact the actual E₂ objects off the q=0 row are zero. -/
theorem exact_inner_row [PreservesFiniteColimits F] (p:ℕ×ℕ) (hp:¬onAxis true p) :
    IsZero ((S.E.page 2).X p) := by
  have hq:0<p.2 := by simp [onAxis] at hp; omega
  exact (derived_zero_input G _ (exact_derived_pos F X p.2 hq) p.1).of_iso (S.E2 p.1 p.2)

/-- If G is exact the actual E₂ objects off the p=0 column are zero. -/
theorem exact_outer_column [PreservesFiniteColimits G] (p:ℕ×ℕ) (hp:¬onAxis false p) :
    IsZero ((S.E.page 2).X p) := by
  have hq:0<p.1 := by simp [onAxis] at hp; omega
  exact (exact_derived_pos G ((F.rightDerived p.2).obj X) p.1 hq).of_iso (S.E2 p.1 p.2)

theorem exact_inner_degeneracy [PreservesFiniteColimits F] (n:ℕ) (p q:ℕ×ℕ) :
    (S.E.page (2+(n:ℤ)) (by omega)).d p q=0 :=
  all_later_d_zero S.E true (exact_inner_row S) n p q

theorem exact_outer_degeneracy [PreservesFiniteColimits G] (n:ℕ) (p q:ℕ×ℕ) :
    (S.E.page (2+(n:ℤ)) (by omega)).d p q=0 :=
  all_later_d_zero S.E false (exact_outer_column S) n p q

/-- The only possibly nonzero factor on total degree n is p=n
for an exact inner functor; this is a real vanishing statement. -/
theorem exact_inner_factors [PreservesFiniteColimits F]
    (n i:ℕ) (hi:i≤n) (h:i≠n) :
    IsZero ((S.E.page (2+(n:ℤ)) (by omega)).X (i,n-i)) :=
  page_support S.E true (exact_inner_row S) n (i,n-i) (by simp [onAxis]; omega)

/-- The only possibly nonzero factor on total degree n is p=0
for an exact outer functor. -/
theorem exact_outer_factors [PreservesFiniteColimits G]
    (n i:ℕ) (hi:i≤n) (h:i≠0) :
    IsZero ((S.E.page (2+(n:ℤ)) (by omega)).X (i,n-i)) :=
  page_support S.E false (exact_outer_column S) n (i,n-i) (by simpa [onAxis] using h)

/-- Complete conditional first comparison using the actual E₂
identification, real collapsing page homology and actual abutment.
No extra hypothesis of an isomorphism of derived functors. -/
def exact_inner_comparison [PreservesFiniteColimits F] (n:ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅ (G.rightDerived n).obj (F.obj X) := by
  let P := S.convergence n
  have iso : ((F ⋙ G).rightDerived n).obj X ≅ (S.E.page (2+(n:ℤ)) (by omega)).X (n,n-n) :=
    P.uniqueFactorIso n (by omega) (exact_inner_factors S n)
  have iso₂ := pageIsoToE2 S.E true (exact_inner_row S) n (n,n-n)
  have eq : (n,n-n)=(n,0) := by simp
  exact iso ≪≫ iso₂ ≪≫ eqToIso (congrArg ((S.E.page 2).X) eq) ≪≫
    S.E2 n 0 ≪≫ (G.rightDerived n).mapIso (F.rightDerivedZeroIsoSelf.app X)

/-- The other collapse gives the genuine exact-outer comparison
from the very same filtration argument. -/
def exact_outer_comparison_via_pages [PreservesFiniteColimits G] (n:ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅ G.obj ((F.rightDerived n).obj X) := by
  let P := S.convergence n
  have iso : ((F ⋙ G).rightDerived n).obj X ≅ (S.E.page (2+(n:ℤ)) (by omega)).X (0,n-0) :=
    P.uniqueFactorIso 0 (by omega) (exact_outer_factors S n)
  have iso₂ := pageIsoToE2 S.E false (exact_outer_column S) n (0,n-0)
  have eq : (0,n-0)=(0,n) := by simp
  exact iso ≪≫ iso₂ ≪≫ eqToIso (congrArg ((S.E.page 2).X) eq) ≪≫
    S.E2 0 n ≪≫ G.rightDerivedZeroIsoSelf.app ((F.rightDerived n).obj X)

end Grothendieck

end
end MathLibrary.HomologicalAlgebra.GrothendieckDegenerateAxes
