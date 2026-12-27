import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Homology.Homotopy

/-!
# Independent lifts of boundary bases and contracting homotopies over a PID

The chain terms are actual modules of a Mathlib chain complex. For each
term we construct the complement to cycles from an arbitrarily prescribed
basis of the preceding boundary module and arbitrary chosen lifts of it.
-/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits ZeroObject
open Module
namespace MathLibrary.HomologicalAlgebra.PIDChainSplitting
noncomputable section
universe u v w
variable (R : Type u) [CommRing R]
variable (C : ChainComplex (ModuleCat.{max u v} R) ℤ)

/-- The outgoing linear differential in physical homological degree n. -/
abbrev diff (n : ℤ) : C.X n →ₗ[R] C.X (n-1) := (C.d n (n-1)).hom
abbrev Cycles (n : ℤ) := LinearMap.ker (diff R C n)
abbrev BoundariesBelow (n : ℤ) := LinearMap.range (diff R C n)

def ontoBoundaries (n : ℤ) : C.X n →ₗ[R] BoundariesBelow R C n := (diff R C n).rangeRestrict

lemma ontoBoundaries_surjective (n : ℤ) : Function.Surjective (ontoBoundaries R C n) := by
  intro y
  obtain ⟨x,hx⟩ := y.2
  exact ⟨x,Subtype.ext hx⟩

lemma ontoBoundaries_ker (n : ℤ) : LinearMap.ker (ontoBoundaries R C n) = Cycles R C n := by
  ext x
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

section FreeTerms
variable [IsDomain R] [IsPrincipalIdealRing R]
variable [∀ n, Module.Free R (C.X n)] [∀ n, Module.Finite R (C.X n)]

/-- Cycles and boundaries in a finite free chain over a PID are both
finite free. The result applies in every degree with no global bound needed. -/
theorem cycles_free (n : ℤ) : Module.Free R (Cycles R C n) := by infer_instance

theorem boundaries_free (n : ℤ) : Module.Free R (BoundariesBelow R C n) := by infer_instance

omit [IsDomain R] [∀ n, Module.Free R (C.X n)] in
theorem cycles_finite (n : ℤ) : Module.Finite R (Cycles R C n) := by infer_instance

omit [IsDomain R] [IsPrincipalIdealRing R] [∀ n, Module.Free R (C.X n)] in
theorem boundaries_finite (n : ℤ) : Module.Finite R (BoundariesBelow R C n) := by infer_instance

end FreeTerms

section GivenLifts
variable (n : ℤ) {I : Type w}
variable (b : Basis I R (BoundariesBelow R C n)) (lift : I → C.X n)

/-- Linear extension of any chosen lifts of a prescribed boundary basis. -/
def sectionFromBasis : BoundariesBelow R C n →ₗ[R] C.X n := b.constr R lift

@[simp] lemma sectionFromBasis_apply (i : I) : sectionFromBasis R C n b lift (b i) = lift i :=
  b.constr_basis R lift i

variable (hl : ∀ i, ontoBoundaries R C n (lift i) = b i)
include hl

lemma section_right_inverse : (ontoBoundaries R C n).comp (sectionFromBasis R C n b lift) = LinearMap.id := by
  apply b.ext
  intro i
  rw [LinearMap.comp_apply,sectionFromBasis_apply,LinearMap.id_apply]
  exact hl i

lemma section_injective : Function.Injective (sectionFromBasis R C n b lift) := by
  intro x y h
  have h' := congrArg (ontoBoundaries R C n) h
  have H := section_right_inverse R C n b lift hl
  change ((ontoBoundaries R C n).comp (sectionFromBasis R C n b lift)) x =
    ((ontoBoundaries R C n).comp (sectionFromBasis R C n b lift)) y at h'
  rwa [H,LinearMap.id_apply,LinearMap.id_apply] at h'

abbrev LiftComplement := LinearMap.range (sectionFromBasis R C n b lift)

/-- The chosen boundary lifts form an actual submodule complement. -/
theorem lifts_isCompl : IsCompl (Cycles R C n) (LiftComplement R C n b lift) := by
  let d := ontoBoundaries R C n
  let s := sectionFromBasis R C n b lift
  have hds : d.comp s = LinearMap.id := section_right_inverse R C n b lift hl
  have hds' (y : BoundariesBelow R C n) : d (s y) = y := LinearMap.congr_fun hds y
  refine ⟨?_,?_⟩
  · rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨z,hz⟩ := hx.2
    have hzero : d x = 0 := by
      change x ∈ LinearMap.ker d
      rw [ontoBoundaries_ker]
      exact hx.1
    rw [← hz,hds'] at hzero
    rw [← hz,hzero,map_zero]
    exact Submodule.zero_mem _
  · rw [codisjoint_iff_le_sup]
    intro x _
    have hz : x - s (d x) ∈ Cycles R C n := by
      rw [← ontoBoundaries_ker]
      change d (x - s (d x)) = 0
      rw [map_sub,hds',sub_self]
    have hs : s (d x) ∈ LiftComplement R C n b lift := ⟨d x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨x-s (d x),hz,s (d x),hs,sub_add_cancel _ _⟩

/-- The prescribed boundary basis transports to a basis of the actual
complement, and its basis vectors are exactly the arbitrary lifts. -/
def liftEquiv : BoundariesBelow R C n ≃ₗ[R] LiftComplement R C n b lift :=
  LinearEquiv.ofInjective (sectionFromBasis R C n b lift) (section_injective R C n b lift hl)

def liftedBasis : Basis I R (LiftComplement R C n b lift) := b.map (liftEquiv R C n b lift hl)

theorem liftedBasis_val (i : I) : (liftedBasis R C n b lift hl i : C.X n) = lift i := by
  exact sectionFromBasis_apply R C n b lift i

/-- The inverse of the lift is precisely outgoing differentiation onto the
boundary module, not an arbitrary linear equivalence. -/
theorem liftEquiv_symm_is_differential (z : LiftComplement R C n b lift) :
    (liftEquiv R C n b lift hl).symm z = ontoBoundaries R C n z.val := by
  obtain ⟨y,rfl⟩ := (liftEquiv R C n b lift hl).surjective z
  rw [LinearEquiv.symm_apply_apply]
  have H := section_right_inverse R C n b lift hl
  exact (LinearMap.congr_fun H y).symm

/-- The whole chain term splits as cycles plus the complement generated by
exactly the chosen lifts. -/
def cycleLiftDirectSum : (Cycles R C n × LiftComplement R C n b lift) ≃ₗ[R] C.X n :=
  Submodule.prodEquivOfIsCompl _ _ (lifts_isCompl R C n b lift hl)

end GivenLifts

section Existence

/-- For every degree and every arbitrary given boundary basis, lifts exist.
No compatibility condition across distinct degrees is needed. -/
theorem exists_lifts_of_boundary_basis (n : ℤ) {I : Type w}
    (b : Basis I R (BoundariesBelow R C n)) :
    ∃ lift : I → C.X n, ∀ i, ontoBoundaries R C n (lift i) = b i := by
  choose lift hl using fun i => ontoBoundaries_surjective R C n (b i)
  exact ⟨lift,hl⟩

variable [IsDomain R] [IsPrincipalIdealRing R]
variable [∀ n, Module.Free R (C.X n)] [∀ n, Module.Finite R (C.X n)]

/-- In particular there is such a complement at every degree. -/
theorem exists_cycle_complement (n : ℤ) : ∃ S : Submodule R (C.X n),
    IsCompl (Cycles R C n) S ∧ Nonempty (S ≃ₗ[R] BoundariesBelow R C n) := by
  letI := boundaries_free R C n
  let b := Module.Free.chooseBasis R (BoundariesBelow R C n)
  obtain ⟨lift,hl⟩ := exists_lifts_of_boundary_basis R C n b
  exact ⟨LiftComplement R C n b lift,lifts_isCompl R C n b lift hl,
    ⟨(liftEquiv R C n b lift hl).symm⟩⟩

end Existence

section Contractible
variable [IsDomain R] [IsPrincipalIdealRing R]
variable [∀ n, Module.Free R (C.X n)] [∀ n, Module.Finite R (C.X n)]

/-- Regard any differential as taking values in the cycles of its target. -/
def intoCycles (i j : ℤ) : C.X i →ₗ[R] Cycles R C j :=
  (C.d i j).hom.codRestrict _ (by
    intro x
    change (C.d j (j-1)).hom ((C.d i j).hom x) = 0
    exact congrArg (fun g : C.X i ⟶ C.X (j-1) => g.hom x) (C.d_comp_d i j (j-1)))

omit [IsDomain R] [IsPrincipalIdealRing R] [∀ n, Module.Free R (C.X n)]
  [∀ n, Module.Finite R (C.X n)] in
lemma intoCycles_surj (hC : C.Acyclic) (i j : ℤ) (h : i=j+1) :
    Function.Surjective (intoCycles R C i j) := by
  have hex := (C.exactAt_iff' i j (j-1) (by simp [h]) (by simp)).mp (hC j)
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex
  intro z
  have hz : (C.d j (j-1)).hom z.val = 0 := z.2
  obtain ⟨x,hx⟩ := (hex z.val).1 hz
  exact ⟨x,Subtype.ext hx⟩

/-- A section of the differential onto the cycles of the predecessor.
Outside the homotopy shape, it is zero. -/
def cycleSection (hC : C.Acyclic) (i j : ℤ) : Cycles R C i →ₗ[R] C.X j :=
  if h : j=i+1 then by
    letI : Module.Free R (Cycles R C i) := cycles_free R C i
    exact Classical.choose (Module.projective_lifting_property (intoCycles R C j i)
      (LinearMap.id : Cycles R C i →ₗ[R] Cycles R C i) (intoCycles_surj R C hC j i h))
  else 0

lemma cycleSection_right_inverse (hC : C.Acyclic) (i j : ℤ) (h : j=i+1) (z : Cycles R C i) :
    intoCycles R C j i (cycleSection R C hC i j z) = z := by
  unfold cycleSection
  rw [dif_pos h]
  letI : Module.Free R (Cycles R C i) := cycles_free R C i
  exact LinearMap.congr_fun (Classical.choose_spec (Module.projective_lifting_property (intoCycles R C j i)
      (LinearMap.id : Cycles R C i →ₗ[R] Cycles R C i) (intoCycles_surj R C hC j i h))) z

lemma cycleSection_zero (hC : C.Acyclic) (i j : ℤ) (h : j≠i+1) :
    cycleSection R C hC i j = 0 := by simp [cycleSection,h]

/-- Project a chain to its cycle part by subtracting the chosen lift of
its boundary. This projection is the identity on every actual cycle. -/
def cycleProjection (hC : C.Acyclic) (n : ℤ) : C.X n →ₗ[R] Cycles R C n :=
  (LinearMap.id - (cycleSection R C hC (n-1) n).comp (intoCycles R C n (n-1))).codRestrict _ (by
    intro x
    change diff R C n (x - cycleSection R C hC (n-1) n (intoCycles R C n (n-1) x)) = 0
    rw [map_sub]
    have h := cycleSection_right_inverse R C hC (n-1) n (by omega) (intoCycles R C n (n-1) x)
    have h' : diff R C n (cycleSection R C hC (n-1) n (intoCycles R C n (n-1) x)) =
      diff R C n x := congrArg Subtype.val h
    rw [h',sub_self])

lemma cycleProjection_val (hC : C.Acyclic) (n : ℤ) (x : C.X n) :
    (cycleProjection R C hC n x).val =
      x - cycleSection R C hC (n-1) n (intoCycles R C n (n-1) x) := rfl

lemma cycleProjection_id (hC : C.Acyclic) (n : ℤ) (z : Cycles R C n) :
    cycleProjection R C hC n z.val = z := by
  apply Subtype.ext
  rw [cycleProjection_val]
  have hz : intoCycles R C n (n-1) z.val = 0 := Subtype.ext z.2
  rw [hz,map_zero,sub_zero]

/-- The actual contracting homotopy components are h_{ij}=s_{ij}p_i. -/
def contractionMap (hC : C.Acyclic) (i j : ℤ) : C.X i ⟶ C.X j :=
  ModuleCat.ofHom ((cycleSection R C hC i j).comp (cycleProjection R C hC i))

lemma contractionMap_zero (hC : C.Acyclic) (i j : ℤ) (h : j≠i+1) :
    contractionMap R C hC i j = 0 := by
  apply ModuleCat.hom_ext
  change (cycleSection R C hC i j).comp (cycleProjection R C hC i) = 0
  rw [cycleSection_zero R C hC i j h,LinearMap.zero_comp]

lemma contraction_identity (hC : C.Acyclic) (n : ℤ) :
    C.d n (n-1) ≫ contractionMap R C hC (n-1) n +
      contractionMap R C hC n (n+1) ≫ C.d (n+1) n = 𝟙 (C.X n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change cycleSection R C hC (n-1) n (cycleProjection R C hC (n-1) (diff R C n x)) +
    (C.d (n+1) n).hom (cycleSection R C hC n (n+1) (cycleProjection R C hC n x)) = x
  have h₁ := cycleProjection_id R C hC (n-1) (intoCycles R C n (n-1) x)
  change cycleProjection R C hC (n-1) (diff R C n x) = intoCycles R C n (n-1) x at h₁
  have h₂ := congrArg Subtype.val (cycleSection_right_inverse R C hC n (n+1) rfl (cycleProjection R C hC n x))
  change (C.d (n+1) n).hom (cycleSection R C hC n (n+1) (cycleProjection R C hC n x)) =
    (cycleProjection R C hC n x).val at h₂
  rw [h₁,h₂,cycleProjection_val]
  abel

/-- Acyclic finite free PID chain complexes are actually contractible.
The construction works degreewise even without assuming a bound on C. -/
def acyclicContraction (hC : C.Acyclic) : Homotopy (𝟙 C) (0 : C ⟶ C) where
  hom := contractionMap R C hC
  zero i j h := contractionMap_zero R C hC i j (by simpa [ne_comm] using h)
  comm n := by
    change 𝟙 (C.X n) = dNext n (contractionMap R C hC) + prevD n (contractionMap R C hC) + 0
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n-1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (n+1) n by simp),add_zero]
    exact (contraction_identity R C hC n).symm

end Contractible

section Counterexample
open MathLibrary.HomologicalAlgebra

/-- The actual integral cyclic short exact sequence at modulus 2, placed
in degrees 2, 1, 0. It is not a chain of free modules. -/
def badTerms : ℕ → ModuleCat ℤ
  | 0 => (cyclicIntegerSequence 2).X₃
  | 1 => (cyclicIntegerSequence 2).X₂
  | 2 => (cyclicIntegerSequence 2).X₁
  | _+3 => 0

def badDifferential : ∀ n, badTerms (n+1) ⟶ badTerms n
  | 0 => (cyclicIntegerSequence 2).g
  | 1 => (cyclicIntegerSequence 2).f
  | _+2 => 0

def badComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of badTerms badDifferential (by
    intro n
    cases n with
    | zero => exact (cyclicIntegerSequence 2).zero
    | succ n => cases n <;> simp [badDifferential])

lemma badComplex_d (n : ℕ) : badComplex.d (n+1) n = badDifferential n :=
  ChainComplex.of_d _ _ _ n

lemma badComplex_zero_above (n : ℕ) : IsZero (badComplex.X (n+3)) := isZero_zero _

/-- Every degree of Z --2→ Z --mod 2→ Z/2, with zero ends, is exact. -/
theorem badComplex_acyclic : badComplex.Acyclic := by
  let K := badComplex
  let S := cyclicIntegerSequence 2
  have hS := cyclicIntegerSequence_shortExact (m := 2) (by decide)
  intro n
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' K 1 0 0 (by simp) (by simp)]
    have hz : K.d 0 0 = 0 := ChainComplex.of_d_ne _ _ _ (by decide)
    refine (ShortComplex.exact_iff_epi (S := K.sc' 1 0 0) hz).2 ?_
    change Epi (K.d 1 0)
    rw [badComplex_d]
    exact hS.epi_g
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' K (n+2) (n+1) n (by simp) (by simp)]
    cases n with
    | zero =>
      let e : K.sc' 2 1 0 ≅ S := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change (𝟙 _) ≫ S.f = K.d 2 1 ≫ (𝟙 _)
          rw [Category.id_comp,Category.comp_id,badComplex_d]
          rfl)
        (by
          change (𝟙 _) ≫ S.g = K.d 1 0 ≫ (𝟙 _)
          rw [Category.id_comp,Category.comp_id,badComplex_d]
          rfl)
      exact (ShortComplex.exact_iff_of_iso e).2 hS.exact
    | succ n =>
      cases n with
      | zero =>
        have hz : K.d 3 2 = 0 := badComplex_d 2
        refine (ShortComplex.exact_iff_mono (S := K.sc' 3 2 1) hz).2 ?_
        change Mono (K.d 2 1)
        rw [badComplex_d]
        exact hS.mono_f
      | succ n =>
        apply ShortComplex.exact_of_isZero_X₂
        change IsZero (K.X (n+3))
        exact badComplex_zero_above n

/-- Were this actual chain contractible, its zero-degree homotopy
condition would split reduction modulo 2. Such a lift of 1 is killed by
2 in the free group Z, hence zero, which contradicts reduction to 1. -/
theorem badComplex_not_contractible : ¬ Nonempty (Homotopy (𝟙 badComplex) (0 : badComplex ⟶ badComplex)) := by
  rintro ⟨h⟩
  have h0 := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,zero_add] at h0
  change 𝟙 (badComplex.X 0) = h.hom 0 1 ≫ badComplex.d 1 0 + 0 at h0
  rw [add_zero,badComplex_d] at h0
  let t : ZMod 2 →ₗ[ℤ] ℤ := (h.hom 0 1).hom
  have hkill : (2:ℤ) • (1 : ZMod 2) = 0 := by decide
  have hz := congrArg t hkill
  rw [t.map_smul,map_zero] at hz
  change (2:ℤ) * t 1 = 0 at hz
  have ht : t 1 = 0 := by omega
  have he := congrArg (fun g : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) => g.hom 1) h0
  change (1 : ZMod 2) = (cyclicIntegerSequence 2).g.hom (t 1) at he
  rw [ht] at he
  have he0 : (1 : ZMod 2) = 0 := he.trans (cyclicIntegerSequence 2).g.hom.map_zero
  exact (show (1 : ZMod 2) ≠ 0 by decide) he0

end Counterexample

end
end MathLibrary.HomologicalAlgebra.PIDChainSplitting
