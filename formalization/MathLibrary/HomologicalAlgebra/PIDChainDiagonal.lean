import MathLibrary.HomologicalAlgebra.PIDChainSplitting
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Module.ULift

/-!
# Simultaneous diagonalization of a finite free PID chain complex

We construct the actual change-of-basis isomorphism of chain complexes,
not just a collection of independently diagonalized linear maps.
-/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Module
namespace MathLibrary.HomologicalAlgebra.PIDChainDiagonal
open PIDChainSplitting
noncomputable section
universe u v
variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (C : ChainComplex (ModuleCat.{max u v} R) ℤ)
variable [∀ n, Module.Free R (C.X n)] [∀ n, Module.Finite R (C.X n)]

/-- The actual incoming boundary submodule, viewed inside the cycles. -/
def boundaryInCycles (n : ℤ) : Submodule R (Cycles R C n) :=
  (LinearMap.range (C.d (n+1) n).hom).comap (Cycles R C n).subtype

/-- Outgoing boundaries lie in the actual cycles one degree below. -/
def belowToInside (n : ℤ) : BoundariesBelow R C n ≃ₗ[R] boundaryInCycles R C (n-1) where
  toFun x := ⟨⟨x.val,by
    obtain ⟨z,hz⟩ := x.2
    change (C.d (n-1) (n-1-1)).hom x.val = 0
    rw [← hz]
    exact congrArg (fun f : C.X n ⟶ C.X (n-1-1) => f.hom z) (C.d_comp_d n (n-1) (n-1-1))⟩,by
    change x.val ∈ LinearMap.range (C.d (n-1+1) (n-1)).hom
    rw [show n-1+1=n by omega]
    exact x.2⟩
  invFun x := ⟨x.val.val,by
    have hx := x.2
    change x.val.val ∈ LinearMap.range (C.d (n-1+1) (n-1)).hom at hx
    rw [show n-1+1=n by omega] at hx
    exact hx⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsDomain R] [IsPrincipalIdealRing R] [∀ n, Module.Free R (C.X n)]
  [∀ n, Module.Finite R (C.X n)] in
@[simp] theorem belowToInside_val (n : ℤ) (x : BoundariesBelow R C n) :
    ((belowToInside R C n x).val).val = x.val := rfl

/-- Choose a Smith basis of the inclusion of actual boundaries into the
actual cycles, separately at each degree. Mathlib's structure provides
a diagonal embedding; we do not assume an unrecorded divisibility order. -/
def smithData (n : ℤ) : Σ b : ℕ,
    Basis.SmithNormalForm (boundaryInCycles R C n) (Fin (Module.finrank R (Cycles R C n))) b := by
  letI : Module.Free R (Cycles R C n) := cycles_free R C n
  letI : Module.Finite R (Cycles R C n) := cycles_finite R C n
  exact (boundaryInCycles R C n).smithNormalForm (Module.finBasis R (Cycles R C n))

abbrev zRank (n : ℤ) := Module.finrank R (Cycles R C n)
abbrev bRank (n : ℤ) := (smithData R C n).1
abbrev smith (n : ℤ) := (smithData R C n).2

/-- A Smith boundary basis at the preceding degree is pulled back to the
actual outgoing boundary submodule of the current degree. -/
def outgoingBasis (n : ℤ) : Basis (Fin (bRank R C (n-1))) R (BoundariesBelow R C n) :=
  (smith R C (n-1)).bN.map (belowToInside R C n).symm

/-- Choose arbitrary lifts of this previously determined boundary basis.
Their choice doesn't change the independent cycle-basis choice at n. -/
def chosenLifts (n : ℤ) : Fin (bRank R C (n-1)) → C.X n :=
  Classical.choose (exists_lifts_of_boundary_basis R C n (outgoingBasis R C n))

lemma chosenLifts_spec (n : ℤ) (i : Fin (bRank R C (n-1))) :
    ontoBoundaries R C n (chosenLifts R C n i) = outgoingBasis R C n i :=
  Classical.choose_spec (exists_lifts_of_boundary_basis R C n (outgoingBasis R C n)) i

abbrev chosenComplement (n : ℤ) := LiftComplement R C n (outgoingBasis R C n) (chosenLifts R C n)

def splitEquiv (n : ℤ) : C.X n ≃ₗ[R] (Cycles R C n × chosenComplement R C n) :=
  (cycleLiftDirectSum R C n (outgoingBasis R C n) (chosenLifts R C n) (chosenLifts_spec R C n)).symm

def backToBoundary (n : ℤ) : chosenComplement R C n ≃ₗ[R] BoundariesBelow R C n :=
  (liftEquiv R C n (outgoingBasis R C n) (chosenLifts R C n) (chosenLifts_spec R C n)).symm

lemma splitEquiv_sum (n : ℤ) (x : C.X n) :
    (splitEquiv R C n x).1.val + (splitEquiv R C n x).2.val = x :=
  (splitEquiv R C n).symm_apply_apply x

lemma splitEquiv_cycle (n : ℤ) (z : Cycles R C n) :
    splitEquiv R C n z.val = (z,0) :=
  Submodule.prodEquivOfIsCompl_symm_apply_left _ _ _ z

lemma splitEquiv_boundary (n : ℤ) (x : C.X n) :
    backToBoundary R C n (splitEquiv R C n x).2 = ontoBoundaries R C n x := by
  rw [backToBoundary,liftEquiv_symm_is_differential]
  have hz : ontoBoundaries R C n (splitEquiv R C n x).1.val = 0 :=
    Subtype.ext (splitEquiv R C n x).1.2
  have he := congrArg (ontoBoundaries R C n) (splitEquiv_sum R C n x)
  rw [map_add,hz,zero_add] at he
  exact he

/-- Finite coordinates: the first block consists of the independently
chosen cycle basis; the second consists of lifts of the preceding
Smith boundary basis. -/
abbrev Coordinates (n : ℤ) := (Fin (zRank R C n) → R) × (Fin (bRank R C (n-1)) → R)

def coordinates (n : ℤ) : C.X n ≃ₗ[R] Coordinates R C n :=
  (splitEquiv R C n).trans (LinearEquiv.prodCongr (smith R C n).bM.equivFun
    ((backToBoundary R C n).trans ((belowToInside R C n).trans (smith R C (n-1)).bN.equivFun)))

lemma coordinates_on_cycle (n : ℤ) (z : Cycles R C n) :
    coordinates R C n z.val = ((smith R C n).bM.equivFun z,0) := by
  unfold coordinates
  rw [LinearEquiv.trans_apply,splitEquiv_cycle]
  simp

lemma coordinates_boundary (n : ℤ) (x : C.X n) :
    (coordinates R C n x).2 = (smith R C (n-1)).bN.equivFun
      (belowToInside R C n (ontoBoundaries R C n x)) := by
  change (smith R C (n-1)).bN.equivFun
      (belowToInside R C n (backToBoundary R C n (splitEquiv R C n x).2)) = _
  rw [splitEquiv_boundary]

lemma diff_coordinates (n : ℤ) (x : C.X n) :
    coordinates R C (n-1) (diff R C n x) =
      ((smith R C (n-1)).bM.equivFun (belowToInside R C n (ontoBoundaries R C n x)).val, 0) := by
  exact coordinates_on_cycle R C (n-1) (belowToInside R C n (ontoBoundaries R C n x)).val

/-- Every actual incoming Smith diagonal coefficient is nonzero, since
it scales a basis vector to a nonzero genuine boundary basis vector. -/
theorem smithCoeff_ne_zero (n : ℤ) (j : Fin (bRank R C n)) : (smith R C n).a j ≠ 0 := by
  intro h
  have hn := (smith R C n).snf j
  rw [h,zero_smul] at hn
  exact (smith R C n).bN.ne_zero j (Subtype.ext hn)
/-- The Smith diagonal insertion into the independently chosen cycle
coordinates: the domain is exactly the boundary coordinate module. -/
def diagonalInsert (n : ℤ) : (Fin (bRank R C n) → R) →ₗ[R] (Fin (zRank R C n) → R) :=
  (smith R C n).bM.equivFun.toLinearMap.comp
    ((boundaryInCycles R C n).subtype.comp (smith R C n).bN.equivFun.symm.toLinearMap)

/-- At a paired coordinate j the only nonzero scalar is a_j; the vector
coefficient is the corresponding j-th boundary coordinate. -/
theorem diagonalInsert_paired (n : ℤ) (v : Fin (bRank R C n) → R) (j : Fin (bRank R C n)) :
    diagonalInsert R C n v ((smith R C n).f j) = (smith R C n).a j * v j := by
  let snf := smith R C n
  let y := snf.bN.equivFun.symm v
  change snf.bM.equivFun y.val (snf.f j) = snf.a j * v j
  have hy : snf.bN.repr y j = v j := by
    exact congrFun (snf.bN.equivFun.apply_symm_apply v) j
  rw [Basis.equivFun_apply,snf.repr_apply_embedding_eq_repr_smul]
  simp [map_smul,Finsupp.smul_apply,smul_eq_mul,hy]

/-- An unpaired cycle coordinate receives no incoming boundary. -/
theorem diagonalInsert_unpaired (n : ℤ) (v : Fin (bRank R C n) → R) (i : Fin (zRank R C n))
    (hi : i ∉ Set.range (smith R C n).f) : diagonalInsert R C n v i = 0 := by
  exact (smith R C n).repr_eq_zero_of_notMem_range ((smith R C n).bN.equivFun.symm v) hi

/-- The outgoing differential uses only the preceding boundary coordinate;
all current-cycle coordinates are killed, and the output has zero lift
coordinates. This is the simultaneous block decomposition identity. -/
theorem diff_coordinates_diagonal (n : ℤ) (x : C.X n) :
    coordinates R C (n-1) (diff R C n x) =
      (diagonalInsert R C (n-1) (coordinates R C n x).2,0) := by
  rw [diff_coordinates,coordinates_boundary]
  congr 1
  change (smith R C (n-1)).bM.equivFun (belowToInside R C n (ontoBoundaries R C n x)).val =
    (smith R C (n-1)).bM.equivFun ((smith R C (n-1)).bN.equivFun.symm
      ((smith R C (n-1)).bN.equivFun (belowToInside R C n (ontoBoundaries R C n x)))).val
  rw [LinearEquiv.symm_apply_apply]

/-- Define the block differential independently of the original chain's
matrix: it is the diagonal Smith embedding on the second coordinate,
and zero into the other coordinate. -/
def blockStep (n : ℤ) : Coordinates R C n →ₗ[R] Coordinates R C (n-1) :=
  ((diagonalInsert R C (n-1)).comp (LinearMap.snd R _ _)).prod 0

@[simp] theorem blockStep_apply (n : ℤ) (x : Coordinates R C n) :
    blockStep R C n x = (diagonalInsert R C (n-1) x.2,0) := rfl

/-- Two consecutive explicit block differentials compose to zero for the
structural reason that the first creates no lift-coordinate component. -/
theorem blockStep_squared (n : ℤ) : (blockStep R C (n-1)).comp (blockStep R C n) = 0 := by
  apply LinearMap.ext
  intro x
  change blockStep R C (n-1) (blockStep R C n x) = 0
  simp


/-- Universe lift only: the block terms live in the same module category as
C even if its finite free modules are represented in a larger universe. -/
abbrev LiftedCoordinates (n : ℤ) := ULift.{v} (Coordinates R C n)
abbrev blockTerm (n : ℤ) := ModuleCat.of R (LiftedCoordinates R C n)

def liftedCoordinates (n : ℤ) : C.X n ≃ₗ[R] LiftedCoordinates R C n :=
  (coordinates R C n).trans ULift.moduleEquiv.symm

def blockStepLift (i : ℤ) : LiftedCoordinates R C i →ₗ[R] LiftedCoordinates R C (i-1) :=
  ULift.moduleEquiv.symm.toLinearMap.comp ((blockStep R C i).comp ULift.moduleEquiv.toLinearMap)

def blockDifferential (i j : ℤ) : blockTerm R C i ⟶ blockTerm R C j :=
  if h : j=i-1 then ModuleCat.ofHom (blockStepLift R C i) ≫ eqToHom (congrArg (blockTerm R C) h.symm)
  else 0

@[simp] lemma blockDifferential_step (i : ℤ) :
    blockDifferential R C i (i-1) = ModuleCat.ofHom (blockStepLift R C i) := by
  unfold blockDifferential
  rw [dif_pos rfl]
  simp

/-- The actual chain complex of all independent scalar blocks. Its
shape and differential-square conditions follow from the explicit block
arrows, not from a transported differential assumed to be diagonal. -/
def blockComplex : ChainComplex (ModuleCat.{max u v} R) ℤ where
  X := blockTerm R C
  d := blockDifferential R C
  shape i j h := by
    unfold blockDifferential
    rw [dif_neg (by intro hj; apply h; simp [hj])]
  d_comp_d' i j k h h' := by
    have hj : j=i-1 := by change j+1=i at h; omega
    have hk : k=j-1 := by change k+1=j at h'; omega
    clear h h'
    subst k j
    rw [blockDifferential_step,blockDifferential_step]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change blockStep R C (i-1) (blockStep R C i x.down) = 0
    exact LinearMap.congr_fun (blockStep_squared R C i) x.down

/-- The single actual chain isomorphism whose degreewise components use
both independent bases. No independent matrix reduction is permitted to
change the preceding degree's already chosen cycle basis. -/
def simultaneousBlockIso : C ≅ blockComplex R C :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (liftedCoordinates R C n).toModuleIso) (by
    intro i j hij
    have hj : j=i-1 := by change j+1=i at hij; omega
    clear hij
    subst j
    change (liftedCoordinates R C i).toModuleIso.hom ≫ blockDifferential R C i (i-1) =
      C.d i (i-1) ≫ (liftedCoordinates R C (i-1)).toModuleIso.hom
    rw [blockDifferential_step]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change blockStep R C i (coordinates R C i x) = coordinates R C (i-1) (diff R C i x)
    rw [blockStep_apply,diff_coordinates_diagonal])

/-- In actual block-chain coordinates, every paired scalar is nonzero and
only reaches its own cycle coordinate; every unpaired coordinate has
zero incoming component. -/
theorem blockComplex_d_paired (n : ℤ) (x : LiftedCoordinates R C n) (j : Fin (bRank R C (n-1))) :
    (((blockComplex R C).d n (n-1)).hom x).down.1 ((smith R C (n-1)).f j) =
      (smith R C (n-1)).a j * x.down.2 j := by
  change ((blockDifferential R C n (n-1)).hom x).down.1 ((smith R C (n-1)).f j) = _
  rw [blockDifferential_step]
  exact diagonalInsert_paired R C (n-1) x.down.2 j

theorem blockComplex_d_unpaired (n : ℤ) (x : LiftedCoordinates R C n) (i : Fin (zRank R C (n-1)))
    (hi : i ∉ Set.range (smith R C (n-1)).f) :
    (((blockComplex R C).d n (n-1)).hom x).down.1 i = 0 := by
  change ((blockDifferential R C n (n-1)).hom x).down.1 i = _
  rw [blockDifferential_step]
  exact diagonalInsert_unpaired R C (n-1) x.down.2 i hi

/-! Actual homology, using same cycle and boundary coordinates. -/

abbrev Unpaired (n : ℤ) := {i : Fin (zRank R C n) // i ∉ Set.range (smith R C n).f}

def coeffIdeal (n : ℤ) (j : Fin (bRank R C n)) : Ideal R := Ideal.span {(smith R C n).a j}

abbrev HomologyCoordinates (n : ℤ) :=
  (Unpaired R C n → R) × ((j : Fin (bRank R C n)) → R ⧸ coeffIdeal R C n j)

/-- Map a cycle to all unpaired coefficients and to all paired coefficients
modulo their actual nonzero Smith factors. -/
def cycleResidues (n : ℤ) : Cycles R C n →ₗ[R] HomologyCoordinates R C n :=
  (LinearMap.pi fun i : Unpaired R C n => (smith R C n).bM.coord i.val).prod
    (LinearMap.pi fun j : Fin (bRank R C n) =>
      ((coeffIdeal R C n j : Submodule R R).mkQ).comp ((smith R C n).bM.coord ((smith R C n).f j)))

@[simp] lemma cycleResidues_unpaired (n : ℤ) (z : Cycles R C n) (i : Unpaired R C n) :
    (cycleResidues R C n z).1 i = (smith R C n).bM.equivFun z i.val := rfl

@[simp] lemma cycleResidues_paired (n : ℤ) (z : Cycles R C n) (j : Fin (bRank R C n)) :
    (cycleResidues R C n z).2 j =
      (coeffIdeal R C n j : Submodule R R).mkQ ((smith R C n).bM.equivFun z ((smith R C n).f j)) := rfl

/-- The exact kernel of the coordinate-residue map is the actual
boundary submodule, proved in both directions by the real Smith bases. -/
theorem cycleResidues_kernel (n : ℤ) :
    LinearMap.ker (cycleResidues R C n) = boundaryInCycles R C n := by
  let snf := smith R C n
  ext z
  constructor
  · intro hz
    have hz0 : cycleResidues R C n z = 0 := hz
    have hp : ∀ j : Fin (bRank R C n), snf.a j ∣ snf.bM.equivFun z (snf.f j) := by
      intro j
      have h := congrFun (congrArg Prod.snd hz0) j
      change (cycleResidues R C n z).2 j = 0 at h
      rw [cycleResidues_paired,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
      change snf.bM.equivFun z (snf.f j) ∈ Ideal.span {snf.a j} at h
      exact Ideal.mem_span_singleton.mp h
    choose v hv using hp
    let y := snf.bN.equivFun.symm v
    have hy : y.val = z := by
      apply snf.bM.equivFun.injective
      funext i
      by_cases hi : i ∈ Set.range snf.f
      · obtain ⟨j,rfl⟩ := hi
        have h := diagonalInsert_paired R C n v j
        change snf.bM.equivFun y.val (snf.f j) = snf.a j * v j at h
        exact h.trans (hv j).symm
      · have h := diagonalInsert_unpaired R C n v i hi
        change snf.bM.equivFun y.val i = 0 at h
        have hz' := congrFun (congrArg Prod.fst hz0) (⟨i,hi⟩ : Unpaired R C n)
        change (cycleResidues R C n z).1 ⟨i,hi⟩ = 0 at hz'
        rw [cycleResidues_unpaired] at hz'
        exact h.trans hz'.symm
    exact hy ▸ y.2
  · intro hz
    let y : boundaryInCycles R C n := ⟨z,hz⟩
    let v := snf.bN.equivFun y
    have hy : snf.bN.equivFun.symm v = y := snf.bN.equivFun.symm_apply_apply y
    change cycleResidues R C n z = 0
    apply Prod.ext
    · funext i
      rw [cycleResidues_unpaired]
      exact snf.repr_eq_zero_of_notMem_range y i.2
    · funext j
      rw [cycleResidues_paired,Submodule.mkQ_apply]
      change Submodule.Quotient.mk (p := (coeffIdeal R C n j : Submodule R R))
        (snf.bM.equivFun z (snf.f j)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change snf.bM.equivFun z (snf.f j) ∈ Ideal.span {snf.a j}
      rw [Ideal.mem_span_singleton]
      have h := diagonalInsert_paired R C n v j
      change snf.bM.equivFun (snf.bN.equivFun.symm v).val (snf.f j) = snf.a j * v j at h
      rw [hy] at h
      exact ⟨v j,h⟩

/-- Choose independent representatives in each paired quotient and arbitrary
unpaired coefficients: the residue map is onto the entire direct product. -/
theorem cycleResidues_surjective (n : ℤ) : Function.Surjective (cycleResidues R C n) := by
  let snf := smith R C n
  rintro ⟨u,q⟩
  choose r hr using fun j => (Ideal.Quotient.mk_surjective (I := coeffIdeal R C n j)) (q j)
  let v : Fin (zRank R C n) → R := fun i =>
    if h : i ∈ Set.range snf.f then r (Classical.choose h) else u ⟨i,h⟩
  let z := snf.bM.equivFun.symm v
  have hz : snf.bM.equivFun z = v := snf.bM.equivFun.apply_symm_apply v
  refine ⟨z,?_⟩
  apply Prod.ext
  · funext i
    rw [cycleResidues_unpaired]
    change snf.bM.equivFun z i.val = u i
    rw [hz]
    exact dif_neg i.2
  · funext j
    rw [cycleResidues_paired]
    change (coeffIdeal R C n j : Submodule R R).mkQ (snf.bM.equivFun z (snf.f j)) = q j
    rw [hz]
    have hj : snf.f j ∈ Set.range snf.f := ⟨j,rfl⟩
    have hchoose : Classical.choose hj = j := snf.f.injective (Classical.choose_spec hj)
    change (coeffIdeal R C n j : Submodule R R).mkQ
      (if h : snf.f j ∈ Set.range snf.f then r (Classical.choose h) else u ⟨snf.f j,h⟩) = q j
    rw [dif_pos hj,hchoose]
    exact hr j

/-- The real homology of C is its genuine cycle quotient by boundaries. -/
def homologyCycleQuotient (n : ℤ) :
    C.homology n ≃ₗ[R] (Cycles R C n ⧸ boundaryInCycles R C n) := by
  let S := C.sc' (n+1) n (n-1)
  have hb : LinearMap.range S.moduleCatToCycles = boundaryInCycles R C n := by
    ext y
    change (∃ z, S.moduleCatToCycles z = y) ↔ ∃ z, (C.d (n+1) n).hom z = y.1
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,congrArg Subtype.val hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,Subtype.ext hz⟩
  exact ((C.homologyIsoSc' (n+1) n (n-1) (by simp) (by simp) ≪≫ S.moduleCatHomologyIso).toLinearEquiv).trans
    (Submodule.quotEquivOfEq _ _ hb)

/-- Actual homology, including its free and cyclic factors, obtained from
the same simultaneous Smith coordinates of the actual chain isomorphism. -/
def homologyCoordinatesEquiv (n : ℤ) : C.homology n ≃ₗ[R] HomologyCoordinates R C n :=
  (homologyCycleQuotient R C n).trans ((Submodule.quotEquivOfEq _ _ (cycleResidues_kernel R C n).symm).trans
    ((cycleResidues R C n).quotKerEquivOfSurjective (cycleResidues_surjective R C n)))


/-! Homotopy classification without choosing ordered invariant factors.

The splitting also lets us lift a map on every actual homology module to a
chain map. Lifts of identity on homology are homotopic to the identity
because their cycle-part error lands in actual boundaries. -/

abbrev QuotientHomology (n : ℤ) := Cycles R C n ⧸ boundaryInCycles R C n

/-- Coordinates before Smith diagonalization: cycles and the boundaries
one degree below. They retain the honest inclusion as the differential. -/
def splitCoordinates (n : ℤ) :
    C.X n ≃ₗ[R] (Cycles R C n × boundaryInCycles R C (n-1)) :=
  (splitEquiv R C n).trans (LinearEquiv.prodCongr (LinearEquiv.refl R _)
    ((backToBoundary R C n).trans (belowToInside R C n)))

lemma splitCoordinates_on_cycle (n : ℤ) (z : Cycles R C n) :
    splitCoordinates R C n z.val = (z,0) := by
  unfold splitCoordinates
  rw [LinearEquiv.trans_apply,splitEquiv_cycle]
  simp

lemma splitCoordinates_boundary (n : ℤ) (x : C.X n) :
    (splitCoordinates R C n x).2 = belowToInside R C n (ontoBoundaries R C n x) := by
  change belowToInside R C n (backToBoundary R C n (splitEquiv R C n x).2) = _
  rw [splitEquiv_boundary]

/-- In split coordinates the only differential is the inclusion of the
preceding boundary module into its cycle module. -/
lemma splitCoordinates_diff (n : ℤ) (x : C.X n) :
    splitCoordinates R C (n-1) (diff R C n x) = ((splitCoordinates R C n x).2.val,0) := by
  rw [splitCoordinates_boundary]
  exact splitCoordinates_on_cycle R C (n-1) (belowToInside R C n (ontoBoundaries R C n x)).val

section LiftMap
variable (D : ChainComplex (ModuleCat.{max u v} R) ℤ)
variable [∀ n, Module.Free R (D.X n)] [∀ n, Module.Finite R (D.X n)]
variable (f : ∀ n : ℤ, QuotientHomology R C n →ₗ[R] QuotientHomology R D n)

def liftCycles (n : ℤ) : Cycles R C n →ₗ[R] Cycles R D n := by
  letI : Module.Free R (Cycles R C n) := cycles_free R C n
  exact Classical.choose (Module.projective_lifting_property (boundaryInCycles R D n).mkQ
    ((f n).comp (boundaryInCycles R C n).mkQ) (boundaryInCycles R D n).mkQ_surjective)

omit [∀ n, Module.Free R (D.X n)] [∀ n, Module.Finite R (D.X n)] in
lemma liftCycles_quotient (n : ℤ) (z : Cycles R C n) :
    (boundaryInCycles R D n).mkQ (liftCycles R C D f n z) =
      f n ((boundaryInCycles R C n).mkQ z) := by
  letI : Module.Free R (Cycles R C n) := cycles_free R C n
  exact LinearMap.congr_fun (Classical.choose_spec
    (Module.projective_lifting_property (boundaryInCycles R D n).mkQ
      ((f n).comp (boundaryInCycles R C n).mkQ) (boundaryInCycles R D n).mkQ_surjective)) z

/-- A lift on cycles automatically restricts to the actual boundary maps. -/
def liftBoundary (n : ℤ) : boundaryInCycles R C n →ₗ[R] boundaryInCycles R D n :=
  ((liftCycles R C D f n).comp (boundaryInCycles R C n).subtype).codRestrict _ (by
    intro z
    change liftCycles R C D f n z.val ∈ boundaryInCycles R D n
    have h := liftCycles_quotient R C D f n z.val
    have hz : (boundaryInCycles R C n).mkQ z.val = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr z.2
    rw [hz,map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h)

omit [∀ n, Module.Free R (D.X n)] [∀ n, Module.Finite R (D.X n)] in
@[simp] lemma liftBoundary_val (n : ℤ) (b : boundaryInCycles R C n) :
    (liftBoundary R C D f n b).val = liftCycles R C D f n b.val := rfl

def liftChainComponent (n : ℤ) : C.X n →ₗ[R] D.X n :=
  (splitCoordinates R D n).symm.toLinearMap.comp
    ((LinearMap.prodMap (liftCycles R C D f n) (liftBoundary R C D f (n-1))).comp
      (splitCoordinates R C n).toLinearMap)

lemma liftChainComponent_coordinates (n : ℤ) (x : C.X n) :
    splitCoordinates R D n (liftChainComponent R C D f n x) =
      (liftCycles R C D f n (splitCoordinates R C n x).1,
        liftBoundary R C D f (n-1) (splitCoordinates R C n x).2) := by
  change splitCoordinates R D n ((splitCoordinates R D n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The maps of the cycle short resolutions in all degrees assemble into
a genuine chain map of the original complexes. -/
def liftChainMap : C ⟶ D where
  f n := ModuleCat.ofHom (liftChainComponent R C D f n)
  comm' i j h := by
    have hj : j=i-1 := by change j+1=i at h; omega
    clear h
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (splitCoordinates R D (i-1)).injective
    change splitCoordinates R D (i-1) (diff R D i (liftChainComponent R C D f i x)) =
      splitCoordinates R D (i-1) (liftChainComponent R C D f (i-1) (diff R C i x))
    rw [splitCoordinates_diff,liftChainComponent_coordinates,liftChainComponent_coordinates,
      splitCoordinates_diff]
    simp

end LiftMap


section HomotopyOfLifts
variable (D : ChainComplex (ModuleCat.{max u v} R) ℤ)
variable [∀ n, Module.Free R (D.X n)] [∀ n, Module.Finite R (D.X n)]
variable (e : ∀ n : ℤ, QuotientHomology R C n ≃ₗ[R] QuotientHomology R D n)

abbrev forwardQuotient := fun n => (e n).toLinearMap
abbrev backwardQuotient := fun n => (e n).symm.toLinearMap

/-- The composition's cycle error has zero image in the true homology
quotient, so it factors through the actual boundary submodule. -/
def compositeError (n : ℤ) : Cycles R C n →ₗ[R] boundaryInCycles R C n :=
  (((liftCycles R D C (backwardQuotient R C D e) n).comp
     (liftCycles R C D (forwardQuotient R C D e) n)) - LinearMap.id).codRestrict _ (by
    intro z
    change liftCycles R D C (backwardQuotient R C D e) n
      (liftCycles R C D (forwardQuotient R C D e) n z) - z ∈ boundaryInCycles R C n
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (boundaryInCycles R C n).mkQ
      (liftCycles R D C (backwardQuotient R C D e) n
        (liftCycles R C D (forwardQuotient R C D e) n z) - z) = 0
    rw [map_sub,liftCycles_quotient,liftCycles_quotient]
    change (e n).symm (e n ((boundaryInCycles R C n).mkQ z)) - _ = 0
    rw [LinearEquiv.symm_apply_apply,sub_self])

lemma compositeError_val (n : ℤ) (z : Cycles R C n) :
    (compositeError R C D e n z).val =
      liftCycles R D C (backwardQuotient R C D e) n (liftCycles R C D (forwardQuotient R C D e) n z) - z := rfl

/-- On the boundary summand the error is exactly the restriction of the
cycle error, since the chain maps respect the actual inclusions. -/
lemma compositeError_on_boundary (n : ℤ) (b : boundaryInCycles R C n) :
    compositeError R C D e n b.val =
      liftBoundary R D C (backwardQuotient R C D e) n (liftBoundary R C D (forwardQuotient R C D e) n b) - b := by
  apply Subtype.ext
  rfl

def boundaryCongr (i j : ℤ) (h : i=j) :
    boundaryInCycles R C i ≃ₗ[R] boundaryInCycles R C j := by
  subst j
  exact LinearEquiv.refl _ _

omit [IsDomain R] [IsPrincipalIdealRing R] [∀ n, Module.Free R (C.X n)]
  [∀ n, Module.Finite R (C.X n)] in
@[simp] lemma boundaryCongr_refl (i : ℤ) (x : boundaryInCycles R C i) :
    boundaryCongr R C i i rfl x = x := rfl

omit [IsDomain R] [IsPrincipalIdealRing R] [∀ n, Module.Free R (C.X n)]
  [∀ n, Module.Finite R (C.X n)] in
lemma boundaryCongr_inverse (i j : ℤ) (h : i=j) (x : boundaryInCycles R C i) :
    boundaryCongr R C j i h.symm (boundaryCongr R C i j h x) = x := by
  subst j
  rfl

/-- The homotopy sends the cycle coordinate to the next higher degree's
boundary-lift coordinate, via the actual composite error. -/
def compositeHomotopyComponent (i j : ℤ) : C.X i ⟶ C.X j :=
  if h : i=j-1 then
    ModuleCat.ofHom ((splitCoordinates R C j).symm.toLinearMap.comp
      ((0 : C.X i →ₗ[R] Cycles R C j).prod
        ((boundaryCongr R C i (j-1) h).toLinearMap.comp
          ((compositeError R C D e i).comp
            ((LinearMap.fst R _ _).comp (splitCoordinates R C i).toLinearMap)))))
  else 0

lemma compositeHomotopyComponent_coordinates (i j : ℤ) (h : i=j-1) (x : C.X i) :
    splitCoordinates R C j ((compositeHomotopyComponent R C D e i j).hom x) =
      (0,boundaryCongr R C i (j-1) h (compositeError R C D e i (splitCoordinates R C i x).1)) := by
  unfold compositeHomotopyComponent
  rw [dif_pos h]
  change splitCoordinates R C j ((splitCoordinates R C j).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The differential formula with independent source and target indices,
and the required index equality exposed as transport. -/
lemma splitCoordinates_diff_rel (i j : ℤ) (h : j=i-1) (x : C.X i) :
    splitCoordinates R C j ((C.d i j).hom x) =
      ((boundaryCongr R C (i-1) j h.symm (splitCoordinates R C i x).2).val,0) := by
  subst j
  exact splitCoordinates_diff R C i x

/-- Both adjacent contributions of the constructed homotopy are exactly
the two components of the composite error. -/
lemma compositeHomotopy_correct (n : ℤ) :
    (liftChainMap R C D (forwardQuotient R C D e) ≫
      liftChainMap R D C (backwardQuotient R C D e)).f n =
    C.d n (n-1) ≫ compositeHomotopyComponent R C D e (n-1) n +
      compositeHomotopyComponent R C D e n (n+1) ≫ C.d (n+1) n + 𝟙 (C.X n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (splitCoordinates R C n).injective
  change splitCoordinates R C n
    (liftChainComponent R D C (backwardQuotient R C D e) n (liftChainComponent R C D (forwardQuotient R C D e) n x)) =
    splitCoordinates R C n (((compositeHomotopyComponent R C D e (n-1) n).hom (diff R C n x)) +
      ((C.d (n+1) n).hom ((compositeHomotopyComponent R C D e n (n+1)).hom x)) + x)
  rw [map_add,map_add,liftChainComponent_coordinates,liftChainComponent_coordinates,
    compositeHomotopyComponent_coordinates R C D e _ _ rfl,
    splitCoordinates_diff,boundaryCongr_refl,
    splitCoordinates_diff_rel R C (n+1) n (by omega),
    compositeHomotopyComponent_coordinates R C D e n (n+1) (by omega)]
  simp only [boundaryCongr_inverse]
  apply Prod.ext
  · change _ = 0 + (compositeError R C D e n (splitCoordinates R C n x).1).val + _
    rw [zero_add,compositeError_val,sub_add_cancel]
  · change _ = compositeError R C D e (n-1) (splitCoordinates R C n x).2.val + 0 + _
    rw [add_zero,compositeError_on_boundary,sub_add_cancel]

/-- In actual Mathlib homotopy data, composing the lifts of inverse
homology maps is homotopic to the identity chain map. -/
def compositeLiftsHomotopy :
    Homotopy (liftChainMap R C D (forwardQuotient R C D e) ≫
      liftChainMap R D C (backwardQuotient R C D e)) (𝟙 C) where
  hom := compositeHomotopyComponent R C D e
  zero i j h := by
    unfold compositeHomotopyComponent
    rw [dif_neg (by intro h'; apply h; change i+1=j; omega)]
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n-1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (n+1) n by simp)]
    exact compositeHomotopy_correct R C D e n

/-- Given isomorphisms on all actual homology quotient modules, construct
an actual chain homotopy equivalence (no Smith factor order needed). -/
def homotopyEquiv_of_quotientIso : HomotopyEquiv C D where
  hom := liftChainMap R C D (forwardQuotient R C D e)
  inv := liftChainMap R D C (backwardQuotient R C D e)
  homotopyHomInvId := compositeLiftsHomotopy R C D e
  homotopyInvHomId := compositeLiftsHomotopy R D C (fun n => (e n).symm)

end HomotopyOfLifts

section Classification
variable (D : ChainComplex (ModuleCat.{max u v} R) ℤ)
variable [∀ n, Module.Free R (D.X n)] [∀ n, Module.Finite R (D.X n)]

/-- The construction uses the true categorical homology, not merely the
isomorphism class claimed by a normal-form label. -/
def homotopyEquiv_of_homologyIso (e : ∀ n, C.homology n ≅ D.homology n) :
    HomotopyEquiv C D :=
  homotopyEquiv_of_quotientIso R C D (fun n =>
    (homologyCycleQuotient R C n).symm.trans
      ((e n).toLinearEquiv.trans (homologyCycleQuotient R D n)))

/-- Homotopy classification of actual PID finite free chain complexes:
the converse follows by the standard invariance of homology under an
actual homotopy equivalence. The proof works without a global bound. -/
theorem homotopy_equiv_iff_homology :
    Nonempty (HomotopyEquiv C D) ↔ ∀ n, Nonempty (C.homology n ≅ D.homology n) := by
  constructor
  · rintro ⟨e⟩ n
    exact ⟨e.toHomologyIso n⟩
  · intro h
    exact ⟨homotopyEquiv_of_homologyIso R C D (fun n => Classical.choice (h n))⟩

end Classification


/-- The number of paired coordinates is precisely the rank of the actual
incoming boundary submodule. -/
theorem bRank_eq_finrank_boundary (n : ℤ) :
    bRank R C n = Module.finrank R (boundaryInCycles R C n) := by
  have h : Module.finrank R (boundaryInCycles R C n) = Fintype.card (Fin (bRank R C n)) :=
    Module.finrank_eq_card_basis (smith R C n).bN
  rw [Fintype.card_fin] at h
  exact h.symm

/-- The number of free unpaired cycle coordinates is the cycle rank minus
the incoming boundary rank, as in the textbook block decomposition. -/
theorem unpaired_count (n : ℤ) :
    Nat.card (Unpaired R C n) = zRank R C n - bRank R C n := by
  letI := Fintype.ofFinite (Unpaired R C n)
  letI := Fintype.ofFinite (Set.range (smith R C n).f)
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {i : Fin (zRank R C n) // i ∉ Set.range (smith R C n).f} = _
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_range,Fintype.card_fin]

/-- A paired unit contributes an actual zero quotient factor. Conversely a
nonunit paired factor is nontrivial in the same homology coordinates. -/
theorem coeffQuotient_subsingleton_iff_unit (n : ℤ) (j : Fin (bRank R C n)) :
    Subsingleton (R ⧸ coeffIdeal R C n j) ↔ IsUnit ((smith R C n).a j) := by
  rw [Submodule.Quotient.subsingleton_iff]
  change coeffIdeal R C n j = ⊤ ↔ _
  exact Ideal.span_singleton_eq_top

end
end MathLibrary.HomologicalAlgebra.PIDChainDiagonal
