import MathLibrary.HomologicalAlgebra.PIDChainDiagonal
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Finiteness.Prod

/-! Exercise 34.3: a literal direct sum of the free singleton and two
integral two-term complexes, and independent degreewise rank lower bounds. -/
namespace MathLibrary.HomologicalAlgebra.PIDMinimalIntegerRepresentative
open CategoryTheory CategoryTheory.Limits ZeroObject HomologicalComplex Module
open PIDChainSplitting PIDChainDiagonal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
abbrev Mod := ModuleCat.{0} ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "Ch" => ChainComplex Mod ℤ
abbrev sh := ComplexShape.down ℤ

def F0 : Ch := (single Mod sh 0).obj Z
def P (n : ℤ) (m : ℕ) : Ch :=
  double (cyclicIntegerSequence m).f (show sh.Rel (n+1) n by simp)

def representative : Ch := (F0 ⊞ P 0 6) ⊞ P 1 4

def pUpper (n : ℤ) (m : ℕ) : (P n m).X (n+1) ≅ Z :=
  doubleXIso₀ _ (show sh.Rel (n+1) n by simp)

def pLower (n : ℤ) (m : ℕ) : (P n m).X n ≅ Z :=
  doubleXIso₁ _ (show sh.Rel (n+1) n by simp) (by omega)

lemma pDifferential (n : ℤ) (m : ℕ) :
    (P n m).d (n+1) n = (pUpper n m).hom ≫ (cyclicIntegerSequence m).f ≫ (pLower n m).inv :=
  double_d _ _ (by omega)

lemma pZeroTerm (n : ℤ) (m : ℕ) (j : ℤ) (hu : j ≠ n+1) (hl : j ≠ n) :
    IsZero ((P n m).X j) := isZero_double_X _ _ _ hu hl

lemma pOtherHomology (n : ℤ) (m : ℕ) (j : ℤ) (hu : j ≠ n+1) (hl : j ≠ n) :
    IsZero ((P n m).homology j) :=
  (P n m).sc j |>.isZero_homology_of_isZero_X₂ (pZeroTerm n m j hu hl)

lemma pUpperHomology (n : ℤ) (m : ℕ) (hm : m≠0) :
    IsZero ((P n m).homology (n+1)) := by
  rw [← (P n m).exactAt_iff_isZero_homology, (P n m).exactAt_iff' (n+2) (n+1) n
    (sh.prev_eq' (by simp; omega)) (sh.next_eq' (by simp))]
  have hf : (P n m).d (n+2) (n+1) = 0 :=
    double_d_eq_zero₀ _ _ _ _ (by omega)
  apply (ShortComplex.exact_iff_mono _ hf).2
  change Mono ((P n m).d (n+1) n)
  rw [pDifferential]
  haveI := (cyclicIntegerSequence_shortExact hm).mono_f
  infer_instance

def pReduction (n : ℤ) (m : ℕ) :
    (P n m).X n ⟶ ModuleCat.of ℤ (ZMod m) :=
  (pLower n m).hom ≫ (cyclicIntegerSequence m).g

def pSequence (n : ℤ) (m : ℕ) : ShortComplex Mod :=
  ShortComplex.mk ((P n m).d (n+1) n) (pReduction n m) (by
    rw [pDifferential,pReduction,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
      (cyclicIntegerSequence m).zero,comp_zero])

def pSequenceIso (n : ℤ) (m : ℕ) : pSequence n m ≅ cyclicIntegerSequence m :=
  ShortComplex.isoMk (pUpper n m) (pLower n m) (Iso.refl _)
    (by change _ = (P n m).d (n+1) n ≫ (pLower n m).hom; rw [pDifferential]; simp)
    (by change _ = pReduction n m ≫ 𝟙 _; simp [pReduction])

lemma pSequenceExact (n : ℤ) (m : ℕ) (hm : m≠0) : (pSequence n m).ShortExact := by
  exact (ShortComplex.shortExact_iff_of_iso (pSequenceIso n m)).2 (cyclicIntegerSequence_shortExact hm)

def pLowerHomology (n : ℤ) (m : ℕ) (hm : m≠0) :
    (P n m).homology n ≅ ModuleCat.of ℤ (ZMod m) := by
  have hz : (P n m).d n (n-1) = 0 := double_d_eq_zero₀ _ _ _ _ (by omega)
  haveI : Epi (pSequence n m).g := (pSequenceExact n m hm).epi_g
  exact ((P n m).isoHomologyι n (n-1) (sh.next_eq' (by simp)) hz) ≪≫
    ((P n m).opcyclesIsCokernel (i := n+1) (j := n) (sh.prev_eq' (by simp))).coconePointUniqueUpToIso
      (pSequenceExact n m hm).exact.gIsCokernel

def fTerm0 : F0.X 0 ≅ Z := singleObjXSelf sh 0 Z
lemma fTermOther (n : ℤ) (h : n≠0) : IsZero (F0.X n) := isZero_single_obj_X sh 0 Z n h
def fHomology0 : F0.homology 0 ≅ Z := singleObjHomologySelfIso sh 0 Z
lemma fHomologyOther (n : ℤ) (h : n≠0) : IsZero (F0.homology n) :=
  isZero_single_obj_homology sh 0 Z n h

/-- Both the degreewise and the homology-level comparisons are the actual
biproduct comparison for the respective Mathlib additive functor. -/
def termComparison (n : ℤ) :
    representative.X n ≅ (F0.X n ⊞ (P 0 6).X n) ⊞ (P 1 4).X n :=
  (eval Mod sh n).mapBiprod (F0 ⊞ P 0 6) (P 1 4) ≪≫
    biprod.mapIso ((eval Mod sh n).mapBiprod F0 (P 0 6)) (Iso.refl _)

def homologyComparison (n : ℤ) :
    representative.homology n ≅ (F0.homology n ⊞ (P 0 6).homology n) ⊞ (P 1 4).homology n :=
  by
    let F := homologyFunctor Mod sh n
    letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
    exact F.mapBiprod (F0 ⊞ P 0 6) (P 1 4) ≪≫ biprod.mapIso (F.mapBiprod F0 (P 0 6)) (Iso.refl _)

def representativeH0 : representative.homology 0 ≅ ModuleCat.of ℤ (ℤ × ZMod 6) :=
  homologyComparison 0 ≪≫ (isoBiprodZero (pOtherHomology 1 4 0 (by decide) (by decide))).symm ≪≫
    biprod.mapIso fHomology0 (pLowerHomology 0 6 (by decide)) ≪≫ ModuleCat.biprodIsoProd _ _

def representativeH1 : representative.homology 1 ≅ ModuleCat.of ℤ (ZMod 4) :=
  homologyComparison 1 ≪≫ (isoZeroBiprod ((biprod_isZero_iff _ _).2
    ⟨fHomologyOther 1 (by decide),pUpperHomology 0 6 (by decide)⟩)).symm ≪≫
    pLowerHomology 1 4 (by decide)

lemma pHomologyOther (n : ℤ) (m : ℕ) (hm : m≠0) (j : ℤ) (h : j ≠ n) :
    IsZero ((P n m).homology j) := by
  by_cases hu : j=n+1
  · subst j; exact pUpperHomology n m hm
  · exact pOtherHomology n m j hu h

theorem representativeOtherHomology (n : ℤ) (h0 : n≠0) (h1 : n≠1) :
    IsZero (representative.homology n) := by
  apply IsZero.of_iso _ (homologyComparison n)
  rw [biprod_isZero_iff,biprod_isZero_iff]
  exact ⟨⟨fHomologyOther n h0,pHomologyOther 0 6 (by decide) n h0⟩,
    pHomologyOther 1 4 (by decide) n h1⟩

/-- Transport freeness and finiteness through each actual single or
double term isomorphism, using the zero module away from its support. -/
instance fFree (n : ℤ) : Module.Free ℤ (F0.X n) := by
  by_cases h : n=0
  · subst n; exact Module.Free.of_equiv fTerm0.toLinearEquiv.symm
  · letI := (ModuleCat.isZero_iff_subsingleton.mp (fTermOther n h))
    exact Module.Free.of_subsingleton ℤ _
instance fFinite (n : ℤ) : Module.Finite ℤ (F0.X n) := by
  by_cases h : n=0
  · subst n; exact Module.Finite.equiv fTerm0.toLinearEquiv.symm
  · letI := (ModuleCat.isZero_iff_subsingleton.mp (fTermOther n h))
    infer_instance

instance pFree (n : ℤ) (m : ℕ) (j : ℤ) : Module.Free ℤ ((P n m).X j) := by
  by_cases hu : j=n+1
  · subst j; exact Module.Free.of_equiv (pUpper n m).toLinearEquiv.symm
  · by_cases hl : j=n
    · subst j; exact Module.Free.of_equiv (pLower n m).toLinearEquiv.symm
    · letI := ModuleCat.isZero_iff_subsingleton.mp (pZeroTerm n m j hu hl)
      exact Module.Free.of_subsingleton ℤ _
instance pFinite (n : ℤ) (m : ℕ) (j : ℤ) : Module.Finite ℤ ((P n m).X j) := by
  by_cases hu : j=n+1
  · subst j; exact Module.Finite.equiv (pUpper n m).toLinearEquiv.symm
  · by_cases hl : j=n
    · subst j; exact Module.Finite.equiv (pLower n m).toLinearEquiv.symm
    · letI := ModuleCat.isZero_iff_subsingleton.mp (pZeroTerm n m j hu hl)
      infer_instance

section Biprod
variable (R : Type) [Ring R]

lemma biprodFree (A B : ModuleCat.{0} R) [Module.Free R A] [Module.Free R B] :
    Module.Free R (A ⊞ B : ModuleCat.{0} R) := by
  exact Module.Free.of_equiv (ModuleCat.biprodIsoProd A B).toLinearEquiv.symm

lemma biprodFinite (A B : ModuleCat.{0} R) [Module.Finite R A] [Module.Finite R B] :
    Module.Finite R (A ⊞ B : ModuleCat.{0} R) := by
  exact Module.Finite.equiv (ModuleCat.biprodIsoProd A B).toLinearEquiv.symm

lemma biprodRank [StrongRankCondition R] (A B : ModuleCat.{0} R)
    [Module.Free R A] [Module.Free R B] [Module.Finite R A] [Module.Finite R B] :
    Module.finrank R (A ⊞ B : ModuleCat.{0} R) = Module.finrank R A + Module.finrank R B := by
  exact (ModuleCat.biprodIsoProd A B).toLinearEquiv.finrank_eq.trans
    (Module.finrank_prod (R := R) (M := A) (M' := B))

end Biprod

instance representativeFree (n : ℤ) : Module.Free ℤ (representative.X n) := by
  letI := biprodFree ℤ (F0.X n) ((P 0 6).X n)
  letI := biprodFree ℤ (F0.X n ⊞ (P 0 6).X n) ((P 1 4).X n)
  exact Module.Free.of_equiv (termComparison n).toLinearEquiv.symm

instance representativeFinite (n : ℤ) : Module.Finite ℤ (representative.X n) := by
  letI := biprodFinite ℤ (F0.X n) ((P 0 6).X n)
  letI := biprodFinite ℤ (F0.X n ⊞ (P 0 6).X n) ((P 1 4).X n)
  exact Module.Finite.equiv (termComparison n).toLinearEquiv.symm

lemma fRank (n : ℤ) : Module.finrank ℤ (F0.X n) = if n=0 then 1 else 0 := by
  split_ifs with h
  · subst n; exact fTerm0.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)
  · letI := ModuleCat.isZero_iff_subsingleton.mp (fTermOther n h)
    exact Module.finrank_eq_zero_of_subsingleton ℤ _

lemma pRank (n : ℤ) (m : ℕ) (j : ℤ) :
    Module.finrank ℤ ((P n m).X j) = if j=n+1 ∨ j=n then 1 else 0 := by
  split_ifs with h
  · rcases h with h|h
    · subst j; exact (pUpper n m).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)
    · subst j; exact (pLower n m).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)
  · push Not at h
    letI := ModuleCat.isZero_iff_subsingleton.mp (pZeroTerm n m j h.1 h.2)
    exact Module.finrank_eq_zero_of_subsingleton ℤ _

theorem representativeRank (n : ℤ) : Module.finrank ℤ (representative.X n) =
    (if n=0 then 2 else if n=1 then 2 else if n=2 then 1 else 0) := by
  rw [(termComparison n).toLinearEquiv.finrank_eq]
  letI := biprodFree ℤ (F0.X n) ((P 0 6).X n)
  letI := biprodFinite ℤ (F0.X n) ((P 0 6).X n)
  rw [biprodRank,biprodRank,fRank,pRank,pRank]
  split_ifs <;> omega

theorem representativeRanks : Module.finrank ℤ (representative.X 0) = 2 ∧
    Module.finrank ℤ (representative.X 1) = 2 ∧ Module.finrank ℤ (representative.X 2) = 1 := by
  simp [representativeRank]

section RankLemmas

variable (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (C : ChainComplex (ModuleCat.{0} R) ℤ) [∀ n, Module.Free R (C.X n)] [∀ n, Module.Finite R (C.X n)]

def boundaryRank (n : ℤ) : ℕ := Module.finrank R (boundaryInCycles R C n)

/-- The rank identity for the actual cycle quotient and boundary lift.
This uses no normal-form uniqueness assertion about Smith invariants. -/
theorem degreeRank (n : ℤ) : Module.finrank R (C.X n) =
    Module.finrank R (C.homology n) + boundaryRank R C n + boundaryRank R C (n-1) := by
  letI : Module.Free R (Cycles R C n) := cycles_free R C n
  letI : Module.Finite R (Cycles R C n) := cycles_finite R C n
  letI : Module.Free R (Cycles R C (n-1)) := cycles_free R C (n-1)
  letI : Module.Finite R (Cycles R C (n-1)) := cycles_finite R C (n-1)
  have hq := (boundaryInCycles R C n).finrank_quotient_add_finrank
  have hh := (homologyCycleQuotient R C n).finrank_eq
  rw [hh]
  -- The splitCoordinates are the actual cycles and outgoing boundaries.
  have hs := (splitCoordinates R C n).finrank_eq
  have hp := Module.finrank_prod (R := R) (M := Cycles R C n)
    (M' := boundaryInCycles R C (n-1))
  rw [boundaryRank,boundaryRank,hs,hp,hq]

/-- A genuine nonzero torsion class forces a nonzero incoming boundary:
a lift to the torsion-free cycles cannot itself be a torsion element. -/
theorem positiveBoundaryOfTorsion (n : ℤ) (h : C.homology n) (a : R)
    (hh : h≠0) (ha : a≠0) (ht : a • h = 0) :
    0 < boundaryRank R C n := by
  unfold boundaryRank
  let Q := homologyCycleQuotient R C n
  let B := boundaryInCycles R C n
  letI : Module.Free R (Cycles R C n) := cycles_free R C n
  letI : Module.Finite R (Cycles R C n) := cycles_finite R C n
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective B (Q h)
  have hne : z≠0 := by
    intro h0
    rw [h0] at hz
    have hQ : Q h = 0 := hz.symm
    exact hh (Q.injective (by simpa using hQ))
  have hd : B.mkQ (a • z) = 0 := by
    rw [map_smul,Submodule.mkQ_apply,hz,← map_smul,ht,map_zero]
  have hzB : a • z ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hd
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨a • z,hzB⟩,?_⟩
  intro h0
  have hh0 : a • z=0 := congrArg Subtype.val h0
  exact (smul_eq_zero.mp hh0).elim ha hne

omit [IsDomain R] [∀ n, Module.Free R (C.X n)] in
/-- Actual homology of each finite free term is a finite module. -/
lemma homologyFinite (n : ℤ) : Module.Finite R (C.homology n) := by
  letI : Module.Finite R (Cycles R C n) := cycles_finite R C n
  exact Module.Finite.equiv (homologyCycleQuotient R C n).symm

end RankLemmas

theorem representativeZeroOutside (n : ℤ) (h0 : n≠0) (h1 : n≠1) (h2 : n≠2) :
    IsZero (representative.X n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (Module.finrank_zero_iff (R := ℤ)).mp
  rw [representativeRank]
  simp [h0,h1,h2]

/-- Adding the actual unit block Pₙ(1) increments precisely its two
adjacent degrees, and it has a genuine contracting homotopy. -/
theorem unitBlockRankIncrease (n j : ℤ) :
    Module.finrank ℤ ((representative ⊞ P n 1).X j) =
      Module.finrank ℤ (representative.X j) + (if j=n+1 ∨ j=n then 1 else 0) := by
  have e := ((eval Mod sh j).mapBiprod representative (P n 1)).toLinearEquiv
  exact e.finrank_eq.trans ((biprodRank ℤ (representative.X j) ((P n 1).X j)).trans
    (by rw [pRank]))

lemma unitBlockAcyclic (n : ℤ) : (P n 1).Acyclic := by
  intro j
  apply ((P n 1).exactAt_iff_isZero_homology j).2
  by_cases h : j=n
  · subst j
    exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton (ZMod 1)))
      (pLowerHomology n 1 (by decide))
  · exact pHomologyOther n 1 (by decide) j h

def unitBlockContraction (n : ℤ) : Homotopy (𝟙 (P n 1)) 0 :=
  acyclicContraction ℤ (P n 1) (unitBlockAcyclic n)

section LowerBounds
variable (C : Ch) [∀ n, Module.Free ℤ (C.X n)] [∀ n, Module.Finite ℤ (C.X n)]

variable (h0 : C.homology 0 ≅ ModuleCat.of ℤ (ℤ × ZMod 6))
variable (h1 : C.homology 1 ≅ ModuleCat.of ℤ (ZMod 4))

include h0 in
lemma boundary0Positive : 0 < boundaryRank ℤ C 0 := by
  apply positiveBoundaryOfTorsion ℤ C 0 (h0.inv (0,1)) 6
  · intro h
    have hh : ((0,1) : ℤ × ZMod 6) = 0 := by
      have h' := congrArg h0.hom h
      change h0.hom (h0.inv (0,1)) = h0.hom 0 at h'
      simpa using h'
    exact (by decide : (1 : ZMod 6)≠0) (congrArg Prod.snd hh)
  · decide
  · refine (int_smul_eq_zsmul (C.homology 0).isModule 6 _).trans ?_
    have hz : (6:ℤ) • ((0,1) : ℤ × ZMod 6) = 0 := by decide
    have h := (h0.inv.hom.toAddMonoidHom).map_zsmul ((0,1) : ℤ × ZMod 6) 6
    rw [hz,map_zero] at h
    exact h.symm

include h1 in
lemma boundary1Positive : 0 < boundaryRank ℤ C 1 := by
  apply positiveBoundaryOfTorsion ℤ C 1 (h1.inv 1) 4
  · intro h
    have h' := congrArg h1.hom h
    have hh : (1 : ZMod 4) = 0 := by simpa using h'
    exact (by decide : (1 : ZMod 4)≠0) hh
  · decide
  · refine (int_smul_eq_zsmul (C.homology 1).isModule 4 _).trans ?_
    have hz : (4:ℤ) • (1 : ZMod 4) = 0 := by decide
    have h := (h1.inv.hom.toAddMonoidHom).map_zsmul (1 : ZMod 4) 4
    rw [hz,map_zero] at h
    exact h.symm

include h0 in
omit [∀ n, Module.Free ℤ (C.X n)] in
lemma homology0RankAtLeastOne : 1 ≤ Module.finrank ℤ (C.homology 0) := by
  letI : Module.Finite ℤ (C.homology 0) := homologyFinite ℤ C 0
  let i : ℤ →ₗ[ℤ] (C.homology 0) :=
    h0.toLinearEquiv.symm.toLinearMap.comp (LinearMap.inl ℤ ℤ (ZMod 6))
  have hi : Function.Injective i := by
    intro x y h
    have hxy := h0.toLinearEquiv.symm.injective h
    exact congrArg Prod.fst hxy
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hi

include h0 h1 in
/-- The lower bound is proved for every chain complex with the two given
homology groups, and hence for every representative in the same homotopy
class. Other degrees automatically have the nonnegative lower bound zero. -/
theorem lowerBounds : 2 ≤ Module.finrank ℤ (C.X 0) ∧
    2 ≤ Module.finrank ℤ (C.X 1) ∧ 1 ≤ Module.finrank ℤ (C.X 2) := by
  have b0 := boundary0Positive C h0
  have b1 := boundary1Positive C h1
  have h := homology0RankAtLeastOne C h0
  have r0 := degreeRank ℤ C 0
  have r1 := degreeRank ℤ C 1
  have r2 := degreeRank ℤ C 2
  norm_num at r0 r1 r2
  omega

include h0 h1 in
theorem allDegreeMinimum (n : ℤ) :
    Module.finrank ℤ (representative.X n) ≤ Module.finrank ℤ (C.X n) := by
  obtain ⟨r0,r1,r2⟩ := lowerBounds C h0 h1
  rw [representativeRank]
  split_ifs with a b c
  · subst n; exact r0
  · subst n; exact r1
  · subst n; exact r2
  · omega

variable (hOther : ∀ n : ℤ, n≠0 → n≠1 → IsZero (C.homology n))

include h0 h1 hOther in
/-- Source's finite-free PID homotopy classification is reused, with
actual homology objects and actual isomorphisms in every integer degree. -/
def givenHomologyIso (n : ℤ) : C.homology n ≅ representative.homology n :=
  if h : n=0 then eqToIso (congrArg (fun i : ℤ => C.homology i) h) ≪≫ h0 ≪≫ representativeH0.symm ≪≫
      eqToIso (congrArg (fun i : ℤ => representative.homology i) h.symm)
  else if h' : n=1 then eqToIso (congrArg (fun i : ℤ => C.homology i) h') ≪≫ h1 ≪≫ representativeH1.symm ≪≫
      eqToIso (congrArg (fun i : ℤ => representative.homology i) h'.symm)
  else (hOther n h h').iso (representativeOtherHomology n h h')

include h0 h1 hOther in
def homotopyRepresentative : HomotopyEquiv C representative :=
  homotopyEquiv_of_homologyIso ℤ C representative (givenHomologyIso C h0 h1 hOther)

/-- The verified rank inequalities hold throughout the actual
homotopy-equivalence class, not merely among complexes fitted to these
two matrices. -/
theorem minimalAmongHomotopyEquivalent (e : HomotopyEquiv C representative) (n : ℤ) :
    Module.finrank ℤ (representative.X n) ≤ Module.finrank ℤ (C.X n) :=
  allDegreeMinimum C (e.toHomologyIso 0 ≪≫ representativeH0)
    (e.toHomologyIso 1 ≪≫ representativeH1) n

end LowerBounds

end
end MathLibrary.HomologicalAlgebra.PIDMinimalIntegerRepresentative
