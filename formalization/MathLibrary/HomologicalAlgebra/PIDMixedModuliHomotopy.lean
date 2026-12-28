import MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples
import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Tactic

/-! # Actual mixed-modulus homotopy classes
Exercise 35.1: actual P₀(6)→P₀(9) and P₀(6)→P₁(9) HomotopyCategory
groups, generators, and the genuine homology coordinate. -/
namespace MathLibrary.HomologicalAlgebra.PIDMixedModuliHomotopy

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex ZeroObject
open MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

local notation "Mod" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ

/-- All actual same-degree maps between the specified blocks use the
integer parameter multiplying the true coefficients 3 and 2. -/
def same69 (r : ℤ) : P0 6 ⟶ P0 9 :=
  sameMap 6 9 (3*r) (2*r) (by ring)

theorem same69_components (r : ℤ) :
    (same69 r).f 0 = intMul (3*r) ∧ (same69 r).f 1 = intMul (2*r) := ⟨rfl,rfl⟩

theorem same69_all_maps (f : P0 6 ⟶ P0 9) :
    ∃ r : ℤ, f = same69 r := by
  let u : Z ⟶ Z := f.f 0
  let v : Z ⟶ Z := f.f 1
  have h := f.comm 1 0
  change v ≫ intMul 9 = intMul 6 ≫ u at h
  have h' := congrArg (fun g : Z ⟶ Z => g.hom 1) h
  change 9*v.hom 1 = u.hom (6*1) at h'
  simp only [mul_one] at h'
  rw [intMap_eval u 6] at h'
  let r := u.hom 1 / 3
  have hu : u.hom 1=3*r := by dsimp [r]; omega
  have hv : v.hom 1=2*r := by dsimp [r]; omega
  refine ⟨r,?_⟩
  ext i : 1
  rcases i with _|_|i
  · change u = intMul (3*r)
    rw [intMap_eq u,hu]
  · change v = intMul (2*r)
    rw [intMap_eq v,hv]
  · exact (isZero_zero Mod).eq_of_src _ _

def same69HComp (c : ℤ) : ∀ i j, p0Obj i ⟶ p0Obj j
  | 0,1 => intMul c
  | _,_ => 0

def same69Homotopy (c : ℤ) : Homotopy (same69 (3*c)) 0 where
  hom := same69HComp c
  zero i j h := by
    rcases i with _|i
    · rcases j with _|_|j
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm i := by
    rcases i with _|_|i
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,P0_d]
      change intMul (3*(3*c)) = (0 : Z ⟶ Z) + (intMul c ≫ intMul 9) + (0 : Z ⟶ Z)
      rw [intMul_comp,zero_add,add_zero]
      congr 1
      ring
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,P0_d]
      change intMul (2*(3*c)) = (intMul 6 ≫ intMul c) +
        ((0 : Z ⟶ (0 : Mod)) ≫ (0 : (0 : Mod) ⟶ Z)) + (0 : Z ⟶ Z)
      rw [intMul_comp,comp_zero,add_zero,add_zero]
      congr 1
      ring
    · exact (isZero_zero Mod).eq_of_src _ _

/-- The actual null-homotopy criterion for the same-degree parameter. -/
theorem same69_homotopic_zero_iff (r : ℤ) :
    Nonempty (Homotopy (same69 r) 0) ↔ (3:ℤ)∣r := by
  constructor
  · rintro ⟨h⟩
    have hh := h.comm 0
    rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,P0_d] at hh
    let t : Z ⟶ Z := h.hom 0 1
    change intMul (3*r) = (0 : Z ⟶ Z)+(t ≫ intMul 9)+(0 : Z ⟶ Z) at hh
    simp only [zero_add,add_zero] at hh
    have hv := congrArg (fun f : Z ⟶ Z => f.hom 1) hh
    change (3*r)*1 = 9*t.hom 1 at hv
    simp only [mul_one] at hv
    exact ⟨t.hom 1,by omega⟩
  · rintro ⟨c,rfl⟩
    exact ⟨same69Homotopy c⟩

/-- An actual adjacent-degree homotopy uses the Bézout combination
6·(-c)+9·c=3c of the two true differentials. -/
def adjacent69HComp (c : ℤ) : ∀ i j, p0Obj i ⟶ p1Obj j
  | 0,1 => intMul (-c)
  | 1,2 => intMul c
  | _,_ => 0

def adjacent69Homotopy (c : ℤ) : Homotopy (adjacent01 6 9 (3*c)) 0 where
  hom := adjacent69HComp c
  zero i j h := by
    rcases i with _|_|i
    · rcases j with _|_|j
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rcases j with _|_|_|j
      · rfl
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm i := by
    rcases i with _|_|i
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,P1_d]
      change (0 : Z ⟶ (0 : Mod)) = (0 : Z ⟶ (0 : Mod)) +
        (intMul (-c) ≫ (0 : Z ⟶ (0 : Mod)))+(0 : Z ⟶ (0 : Mod))
      simp only [comp_zero,add_zero]
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,P1_d]
      change intMul (3*c) = (intMul 6 ≫ intMul (-c)) + (intMul c ≫ intMul 9) + (0 : Z ⟶ Z)
      rw [intMul_comp,intMul_comp,add_zero,← intMul_add]
      congr 1
      ring
    · exact (isZero_zero Mod).eq_of_src _ _

theorem adjacent69_homotopic_zero_iff (r : ℤ) :
    Nonempty (Homotopy (adjacent01 6 9 r) 0) ↔ (3:ℤ)∣r := by
  constructor
  · rintro ⟨h⟩
    have hh := h.comm 1
    rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,P1_d] at hh
    let t : Z ⟶ Z := h.hom 0 1
    let u : Z ⟶ Z := h.hom 1 2
    change intMul r = (intMul 6 ≫ t)+(u ≫ intMul 9)+(0 : Z ⟶ Z) at hh
    simp only [add_zero] at hh
    have hv := congrArg (fun f : Z ⟶ Z => f.hom 1) hh
    change r*1 = t.hom (6*1)+9*u.hom 1 at hv
    simp only [mul_one] at hv
    rw [intMap_eval t 6] at hv
    refine ⟨2*t.hom 1+3*u.hom 1,?_⟩
    rw [hv]
    ring
  · rintro ⟨c,rfl⟩
    exact ⟨adjacent69Homotopy c⟩

def same69Linear : ℤ →ₗ[ℤ] (P0 6 ⟶ P0 9) where
  toFun := same69
  map_add' r s := by
    ext i : 1
    rcases i with _|_|i
    · change intMul (3*(r+s)) = intMul (3*r)+intMul (3*s)
      rw [mul_add,intMul_add]
    · change intMul (2*(r+s)) = intMul (2*r)+intMul (2*s)
      rw [mul_add,intMul_add]
    · exact (isZero_zero Mod).eq_of_src _ _
  map_smul' r s := by
    ext i : 1
    rcases i with _|_|i
    · change intMul (3*(r*s)) = r • intMul (3*s)
      rw [← intMul_smul]
      congr 1
      ring
    · change intMul (2*(r*s)) = r • intMul (2*s)
      rw [← intMul_smul]
      congr 1
      ring
    · exact (isZero_zero Mod).eq_of_src _ _

def adjacent69Linear : ℤ →ₗ[ℤ] (P0 6 ⟶ P1 9) where
  toFun := adjacent01 6 9
  map_add' r s := by
    ext i : 1
    rcases i with _|_|i
    · exact (isZero_zero Mod).eq_of_tgt _ _
    · change intMul (r+s) = intMul r+intMul s
      exact intMul_add r s
    · exact (isZero_zero Mod).eq_of_src _ _
  map_smul' r s := by
    ext i : 1
    rcases i with _|_|i
    · exact (isZero_zero Mod).eq_of_tgt _ _
    · change intMul (r*s) = r • intMul s
      exact intMul_smul r s
    · exact (isZero_zero Mod).eq_of_src _ _

abbrev HSame69 := Q.obj (P0 6) ⟶ Q.obj (P0 9)
abbrev HAdjacent69 := Q.obj (P0 6) ⟶ Q.obj (P1 9)

def same69ClassMap : ℤ →ₗ[ℤ] HSame69 :=
  (Q.mapLinearMap ℤ).comp same69Linear

def adjacent69ClassMap : ℤ →ₗ[ℤ] HAdjacent69 :=
  (Q.mapLinearMap ℤ).comp adjacent69Linear

theorem same69ClassMap_apply (r : ℤ) : same69ClassMap r = Q.map (same69 r) := rfl
theorem adjacent69ClassMap_apply (r : ℤ) : adjacent69ClassMap r = Q.map (adjacent01 6 9 r) := rfl

theorem same69Class_ker :
    LinearMap.ker same69ClassMap = (Ideal.span {(3:ℤ)} : Submodule ℤ ℤ) := by
  ext r
  change Q.map (same69 r) = 0 ↔ r∈Ideal.span {(3:ℤ)}
  rw [HomotopyCategory.quotient_map_eq_zero_iff,same69_homotopic_zero_iff,Ideal.mem_span_singleton]

theorem adjacent69Class_ker :
    LinearMap.ker adjacent69ClassMap = (Ideal.span {(3:ℤ)} : Submodule ℤ ℤ) := by
  ext r
  change Q.map (adjacent01 6 9 r) = 0 ↔ r∈Ideal.span {(3:ℤ)}
  rw [HomotopyCategory.quotient_map_eq_zero_iff,adjacent69_homotopic_zero_iff,Ideal.mem_span_singleton]

theorem same69Class_surj : Function.Surjective same69ClassMap := by
  intro u
  let f : P0 6 ⟶ P0 9 := Q.preimage u
  obtain ⟨r,hr⟩ := same69_all_maps f
  refine ⟨r,?_⟩
  rw [same69ClassMap_apply,← hr]
  exact Q.map_preimage u

theorem adjacent69Class_surj : Function.Surjective adjacent69ClassMap := by
  intro u
  let f : P0 6 ⟶ P1 9 := Q.preimage u
  refine ⟨(show Z ⟶ Z from f.f 1).hom 1,?_⟩
  rw [adjacent69ClassMap_apply,← adjacent01_all_maps 6 9 f]
  exact Q.map_preimage u

/-- Both actual mixed-modulus HomotopyCategory Hom modules are ZMod 3. -/
def same69Iso : ZMod 3 ≃ₗ[ℤ] HSame69 :=
  residueIso 3 same69ClassMap same69Class_ker same69Class_surj

def adjacent69Iso : ZMod 3 ≃ₗ[ℤ] HAdjacent69 :=
  residueIso 3 adjacent69ClassMap adjacent69Class_ker adjacent69Class_surj

theorem same69Iso_cast (r : ℤ) : same69Iso (r : ZMod 3) = Q.map (same69 r) :=
  residueIso_cast 3 same69ClassMap same69Class_ker same69Class_surj r

theorem adjacent69Iso_cast (r : ℤ) : adjacent69Iso (r : ZMod 3) = Q.map (adjacent01 6 9 r) :=
  residueIso_cast 3 adjacent69ClassMap adjacent69Class_ker adjacent69Class_surj r

theorem same_generator_class : same69Iso (1 : ZMod 3) = Q.map (same69 1) := same69Iso_cast 1

theorem adjacent_generator_class : adjacent69Iso (1 : ZMod 3) = Q.map (adjacent01 6 9 1) := adjacent69Iso_cast 1

theorem same_generator_nonzero : Q.map (same69 1) ≠ 0 := by
  rw [← same_generator_class]
  exact same69Iso.map_ne_zero_iff.mpr (by decide)

theorem adjacent_generator_nonzero : Q.map (adjacent01 6 9 1) ≠ 0 := by
  rw [← adjacent_generator_class]
  exact adjacent69Iso.map_ne_zero_iff.mpr (by decide)

/-- Every actual adjacent map is a genuine homology-zero map. -/
theorem adjacent69_homology_zero (r : ℤ) (i : ℕ) :
    homologyMap (adjacent01 6 9 r) i = 0 := by
  apply p0_upper_homology_zero 6 (by decide) (adjacent01 6 9 r) _ i
  intro j hj
  rcases j with _|_|n
  · rfl
  · exact (hj rfl).elim
  · rfl


/-- The actual annihilator subgroup in ZMod 9, using the genuine
integer-module scalar multiplication. -/
abbrev KilledSix := LinearMap.ker ((6 : ℤ) • (LinearMap.id : ZMod 9 →ₗ[ℤ] ZMod 9))

def torsionCoordinate : ZMod 3 ≃+ KilledSix :=
  zmod_multiplication_kernel_gcd 6 9 (by decide)

theorem torsionCoordinate_cast (r : ℤ) :
    (torsionCoordinate (r : ZMod 3)).val = ((3*r : ℤ) : ZMod 9) :=
  zmod_multiplication_kernel_gcd_intCast 6 9 (by decide) r

theorem killedSix_values (x : ZMod 9) :
    (6:ℤ) • x=0 ↔ x=0 ∨ x=3 ∨ x=6 := by
  obtain ⟨r,hr⟩ := ZMod.intCast_surjective x
  rw [← hr,zsmul_eq_mul,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (9:ℤ) ∣ 6*r ↔ (r : ZMod 9)=((0:ℤ):ZMod 9) ∨ (r : ZMod 9)=((3:ℤ):ZMod 9) ∨ (r : ZMod 9)=((6:ℤ):ZMod 9)
  rw [ZMod.intCast_eq_intCast_iff' r 0 9,ZMod.intCast_eq_intCast_iff' r 3 9,ZMod.intCast_eq_intCast_iff' r 6 9]
  omega

/-- The same-degree actual HomotopyCategory Hom is genuinely the
annihilator subgroup (ZMod 9)[6]. -/
def same69TorsionIso : HSame69 ≃ₗ[ℤ] KilledSix :=
  same69Iso.symm.trans torsionCoordinate.toIntLinearEquiv

theorem same69TorsionIso_cast (r : ℤ) :
    (same69TorsionIso (Q.map (same69 r))).val = ((3*r : ℤ) : ZMod 9) := by
  rw [← same69Iso_cast]
  change (torsionCoordinate (same69Iso.symm (same69Iso (r : ZMod 3)))).val = _
  rw [LinearEquiv.symm_apply_apply,torsionCoordinate_cast]

/-- The actual two-generator ideal is exactly its gcd ideal. -/
theorem mixedIdeal :
    Ideal.span ({6,9} : Set ℤ) = Ideal.span {(3:ℤ)} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · change (6:ℤ) ∈ Ideal.span {(3:ℤ)}
      rw [Ideal.mem_span_singleton]
      decide
    · change (9:ℤ) ∈ Ideal.span {(3:ℤ)}
      rw [Ideal.mem_span_singleton]
      decide
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have h6 : (6:ℤ) ∈ Ideal.span ({6,9} : Set ℤ) := Ideal.subset_span (by simp)
    have h9 : (9:ℤ) ∈ Ideal.span ({6,9} : Set ℤ) := Ideal.subset_span (by simp)
    have h := (Ideal.span ({6,9} : Set ℤ)).sub_mem h9 h6
    norm_num at h
    exact h

/-- The adjacent group is also genuinely the original quotient ℤ/(6,9),
not merely a numerical size calculation. -/
def adjacentIdealIso : (ℤ ⧸ Ideal.span ({6,9} : Set ℤ)) ≃ₗ[ℤ] HAdjacent69 :=
  ((Submodule.quotEquivOfEq _ _ (congrArg (fun I : Ideal ℤ => (I : Submodule ℤ ℤ)) mixedIdeal)).trans
    (Int.quotientSpanNatEquivZMod 3).toAddEquiv.toIntLinearEquiv).trans adjacent69Iso

theorem adjacentIdealIso_mk (r : ℤ) :
    adjacentIdealIso (Ideal.Quotient.mk (Ideal.span ({6,9} : Set ℤ)) r) =
      Q.map (adjacent01 6 9 r) := by
  unfold adjacentIdealIso
  change adjacent69Iso ((Int.quotientSpanNatEquivZMod 3)
    ((Submodule.quotEquivOfEq (Ideal.span ({6,9} : Set ℤ) : Submodule ℤ ℤ)
      (Ideal.span {(3:ℤ)} : Submodule ℤ ℤ)
      (congrArg (fun I : Ideal ℤ => (I : Submodule ℤ ℤ)) mixedIdeal))
      (Submodule.Quotient.mk (p := (Ideal.span ({6,9} : Set ℤ) : Submodule ℤ ℤ)) r))) = _
  rw [Submodule.quotEquivOfEq_mk]
  have h : (Int.quotientSpanNatEquivZMod 3) (Ideal.Quotient.mk (Ideal.span {(3:ℤ)}) r) =
      (r : ZMod 3) := congrArg (fun f : ℤ →+* ZMod 3 => f r)
        (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 3)
  change adjacent69Iso ((Int.quotientSpanNatEquivZMod 3)
    (Ideal.Quotient.mk (Ideal.span {(3:ℤ)}) r)) = _
  rw [h,adjacent69Iso_cast]

/-- Real degree-zero homology is the ordinary cyclic residue module. -/
def H0Iso (a : ℕ) (ha : a≠0) :
    (P0 a).homology 0 ≅ ModuleCat.of ℤ (ZMod a) :=
  (P0 a).isoHomologyι₀ ≪≫ p0OpcyclesIso a ha

/-- Actual degree-zero homology class of a literal degree-zero chain. -/
def H0Representative (a : ℕ) : (P0 a).X 0 ⟶ (P0 a).homology 0 :=
  (P0 a).pOpcycles 0 ≫ (P0 a).isoHomologyι₀.inv

theorem H0Representative_comm (a : ℕ) (ha : a≠0) :
    H0Representative a ≫ (H0Iso a ha).hom = (cyclicIntegerSequence a).g := by
  simp only [H0Representative,H0Iso,Iso.trans_hom,assoc,Iso.inv_hom_id_assoc,p0OpcyclesIso_comm]

theorem H0Representative_coordinate (a : ℕ) (ha : a≠0) (r : ℤ) :
    (H0Iso a ha).hom (H0Representative a (show (P0 a).X 0 from r)) = (r : ZMod a) := by
  exact ConcreteCategory.congr_hom (H0Representative_comm a ha) r

theorem H0Representative_natural (a b : ℕ) (f : P0 a ⟶ P0 b) :
    H0Representative a ≫ homologyMap f 0 = f.f 0 ≫ H0Representative b := by
  apply (cancel_mono ((P0 b).isoHomologyι₀.hom)).1
  change (H0Representative a ≫ homologyMap f 0) ≫ (P0 b).homologyι 0 =
    (f.f 0 ≫ H0Representative b) ≫ (P0 b).homologyι 0
  rw [assoc,homologyι_naturality]
  change (H0Representative a ≫ (P0 a).isoHomologyι₀.hom) ≫ opcyclesMap f 0 =
    (f.f 0 ≫ H0Representative b) ≫ (P0 b).isoHomologyι₀.hom
  simp only [H0Representative,assoc,Iso.inv_hom_id,comp_id,p_opcyclesMap]

theorem H0Representative_one (a : ℕ) (ha : a≠0) :
    H0Representative a (show (P0 a).X 0 from (1:ℤ)) = (H0Iso a ha).inv 1 := by
  apply (ModuleCat.mono_iff_injective (H0Iso a ha).hom).1 inferInstance
  rw [H0Representative_coordinate,(H0Iso a ha).inv_hom_id_apply]
  exact Int.cast_one

/-- Actual homology map sends the generator 1 mod6 to the lower scalar
coefficient 3r mod9. Thus its homotopy-class coordinate is genuinely
visible in degree-zero homology. -/
theorem same69_H0_on_one (r : ℤ) :
    (H0Iso 9 (by decide)).hom
      (homologyMap (same69 r) 0 ((H0Iso 6 (by decide)).inv 1)) =
      ((3*r : ℤ) : ZMod 9) := by
  rw [← H0Representative_one 6 (by decide)]
  have h := ConcreteCategory.congr_hom (H0Representative_natural 6 9 (same69 r))
    (show (P0 6).X 0 from (1:ℤ))
  change homologyMap (same69 r) 0 (H0Representative 6 (show (P0 6).X 0 from (1:ℤ))) =
    H0Representative 9 (intMul (3*r) (1:ℤ)) at h
  rw [h]
  change (H0Iso 9 (by decide)).hom
    (H0Representative 9 (show (P0 9).X 0 from (3*r)*1)) = _
  rw [H0Representative_coordinate]
  exact congrArg (fun q : ℤ => (q : ZMod 9)) (mul_one (3*r))

theorem same_generator_H0 :
    (H0Iso 9 (by decide)).hom
      (homologyMap (same69 1) 0 ((H0Iso 6 (by decide)).inv 1)) = (3 : ZMod 9) := by
  simpa using same69_H0_on_one 1

theorem same_generator_homology_nonzero : homologyMap (same69 1) 0 ≠ 0 := by
  intro hz
  have h := same_generator_H0
  rw [hz] at h
  change (H0Iso 9 (by decide)).hom 0 = (3 : ZMod 9) at h
  rw [map_zero] at h
  exact (by decide : (0:ZMod 9)≠3) h

/-- In particular the abstract-looking annihilator coordinate is the
actual visible degree-zero homology action on the cyclic generator. -/
theorem same69_class_detected (r : ℤ) :
    (same69TorsionIso (Q.map (same69 r))).val =
      (H0Iso 9 (by decide)).hom (homologyMap (same69 r) 0 ((H0Iso 6 (by decide)).inv 1)) := by
  rw [same69TorsionIso_cast,same69_H0_on_one]

end
end MathLibrary.HomologicalAlgebra.PIDMixedModuliHomotopy
