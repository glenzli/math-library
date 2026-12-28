import MathLibrary.HomologicalAlgebra.HeisenbergTwistedCohomology
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.HeisenbergCupPairing

open CategoryTheory CategoryTheory.Category Limits
open MathLibrary.HomologicalAlgebra.HeisenbergTwistedCohomology
open scoped Matrix
noncomputable section
variable (k : Type*) [Field k]

abbrev C := CE k 0
abbrev H (n : ℕ) := (C k).homology n

theorem D0_zero : D0 k 0 = 0 := by
  apply LinearMap.ext
  intro a
  apply (coord1 k).injective
  change coord1 k (D0 k 0 a) = coord1 k 0
  rw [D0_coord,map_zero]
  funext i; fin_cases i <;> simp

theorem D2_zero : D2 k 0 = 0 := by
  apply LinearMap.ext
  intro a
  apply (coord3 k).injective
  change coord3 k (D2 k 0 a) = coord3 k 0
  rw [D2_coord,map_zero]
  simp

abbrev Z1 := (D1 k 0).ker
abbrev Q2 := Co k 2 ⧸ (D1 k 0).range

theorem closed1_iff (a : Co k 1) : a ∈ Z1 k ↔ coord1 k a 2 = 0 := by
  constructor
  · intro ha
    have hh := congrArg (coord2 k) (LinearMap.mem_ker.mp ha)
    rw [D1_coord,map_zero] at hh
    have he := congrFun hh 0
    change 0*coord1 k a 1-coord1 k a 2 = 0 at he
    simpa using he
  · intro ha
    apply LinearMap.mem_ker.mpr
    apply (coord2 k).injective
    rw [D1_coord,map_zero]
    funext i; fin_cases i <;> simp [ha]

theorem boundary2_iff (a : Co k 2) :
    a ∈ (D1 k 0).range ↔ coord2 k a 1 = 0 ∧ coord2 k a 2 = 0 := by
  constructor
  · rintro ⟨b,rfl⟩
    rw [D1_coord]
    simp
  · rintro ⟨h1,h2⟩
    refine ⟨(coord1 k).symm ![0,0,-coord2 k a 0], (coord2 k).injective ?_⟩
    rw [D1_coord,LinearEquiv.apply_symm_apply]
    funext i; fin_cases i <;> simp [h1,h2]

noncomputable def S1 : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (0 : Obj k 0 ⟶ Obj k 1) (ModuleCat.ofHom (D1 k 0)) (zero_comp)

noncomputable def S2 : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (ModuleCat.ofHom (D1 k 0)) (0 : Obj k 2 ⟶ Obj k 3) (comp_zero)

noncomputable def sc1Iso : (C k).sc' 0 1 2 ≅ S1 k :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ 0 = (C k).d 0 (0+1) ≫ 𝟙 _
      rw [id_comp,comp_id,CE_d0,D0_zero]
      rfl)
    (by
      change 𝟙 _ ≫ ModuleCat.ofHom (D1 k 0) = (C k).d 1 (1+1) ≫ 𝟙 _
      rw [id_comp,comp_id,CE_d1])

noncomputable def sc2Iso : (C k).sc' 1 2 3 ≅ S2 k :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ ModuleCat.ofHom (D1 k 0) = (C k).d 1 (1+1) ≫ 𝟙 _
      rw [id_comp,comp_id,CE_d1])
    (by
      change 𝟙 _ ≫ 0 = (C k).d 2 (2+1) ≫ 𝟙 _
      rw [id_comp,comp_id,CE_d2,D2_zero]
      rfl)

/-- Actual H¹ is the true kernel, since there are no degree-one boundaries. -/
noncomputable def H1ZIso : H k 1 ≅ ModuleCat.of k (Z1 k) :=
  (C k).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (sc1Iso k) ≪≫
    (S1 k).leftHomologyIso.symm ≪≫
    ((S1 k).cyclesIsoLeftHomology rfl).symm ≪≫
    (S1 k).moduleCatCyclesIso

/-- Actual H² is the true quotient by the range of D¹, since D²=0. -/
noncomputable def H2QIso : H k 2 ≅ ModuleCat.of k (Q2 k) :=
  (C k).homologyIsoSc' 1 2 3 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (sc2Iso k) ≪≫
    (S2 k).rightHomologyIso.symm ≪≫
    ((S2 k).opcyclesIsoRightHomology rfl).symm ≪≫
    (S2 k).moduleCatOpcyclesIso

noncomputable def H3Iso : H k 3 ≅ ModuleCat.of k (Co k 3) := by
  let S := (C k).sc' 2 3 4
  have hf : S.f = 0 := by
    change (C k).d 2 (2+1) = 0
    rw [CE_d2,D2_zero]
    rfl
  have hg : S.g = 0 := CE_higher_d_zero k 0 3 (by decide)
  exact (C k).homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫
    S.leftHomologyIso.symm ≪≫ (S.cyclesIsoLeftHomology hf).symm ≪≫ S.cyclesIsoX₂ hg

noncomputable def Z1proj : Z1 k →ₗ[k] (Fin 2 → k) where
  toFun a := ![coord1 k a.val 0, coord1 k a.val 1]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' r a := by funext i; fin_cases i <;> simp

theorem Z1proj_bijective : Function.Bijective (Z1proj k) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply (coord1 k).injective
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · change coord1 k a.val 2 = coord1 k b.val 2
      rw [(closed1_iff k a.val).mp a.property,(closed1_iff k b.val).mp b.property]
  · intro a
    refine ⟨⟨(coord1 k).symm ![a 0,a 1,0], (closed1_iff k _).mpr ?_⟩,?_⟩
    · rw [LinearEquiv.apply_symm_apply]; rfl
    · ext i; fin_cases i <;> simp [Z1proj]

noncomputable def Z1Coord : Z1 k ≃ₗ[k] (Fin 2 → k) :=
  LinearEquiv.ofBijective (Z1proj k) (Z1proj_bijective k)

noncomputable def Q2proj : Co k 2 →ₗ[k] (Fin 2 → k) where
  toFun a := ![coord2 k a 1,coord2 k a 2]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' r a := by funext i; fin_cases i <;> simp

theorem Q2proj_surj : Function.Surjective (Q2proj k) := by
  intro a
  refine ⟨(coord2 k).symm ![0,a 0,a 1],?_⟩
  ext i; fin_cases i <;> simp [Q2proj]

theorem Q2proj_ker : (D1 k 0).range = (Q2proj k).ker := by
  ext a
  rw [boundary2_iff, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1,h2⟩
    funext i; fin_cases i <;> simp [Q2proj,h1,h2]
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩

noncomputable def Q2Coord : Q2 k ≃ₗ[k] (Fin 2 → k) :=
  (Submodule.quotEquivOfEq _ _ (Q2proj_ker k)).trans
    ((Q2proj k).quotKerEquivOfSurjective (Q2proj_surj k))

theorem Q2Coord_mk (a : Co k 2) :
    Q2Coord k (Submodule.Quotient.mk a) = Q2proj k a := by
  simp [Q2Coord,LinearMap.quotKerEquivOfSurjective_apply_mk,Submodule.quotEquivOfEq_mk]

noncomputable def H1Coord : H k 1 ≃ₗ[k] (Fin 2 → k) :=
  (H1ZIso k).toLinearEquiv.trans (Z1Coord k)

noncomputable def H2Coord : H k 2 ≃ₗ[k] (Fin 2 → k) :=
  (H2QIso k).toLinearEquiv.trans (Q2Coord k)

noncomputable def H3Coord : H k 3 ≃ₗ[k] k :=
  (H3Iso k).toLinearEquiv.trans (coord3 k)

theorem coord2_from2 (v : Fin 3 → k) : coord2 k (from2 k v) = v := eval2_from2 k v

theorem coord3_from3 (v : k) : coord3 k (from3 k v) = v := eval3_from3 k v

/-- The genuine wedge of two degree-one cochains, given by all three minors
in the actual exterior-power dual coordinates. -/
def wedge11 (a b : Co k 1) : Co k 2 :=
  from2 k ![coord1 k a 0*coord1 k b 1-coord1 k a 1*coord1 k b 0,
    coord1 k a 0*coord1 k b 2-coord1 k a 2*coord1 k b 0,
    coord1 k a 1*coord1 k b 2-coord1 k a 2*coord1 k b 1]

theorem wedge11_coord (a b : Co k 1) :
    coord2 k (wedge11 k a b) = ![
      coord1 k a 0*coord1 k b 1-coord1 k a 1*coord1 k b 0,
      coord1 k a 0*coord1 k b 2-coord1 k a 2*coord1 k b 0,
      coord1 k a 1*coord1 k b 2-coord1 k a 2*coord1 k b 1] := coord2_from2 k _

theorem wedge11_formula (a b : Co k 1) (u v : L k) :
    wedge11 k a b (exteriorPower.ιMulti k 2 ![u,v]) =
      a (exteriorPower.ιMulti k 1 (fun _ => u))*b (exteriorPower.ιMulti k 1 (fun _ => v)) -
      a (exteriorPower.ιMulti k 1 (fun _ => v))*b (exteriorPower.ιMulti k 1 (fun _ => u)) := by
  rw [co2_formula,wedge11_coord]
  simp only [co1_formula]
  simp
  ring

/-- Left wedge by a degree-one form on genuine degree-two exterior cochains. -/
def wedge12 (a : Co k 1) : Co k 2 →ₗ[k] Co k 3 where
  toFun b := from3 k (coord1 k a 0*coord2 k b 2-coord1 k a 1*coord2 k b 1+
    coord1 k a 2*coord2 k b 0)
  map_add' b c := by
    apply (coord3 k).injective
    simp [coord3_from3, Pi.add_apply]
    ring
  map_smul' r b := by
    apply (coord3 k).injective
    simp [coord3_from3, Pi.smul_apply,smul_eq_mul]
    ring

theorem wedge12_coord (a : Co k 1) (b : Co k 2) :
    coord3 k (wedge12 k a b) =
      coord1 k a 0*coord2 k b 2-coord1 k a 1*coord2 k b 1+
      coord1 k a 2*coord2 k b 0 := coord3_from3 k _

theorem wedge12_formula (a : Co k 1) (b : Co k 2) (u v w : L k) :
    wedge12 k a b (exteriorPower.ιMulti k 3 ![u,v,w]) =
      a (exteriorPower.ιMulti k 1 (fun _ => u))*b (exteriorPower.ιMulti k 2 ![v,w]) -
      a (exteriorPower.ιMulti k 1 (fun _ => v))*b (exteriorPower.ιMulti k 2 ![u,w]) +
      a (exteriorPower.ιMulti k 1 (fun _ => w))*b (exteriorPower.ιMulti k 2 ![u,v]) := by
  rw [co3_formula,wedge12_coord]
  simp only [co1_formula,co2_formula]
  ring

def rep1 (a : H k 1) : Co k 1 := ((H1ZIso k).toLinearEquiv a : Z1 k).val

theorem rep1_closed (a : H k 1) : rep1 k a ∈ Z1 k :=
  ((H1ZIso k).toLinearEquiv a : Z1 k).property

def class1 (a : Z1 k) : H k 1 := (H1ZIso k).toLinearEquiv.symm a

def class2 (b : Co k 2) : H k 2 :=
  (H2QIso k).toLinearEquiv.symm (Submodule.Quotient.mk b)

def class3 (b : Co k 3) : H k 3 := (H3Iso k).toLinearEquiv.symm b

theorem class2_coord (b : Co k 2) :
    H2Coord k (class2 k b) = Q2proj k b := by
  change Q2Coord k ((H2QIso k).toLinearEquiv ((H2QIso k).toLinearEquiv.symm
    (Submodule.Quotient.mk b))) = Q2proj k b
  rw [LinearEquiv.apply_symm_apply,Q2Coord_mk]

theorem class2_surj : Function.Surjective (class2 k) := by
  intro b
  rcases Submodule.Quotient.mk_surjective (D1 k 0).range ((H2QIso k).toLinearEquiv b) with ⟨a,ha⟩
  exact ⟨a,(H2QIso k).toLinearEquiv.injective (by simp [class2,ha])⟩

theorem rep1_coord_first (a : H k 1) :
    coord1 k (rep1 k a) 0 = H1Coord k a 0 := rfl

theorem rep1_coord_second (a : H k 1) :
    coord1 k (rep1 k a) 1 = H1Coord k a 1 := rfl

/-- Product of two actual H¹ classes, using their unique genuine closed
representatives and the actual H² quotient. -/
def cup11 (a b : H k 1) : H k 2 :=
  class2 k (wedge11 k (rep1 k a) (rep1 k b))

theorem cup11_zero (a b : H k 1) : cup11 k a b = 0 := by
  apply (H2Coord k).injective
  rw [cup11,class2_coord,map_zero]
  change ![coord2 k (wedge11 k (rep1 k a) (rep1 k b)) 1,
    coord2 k (wedge11 k (rep1 k a) (rep1 k b)) 2] = _
  rw [wedge11_coord,(closed1_iff k _).mp (rep1_closed k a),
    (closed1_iff k _).mp (rep1_closed k b)]
  funext i; fin_cases i <;> simp

theorem wedge12_boundary_zero (a : H k 1) (b : Co k 2)
    (hb : b ∈ (D1 k 0).range) : wedge12 k (rep1 k a) b = 0 := by
  apply (coord3 k).injective
  rw [wedge12_coord,map_zero,(closed1_iff k _).mp (rep1_closed k a),
    (boundary2_iff k b).mp hb |>.1, (boundary2_iff k b).mp hb |>.2]
  simp

/-- The genuine linear map descends to the true quotient by degree-two
boundaries, because every such boundary is killed. -/
def wedge12Quot (a : H k 1) : Q2 k →ₗ[k] Co k 3 :=
  (D1 k 0).range.liftQ (wedge12 k (rep1 k a)) (by
    intro b hb
    exact wedge12_boundary_zero k a b hb)

def cup12 (a : H k 1) : H k 2 →ₗ[k] H k 3 :=
  (H3Iso k).toLinearEquiv.symm.toLinearMap.comp
    ((wedge12Quot k a).comp (H2QIso k).toLinearEquiv.toLinearMap)

theorem cup12_class2 (a : H k 1) (b : Co k 2) :
    cup12 k a (class2 k b) = class3 k (wedge12 k (rep1 k a) b) := by
  change (H3Iso k).toLinearEquiv.symm (wedge12Quot k a
    ((H2QIso k).toLinearEquiv ((H2QIso k).toLinearEquiv.symm (Submodule.Quotient.mk b)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem cup12_coord (a : H k 1) (b : H k 2) :
    H3Coord k (cup12 k a b) = H1Coord k a 0*H2Coord k b 1-H1Coord k a 1*H2Coord k b 0 := by
  rcases class2_surj k b with ⟨c,rfl⟩
  rw [cup12_class2,class2_coord]
  change coord3 k ((H3Iso k).toLinearEquiv ((H3Iso k).toLinearEquiv.symm
    (wedge12 k (rep1 k a) c))) = _
  rw [LinearEquiv.apply_symm_apply,wedge12_coord,rep1_coord_first,rep1_coord_second,
    (closed1_iff k _).mp (rep1_closed k a)]
  simp [Q2proj]

def aForm : Co k 1 := (coord1 k).symm ![1,0,0]
def bForm : Co k 1 := (coord1 k).symm ![0,1,0]
def cForm : Co k 1 := (coord1 k).symm ![0,0,1]

def ha : H k 1 := class1 k ⟨aForm k, (closed1_iff k _).mpr (by simp [aForm])⟩
def hb : H k 1 := class1 k ⟨bForm k, (closed1_iff k _).mpr (by simp [bForm])⟩

def hac : H k 2 := class2 k (wedge11 k (aForm k) (cForm k))
def hbc : H k 2 := class2 k (wedge11 k (bForm k) (cForm k))

def habc : H k 3 := class3 k (wedge12 k (aForm k) (wedge11 k (bForm k) (cForm k)))

theorem ha_coord : H1Coord k (ha k) = ![1,0] := by
  change Z1Coord k ((H1ZIso k).toLinearEquiv ((H1ZIso k).toLinearEquiv.symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  change ![coord1 k (aForm k) 0,coord1 k (aForm k) 1] = _
  simp [aForm]

theorem hb_coord : H1Coord k (hb k) = ![0,1] := by
  change Z1Coord k ((H1ZIso k).toLinearEquiv ((H1ZIso k).toLinearEquiv.symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  change ![coord1 k (bForm k) 0,coord1 k (bForm k) 1] = _
  simp [bForm]

theorem hac_coord : H2Coord k (hac k) = ![1,0] := by
  rw [hac,class2_coord]
  change ![coord2 k (wedge11 k (aForm k) (cForm k)) 1,
    coord2 k (wedge11 k (aForm k) (cForm k)) 2] = _
  rw [wedge11_coord]
  simp [aForm,cForm]

theorem hbc_coord : H2Coord k (hbc k) = ![0,1] := by
  rw [hbc,class2_coord]
  change ![coord2 k (wedge11 k (bForm k) (cForm k)) 1,
    coord2 k (wedge11 k (bForm k) (cForm k)) 2] = _
  rw [wedge11_coord]
  simp [bForm,cForm]

theorem habc_coord : H3Coord k (habc k) = 1 := by
  change coord3 k ((H3Iso k).toLinearEquiv ((H3Iso k).toLinearEquiv.symm _)) = 1
  rw [LinearEquiv.apply_symm_apply,wedge12_coord,wedge11_coord]
  simp [aForm,bForm,cForm]

theorem H2_nonzero : hac k ≠ 0 := by
  intro h
  have hh := congrArg (H2Coord k) h
  rw [hac_coord,map_zero] at hh
  exact one_ne_zero (congrFun hh 0)

theorem H3_nonzero : habc k ≠ 0 := by
  intro h
  have hh := congrArg (H3Coord k) h
  rw [habc_coord,map_zero] at hh
  exact one_ne_zero hh

/-- The requested pairing matrix, with rows [a],[b], columns [a∧c],[b∧c]
and values expressed using the true nonzero [a∧b∧c]. -/
theorem pairing_matrix :
    cup12 k (ha k) (hac k) = 0 ∧
      cup12 k (ha k) (hbc k) = habc k ∧
      cup12 k (hb k) (hac k) = -habc k ∧
      cup12 k (hb k) (hbc k) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply (H3Coord k).injective <;>
    simp [cup12_coord,ha_coord,hb_coord,hac_coord,hbc_coord,habc_coord]

/-- The product descends as an actual bilinear pairing in both cohomology arguments. -/
def cup12Bilinear : H k 1 →ₗ[k] H k 2 →ₗ[k] H k 3 where
  toFun := cup12 k
  map_add' a b := by
    apply LinearMap.ext
    intro c
    apply (H3Coord k).injective
    simp [cup12_coord,Pi.add_apply]
    ring
  map_smul' r a := by
    apply LinearMap.ext
    intro c
    apply (H3Coord k).injective
    simp [cup12_coord,Pi.smul_apply,smul_eq_mul]
    ring

def H1Basis : Module.Basis (Fin 2) k (H k 1) :=
  (Pi.basisFun k (Fin 2)).map (H1Coord k).symm

def H2Basis : Module.Basis (Fin 2) k (H k 2) :=
  (Pi.basisFun k (Fin 2)).map (H2Coord k).symm

theorem H1Basis_pair : H1Basis k 0 = ha k ∧ H1Basis k 1 = hb k := by
  constructor <;> apply (H1Coord k).injective
  · change H1Coord k ((H1Coord k).symm ((Pi.basisFun k (Fin 2)) 0)) = _
    rw [LinearEquiv.apply_symm_apply,ha_coord]
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]
  · change H1Coord k ((H1Coord k).symm ((Pi.basisFun k (Fin 2)) 1)) = _
    rw [LinearEquiv.apply_symm_apply,hb_coord]
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]

theorem H2Basis_pair : H2Basis k 0 = hac k ∧ H2Basis k 1 = hbc k := by
  constructor <;> apply (H2Coord k).injective
  · change H2Coord k ((H2Coord k).symm ((Pi.basisFun k (Fin 2)) 0)) = _
    rw [LinearEquiv.apply_symm_apply,hac_coord]
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]
  · change H2Coord k ((H2Coord k).symm ((Pi.basisFun k (Fin 2)) 1)) = _
    rw [LinearEquiv.apply_symm_apply,hbc_coord]
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]

/-- The actual degree-two span generated by products of degree-one classes
is zero, even though actual H² is nonzero. -/
theorem degreeTwoProducts_span_bot :
    Submodule.span k (Set.range (fun t : H k 1 × H k 1 => cup11 k t.1 t.2)) = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact cup11_zero k t.1 t.2

theorem degreeTwo_not_generated :
    Submodule.span k (Set.range (fun t : H k 1 × H k 1 => cup11 k t.1 t.2)) ≠ ⊤ := by
  rw [degreeTwoProducts_span_bot]
  intro h
  have hm : hac k ∈ (⊥ : Submodule k (H k 2)) := h.symm ▸ Submodule.mem_top
  exact H2_nonzero k hm

end

end MathLibrary.HomologicalAlgebra.HeisenbergCupPairing
