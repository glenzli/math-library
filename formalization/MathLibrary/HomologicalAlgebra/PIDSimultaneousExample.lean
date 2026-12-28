import MathLibrary.HomologicalAlgebra.PIDDirectSumHomotopy
import MathLibrary.HomologicalAlgebra.PIDMixedModuliHomotopy
import Mathlib.Tactic

/-! # Exercise 34.1: actual simultaneous two-block chain decomposition.
All differentials, integral basis change, biproduct structure, and
homology maps are genuine Mathlib objects. -/
namespace MathLibrary.HomologicalAlgebra.PIDSimultaneousExample
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category ZeroObject
open HomologicalComplex
open MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples
open MathLibrary.HomologicalAlgebra.PIDDirectSumHomotopy (upperMap secondMap)
noncomputable section
set_option maxHeartbeats 1200000
local notation "Mod" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "ZZ" => ModuleCat.of ℤ (ℤ×ℤ)

/-- True matrix d1=(3,6). -/
def row : ZZ ⟶ Z := ModuleCat.ofHom {
  toFun := fun x => 3*x.1+6*x.2
  map_add' := by intro x y; dsimp; ring
  map_smul' := by intro r x; change 3*(r*x.1)+6*(r*x.2)=r*(3*x.1+6*x.2); ring }

/-- True matrix d2=(-10,5)^T. -/
def col : Z ⟶ ZZ := upperMap (-10) 5

theorem row_apply (x : ℤ×ℤ) : row.hom x=3*x.1+6*x.2 := rfl
theorem col_apply (x : ℤ) : col.hom x=(-10*x,5*x) := rfl
theorem col_row_zero : col ≫ row=0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change 3*((-10:ℤ)*x)+6*(5*x)=0
  ring

def middleV : ℤ×ℤ := (-2,1)
def middleU : ℤ×ℤ := (1,0)

/-- The two specified vectors really form an integral basis, with an
explicit integer inverse. -/
def middleBasisEquiv : (ℤ×ℤ) ≃ₗ[ℤ] (ℤ×ℤ) where
  toFun := fun x => (-2*x.1+x.2,x.1)
  invFun := fun x => (x.2,x.1+2*x.2)
  left_inv := by intro x; ext <;> dsimp <;> ring
  right_inv := by intro x; ext <;> dsimp <;> ring
  map_add' := by intro x y; ext <;> dsimp <;> ring
  map_smul' := by intro r x; ext <;> dsimp <;> ring

theorem middleBasis_v : middleBasisEquiv (1,0)=middleV := rfl
theorem middleBasis_u : middleBasisEquiv (0,1)=middleU := rfl
theorem middleBasis_det : (-2:ℤ)*0-1*1 = -1 := by decide

theorem row_kernel (x : ℤ×ℤ) : row.hom x=0 ↔ ∃ t : ℤ, x=t • middleV := by
  change 3*x.1+6*x.2=0 ↔ _
  constructor
  · intro h
    refine ⟨x.2,?_⟩
    ext <;> dsimp [middleV] <;> omega
  · rintro ⟨t,rfl⟩
    change 3*(t*(-2))+6*(t*1)=0
    ring

theorem row_image (y : ℤ) : (∃ x : ℤ×ℤ, row.hom x=y) ↔ (3:ℤ)∣y := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x.1+2*x.2,?_⟩
    rw [← hx,row_apply]; ring
  · rintro ⟨t,rfl⟩
    exact ⟨(t,0),by rw [row_apply]; ring⟩

theorem row_v : row.hom middleV=0 := by decide
theorem row_u : row.hom middleU=3 := by decide
theorem col_one : col.hom 1=5 • middleV := by decide

def cObj : ℕ → Mod
  | 0 => Z
  | 1 => ZZ
  | 2 => Z
  | _+3 => 0

def cD : ∀ j, cObj (j+1) ⟶ cObj j
  | 0 => row
  | 1 => col
  | _+2 => 0

theorem cSq (j : ℕ) : cD (j+1) ≫ cD j = 0 := by
  rcases j with _|_|j
  · exact col_row_zero
  · simp [cD]
  · simp [cD]

def C : ChainComplex Mod ℕ := ChainComplex.of cObj cD cSq

theorem C_d (j : ℕ) : C.d (j+1) j = cD j := ChainComplex.of_d _ _ _ j

/-- Projection onto the u-coordinate in the new basis. -/
def coordU : ZZ ⟶ Z := ModuleCat.ofHom {
  toFun := fun x => x.1+2*x.2
  map_add' := by intro x y; dsimp; ring
  map_smul' := by intro r x; change r*x.1+2*(r*x.2)=r*(x.1+2*x.2); ring }

/-- P₀(3) embeds its upper generator as u. -/
def i0 : P0 3 ⟶ C := ChainComplex.ofHom p0Obj (d0 3) (sq0 3) cObj cD cSq
    (fun j => match j with | 0 => 𝟙 Z | 1 => upperMap 1 0 | _+2 => 0) (by
  intro j; rcases j with _|_|_|j
  · change upperMap 1 0 ≫ row = intMul 3 ≫ 𝟙 Z
    rw [comp_id]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change 3*(1*x)+6*(0*x)=3*x; ring
  · simp [d0,cD]
  · simp [d0,cD]
  · simp [d0,cD])

def p0 : C ⟶ P0 3 := ChainComplex.ofHom cObj cD cSq p0Obj (d0 3) (sq0 3)
    (fun j => match j with | 0 => 𝟙 Z | 1 => coordU | _+2 => 0) (by
  intro j; rcases j with _|_|_|j
  · change coordU ≫ intMul 3 = row ≫ 𝟙 Z
    rw [comp_id]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change 3*(x.1+2*x.2)=3*x.1+6*x.2; ring
  · change (0 : Z ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ Z)=col ≫ coordU
    rw [zero_comp]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change 0=(-10)*x+2*(5*x); ring
  · simp [d0,cD]
  · simp [d0,cD])

/-- P₁(5) embeds its lower generator as v. -/
def i1 : P1 5 ⟶ C := ChainComplex.ofHom p1Obj (d1 5) (sq1 5) cObj cD cSq
    (fun j => match j with | 0 => 0 | 1 => upperMap (-2) 1 | 2 => 𝟙 Z | _+3 => 0) (by
  intro j; rcases j with _|_|_|j
  · change upperMap (-2) 1 ≫ row = (0 : Z ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ Z)
    rw [zero_comp]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change 3*((-2)*x)+6*(1*x)=0; ring
  · change (𝟙 Z) ≫ col = intMul 5 ≫ upperMap (-2) 1
    rw [id_comp]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change ((-10)*x,5*x)=((-2)*(5*x),1*(5*x))
    ext <;> dsimp <;> ring
  · simp [d1,cD]
  · simp [d1,cD])

def p1 : C ⟶ P1 5 := ChainComplex.ofHom cObj cD cSq p1Obj (d1 5) (sq1 5)
    (fun j => match j with | 0 => 0 | 1 => secondMap 1 | 2 => 𝟙 Z | _+3 => 0) (by
  intro j; rcases j with _|_|_|j
  · simp [d1,cD]
  · change (𝟙 Z) ≫ intMul 5 = col ≫ secondMap 1
    rw [id_comp]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change 5*x=1*(5*x); ring
  · simp [d1,cD]
  · simp [d1,cD])

theorem i0_p0 : i0 ≫ p0=𝟙 (P0 3) := by
  ext j : 1; rcases j with _|_|j
  · change (𝟙 Z) ≫ (𝟙 Z)=𝟙 Z; simp
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(show ℤ from x)+2*(0*(show ℤ from x))=(show ℤ from x); ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem i0_p1 : i0 ≫ p1=0 := by
  ext j : 1; rcases j with _|_|j
  · exact (isZero_zero Mod).eq_of_tgt _ _
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(0*(show ℤ from x))=0; ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem i1_p0 : i1 ≫ p0=0 := by
  ext j : 1; rcases j with _|_|_|j
  · exact (isZero_zero Mod).eq_of_src _ _
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (-2:ℤ)*(show ℤ from x)+2*(1*(show ℤ from x))=0; ring
  · exact (isZero_zero Mod).eq_of_tgt _ _
  · exact (isZero_zero Mod).eq_of_src _ _

theorem i1_p1 : i1 ≫ p1=𝟙 (P1 5) := by
  ext j : 1; rcases j with _|_|_|j
  · exact (isZero_zero Mod).eq_of_src _ _
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(1*(show ℤ from x))=(show ℤ from x); ring
  · change (𝟙 Z) ≫ (𝟙 Z)=𝟙 Z; simp
  · exact (isZero_zero Mod).eq_of_src _ _

theorem total : p1 ≫ i1 + p0 ≫ i0=𝟙 C := by
  ext j : 1; rcases j with _|_|_|j
  · change ((0 : Z ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ Z)) + (𝟙 Z) ≫ (𝟙 Z)=𝟙 Z
    simp
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let z : ℤ×ℤ := x
    change ((-2)*(1*z.2),1*(1*z.2))+(1*(z.1+2*z.2),0*(z.1+2*z.2))=z
    ext <;> dsimp <;> ring
  · change (𝟙 Z) ≫ (𝟙 Z)+((0 : Z ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ Z))=𝟙 Z
    simp
  · exact (isZero_zero Mod).eq_of_src _ _

def bicone : BinaryBicone (P1 5) (P0 3) where
  pt := C
  fst := p1
  snd := p0
  inl := i1
  inr := i0
  inl_fst := i1_p1
  inl_snd := i1_p0
  inr_fst := i0_p1
  inr_snd := i0_p0

def bilimit : bicone.IsBilimit := isBinaryBilimitOfTotal _ total

/-- Actual simultaneous chain isomorphism as stated in the answer. -/
def simultaneousIso : C ≅ P1 5 ⊞ P0 3 := biprod.uniqueUpToIso _ _ bilimit


/-- From a zero actual cycle inclusion the actual homology object is zero. -/
theorem homology_zero_of_iCycles_zero (D : ChainComplex Mod ℕ) (j : ℕ)
    (hz : D.iCycles j=0) : IsZero (D.homology j) := by
  have hc : IsZero (D.cycles j) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (D.iCycles j)).1
    rw [id_comp,zero_comp,hz]
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (D.homologyπ j)).1
  rw [comp_id,comp_zero]
  exact hc.eq_of_src _ _

theorem homology_zero_of_Xzero (D : ChainComplex Mod ℕ) (j : ℕ)
    (hz : IsZero (D.X j)) : IsZero (D.homology j) :=
  homology_zero_of_iCycles_zero D j (hz.eq_of_tgt _ _)

/-- Actual top-degree cycles of a nonzero two-term multiplication vanish. -/
theorem P0_upper_zero (a : ℤ) (ha : a≠0) : IsZero ((P0 a).homology 1) := by
  apply homology_zero_of_iCycles_zero
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  let v : ℤ := (P0 a).iCycles 1 z
  have h := congrArg (fun f : (P0 a).cycles 1 ⟶ Z => f.hom z) ((P0 a).iCycles_d 1 0)
  change a*v=0 at h
  change v=0
  exact (mul_eq_zero.mp h).resolve_left ha

theorem P1_upper_zero (a : ℤ) (ha : a≠0) : IsZero ((P1 a).homology 2) := by
  apply homology_zero_of_iCycles_zero
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  let v : ℤ := (P1 a).iCycles 2 z
  have h := congrArg (fun f : (P1 a).cycles 2 ⟶ Z => f.hom z) ((P1 a).iCycles_d 2 1)
  change a*v=0 at h
  change v=0
  exact (mul_eq_zero.mp h).resolve_left ha

theorem P0_off_degree_zero (a : ℤ) (ha : a≠0) (j : ℕ) (hj : j≠0) : IsZero ((P0 a).homology j) := by
  rcases j with _|_|j
  · exact (hj rfl).elim
  · exact P0_upper_zero a ha
  · apply homology_zero_of_Xzero
    exact isZero_zero Mod

theorem P1_off_degree_zero (a : ℤ) (ha : a≠0) (j : ℕ) (hj : j≠1) : IsZero ((P1 a).homology j) := by
  rcases j with _|_|_|j
  · apply homology_zero_of_Xzero
    exact isZero_zero Mod
  · exact (hj rfl).elim
  · exact P1_upper_zero a ha
  · apply homology_zero_of_Xzero
    exact isZero_zero Mod

/-- The actual homology maps respect the sum of the two chain-block
projections/inclusions, so the decomposition acts on true homology. -/
theorem total_homology (j : ℕ) : homologyMap p1 j ≫ homologyMap i1 j +
    homologyMap p0 j ≫ homologyMap i0 j = 𝟙 (C.homology j) := by
  rw [← homologyMap_comp,← homologyMap_comp,← homologyMap_add,total,homologyMap_id]

def H0_block_iso : C.homology 0 ≅ (P0 3).homology 0 where
  hom := homologyMap p0 0
  inv := homologyMap i0 0
  hom_inv_id := by
    have hz : homologyMap p1 0=0 := (P1_off_degree_zero 5 (by decide) 0 (by decide)).eq_of_tgt _ _
    have h := total_homology 0
    rw [hz,zero_comp,zero_add] at h
    exact h
  inv_hom_id := by rw [← homologyMap_comp,i0_p0,homologyMap_id]

def H1_block_iso : C.homology 1 ≅ (P1 5).homology 1 where
  hom := homologyMap p1 1
  inv := homologyMap i1 1
  hom_inv_id := by
    have hz : homologyMap p0 1=0 := (P0_off_degree_zero 3 (by decide) 1 (by decide)).eq_of_tgt _ _
    have h := total_homology 1
    rw [hz,zero_comp,add_zero] at h
    exact h
  inv_hom_id := by rw [← homologyMap_comp,i1_p1,homologyMap_id]

/-- True homology H₀ ≅ Z/3 from the P₀(3) block. -/
def H0_iso : C.homology 0 ≅ ModuleCat.of ℤ (ZMod 3) :=
  H0_block_iso ≪≫ MathLibrary.HomologicalAlgebra.PIDMixedModuliHomotopy.H0Iso 3 (by decide)

/-- True homology H₁ ≅ Z/5 from the P₁(5) block. -/
def H1_iso : C.homology 1 ≅ ModuleCat.of ℤ (ZMod 5) :=
  H1_block_iso ≪≫ MathLibrary.HomologicalAlgebra.PIDDirectSumHomotopy.p1HIso 5 (by decide)

theorem homology_others_zero (j : ℕ) (h0 : j≠0) (h1 : j≠1) : IsZero (C.homology j) := by
  rw [IsZero.iff_id_eq_zero]
  have hz0 : homologyMap p0 j=0 := (P0_off_degree_zero 3 (by decide) j h0).eq_of_tgt _ _
  have hz1 : homologyMap p1 j=0 := (P1_off_degree_zero 5 (by decide) j h1).eq_of_tgt _ _
  have h := total_homology j
  rw [hz0,hz1,zero_comp,zero_comp,zero_add] at h
  exact h.symm

end
end MathLibrary.HomologicalAlgebra.PIDSimultaneousExample
