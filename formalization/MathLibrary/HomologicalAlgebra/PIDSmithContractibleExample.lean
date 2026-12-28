import MathLibrary.HomologicalAlgebra.PIDDirectSumHomotopy
import MathLibrary.HomologicalAlgebra.PIDMixedModuliHomotopy
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Exercise 34.4: actual Smith equivalence but no chain isomorphism.
All equivalences and homotopies are actual Mathlib chain data. -/
namespace MathLibrary.HomologicalAlgebra.PIDSmithContractibleExample
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category ZeroObject
open HomologicalComplex
open MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples
open MathLibrary.HomologicalAlgebra.PIDDirectSumHomotopy (upperMap lowerMap secondMap pairMap)
noncomputable section
set_option maxHeartbeats 1500000
local notation "Mod" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "ZZ" => ModuleCat.of ℤ (ℤ×ℤ)

/-- Actual diagonal differential. -/
def diagonal (a b : ℤ) : ZZ ⟶ ZZ := pairMap a 0 0 b

def diagObj : ℕ → Mod
  | 0 => ZZ
  | 1 => ZZ
  | _+2 => 0

def diagD (a b : ℤ) : ∀ j, diagObj (j+1) ⟶ diagObj j
  | 0 => diagonal a b
  | _+1 => 0

theorem diagSq (a b : ℤ) (j : ℕ) : diagD a b (j+1) ≫ diagD a b j=0 := by
  cases j <;> simp [diagD]

def D (a b : ℤ) : ChainComplex Mod ℕ := ChainComplex.of diagObj (diagD a b) (diagSq a b)

theorem D_d (a b : ℤ) (j : ℕ) : (D a b).d (j+1) j=diagD a b j := ChainComplex.of_d _ _ _ j

/-- Literal first and second inclusions and projections in both degrees. -/
def iL (a b : ℤ) : P0 a ⟶ D a b := ChainComplex.ofHom p0Obj (d0 a) (sq0 a)
  diagObj (diagD a b) (diagSq a b) (fun j => match j with
    | 0 => upperMap 1 0 | 1 => upperMap 1 0 | _+2 => 0) (by
  intro j; rcases j with _|_|j
  · change upperMap 1 0 ≫ diagonal a b = intMul a ≫ upperMap 1 0
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (a*(1*x)+0*(0*x),0*(1*x)+b*(0*x))=(1*(a*x),0*(a*x))
    ext <;> dsimp <;> ring
  · simp [d0,diagD]
  · simp [d0,diagD])

def iR (a b : ℤ) : P0 b ⟶ D a b := ChainComplex.ofHom p0Obj (d0 b) (sq0 b)
  diagObj (diagD a b) (diagSq a b) (fun j => match j with
    | 0 => upperMap 0 1 | 1 => upperMap 0 1 | _+2 => 0) (by
  intro j; rcases j with _|_|j
  · change upperMap 0 1 ≫ diagonal a b = intMul b ≫ upperMap 0 1
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (a*(0*x)+0*(1*x),0*(0*x)+b*(1*x))=(0*(b*x),1*(b*x))
    ext <;> dsimp <;> ring
  · simp [d0,diagD]
  · simp [d0,diagD])

def pL (a b : ℤ) : D a b ⟶ P0 a := ChainComplex.ofHom diagObj (diagD a b) (diagSq a b)
  p0Obj (d0 a) (sq0 a) (fun j => match j with
    | 0 => lowerMap 1 | 1 => lowerMap 1 | _+2 => 0) (by
  intro j; rcases j with _|_|j
  · change lowerMap 1 ≫ intMul a = diagonal a b ≫ lowerMap 1
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change a*(1*x.1)=1*(a*x.1+0*x.2); ring
  · simp [d0,diagD]
  · simp [d0,diagD])

def pR (a b : ℤ) : D a b ⟶ P0 b := ChainComplex.ofHom diagObj (diagD a b) (diagSq a b)
  p0Obj (d0 b) (sq0 b) (fun j => match j with
    | 0 => secondMap 1 | 1 => secondMap 1 | _+2 => 0) (by
  intro j; rcases j with _|_|j
  · change secondMap 1 ≫ intMul b = diagonal a b ≫ secondMap 1
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change b*(1*x.2)=1*(0*x.1+b*x.2); ring
  · simp [d0,diagD]
  · simp [d0,diagD])

theorem iL_pL (a b : ℤ) : iL a b ≫ pL a b=𝟙 (P0 a) := by
  ext j : 1; rcases j with _|_|j
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(1*(show ℤ from x))=(show ℤ from x); ring
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(1*(show ℤ from x))=(show ℤ from x); ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem iL_pR (a b : ℤ) : iL a b ≫ pR a b=0 := by
  ext j : 1; rcases j with _|_|j
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(0*(show ℤ from x))=0; ring
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(0*(show ℤ from x))=0; ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem iR_pL (a b : ℤ) : iR a b ≫ pL a b=0 := by
  ext j : 1; rcases j with _|_|j
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(0*(show ℤ from x))=0; ring
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(0*(show ℤ from x))=0; ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem iR_pR (a b : ℤ) : iR a b ≫ pR a b=𝟙 (P0 b) := by
  ext j : 1; rcases j with _|_|j
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(1*(show ℤ from x))=(show ℤ from x); ring
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1:ℤ)*(1*(show ℤ from x))=(show ℤ from x); ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem total (a b : ℤ) : pL a b ≫ iL a b + pR a b ≫ iR a b=𝟙 (D a b) := by
  ext j : 1; rcases j with _|_|j
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let z : ℤ×ℤ := x
    change (1*(1*z.1),0*(1*z.1))+(0*(1*z.2),1*(1*z.2))=z
    ext <;> dsimp <;> ring
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let z : ℤ×ℤ := x
    change (1*(1*z.1),0*(1*z.1))+(0*(1*z.2),1*(1*z.2))=z
    ext <;> dsimp <;> ring
  · exact (isZero_zero Mod).eq_of_src _ _

def bicone (a b : ℤ) : BinaryBicone (P0 a) (P0 b) where
  pt := D a b
  fst := pL a b
  snd := pR a b
  inl := iL a b
  inr := iR a b
  inl_fst := iL_pL a b
  inl_snd := iL_pR a b
  inr_fst := iR_pL a b
  inr_snd := iR_pR a b

def bilimit (a b : ℤ) : (bicone a b).IsBilimit := isBinaryBilimitOfTotal _ (total a b)

def diagBiprodIso (a b : ℤ) : D a b ≅ P0 a ⊞ P0 b := biprod.uniqueUpToIso _ _ (bilimit a b)

/-- Two actual integral column basis equivalences V and U with det=-1.
The differential satisfies diag(3,4) V = U diag(1,12). -/
def V : (ℤ×ℤ) ≃ₗ[ℤ] (ℤ×ℤ) where
  toFun := fun x => (-x.1+4*x.2,x.1-3*x.2)
  invFun := fun x => (3*x.1+4*x.2,x.1+x.2)
  left_inv := by intro x; ext <;> dsimp <;> ring
  right_inv := by intro x; ext <;> dsimp <;> ring
  map_add' := by intro x y; ext <;> dsimp <;> ring
  map_smul' := by intro r x; ext <;> dsimp <;> ring

def U : (ℤ×ℤ) ≃ₗ[ℤ] (ℤ×ℤ) where
  toFun := fun x => (-3*x.1+x.2,4*x.1-x.2)
  invFun := fun x => (x.1+x.2,4*x.1+3*x.2)
  left_inv := by intro x; ext <;> dsimp <;> ring
  right_inv := by intro x; ext <;> dsimp <;> ring
  map_add' := by intro x y; ext <;> dsimp <;> ring
  map_smul' := by intro r x; ext <;> dsimp <;> ring

theorem V_det : (-1:ℤ)*(-3)-4*1 = -1 := by decide
theorem U_det : (-3:ℤ)*(-1)-1*4 = -1 := by decide

theorem actual_smith_identity : ModuleCat.ofHom V.toLinearMap ≫ diagonal 3 4 =
  diagonal 1 12 ≫ ModuleCat.ofHom U.toLinearMap := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (3*(-x.1+4*x.2)+0*(x.1-3*x.2),0*(-x.1+4*x.2)+4*(x.1-3*x.2))=
    (-3*(1*x.1+0*x.2)+(0*x.1+12*x.2),4*(1*x.1+0*x.2)-(0*x.1+12*x.2))
  ext <;> dsimp <;> ring

theorem actual_smith_inverse_identity : ModuleCat.ofHom V.symm.toLinearMap ≫ diagonal 1 12 =
  diagonal 3 4 ≫ ModuleCat.ofHom U.symm.toLinearMap := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (1*(3*x.1+4*x.2)+0*(x.1+x.2),0*(3*x.1+4*x.2)+12*(x.1+x.2))=
    ((3*x.1+0*x.2)+(0*x.1+4*x.2),4*(3*x.1+0*x.2)+3*(0*x.1+4*x.2))
  ext <;> dsimp <;> ring

def smithForward : D 1 12 ⟶ D 3 4 := ChainComplex.ofHom diagObj (diagD 1 12) (diagSq 1 12)
  diagObj (diagD 3 4) (diagSq 3 4) (fun j => match j with
  | 0 => ModuleCat.ofHom U.toLinearMap | 1 => ModuleCat.ofHom V.toLinearMap | _+2 => 0) (by
    intro j; rcases j with _|_|j
    · exact actual_smith_identity
    · simp [diagD]
    · simp [diagD])

def smithBackward : D 3 4 ⟶ D 1 12 := ChainComplex.ofHom diagObj (diagD 3 4) (diagSq 3 4)
  diagObj (diagD 1 12) (diagSq 1 12) (fun j => match j with
  | 0 => ModuleCat.ofHom U.symm.toLinearMap | 1 => ModuleCat.ofHom V.symm.toLinearMap | _+2 => 0) (by
    intro j; rcases j with _|_|j
    · exact actual_smith_inverse_identity
    · simp [diagD]
    · simp [diagD])

def smithIso : D 1 12 ≅ D 3 4 where
  hom := smithForward
  inv := smithBackward
  hom_inv_id := by
    ext j : 1; rcases j with _|_|j
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact U.symm_apply_apply x
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact V.symm_apply_apply x
    · exact (isZero_zero Mod).eq_of_src _ _
  inv_hom_id := by
    ext j : 1; rcases j with _|_|j
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact U.apply_symm_apply x
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact V.apply_symm_apply x
    · exact (isZero_zero Mod).eq_of_src _ _

/-- The exact biproduct chain isomorphism described by the Smith invariants. -/
def smithBiprodIso : (P0 3 ⊞ P0 4) ≅ (P0 1 ⊞ P0 12) :=
  (diagBiprodIso 3 4).symm ≪≫ smithIso.symm ≪≫ diagBiprodIso 1 12

/-- The rank difference precludes a chain isomorphism, although a
homotopy equivalence will exist. -/
theorem no_chain_iso : ¬ Nonempty (P0 12 ≅ (P0 3 ⊞ P0 4)) := by
  rintro ⟨e⟩
  let e0 : Z ≅ ZZ := (HomologicalComplex.eval Mod (ComplexShape.down ℕ) 0).mapIso (e ≪≫ (diagBiprodIso 3 4).symm)
  have h := e0.toLinearEquiv.finrank_eq
  change Module.finrank ℤ ℤ = Module.finrank ℤ (ℤ×ℤ) at h
  rw [Module.finrank_prod,Module.finrank_self] at h
  omega

/-- The original 2x2 matrix has first determinantal divisor one and
determinant 12; the indicated Smith diagonal has the actual basis proof. -/
def originalMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![3,0;0,4]

theorem original_entry_gcd : Int.gcd (Int.gcd (originalMatrix 0 0) (originalMatrix 0 1))
    (Int.gcd (originalMatrix 1 0) (originalMatrix 1 1)) = 1 := by decide

theorem original_matrix_det : originalMatrix.det=12 := by
  rw [Matrix.det_fin_two]
  decide


/-- The actual P₀(1) unit block contracts by the identity map from
lower to upper degree. -/
def unitHComponent : ∀ j k, p0Obj j ⟶ p0Obj k
  | 0,1 => 𝟙 Z
  | _,_ => 0

def unitContraction : Homotopy (𝟙 (P0 1)) 0 where
  hom := unitHComponent
  zero j k h := by
    rcases j with _|j
    · rcases k with _|_|k
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm j := by
    rcases j with _|_|j
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,P0_d]
      change 𝟙 Z = (0 : Z ⟶ Z)+(𝟙 Z) ≫ intMul 1+(0 : Z ⟶ Z)
      rw [intMul_id,id_comp,zero_add,add_zero]
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,P0_d]
      change 𝟙 Z = intMul 1 ≫ (𝟙 Z)+((0 : Z ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ Z))+(0 : Z ⟶ Z)
      rw [intMul_id,id_comp,zero_comp,add_zero,add_zero]
    · exact (isZero_zero Mod).eq_of_src _ _

/-- The homotopy supported in precisely the first, unit summand. -/
def removeHComponent : ∀ j k, diagObj j ⟶ diagObj k
  | 0,1 => pairMap 1 0 0 0
  | _,_ => 0

def removeUnitHomotopy : Homotopy (𝟙 (D 1 12)) (pR 1 12 ≫ iR 1 12) where
  hom := removeHComponent
  zero j k h := by
    rcases j with _|j
    · rcases k with _|_|k
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm j := by
    rcases j with _|_|j
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,D_d]
      change 𝟙 ZZ = (0 : ZZ ⟶ ZZ)+pairMap 1 0 0 0 ≫ diagonal 1 12 + secondMap 1 ≫ upperMap 0 1
      rw [zero_add]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      let z : ℤ×ℤ := x
      change z=(1*(1*z.1+0*z.2)+0*(0*z.1+0*z.2),0*(1*z.1+0*z.2)+12*(0*z.1+0*z.2))+
        (0*(1*z.2),1*(1*z.2))
      ext <;> dsimp <;> ring
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,D_d,D_d]
      change 𝟙 ZZ = diagonal 1 12 ≫ pairMap 1 0 0 0 +
        ((0 : ZZ ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ ZZ)) + secondMap 1 ≫ upperMap 0 1
      rw [zero_comp,add_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      let z : ℤ×ℤ := x
      change z=(1*(1*z.1+0*z.2)+0*(0*z.1+12*z.2),0*(1*z.1+0*z.2)+0*(0*z.1+12*z.2))+
        (0*(1*z.2),1*(1*z.2))
      ext <;> dsimp <;> ring
    · exact (isZero_zero Mod).eq_of_src _ _

/-- Removal of the actual unit block gives a genuine chain homotopy
equivalence with the remaining P₀(12). -/
def removeUnitEquiv : HomotopyEquiv (D 1 12) (P0 12) where
  hom := pR 1 12
  inv := iR 1 12
  homotopyHomInvId := removeUnitHomotopy.symm
  homotopyInvHomId := iR_pR 1 12 ▸ Homotopy.refl (iR 1 12 ≫ pR 1 12)

def trueHomotopyEquiv : HomotopyEquiv (P0 3 ⊞ P0 4) (P0 12) :=
  (HomotopyEquiv.ofIso ((diagBiprodIso 3 4).symm ≪≫ smithIso.symm)).trans removeUnitEquiv

def H0_single : (P0 12).homology 0 ≅ ModuleCat.of ℤ (ZMod 12) :=
  MathLibrary.HomologicalAlgebra.PIDMixedModuliHomotopy.H0Iso 12 (by decide)

def H0_double : (P0 3 ⊞ P0 4).homology 0 ≅ ModuleCat.of ℤ (ZMod 12) :=
  trueHomotopyEquiv.toHomologyIso 0 ≪≫ H0_single


/-- The chain-group ranks in both support degrees, as in the source. -/
theorem single_ranks : Module.finrank ℤ ((P0 12).X 0) = 1 ∧ Module.finrank ℤ ((P0 12).X 1) = 1 := by
  constructor <;> exact Module.finrank_self ℤ

theorem double_ranks : Module.finrank ℤ ((P0 3 ⊞ P0 4).X 0)=2 ∧
    Module.finrank ℤ ((P0 3 ⊞ P0 4).X 1)=2 := by
  let e0 := (HomologicalComplex.eval Mod (ComplexShape.down ℕ) 0).mapIso (diagBiprodIso 3 4).symm
  let e1 := (HomologicalComplex.eval Mod (ComplexShape.down ℕ) 1).mapIso (diagBiprodIso 3 4).symm
  have h0 := e0.toLinearEquiv.finrank_eq
  have h1 := e1.toLinearEquiv.finrank_eq
  change Module.finrank ℤ ((P0 3 ⊞ P0 4).X 0) = Module.finrank ℤ (ℤ×ℤ) at h0
  change Module.finrank ℤ ((P0 3 ⊞ P0 4).X 1) = Module.finrank ℤ (ℤ×ℤ) at h1
  rw [Module.finrank_prod,Module.finrank_self] at h0 h1
  exact ⟨h0,h1⟩

end
end MathLibrary.HomologicalAlgebra.PIDSmithContractibleExample
