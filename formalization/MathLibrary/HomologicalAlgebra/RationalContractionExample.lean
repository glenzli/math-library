import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-! # Actual rational contraction for exercise 36.1.
The source complex has bases (u,w) in degree one and v in degree zero;
the smaller complex has w only in degree one. The maps, homotopy and
side conditions below are actual Mathlib ChainComplex data. -/
namespace MathLibrary.HomologicalAlgebra.RationalContractionExample
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex
noncomputable section
local notation "Mod" => ModuleCat ℚ
local notation "Q" => ModuleCat.of ℚ ℚ
local notation "QQ" => ModuleCat.of ℚ (ℚ×ℚ)

/-- d(u,w) = 2u, with u and w given by the first and second basis. -/
def differential : QQ ⟶ Q := ModuleCat.ofHom {
  toFun := fun x => 2*x.1
  map_add' := by intro x y; change 2*(x.1+y.1) = 2*x.1+2*y.1; ring
  map_smul' := by intro r x; change 2*(r*x.1) = r*(2*x.1); ring }

def includeW : Q ⟶ QQ := ModuleCat.ofHom {
  toFun := fun y => (0,y)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro r x; ext <;> simp }

def projectW : QQ ⟶ Q := ModuleCat.ofHom {
  toFun := Prod.snd
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl }

/-- h(v)=u/2. -/
def liftU : Q ⟶ QQ := ModuleCat.ofHom {
  toFun := fun v => (v/2,0)
  map_add' := by intro x y; ext <;> dsimp <;> ring
  map_smul' := by intro r x; ext <;> dsimp <;> ring }

theorem differential_basis_u : differential.hom (1,0) = 2 := by norm_num [differential]
theorem differential_basis_w : differential.hom (0,1) = 0 := by norm_num [differential]
theorem includeW_basis : includeW.hom 1 = (0,1) := rfl
theorem projectW_basis_w : projectW.hom (0,1)=1 := rfl
theorem projectW_basis_u : projectW.hom (1,0)=0 := rfl
theorem liftU_basis : liftU.hom 1=(1/2,0) := rfl

def cObj : ℕ → Mod
  | 0 => Q
  | 1 => QQ
  | _+2 => 0

def kObj : ℕ → Mod
  | 0 => 0
  | 1 => Q
  | _+2 => 0

def cD : ∀ j, cObj (j+1) ⟶ cObj j
  | 0 => differential
  | _+1 => 0

def kD : ∀ j, kObj (j+1) ⟶ kObj j := fun _ => 0

theorem cSq (j : ℕ) : cD (j+1) ≫ cD j = 0 := by cases j <;> simp [cD]
theorem kSq (j : ℕ) : kD (j+1) ≫ kD j = 0 := by simp [kD]

def C : ChainComplex Mod ℕ := ChainComplex.of cObj cD cSq

def K : ChainComplex Mod ℕ := ChainComplex.of kObj kD kSq

theorem C_d (j : ℕ) : C.d (j+1) j = cD j := ChainComplex.of_d _ _ _ j
theorem K_d (j : ℕ) : K.d (j+1) j = 0 := ChainComplex.of_d _ _ _ j

def iComponents : ∀ j, kObj j ⟶ cObj j
  | 0 => 0
  | 1 => includeW
  | _+2 => 0

def pComponents : ∀ j, cObj j ⟶ kObj j
  | 0 => 0
  | 1 => projectW
  | _+2 => 0

def incl : K ⟶ C := ChainComplex.ofHom kObj kD kSq cObj cD cSq iComponents (by
  intro j
  rcases j with _|_|j
  · change includeW ≫ differential = (0 : Q ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ Q)
    rw [zero_comp]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; change (2:ℚ)*0=0; ring
  · simp [iComponents,cD,kD]
  · simp [iComponents,cD,kD])

def proj : C ⟶ K := ChainComplex.ofHom cObj cD cSq kObj kD kSq pComponents (by
  intro j; rcases j with _|_|j <;> simp [pComponents,cD,kD])

theorem incl_degree_one : incl.f 1 = includeW := rfl
theorem proj_degree_one : proj.f 1 = projectW := rfl
theorem proj_degree_zero : proj.f 0 = 0 := rfl

/-- p i = 1 on the actual smaller complex. -/
theorem retraction : incl ≫ proj = 𝟙 K := by
  ext j : 1
  rcases j with _|_|j
  · exact (isZero_zero Mod).eq_of_src _ _
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    rfl
  · exact (isZero_zero Mod).eq_of_src _ _

def hComponents : ∀ j k, cObj j ⟶ cObj k
  | 0,1 => liftU
  | _,_ => 0

/-- Actual Mathlib homotopy encoding d h + h d = 1 − i p. -/
def contraction : Homotopy (𝟙 C) (proj ≫ incl) where
  hom := hComponents
  zero j k h := by
    rcases j with _|j
    · rcases k with _|_|k
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm j := by
    rcases j with _|_|j
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,C_d]
      change (𝟙 Q) = (0 : Q ⟶ Q) + (liftU ≫ differential) +
        ((0 : Q ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ Q))
      simp only [zero_add,zero_comp,add_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change (show ℚ from x) = 2*((show ℚ from x)/2)
      ring
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,C_d,C_d]
      change 𝟙 QQ = differential ≫ liftU +
        ((0 : QQ ⟶ (0:Mod)) ≫ (0 : (0:Mod) ⟶ QQ)) + projectW ≫ includeW
      simp only [zero_comp,add_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      let z : ℚ×ℚ := x
      change z = ((2*z.1)/2,0)+(0,z.2)
      ext <;> dsimp <;> ring
    · exact (isZero_zero Mod).eq_of_src _ _

/-- In particular the actual homotopy has precisely the source's basis action. -/
theorem contraction_degree_zero : contraction.hom 0 1 = liftU := rfl
theorem contraction_degree_one (k : ℕ) : contraction.hom 1 k=0 := rfl

/-- The three side conditions, checked in every actual pair of degrees. -/
theorem h_i_zero (j k : ℕ) : incl.f j ≫ contraction.hom j k = 0 := by
  rcases j with _|j
  · exact (isZero_zero Mod).eq_of_src _ _
  · change _ ≫ (0 : C.X (j+1) ⟶ C.X k) = 0; simp

theorem p_h_zero (j k : ℕ) : contraction.hom j k ≫ proj.f k = 0 := by
  rcases j with _|j
  · rcases k with _|_|k
    · change (0 : Q ⟶ Q) ≫ _=0; simp
    · change liftU ≫ projectW = 0
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    · change (0 : Q ⟶ (0:Mod)) ≫ _=0; simp
  · change (0 : C.X (j+1) ⟶ C.X k) ≫ _=0; simp

theorem h_h_zero (j k l : ℕ) : contraction.hom j k ≫ contraction.hom k l = 0 := by
  rcases j with _|j
  · rcases k with _|_|k
    · change (0 : Q ⟶ Q) ≫ _=0; simp
    · change liftU ≫ (0 : QQ ⟶ C.X l)=0; simp
    · change (0 : Q ⟶ (0:Mod)) ≫ _=0; simp
  · change (0 : C.X (j+1) ⟶ C.X k) ≫ _=0; simp

/-- The original chain complex genuinely deformation retracts onto K,
not merely an isomorphic abstract quotient. -/
def actualEquiv : HomotopyEquiv C K where
  hom := proj
  inv := incl
  homotopyHomInvId := contraction.symm
  homotopyInvHomId := retraction ▸ Homotopy.refl (incl ≫ proj)

/-- Equation (36.1) with all five conditions in the actual chain category. -/
theorem all_conditions : incl ≫ proj = 𝟙 K ∧
    (∀ j : ℕ, (𝟙 C : C ⟶ C).f j = dNext j contraction.hom +
      prevD j contraction.hom + (proj ≫ incl).f j) ∧
    (∀ j k, incl.f j ≫ contraction.hom j k = 0) ∧
    (∀ j k, contraction.hom j k ≫ proj.f k = 0) ∧
    (∀ j k l, contraction.hom j k ≫ contraction.hom k l = 0) :=
  ⟨retraction,contraction.comm,h_i_zero,p_h_zero,h_h_zero⟩

end
end MathLibrary.HomologicalAlgebra.RationalContractionExample
