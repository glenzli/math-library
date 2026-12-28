import MathLibrary.HomologicalAlgebra.FiniteFilteredPerturbation
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-! # Exercise 36.5: filtration lowering does not force a differential.
Actual three-degree rational complex with zero old differential and
actual degree-minus-one perturbation on the total module. The actual
finite correction operator from exercise 36.2 is used. -/
namespace MathLibrary.HomologicalAlgebra.FilteredNonDifferential
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex
open MathLibrary.HomologicalAlgebra.FiniteFilteredPerturbation
noncomputable section
local notation "Mod" => ModuleCat ℚ
local notation "Q" => ModuleCat.of ℚ ℚ
abbrev V := ℚ×ℚ×ℚ
abbrev E := Module.End ℚ V

def w0 : V := (1,0,0)
def w1 : V := (0,1,0)
def w2 : V := (0,0,1)

/-- True linear map δ(w₂)=w₁, δ(w₁)=w₀, δ(w₀)=0. -/
def delta : E := {
  toFun := fun x => (x.2.1,x.2.2,0)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro r x; ext <;> simp }

theorem delta_w2 : delta w2=w1 := rfl
theorem delta_w1 : delta w1=w0 := rfl
theorem delta_w0 : delta w0=0 := rfl

theorem w0_nonzero : w0≠0 := by
  intro h; have a := congrArg Prod.fst h; norm_num [w0] at a

theorem delta_sq_w2 : (delta^2) w2=w0 := rfl

theorem delta_sq_ne_zero : delta^2≠0 := by
  intro h
  have he := congrArg (fun f : E => f w2) h
  exact w0_nonzero (delta_sq_w2.symm.trans he)

/-- Actual coordinate projection to the two higher grades. -/
def tailMap : V →ₗ[ℚ] ℚ×ℚ := {
  toFun := Prod.snd
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl }

def lastMap : V →ₗ[ℚ] ℚ := {
  toFun := fun x => x.2.2
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl }

/-- The shifted actual submodule filtration: 0, Qw₀, Qw₀+Qw₁, V. -/
def F : ℕ → Submodule ℚ V
  | 0 => ⊥
  | 1 => LinearMap.ker tailMap
  | 2 => LinearMap.ker lastMap
  | _+3 => ⊤

theorem F_zero : F 0=⊥ := rfl
theorem F_top : F 3=⊤ := rfl

theorem F_one_mem (x : V) : x ∈ F 1 ↔ x.2.1=0 ∧ x.2.2=0 := by
  change tailMap x=0 ↔ _
  change x.2=(0,0) ↔ _
  exact Prod.ext_iff

theorem F_two_mem (x : V) : x ∈ F 2 ↔ x.2.2=0 := by rfl

theorem F_monotone : Monotone F := by
  apply monotone_nat_of_le_succ
  intro j
  rcases j with _|_|_|j
  · exact bot_le
  · intro x hx
    exact (F_two_mem x).2 ((F_one_mem x).1 hx).2
  · exact le_top
  · exact le_rfl

theorem w0_layer : w0 ∈ F 1 ∧ w0∉F 0 := by
  refine ⟨(F_one_mem w0).2 ⟨rfl,rfl⟩,?_⟩
  change ¬ w0 ∈ (⊥ : Submodule ℚ V)
  intro h
  rw [Submodule.mem_bot] at h
  exact w0_nonzero h

theorem w1_layer : w1 ∈ F 2 ∧ w1∉F 1 := by
  refine ⟨(F_two_mem w1).2 rfl,?_⟩
  rw [F_one_mem]
  norm_num [w1]

theorem w2_layer : w2 ∈ F 3 ∧ w2∉F 2 := by
  refine ⟨by simp [F],?_⟩
  rw [F_two_mem]
  norm_num [w2]

/-- Every actual filtration layer is sent into the preceding layer. -/
theorem delta_lowers : Lowers F delta := by
  intro j x hx
  rcases j with _|_|_|j
  · obtain ⟨h1,h2⟩ := (F_one_mem x).1 hx
    change delta x∈(⊥ : Submodule ℚ V)
    rw [Submodule.mem_bot]
    change (x.2.1,x.2.2,0)=(0,0,0)
    rw [h1,h2]
  · apply (F_one_mem (delta x)).2
    exact ⟨(F_two_mem x).1 hx,rfl⟩
  · exact (F_two_mem (delta x)).2 rfl
  · exact Submodule.mem_top

theorem delta_cube_zero : delta^3=0 :=
  lowers_nilpotent 2 F_zero F_top delta_lowers

/-- The formula itself gives A=δ when h=0, using the actual finite
correction from exercise 36.2. -/
theorem actual_correction : correction 2 delta (0:E) = delta := by
  simp [correction,series,Finset.sum_range_succ]

/-- With d_K=0, i=p=1 and h=0 the actual candidate D_K equals A. -/
def candidateDK : E := 0 + 1 * correction 2 delta (0:E) * 1

theorem candidateDK_eq_delta : candidateDK=delta := by simp [candidateDK,actual_correction]

theorem candidateDK_sq_ne_zero : candidateDK^2≠0 := by rw [candidateDK_eq_delta]; exact delta_sq_ne_zero

/-- The old and smaller complexes really are the same zero-differential
complex, one basis vector in each degree 0,1,2. -/
def objs : ℕ → Mod
  | 0 => Q
  | 1 => Q
  | 2 => Q
  | _+3 => 0

def oldD : ∀ j, objs (j+1) ⟶ objs j := fun _ => 0

def C : ChainComplex Mod ℕ := ChainComplex.of objs oldD (by intro j; simp [oldD])

theorem old_d_zero (j : ℕ) : C.d (j+1) j = 0 := ChainComplex.of_d _ _ _ j

/-- Old i,p are identities, and old h is the actual zero homotopy. -/
def oldEquiv : HomotopyEquiv C C := HomotopyEquiv.refl C

theorem old_hom_id : oldEquiv.hom = 𝟙 C := rfl
theorem old_inv_id : oldEquiv.inv = 𝟙 C := rfl
theorem old_homotopy_zero (j k : ℕ) : oldEquiv.homotopyHomInvId.hom j k=0 := rfl

/-- Actual embedding of each chain group into the graded total module. -/
def incl0 : Q ⟶ ModuleCat.of ℚ V := ModuleCat.ofHom {
  toFun := fun x => (x,0,0)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro r x; ext <;> simp }

def incl1 : Q ⟶ ModuleCat.of ℚ V := ModuleCat.ofHom {
  toFun := fun x => (0,x,0)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro r x; ext <;> simp }

def incl2 : Q ⟶ ModuleCat.of ℚ V := ModuleCat.ofHom {
  toFun := fun x => (0,0,x)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro r x; ext <;> simp }

def gradeIncl : ∀ j, C.X j ⟶ ModuleCat.of ℚ V
  | 0 => incl0
  | 1 => incl1
  | 2 => incl2
  | _+3 => 0

theorem gradeIncl_basis0 : (gradeIncl 0).hom (show C.X 0 from (1:ℚ))=w0 := rfl
theorem gradeIncl_basis1 : (gradeIncl 1).hom (show C.X 1 from (1:ℚ))=w1 := rfl
theorem gradeIncl_basis2 : (gradeIncl 2).hom (show C.X 2 from (1:ℚ))=w2 := rfl

/-- The genuinely typed family of candidate boundary maps is identity
between degrees 2→1 and 1→0, and zero otherwise. -/
def candidateD : ∀ j, C.X (j+1) ⟶ C.X j
  | 0 => 𝟙 Q
  | 1 => 𝟙 Q
  | _+2 => 0

theorem candidateD_graded (j : ℕ) : gradeIncl (j+1) ≫ ModuleCat.ofHom candidateDK =
    candidateD j ≫ gradeIncl j := by
  rw [candidateDK_eq_delta]
  rcases j with _|_|_|j
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  · exact (isZero_zero Mod).eq_of_src _ _
  · exact (isZero_zero Mod).eq_of_src _ _

theorem candidateD_bottom : gradeIncl 0 ≫ ModuleCat.ofHom candidateDK = 0 := by
  rw [candidateDK_eq_delta]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

/-- It is not even possible to use these genuinely typed maps as a
ChainComplex differential: the necessary differential identity fails. -/
theorem candidateD_composite_nonzero : candidateD 1 ≫ candidateD 0 ≠ 0 := by
  change (𝟙 Q) ≫ (𝟙 Q) ≠ 0
  rw [id_comp]
  intro h
  have he := congrArg (fun f : Q ⟶ Q => f.hom 1) h
  exact (one_ne_zero : (1:ℚ)≠0) he

theorem failed_chain_condition : ¬ ∀ j, candidateD (j+1) ≫ candidateD j = 0 :=
  fun h => candidateD_composite_nonzero (h 0)

/-- Strict filtration lowering and nilpotence of higher exponent do not
imply square-zero, so (d+δ)^2=0 cannot be omitted. -/
theorem counterexample : Lowers F delta ∧ delta^3=0 ∧ delta^2≠0 ∧
    candidateDK=delta ∧ candidateDK^2≠0 ∧ (¬ ∀ j, candidateD (j+1) ≫ candidateD j=0) :=
  ⟨delta_lowers,delta_cube_zero,delta_sq_ne_zero,candidateDK_eq_delta,candidateDK_sq_ne_zero,failed_chain_condition⟩

end
end MathLibrary.HomologicalAlgebra.FilteredNonDifferential
