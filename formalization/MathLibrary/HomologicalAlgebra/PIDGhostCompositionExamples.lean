import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! # Actual PID-block ghost compositions
Exercise 35.2. All maps and homotopies below are genuine Mathlib chain
maps and HomotopyCategory morphisms on the stated free complexes. -/
namespace MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex ZeroObject

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

local notation "Mod" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ

def intMul (r : ℤ) : Z ⟶ Z := ModuleCat.ofHom (r • LinearMap.id)

theorem intMul_apply (r x : ℤ) : (intMul r).hom x = r*x := rfl

theorem intMul_zero : intMul 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change 0*x=0
  simp

theorem intMul_comp (r s : ℤ) : intMul r ≫ intMul s = intMul (r*s) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change s*(r*x)=(r*s)*x
  ring

theorem intMul_id : intMul 1 = 𝟙 Z := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change 1*x=x
  simp

theorem intMul_add (r s : ℤ) : intMul (r+s) = intMul r + intMul s := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (r+s)*x=r*x+s*x
  ring

theorem intMul_smul (r s : ℤ) : intMul (r*s) = r • intMul s := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (r*s)*x=r*(s*x)
  ring

theorem intMap_eval (f : Z ⟶ Z) (r : ℤ) : f.hom r = r*f.hom 1 := by
  have h := f.hom.map_smul r (1 : ℤ)
  change f.hom (r*1) = r*f.hom 1 at h
  rw [mul_one] at h
  exact h

theorem intMap_eq (f : Z ⟶ Z) : f = intMul (f.hom 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [intMul_apply,intMap_eval]
  ring

def p0Obj : ℕ → Mod
  | 0 => Z
  | 1 => Z
  | _+2 => 0

def p1Obj : ℕ → Mod
  | 0 => 0
  | 1 => Z
  | 2 => Z
  | _+3 => 0

def p2Obj : ℕ → Mod
  | 0 => 0
  | 1 => 0
  | 2 => Z
  | 3 => Z
  | _+4 => 0

def f1Obj : ℕ → Mod
  | 0 => 0
  | 1 => Z
  | _+2 => 0

def d0 (a : ℤ) : ∀ i, p0Obj (i+1) ⟶ p0Obj i
  | 0 => intMul a
  | _+1 => 0

def d1 (a : ℤ) : ∀ i, p1Obj (i+1) ⟶ p1Obj i
  | 0 => 0
  | 1 => intMul a
  | _+2 => 0

def d2 (a : ℤ) : ∀ i, p2Obj (i+1) ⟶ p2Obj i
  | 0 => 0
  | 1 => 0
  | 2 => intMul a
  | _+3 => 0

def df : ∀ i, f1Obj (i+1) ⟶ f1Obj i := fun _ => 0

theorem sq0 (a : ℤ) (i : ℕ) : d0 a (i+1) ≫ d0 a i = 0 := by
  cases i <;> simp [d0]

theorem sq1 (a : ℤ) (i : ℕ) : d1 a (i+1) ≫ d1 a i = 0 := by
  rcases i with _|_|i <;> simp [d1]

theorem sq2 (a : ℤ) (i : ℕ) : d2 a (i+1) ≫ d2 a i = 0 := by
  rcases i with _|_|_|i <;> simp [d2]

theorem sqf (i : ℕ) : df (i+1) ≫ df i = 0 := by simp [df]

def P0 (a : ℤ) : ChainComplex Mod ℕ := ChainComplex.of p0Obj (d0 a) (sq0 a)
def P1 (a : ℤ) : ChainComplex Mod ℕ := ChainComplex.of p1Obj (d1 a) (sq1 a)
def P2 (a : ℤ) : ChainComplex Mod ℕ := ChainComplex.of p2Obj (d2 a) (sq2 a)
def F1 : ChainComplex Mod ℕ := ChainComplex.of f1Obj df sqf

theorem P0_d (a : ℤ) (i : ℕ) : (P0 a).d (i+1) i = d0 a i := ChainComplex.of_d _ _ _ i
theorem P1_d (a : ℤ) (i : ℕ) : (P1 a).d (i+1) i = d1 a i := ChainComplex.of_d _ _ _ i
theorem P2_d (a : ℤ) (i : ℕ) : (P2 a).d (i+1) i = d2 a i := ChainComplex.of_d _ _ _ i
theorem F1_d (i : ℕ) : F1.d (i+1) i = 0 := ChainComplex.of_d _ _ _ i

def sameComponents (u v : ℤ) : ∀ i, p0Obj i ⟶ p0Obj i
  | 0 => intMul u
  | 1 => intMul v
  | _+2 => 0

def sameMap (a b u v : ℤ) (h : b*v=a*u) : P0 a ⟶ P0 b :=
  ChainComplex.ofHom p0Obj (d0 a) (sq0 a) p0Obj (d0 b) (sq0 b) (sameComponents u v) (by
    intro i
    rcases i with _|_|i
    · change intMul v ≫ intMul b = intMul a ≫ intMul u
      rw [intMul_comp,intMul_comp,mul_comm v b,h]
    · simp [sameComponents,d0]
    · simp [sameComponents,d0])

def ghostComponents (r : ℤ) : ∀ i, p0Obj i ⟶ f1Obj i
  | 0 => 0
  | 1 => intMul r
  | _+2 => 0

def ghost (a r : ℤ) : P0 a ⟶ F1 :=
  ChainComplex.ofHom p0Obj (d0 a) (sq0 a) f1Obj df sqf (ghostComponents r) (by
    intro i
    rcases i with _|_|i <;> simp [ghostComponents,df,d0])

def adjacent01Components (r : ℤ) : ∀ i, p0Obj i ⟶ p1Obj i
  | 0 => 0
  | 1 => intMul r
  | _+2 => 0

def adjacent01 (a b r : ℤ) : P0 a ⟶ P1 b :=
  ChainComplex.ofHom p0Obj (d0 a) (sq0 a) p1Obj (d1 b) (sq1 b) (adjacent01Components r) (by
    intro i
    rcases i with _|_|i <;> simp [adjacent01Components,d1,d0])

def adjacent12Components (r : ℤ) : ∀ i, p1Obj i ⟶ p2Obj i
  | 0 => 0
  | 1 => 0
  | 2 => intMul r
  | _+3 => 0

def adjacent12 (a b r : ℤ) : P1 a ⟶ P2 b :=
  ChainComplex.ofHom p1Obj (d1 a) (sq1 a) p2Obj (d2 b) (sq2 b) (adjacent12Components r) (by
    intro i
    rcases i with _|_|_|i <;> simp [adjacent12Components,d2,d1])

def f : P0 6 ⟶ P0 3 := sameMap 6 3 1 2 (by decide)

def g : P0 3 ⟶ F1 := ghost 3 1

theorem gf : f ≫ g = ghost 6 2 := by
  ext i : 1
  rcases i with _|_|i
  · change intMul 1 ≫ 0 = 0
    simp
  · change intMul 2 ≫ intMul 1 = intMul 2
    rw [intMul_comp,mul_one]
  · rfl

def adjFirst : P0 2 ⟶ P1 2 := adjacent01 2 2 1

def adjSecond : P1 2 ⟶ P2 2 := adjacent12 2 2 1

/-- Consecutive adjacent-degree generators compose to zero already as
actual chain maps. -/
theorem adjacent_composite_zero : adjFirst ≫ adjSecond = 0 := by
  ext i : 1
  rcases i with _|_|_|i
  · rfl
  · change intMul 1 ≫ 0 = 0
    simp
  · change 0 ≫ intMul 1 = 0
    simp
  · rfl


/-- A single-component degree-raising homotopy, in the actual complexes. -/
def ghostHComp (c : ℤ) : ∀ i j, p0Obj i ⟶ f1Obj j
  | 0,1 => intMul c
  | _,_ => 0

def adjacent01HComp (c : ℤ) : ∀ i j, p0Obj i ⟶ p1Obj j
  | 0,1 => intMul c
  | _,_ => 0

def adjacent12HComp (c : ℤ) : ∀ i j, p1Obj i ⟶ p2Obj j
  | 1,2 => intMul c
  | _,_ => 0

def ghostHomotopy (a c : ℤ) : Homotopy (ghost a (a*c)) 0 where
  hom := ghostHComp c
  zero i j h := by
    rcases i with _|i
    · rcases j with _|_|j
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm i := by
    rcases i with _|_|i
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,F1_d]
      change 0 = 0 + intMul c ≫ 0 + 0
      simp
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,F1_d]
      change intMul (a*c) = (intMul a ≫ intMul c) + ((0 : Z ⟶ (0 : Mod)) ≫ (0 : (0 : Mod) ⟶ Z)) + (0 : Z ⟶ Z)
      simp only [intMul_comp,comp_zero,add_zero]
    · exact (isZero_zero Mod).eq_of_src _ _

def adjacent01Homotopy (a c : ℤ) : Homotopy (adjacent01 a a (a*c)) 0 where
  hom := adjacent01HComp c
  zero i j h := by
    rcases i with _|i
    · rcases j with _|_|j
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm i := by
    rcases i with _|_|i
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,P1_d]
      change 0 = 0 + intMul c ≫ 0 + 0
      simp
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,P1_d]
      change intMul (a*c) = (intMul a ≫ intMul c) + ((0 : Z ⟶ Z) ≫ intMul a) + (0 : Z ⟶ Z)
      simp only [intMul_comp,zero_comp,add_zero]
    · exact (isZero_zero Mod).eq_of_src _ _

def adjacent12Homotopy (a c : ℤ) : Homotopy (adjacent12 a a (a*c)) 0 where
  hom := adjacent12HComp c
  zero i j h := by
    rcases i with _|_|i
    · rfl
    · rcases j with _|_|_|j
      · rfl
      · rfl
      · exact (h (by simp [ComplexShape.down])).elim
      · rfl
    · rfl
  comm i := by
    rcases i with _|_|_|i
    · exact (isZero_zero Mod).eq_of_src _ _
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P1_d,P2_d]
      change (0 : Z ⟶ (0 : Mod)) = ((0 : Z ⟶ (0 : Mod)) ≫ (0 : (0 : Mod) ⟶ (0 : Mod))) + (intMul c ≫ (0 : Z ⟶ (0 : Mod))) + (0 : Z ⟶ (0 : Mod))
      simp only [comp_zero,add_zero]
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P1_d,P2_d]
      change intMul (a*c) = (intMul a ≫ intMul c) + ((0 : Z ⟶ Z) ≫ intMul a) + (0 : Z ⟶ Z)
      simp only [intMul_comp,zero_comp,add_zero]
    · exact (isZero_zero Mod).eq_of_src _ _

/-- Exact divisibility obstruction to null-homotopy, from the actual
homotopy equation in degree one. -/
theorem ghost_homotopic_zero_iff (a r : ℤ) :
    Nonempty (Homotopy (ghost a r) 0) ↔ a ∣ r := by
  constructor
  · rintro ⟨h⟩
    have hh := h.comm 1
    rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,F1_d] at hh
    change intMul r = (intMul a ≫ (show Z ⟶ Z from h.hom 0 1)) + ((show Z ⟶ (0 : Mod) from h.hom 1 2) ≫ (0 : (0 : Mod) ⟶ Z)) + (0 : Z ⟶ Z) at hh
    simp only [comp_zero,add_zero] at hh
    have hv := congrArg (fun f : Z ⟶ Z => f.hom 1) hh
    let t : Z ⟶ Z := h.hom 0 1
    change r*1 = t.hom (a*1) at hv
    simp only [mul_one] at hv
    rw [intMap_eval t a] at hv
    exact ⟨t.hom 1,hv⟩
  · rintro ⟨c,rfl⟩
    exact ⟨ghostHomotopy a c⟩

theorem adjacent01_homotopic_zero_iff (a r : ℤ) :
    Nonempty (Homotopy (adjacent01 a a r) 0) ↔ a ∣ r := by
  constructor
  · rintro ⟨h⟩
    have hh := h.comm 1
    rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P0_d,P1_d] at hh
    change intMul r = (intMul a ≫ (show Z ⟶ Z from h.hom 0 1)) + ((show Z ⟶ Z from h.hom 1 2) ≫ intMul a) + (0 : Z ⟶ Z) at hh
    simp only [add_zero] at hh
    have hv := congrArg (fun f : Z ⟶ Z => f.hom 1) hh
    let t : Z ⟶ Z := h.hom 0 1
    let u : Z ⟶ Z := h.hom 1 2
    change r*1 = t.hom (a*1)+a*u.hom 1 at hv
    simp only [mul_one] at hv
    rw [intMap_eval t a] at hv
    refine ⟨t.hom 1+u.hom 1,?_⟩
    rw [hv]
    ring
  · rintro ⟨c,rfl⟩
    exact ⟨adjacent01Homotopy a c⟩

theorem adjacent12_homotopic_zero_iff (a r : ℤ) :
    Nonempty (Homotopy (adjacent12 a a r) 0) ↔ a ∣ r := by
  constructor
  · rintro ⟨h⟩
    have hh := h.comm 2
    rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,P1_d,P2_d] at hh
    change intMul r = (intMul a ≫ (show Z ⟶ Z from h.hom 1 2)) + ((show Z ⟶ Z from h.hom 2 3) ≫ intMul a) + (0 : Z ⟶ Z) at hh
    simp only [add_zero] at hh
    have hv := congrArg (fun f : Z ⟶ Z => f.hom 1) hh
    let t : Z ⟶ Z := h.hom 1 2
    let u : Z ⟶ Z := h.hom 2 3
    change r*1 = t.hom (a*1)+a*u.hom 1 at hv
    simp only [mul_one] at hv
    rw [intMap_eval t a] at hv
    refine ⟨t.hom 1+u.hom 1,?_⟩
    rw [hv]
    ring
  · rintro ⟨c,rfl⟩
    exact ⟨adjacent12Homotopy a c⟩


/-- All actual maps in each shape are exactly their single overlapping
integer coefficient. This proves fullness of the scalar description,
not merely existence of selected maps. -/
theorem ghost_all_maps (a : ℤ) (u : P0 a ⟶ F1) :
    u = ghost a ((show Z ⟶ Z from u.f 1).hom 1) := by
  ext i : 1
  rcases i with _|_|i
  · exact (isZero_zero Mod).eq_of_tgt _ _
  · change (show Z ⟶ Z from u.f 1) = intMul ((show Z ⟶ Z from u.f 1).hom 1)
    exact intMap_eq _
  · exact (isZero_zero Mod).eq_of_src _ _

theorem adjacent01_all_maps (a b : ℤ) (u : P0 a ⟶ P1 b) :
    u = adjacent01 a b ((show Z ⟶ Z from u.f 1).hom 1) := by
  ext i : 1
  rcases i with _|_|i
  · exact (isZero_zero Mod).eq_of_tgt _ _
  · change (show Z ⟶ Z from u.f 1) = intMul ((show Z ⟶ Z from u.f 1).hom 1)
    exact intMap_eq _
  · exact (isZero_zero Mod).eq_of_src _ _

theorem adjacent12_all_maps (a b : ℤ) (u : P1 a ⟶ P2 b) :
    u = adjacent12 a b ((show Z ⟶ Z from u.f 2).hom 1) := by
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · exact (isZero_zero Mod).eq_of_tgt _ _
  · change (show Z ⟶ Z from u.f 2) = intMul ((show Z ⟶ Z from u.f 2).hom 1)
    exact intMap_eq _
  · exact (isZero_zero Mod).eq_of_src _ _

def ghostLinear (a : ℤ) : ℤ →ₗ[ℤ] (P0 a ⟶ F1) where
  toFun := ghost a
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

def adjacent01Linear (a : ℤ) : ℤ →ₗ[ℤ] (P0 a ⟶ P1 a) where
  toFun := adjacent01 a a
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

def adjacent12Linear (a : ℤ) : ℤ →ₗ[ℤ] (P1 a ⟶ P2 a) where
  toFun := adjacent12 a a
  map_add' r s := by
    ext i : 1
    rcases i with _|_|_|i
    · exact (isZero_zero Mod).eq_of_src _ _
    · exact (isZero_zero Mod).eq_of_tgt _ _
    · change intMul (r+s) = intMul r+intMul s
      exact intMul_add r s
    · exact (isZero_zero Mod).eq_of_src _ _
  map_smul' r s := by
    ext i : 1
    rcases i with _|_|_|i
    · exact (isZero_zero Mod).eq_of_src _ _
    · exact (isZero_zero Mod).eq_of_tgt _ _
    · change intMul (r*s) = r • intMul s
      exact intMul_smul r s
    · exact (isZero_zero Mod).eq_of_src _ _

abbrev Q := HomotopyCategory.quotient Mod (ComplexShape.down ℕ)

abbrev HGhost (a : ℤ) := Q.obj (P0 a) ⟶ Q.obj F1
abbrev HAdj01 (a : ℤ) := Q.obj (P0 a) ⟶ Q.obj (P1 a)
abbrev HAdj12 (a : ℤ) := Q.obj (P1 a) ⟶ Q.obj (P2 a)

def ghostClassMap (a : ℤ) : ℤ →ₗ[ℤ] HGhost a :=
  (Q.mapLinearMap ℤ).comp (ghostLinear a)

def adjacent01ClassMap (a : ℤ) : ℤ →ₗ[ℤ] HAdj01 a :=
  (Q.mapLinearMap ℤ).comp (adjacent01Linear a)

def adjacent12ClassMap (a : ℤ) : ℤ →ₗ[ℤ] HAdj12 a :=
  (Q.mapLinearMap ℤ).comp (adjacent12Linear a)

theorem ghostClassMap_apply (a r : ℤ) : ghostClassMap a r = Q.map (ghost a r) := rfl
theorem adjacent01ClassMap_apply (a r : ℤ) :
    adjacent01ClassMap a r = Q.map (adjacent01 a a r) := rfl
theorem adjacent12ClassMap_apply (a r : ℤ) :
    adjacent12ClassMap a r = Q.map (adjacent12 a a r) := rfl

theorem ghostClass_ker (a : ℤ) :
    LinearMap.ker (ghostClassMap a) = (Ideal.span {a} : Submodule ℤ ℤ) := by
  ext r
  change Q.map (ghost a r) = 0 ↔ r∈Ideal.span {a}
  rw [HomotopyCategory.quotient_map_eq_zero_iff,ghost_homotopic_zero_iff,Ideal.mem_span_singleton]

theorem adjacent01Class_ker (a : ℤ) :
    LinearMap.ker (adjacent01ClassMap a) = (Ideal.span {a} : Submodule ℤ ℤ) := by
  ext r
  change Q.map (adjacent01 a a r) = 0 ↔ r∈Ideal.span {a}
  rw [HomotopyCategory.quotient_map_eq_zero_iff,adjacent01_homotopic_zero_iff,Ideal.mem_span_singleton]

theorem adjacent12Class_ker (a : ℤ) :
    LinearMap.ker (adjacent12ClassMap a) = (Ideal.span {a} : Submodule ℤ ℤ) := by
  ext r
  change Q.map (adjacent12 a a r) = 0 ↔ r∈Ideal.span {a}
  rw [HomotopyCategory.quotient_map_eq_zero_iff,adjacent12_homotopic_zero_iff,Ideal.mem_span_singleton]

theorem ghostClass_surj (a : ℤ) : Function.Surjective (ghostClassMap a) := by
  intro u
  let v : P0 a ⟶ F1 := Q.preimage u
  refine ⟨(show Z ⟶ Z from v.f 1).hom 1,?_⟩
  rw [ghostClassMap_apply,← ghost_all_maps a v]
  exact Q.map_preimage u

theorem adjacent01Class_surj (a : ℤ) : Function.Surjective (adjacent01ClassMap a) := by
  intro u
  let v : P0 a ⟶ P1 a := Q.preimage u
  refine ⟨(show Z ⟶ Z from v.f 1).hom 1,?_⟩
  rw [adjacent01ClassMap_apply,← adjacent01_all_maps a a v]
  exact Q.map_preimage u

theorem adjacent12Class_surj (a : ℤ) : Function.Surjective (adjacent12ClassMap a) := by
  intro u
  let v : P1 a ⟶ P2 a := Q.preimage u
  refine ⟨(show Z ⟶ Z from v.f 2).hom 1,?_⟩
  rw [adjacent12ClassMap_apply,← adjacent12_all_maps a a v]
  exact Q.map_preimage u

/-- Exact quotient construction for the genuine homotopy Hom module. -/
def residueIso {H : Type*} [AddCommGroup H] (a : ℕ) (L : ℤ →ₗ[ℤ] H)
    (hker : LinearMap.ker L = (Ideal.span {(a:ℤ)} : Submodule ℤ ℤ))
    (hs : Function.Surjective L) : ZMod a ≃ₗ[ℤ] H :=
  ((Int.quotientSpanNatEquivZMod a).symm.toAddEquiv.toIntLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ hker.symm)).trans (L.quotKerEquivOfSurjective hs)

theorem residueIso_cast {H : Type*} [AddCommGroup H] (a : ℕ) (L : ℤ →ₗ[ℤ] H)
    (hker : LinearMap.ker L = (Ideal.span {(a:ℤ)} : Submodule ℤ ℤ))
    (hs : Function.Surjective L) (r : ℤ) :
    residueIso a L hker hs (r : ZMod a) = L r := by
  have h : (Int.quotientSpanNatEquivZMod a).symm (r : ZMod a) =
      Ideal.Quotient.mk (Ideal.span {(a:ℤ)}) r :=
    congrArg (fun f : ℤ →+* (ℤ ⧸ Ideal.span {(a:ℤ)}) => f r)
      (Int.quotientSpanNatEquivZMod_comp_castRingHom a)
  unfold residueIso
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  change (L.quotKerEquivOfSurjective hs)
    ((Submodule.quotEquivOfEq _ _ hker.symm)
      ((Int.quotientSpanNatEquivZMod a).symm (r : ZMod a))) = _
  rw [h]
  change (L.quotKerEquivOfSurjective hs)
    ((Submodule.quotEquivOfEq _ _ hker.symm) (Submodule.Quotient.mk r)) = _
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Genuine ZMod classification, now of actual HomotopyCategory Homs. -/
def ghostIso (a : ℕ) : ZMod a ≃ₗ[ℤ] HGhost a :=
  residueIso a (ghostClassMap a) (ghostClass_ker a) (ghostClass_surj a)
def adjacent01Iso (a : ℕ) : ZMod a ≃ₗ[ℤ] HAdj01 a :=
  residueIso a (adjacent01ClassMap a) (adjacent01Class_ker a) (adjacent01Class_surj a)
def adjacent12Iso (a : ℕ) : ZMod a ≃ₗ[ℤ] HAdj12 a :=
  residueIso a (adjacent12ClassMap a) (adjacent12Class_ker a) (adjacent12Class_surj a)

theorem ghostIso_cast (a : ℕ) (r : ℤ) : ghostIso a (r : ZMod a) = Q.map (ghost a r) :=
  residueIso_cast a (ghostClassMap a) (ghostClass_ker a) (ghostClass_surj a) r
theorem adjacent01Iso_cast (a : ℕ) (r : ℤ) :
    adjacent01Iso a (r : ZMod a) = Q.map (adjacent01 a a r) :=
  residueIso_cast a (adjacent01ClassMap a) (adjacent01Class_ker a) (adjacent01Class_surj a) r
theorem adjacent12Iso_cast (a : ℕ) (r : ℤ) :
    adjacent12Iso a (r : ZMod a) = Q.map (adjacent12 a a r) :=
  residueIso_cast a (adjacent12ClassMap a) (adjacent12Class_ker a) (adjacent12Class_surj a) r

theorem gf_class : Q.map (f ≫ g) = ghostIso 6 (2 : ZMod 6) := by
  rw [gf]
  exact (ghostIso_cast 6 2).symm

theorem gf_class_nonzero : Q.map (f ≫ g) ≠ 0 := by
  rw [gf_class]
  exact (ghostIso 6).map_ne_zero_iff.mpr (by decide)

theorem g_class : Q.map g = ghostIso 3 (1 : ZMod 3) :=
  (ghostIso_cast 3 1).symm

theorem g_class_nonzero : Q.map g ≠ 0 := by
  rw [g_class]
  exact (ghostIso 3).map_ne_zero_iff.mpr (by decide)

/-- The genuine composition in the actual homotopy category is nonzero,
although the second factor has zero action on homology. -/
theorem ordinary_ghost_class_composite_nonzero : Q.map f ≫ Q.map g ≠ 0 := by
  rw [← Q.map_comp]
  exact gf_class_nonzero

theorem adjacent_first_class : Q.map adjFirst = adjacent01Iso 2 (1 : ZMod 2) :=
  (adjacent01Iso_cast 2 1).symm

theorem adjacent_second_class : Q.map adjSecond = adjacent12Iso 2 (1 : ZMod 2) :=
  (adjacent12Iso_cast 2 1).symm

theorem adjacent_first_class_nonzero : Q.map adjFirst ≠ 0 := by
  rw [adjacent_first_class]
  exact (adjacent01Iso 2).map_ne_zero_iff.mpr (by decide)

theorem adjacent_second_class_nonzero : Q.map adjSecond ≠ 0 := by
  rw [adjacent_second_class]
  exact (adjacent12Iso 2).map_ne_zero_iff.mpr (by decide)

theorem adjacent_classes_composite_zero : Q.map adjFirst ≫ Q.map adjSecond = 0 := by
  rw [← Q.map_comp,adjacent_composite_zero,Q.map_zero]


/-- An actual map from P₀(a) which is supported only on its upper
degree is zero on all actual homology, for nonzero a. -/
theorem p0_upper_homology_zero {D : ChainComplex Mod ℕ} (a : ℤ) (ha : a≠0)
    (u : P0 a ⟶ D) (hu : ∀ i, i≠1 → u.f i=0) (i : ℕ) :
    homologyMap u i = 0 := by
  apply (cancel_epi ((P0 a).homologyπ i)).1
  rw [homologyπ_naturality,comp_zero]
  have hc : cyclesMap u i = 0 := by
    apply (cancel_mono (D.iCycles i)).1
    rw [cyclesMap_i,zero_comp]
    by_cases hi : i=1
    · subst i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      let v : ℤ := (P0 a).iCycles 1 z
      have hz := congrArg (fun h : (P0 a).cycles 1 ⟶ Z => h.hom z)
        ((P0 a).iCycles_d 1 0)
      change a*v=0 at hz
      have hv : v=0 := (mul_eq_zero.mp hz).resolve_left ha
      have h0 : ((P0 a).iCycles 1).hom z=0 := hv
      change (u.f 1).hom (((P0 a).iCycles 1).hom z) = 0
      rw [h0,map_zero]
    · rw [hu i hi,comp_zero]
  rw [hc,zero_comp]

/-- The analogous actual upper-degree statement for the shifted P₁. -/
theorem p1_upper_homology_zero {D : ChainComplex Mod ℕ} (a : ℤ) (ha : a≠0)
    (u : P1 a ⟶ D) (hu : ∀ i, i≠2 → u.f i=0) (i : ℕ) :
    homologyMap u i = 0 := by
  apply (cancel_epi ((P1 a).homologyπ i)).1
  rw [homologyπ_naturality,comp_zero]
  have hc : cyclesMap u i = 0 := by
    apply (cancel_mono (D.iCycles i)).1
    rw [cyclesMap_i,zero_comp]
    by_cases hi : i=2
    · subst i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      let v : ℤ := (P1 a).iCycles 2 z
      have hz := congrArg (fun h : (P1 a).cycles 2 ⟶ Z => h.hom z)
        ((P1 a).iCycles_d 2 1)
      change a*v=0 at hz
      have hv : v=0 := (mul_eq_zero.mp hz).resolve_left ha
      have h0 : ((P1 a).iCycles 2).hom z=0 := hv
      change (u.f 2).hom (((P1 a).iCycles 2).hom z) = 0
      rw [h0,map_zero]
    · rw [hu i hi,comp_zero]
  rw [hc,zero_comp]

theorem ghost_homology_zero (a r : ℤ) (ha : a≠0) (i : ℕ) :
    homologyMap (ghost a r) i = 0 := by
  apply p0_upper_homology_zero a ha (ghost a r) _ i
  intro j hj
  rcases j with _|_|n
  · rfl
  · exact (hj rfl).elim
  · rfl

theorem g_homology_zero (i : ℕ) : homologyMap g i = 0 :=
  ghost_homology_zero 3 1 (by decide) i

theorem gf_homology_zero (i : ℕ) : homologyMap (f ≫ g) i = 0 := by
  rw [gf]
  exact ghost_homology_zero 6 2 (by decide) i

theorem adjacent_first_homology_zero (i : ℕ) : homologyMap adjFirst i = 0 := by
  apply p0_upper_homology_zero 2 (by decide) adjFirst _ i
  intro j hj
  rcases j with _|_|n
  · rfl
  · exact (hj rfl).elim
  · rfl

theorem adjacent_second_homology_zero (i : ℕ) : homologyMap adjSecond i = 0 := by
  apply p1_upper_homology_zero 2 (by decide) adjSecond _ i
  intro j hj
  rcases j with _|_|_|n
  · rfl
  · rfl
  · exact (hj rfl).elim
  · rfl

/-- The initial same-degree f is genuinely a homology-visible map.
Its actual degree-zero cyclic quotient sees the coefficient 1. -/
def p0OpcyclesIso (a : ℕ) (ha : a≠0) :
    (P0 a).opcycles 0 ≅ ModuleCat.of ℤ (ZMod a) := by
  haveI : Epi (cyclicIntegerSequence a).g := (cyclicIntegerSequence_shortExact ha).epi_g
  exact ((P0 a).opcyclesIsCokernel (i := 1) (j := 0) (by simp [ComplexShape.prev])).coconePointUniqueUpToIso
    (cyclicIntegerSequence_shortExact ha).exact.gIsCokernel

theorem p0OpcyclesIso_comm (a : ℕ) (ha : a≠0) :
    (P0 a).pOpcycles 0 ≫ (p0OpcyclesIso a ha).hom = (cyclicIntegerSequence a).g := by
  haveI : Epi (cyclicIntegerSequence a).g := (cyclicIntegerSequence_shortExact ha).epi_g
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((P0 a).opcyclesIsCokernel (i := 1) (j := 0) (by simp [ComplexShape.prev]))
    (cyclicIntegerSequence_shortExact ha).exact.gIsCokernel WalkingParallelPair.one

theorem f_homology_nonzero : homologyMap f 0 ≠ 0 := by
  intro hf
  have h := homologyι_naturality f 0
  rw [hf,zero_comp] at h
  let e := (P0 6).isoHomologyι₀
  haveI : Epi ((P0 6).homologyι 0) := inferInstanceAs (Epi e.hom)
  have ho : opcyclesMap f 0 = 0 := by
    apply (cancel_epi ((P0 6).homologyι 0)).1
    rw [comp_zero]
    exact h.symm
  have hp := p_opcyclesMap f 0
  rw [ho,comp_zero] at hp
  have hh := congrArg (fun u => u ≫ (p0OpcyclesIso 3 (by decide)).hom) hp
  dsimp only at hh
  rw [zero_comp,assoc] at hh
  have hzero : f.f 0 ≫ (cyclicIntegerSequence 3).g = 0 := by
    calc
      _ = f.f 0 ≫ ((P0 3).pOpcycles 0 ≫ (p0OpcyclesIso 3 (by decide)).hom) :=
        congrArg (fun t => f.f 0 ≫ t) (p0OpcyclesIso_comm 3 (by decide)).symm
      _ = 0 := hh.symm
  have hv := congrArg (fun t : (P0 6).X 0 ⟶ ModuleCat.of ℤ (ZMod 3) =>
    t.hom (show (P0 6).X 0 from (1:ℤ))) hzero
  change (1 : ZMod 3) = 0 at hv
  exact one_ne_zero hv

end
end MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples
