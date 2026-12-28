import MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples
import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Tactic

/-! # Actual direct-sum homotopy Hom for exercise 35.3.
The two summands give a rank-two free group in degree two, and a rank-one
free group in degree one. Work with the genuine ChainComplex and its
HomotopyCategory quotient. -/
namespace MathLibrary.HomologicalAlgebra.PIDDirectSumHomotopy
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex ZeroObject
open MathLibrary.HomologicalAlgebra.PIDGhostCompositionExamples
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
local notation "Mod" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "ZZ" => ModuleCat.of ℤ (ℤ × ℤ)

def pairMap (u v w t : ℤ) : ZZ ⟶ ZZ := ModuleCat.ofHom {
  toFun := fun x => (u*x.1+v*x.2,w*x.1+t*x.2)
  map_add' := by intro x y; ext <;> dsimp <;> ring
  map_smul' := by intro r x; ext <;> change _ = _ <;> dsimp <;> ring }

def lowerMap (a : ℤ) : ZZ ⟶ Z := ModuleCat.ofHom {
  toFun := fun x => a*x.1
  map_add' := by intro x y; dsimp; ring
  map_smul' := by intro r x; change a*(r*x.1)=r*(a*x.1); ring }

def upperMap (u v : ℤ) : Z ⟶ ZZ := ModuleCat.ofHom {
  toFun := fun x => (u*x,v*x)
  map_add' := by intro x y; ext <;> dsimp <;> ring
  map_smul' := by intro r x; ext <;> dsimp <;> ring }

theorem pairMap_apply (u v w t : ℤ) (x : ℤ×ℤ) :
    (pairMap u v w t).hom x = (u*x.1+v*x.2,w*x.1+t*x.2) := rfl

theorem lowerMap_apply (a : ℤ) (x : ℤ×ℤ) : (lowerMap a).hom x = a*x.1 := rfl

theorem upperMap_apply (u v x : ℤ) : (upperMap u v).hom x = (u*x,v*x) := rfl

theorem pairMap_eval (f : ZZ ⟶ ZZ) (x : ℤ×ℤ) :
    f.hom x = x.1 • f.hom (1,0) + x.2 • f.hom (0,1) := by
  have h : x = x.1 • ((1,0) : ℤ×ℤ) + x.2 • ((0,1) : ℤ×ℤ) := by ext <;> simp
  conv_lhs => rw [h]
  rw [map_add,map_smul,map_smul]

theorem pairMap_eq (f : ZZ ⟶ ZZ) : f = pairMap (f.hom (1,0)).1 (f.hom (0,1)).1
    (f.hom (1,0)).2 (f.hom (0,1)).2 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  rw [pairMap_eval,pairMap_apply]
  ext <;> simp [zsmul_eq_mul] <;> ring

def cObj : ℕ → Mod
  | 0 => 0
  | 1 => Z
  | 2 => ZZ
  | _+3 => 0

def cD (a : ℤ) : ∀ i, cObj (i+1) ⟶ cObj i
  | 0 => 0
  | 1 => lowerMap a
  | _+2 => 0

theorem cD_sq (a : ℤ) (i : ℕ) : cD a (i+1) ≫ cD a i = 0 := by
  rcases i with _|_|i <;> simp [cD]

def C (a : ℤ) : ChainComplex Mod ℕ := ChainComplex.of cObj (cD a) (cD_sq a)

theorem C_d (a : ℤ) (i : ℕ) : (C a).d (i+1) i = cD a i := ChainComplex.of_d _ _ _ i

/-- Parameters (t,r,s): the free component, mixed torsion diagonal, and
adjacent ghost component respectively. -/
def components (t r s : ℤ) : ∀ i, cObj i ⟶ cObj i
  | 0 => 0
  | 1 => intMul (3*r)
  | 2 => pairMap (2*r) 0 s t
  | _+3 => 0

def f46 (t r s : ℤ) : C 4 ⟶ C 6 :=
  ChainComplex.ofHom cObj (cD 4) (cD_sq 4) cObj (cD 6) (cD_sq 6) (components t r s) (by
    intro i
    rcases i with _|_|_|i
    · simp [components,cD]
    · change pairMap (2*r) 0 s t ≫ lowerMap 6 = lowerMap 4 ≫ intMul (3*r)
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change 6*((2*r)*x.1+0*x.2) = (3*r)*(4*x.1)
      ring
    · simp [components,cD]
    · simp [components,cD])

theorem f46_components (t r s : ℤ) :
    (f46 t r s).f 1 = intMul (3*r) ∧ (f46 t r s).f 2 = pairMap (2*r) 0 s t := ⟨rfl,rfl⟩

theorem f46_all_maps (f : C 4 ⟶ C 6) : ∃ t r s : ℤ, f = f46 t r s := by
  let u : Z ⟶ Z := f.f 1
  let v : ZZ ⟶ ZZ := f.f 2
  have h := f.comm 2 1
  change v ≫ lowerMap 6 = lowerMap 4 ≫ u at h
  have h1 := congrArg (fun g : ZZ ⟶ Z => g.hom (1,0)) h
  have h2 := congrArg (fun g : ZZ ⟶ Z => g.hom (0,1)) h
  change 6*(v.hom (1,0)).1 = u.hom (4*1) at h1
  change 6*(v.hom (0,1)).1 = u.hom (4*0) at h2
  simp only [mul_one,intMap_eval u 4] at h1
  simp only [mul_zero,map_zero] at h2
  let r := u.hom 1 / 3
  have hu : u.hom 1=3*r := by dsimp [r]; omega
  have hv : (v.hom (1,0)).1=2*r := by dsimp [r]; omega
  have hw : (v.hom (0,1)).1=0 := by omega
  refine ⟨(v.hom (0,1)).2,r,(v.hom (1,0)).2,?_⟩
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · change u = intMul (3*r)
    rw [intMap_eq u,hu]
  · change v = pairMap (2*r) 0 (v.hom (1,0)).2 (v.hom (0,1)).2
    conv_lhs => rw [pairMap_eq v,hv,hw]
  · exact (isZero_zero Mod).eq_of_src _ _

def hComponents (x y : ℤ) : ∀ i j, cObj i ⟶ cObj j
  | 1,2 => upperMap x y
  | _,_ => 0

def f46Homotopy (x y : ℤ) : Homotopy (f46 0 (2*x) (4*y)) 0 where
  hom := hComponents x y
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
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,C_d,C_d]
      change intMul (3*(2*x)) = ((0 : Z ⟶ (0 : Mod)) ≫ (0 : (0 : Mod) ⟶ Z)) +
        (upperMap x y ≫ lowerMap 6) + (0 : Z ⟶ Z)
      simp only [zero_comp,zero_add,add_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      change (3*(2*x))*z=6*(x*z)
      ring
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,C_d,C_d]
      change pairMap (2*(2*x)) 0 (4*y) 0 = (lowerMap 4 ≫ upperMap x y) +
        ((0 : ZZ ⟶ (0 : Mod)) ≫ (0 : (0 : Mod) ⟶ ZZ)) + (0 : ZZ ⟶ ZZ)
      simp only [zero_comp,add_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      change ((2*(2*x))*z.1+0*z.2,(4*y)*z.1+0*z.2) = (x*(4*z.1),y*(4*z.1))
      ext <;> dsimp <;> ring
    · exact (isZero_zero Mod).eq_of_src _ _

theorem f46_homotopic_zero_iff (t r s : ℤ) :
    Nonempty (Homotopy (f46 t r s) 0) ↔ t=0 ∧ (2:ℤ)∣r ∧ (4:ℤ)∣s := by
  constructor
  · rintro ⟨h⟩
    have h1 := h.comm 1
    have h2 := h.comm 2
    rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,C_d,C_d] at h1 h2
    let g : Z ⟶ ZZ := h.hom 1 2
    let h01 : (0 : Mod) ⟶ Z := h.hom 0 1
    let h23 : ZZ ⟶ (0 : Mod) := h.hom 2 3
    change intMul (3*r) = ((0 : Z ⟶ (0 : Mod)) ≫ h01) +
      (g ≫ lowerMap 6) + (0 : Z ⟶ Z) at h1
    simp only [zero_comp,zero_add,add_zero] at h1
    change pairMap (2*r) 0 s t = (lowerMap 4 ≫ g) +
      (h23 ≫ (0 : (0 : Mod) ⟶ ZZ)) + (0 : ZZ ⟶ ZZ) at h2
    simp only [comp_zero,add_zero] at h2
    have a := congrArg (fun f : Z ⟶ Z => f.hom 1) h1
    change (3*r)*1=6*(g.hom 1).1 at a
    have b := congrArg (fun f : ZZ ⟶ ZZ => (f.hom (1,0)).2) h2
    change s*1+t*0 = (g.hom (4*1)).2 at b
    have c := congrArg (fun f : ZZ ⟶ ZZ => (f.hom (0,1)).2) h2
    change s*0+t*1 = (g.hom (4*0)).2 at c
    simp at c
    have hb := g.hom.map_smul (4:ℤ) (1:ℤ)
    change g.hom (4*1) = 4 • g.hom 1 at hb
    rw [hb] at b
    change s*1+t*0=4*(g.hom 1).2 at b
    exact ⟨by omega, ⟨(g.hom 1).1,by omega⟩, ⟨(g.hom 1).2,by omega⟩⟩
  · rintro ⟨rfl,⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact ⟨f46Homotopy x y⟩


abbrev Params := ℤ × ℤ × ℤ
abbrev Residues := ℤ × ZMod 2 × ZMod 4
abbrev HH := Q.obj (C 4) ⟶ Q.obj (C 6)

def paramLinear : Params →ₗ[ℤ] (C 4 ⟶ C 6) where
  toFun p := f46 p.1 p.2.1 p.2.2
  map_add' p q := by
    ext i : 1
    rcases i with _|_|_|i
    · exact (isZero_zero Mod).eq_of_src _ _
    · change intMul (3*(p.2.1+q.2.1)) = intMul (3*p.2.1)+intMul (3*q.2.1)
      rw [mul_add,intMul_add]
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      change ((2*(p.2.1+q.2.1))*z.1+0*z.2,(p.2.2+q.2.2)*z.1+(p.1+q.1)*z.2) =
        ((2*p.2.1)*z.1+0*z.2,p.2.2*z.1+p.1*z.2) + ((2*q.2.1)*z.1+0*z.2,q.2.2*z.1+q.1*z.2)
      ext <;> dsimp <;> ring
    · exact (isZero_zero Mod).eq_of_src _ _
  map_smul' n p := by
    ext i : 1
    rcases i with _|_|_|i
    · exact (isZero_zero Mod).eq_of_src _ _
    · change intMul (3*(n*p.2.1)) = n • intMul (3*p.2.1)
      rw [← intMul_smul]
      congr 1
      ring
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      change ((2*(n*p.2.1))*z.1+0*z.2,(n*p.2.2)*z.1+(n*p.1)*z.2) =
        n • ((2*p.2.1)*z.1+0*z.2,p.2.2*z.1+p.1*z.2)
      ext <;> dsimp <;> ring
    · exact (isZero_zero Mod).eq_of_src _ _

def classMap : Params →ₗ[ℤ] HH := (Q.mapLinearMap ℤ).comp paramLinear

theorem classMap_apply (t r s : ℤ) : classMap (t,r,s) = Q.map (f46 t r s) := rfl

theorem classMap_surj : Function.Surjective classMap := by
  intro u
  let f : C 4 ⟶ C 6 := Q.preimage u
  obtain ⟨t,r,s,hh⟩ := f46_all_maps f
  refine ⟨(t,r,s),?_⟩
  rw [classMap_apply,← hh]
  exact Q.map_preimage u

def reduction : Params →ₗ[ℤ] Residues where
  toFun p := (p.1,(p.2.1 : ZMod 2),(p.2.2 : ZMod 4))
  map_add' p q := by rcases p with ⟨t,r,s⟩; rcases q with ⟨x,y,z⟩; ext <;> simp
  map_smul' n p := by rcases p with ⟨t,r,s⟩; ext <;> simp [zsmul_eq_mul]

theorem reduction_surj : Function.Surjective reduction := by
  rintro ⟨t,r,s⟩
  refine ⟨(t,(r.val:ℤ),(s.val:ℤ)),?_⟩
  change (t,((r.val:ℤ):ZMod 2),((s.val:ℤ):ZMod 4)) = (t,r,s)
  simp

theorem classMap_ker : LinearMap.ker classMap = LinearMap.ker reduction := by
  ext p
  rcases p with ⟨t,r,s⟩
  change Q.map (f46 t r s) = 0 ↔ reduction (t,r,s) = 0
  rw [HomotopyCategory.quotient_map_eq_zero_iff,f46_homotopic_zero_iff]
  change t=0 ∧ (2:ℤ)∣r ∧ (4:ℤ)∣s ↔ (t,(r:ZMod 2),(s:ZMod 4)) = 0
  simp [Prod.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

def actualIso : Residues ≃ₗ[ℤ] HH :=
  (reduction.quotKerEquivOfSurjective reduction_surj).symm.trans
    ((Submodule.quotEquivOfEq _ _ classMap_ker.symm).trans
      (classMap.quotKerEquivOfSurjective classMap_surj))

theorem actualIso_coordinates (t r s : ℤ) :
    actualIso (t,(r:ZMod 2),(s:ZMod 4)) = Q.map (f46 t r s) := by
  change actualIso (reduction (t,r,s)) = classMap (t,r,s)
  unfold actualIso
  simp only [LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]


/- The actual binary direct sum construction. The first coordinate is the
upper term of P1(a); the second is the free degree-two summand. -/
def f2Obj : ℕ → Mod
  | 0 => 0
  | 1 => 0
  | 2 => Z
  | _+3 => 0

def f2D : ∀ i, f2Obj (i+1) ⟶ f2Obj i := fun _ => 0

def F2 : ChainComplex Mod ℕ := ChainComplex.of f2Obj f2D (by intro i; simp [f2D])

theorem F2_d (i : ℕ) : F2.d (i+1) i = 0 := ChainComplex.of_d _ _ _ i

def secondMap (a : ℤ) : ZZ ⟶ Z := ModuleCat.ofHom {
  toFun := fun x => a*x.2
  map_add' := by intro x y; dsimp; ring
  map_smul' := by intro r x; change a*(r*x.2)=r*(a*x.2); ring }

def iP (a : ℤ) : P1 a ⟶ C a := ChainComplex.ofHom p1Obj (d1 a) (sq1 a)
    cObj (cD a) (cD_sq a) (fun i => match i with
    | 0 => 0 | 1 => 𝟙 Z | 2 => upperMap 1 0 | _+3 => 0) (by
  intro i; rcases i with _|_|_|i
  · simp [d1,cD]
  · change upperMap 1 0 ≫ lowerMap a = intMul a ≫ 𝟙 Z
    rw [comp_id]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change a*(1*x)=a*x; ring
  · simp [d1,cD]
  · simp [d1,cD])

def pP (a : ℤ) : C a ⟶ P1 a := ChainComplex.ofHom cObj (cD a) (cD_sq a)
    p1Obj (d1 a) (sq1 a) (fun i => match i with
    | 0 => 0 | 1 => 𝟙 Z | 2 => lowerMap 1 | _+3 => 0) (by
  intro i; rcases i with _|_|_|i
  · simp [d1,cD]
  · change lowerMap 1 ≫ intMul a = lowerMap a ≫ 𝟙 Z
    rw [comp_id]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change a*(1*x.1)=a*x.1; ring
  · simp [d1,cD]
  · simp [d1,cD])

def iF (a : ℤ) : F2 ⟶ C a := ChainComplex.ofHom f2Obj f2D _ cObj (cD a) (cD_sq a)
    (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => upperMap 0 1 | _+3 => 0) (by
  intro i; rcases i with _|_|_|i
  · simp [f2D,cD]
  · change upperMap 0 1 ≫ lowerMap a = (0 : Z ⟶ Z)
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change a*(0*x)=0; ring
  · simp [f2D,cD]
  · simp [f2D,cD])

def pF (a : ℤ) : C a ⟶ F2 := ChainComplex.ofHom cObj (cD a) (cD_sq a) f2Obj f2D _
    (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => secondMap 1 | _+3 => 0) (by
  intro i; rcases i with _|_|_|i <;> simp [f2D,cD])

theorem iP_pP (a : ℤ) : iP a ≫ pP a = 𝟙 (P1 a) := by
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · change (𝟙 Z) ≫ (𝟙 Z) = 𝟙 Z; simp
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change (1:ℤ)*(1*(show ℤ from x))=(show ℤ from x); ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem iP_pF (a : ℤ) : iP a ≫ pF a = 0 := by
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · exact (isZero_zero Mod).eq_of_tgt _ _
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change (1:ℤ)*(0*(show ℤ from x))=0; ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem iF_pP (a : ℤ) : iF a ≫ pP a = 0 := by
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · exact (isZero_zero Mod).eq_of_src _ _
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change (1:ℤ)*(0*(show ℤ from x))=0; ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem iF_pF (a : ℤ) : iF a ≫ pF a = 𝟙 F2 := by
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · exact (isZero_zero Mod).eq_of_src _ _
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change (1:ℤ)*(1*(show ℤ from x))=(show ℤ from x); ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem directSum_total (a : ℤ) : pP a ≫ iP a + pF a ≫ iF a = 𝟙 (C a) := by
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · have h : (pF a ≫ iF a).f 1 = 0 := by change (0 : Z ⟶ (0 : Mod)) ≫ (0 : (0 : Mod) ⟶ Z) = 0; simp
    change ((pP a ≫ iP a).f 1 + (pF a ≫ iF a).f 1) = _
    rw [h,add_zero]
    change (𝟙 Z) ≫ (𝟙 Z) = 𝟙 Z
    simp
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (1*(1*x.1),0*(1*x.1))+(0*(1*x.2),1*(1*x.2))=x
    ext <;> dsimp <;> ring
  · exact (isZero_zero Mod).eq_of_src _ _

def actualBicone (a : ℤ) : BinaryBicone F2 (P1 a) where
  pt := C a
  fst := pF a
  snd := pP a
  inl := iF a
  inr := iP a
  inl_fst := iF_pF a
  inl_snd := iF_pP a
  inr_fst := iP_pF a
  inr_snd := iP_pP a

def actualBiconeBilimit (a : ℤ) : (actualBicone a).IsBilimit :=
  isBinaryBilimitOfTotal _ (by change pF a ≫ iF a + pP a ≫ iP a = 𝟙 (C a); rw [add_comm,directSum_total])

/-- The concrete complexes really are the stated categorical direct sums. -/
def actualDirectSumIso (a : ℤ) : F2 ⊞ P1 a ≅ C a :=
  (biprod.uniqueUpToIso F2 (P1 a) (actualBiconeBilimit a)).symm

/-- The fourth matrix block F2→P1(6) is zero for all actual chain maps:
the upper-degree target differential is injective. -/
theorem F2_to_P1_zero (f : F2 ⟶ P1 6) : f=0 := by
  have h := f.comm 2 1
  let g : Z ⟶ Z := f.f 2
  change g ≫ intMul 6 = (0 : Z ⟶ (0 : Mod)) ≫ (f.f 1) at h
  rw [zero_comp] at h
  have hh := congrArg (fun k : Z ⟶ Z => k.hom 1) h
  change (6:ℤ)*g.hom 1=0 at hh
  have hg : g.hom 1=0 := (mul_eq_zero.mp hh).resolve_left (by decide)
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · exact (isZero_zero Mod).eq_of_src _ _
  · change g=0; rw [intMap_eq g,hg,intMul_zero]
  · exact (isZero_zero Mod).eq_of_src _ _


/-- Transports the actual coefficient Hom isomorphism to the literal
categorical binary biproducts and their genuine homotopy classes. -/
def actualBiprodHomIso : Residues ≃ₗ[ℤ]
    (Q.obj (F2 ⊞ P1 4) ⟶ Q.obj (F2 ⊞ P1 6)) := actualIso.trans {
  toFun := fun f => Q.map (actualDirectSumIso 4).hom ≫ f ≫ Q.map (actualDirectSumIso 6).inv
  invFun := fun f => Q.map (actualDirectSumIso 4).inv ≫ f ≫ Q.map (actualDirectSumIso 6).hom
  left_inv := by intro f; simp [← Q.map_comp_assoc,← Q.map_comp]
  right_inv := by intro f; simp [← Q.map_comp_assoc,← Q.map_comp]
  map_add' := by intro x y; simp [Preadditive.comp_add,Preadditive.add_comp]
  map_smul' := by intro n x; simp [Linear.comp_smul,Linear.smul_comp] }

/-- Genuine degree-one torsion homology on the two-term block. -/
def p1OpcyclesIso (a : ℕ) (ha : a≠0) : (P1 a).opcycles 1 ≅ ModuleCat.of ℤ (ZMod a) := by
  haveI : Epi (cyclicIntegerSequence a).g := (cyclicIntegerSequence_shortExact ha).epi_g
  exact ((P1 a).opcyclesIsCokernel (i := 2) (j := 1) (by simp [ComplexShape.prev])).coconePointUniqueUpToIso
    (cyclicIntegerSequence_shortExact ha).exact.gIsCokernel

theorem p1OpcyclesIso_comm (a : ℕ) (ha : a≠0) :
    (P1 a).pOpcycles 1 ≫ (p1OpcyclesIso a ha).hom = (cyclicIntegerSequence a).g := by
  haveI : Epi (cyclicIntegerSequence a).g := (cyclicIntegerSequence_shortExact ha).epi_g
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((P1 a).opcyclesIsCokernel (i := 2) (j := 1) (by simp [ComplexShape.prev]))
    (cyclicIntegerSequence_shortExact ha).exact.gIsCokernel WalkingParallelPair.one

def p1HIso (a : ℕ) (ha : a≠0) : (P1 a).homology 1 ≅ ModuleCat.of ℤ (ZMod a) :=
  (P1 a).isoHomologyι 1 0 (ChainComplex.next_nat_succ 0) (by rw [P1_d]; rfl) ≪≫ p1OpcyclesIso a ha

def p1Rep (a : ℕ) : (P1 a).X 1 ⟶ (P1 a).homology 1 :=
  (P1 a).pOpcycles 1 ≫ ((P1 a).isoHomologyι 1 0 (ChainComplex.next_nat_succ 0) (by rw [P1_d]; rfl)).inv

theorem p1Rep_comp (a : ℕ) (ha : a≠0) : p1Rep a ≫ (p1HIso a ha).hom = (cyclicIntegerSequence a).g := by
  simp only [p1Rep,p1HIso,Iso.trans_hom,assoc,Iso.inv_hom_id_assoc,p1OpcyclesIso_comm]

theorem p1Rep_coord (a : ℕ) (ha : a≠0) (r : ℤ) :
    (p1HIso a ha).hom (p1Rep a (show (P1 a).X 1 from r)) = (r : ZMod a) :=
  ConcreteCategory.congr_hom (p1Rep_comp a ha) r

theorem p1Rep_natural (a b : ℕ) (f : P1 a ⟶ P1 b) :
    p1Rep a ≫ homologyMap f 1 = f.f 1 ≫ p1Rep b := by
  apply (cancel_mono ((P1 b).isoHomologyι 1 0 (ChainComplex.next_nat_succ 0) (by rw [P1_d]; rfl)).hom).1
  change (p1Rep a ≫ homologyMap f 1) ≫ (P1 b).homologyι 1 =
    (f.f 1 ≫ p1Rep b) ≫ (P1 b).homologyι 1
  rw [assoc,homologyι_naturality]
  change (p1Rep a ≫ ((P1 a).isoHomologyι 1 0 (ChainComplex.next_nat_succ 0) (by rw [P1_d]; rfl)).hom) ≫ opcyclesMap f 1 =
    (f.f 1 ≫ p1Rep b) ≫ ((P1 b).isoHomologyι 1 0 (ChainComplex.next_nat_succ 0) (by rw [P1_d]; rfl)).hom
  simp only [p1Rep,assoc,Iso.inv_hom_id,comp_id,p_opcyclesMap]

def torsionBlock (t r s : ℤ) : P1 4 ⟶ P1 6 := iP 4 ≫ f46 t r s ≫ pP 6

theorem torsionBlock_lower (t r s : ℤ) : (torsionBlock t r s).f 1 = intMul (3*r) := by
  change (𝟙 Z) ≫ intMul (3*r) ≫ (𝟙 Z) = _
  simp

theorem torsionBlock_H1 (t r s : ℤ) :
    (p1HIso 6 (by decide)).hom (homologyMap (torsionBlock t r s) 1
      (p1Rep 4 (show (P1 4).X 1 from (1:ℤ)))) = (3*r : ℤ) := by
  have h := ConcreteCategory.congr_hom (p1Rep_natural 4 6 (torsionBlock t r s))
    (show (P1 4).X 1 from (1:ℤ))
  change homologyMap (torsionBlock t r s) 1 (p1Rep 4 (show (P1 4).X 1 from (1:ℤ))) =
    p1Rep 6 ((torsionBlock t r s).f 1 (show (P1 4).X 1 from (1:ℤ))) at h
  rw [h,torsionBlock_lower]
  change (p1HIso 6 (by decide)).hom (p1Rep 6 (show (P1 6).X 1 from (3*r)*1)) = _
  rw [p1Rep_coord]
  exact congrArg (fun q : ℤ => (q : ZMod 6)) (mul_one (3*r))

/-- The degree-two free summand is its actual degree-two homology. -/
def F2HIso : F2.homology 2 ≅ Z :=
  F2.isoHomologyι 2 1 (ChainComplex.next_nat_succ 1) (F2_d 1) ≪≫ (F2.pOpcyclesIso 3 2 (ChainComplex.prev ℕ 2) (F2_d 2)).symm

def F2Rep : F2.X 2 ⟶ F2.homology 2 := F2.pOpcycles 2 ≫ (F2.isoHomologyι 2 1 (ChainComplex.next_nat_succ 1) (F2_d 1)).inv

theorem F2Rep_comp : F2Rep ≫ F2HIso.hom = 𝟙 Z := by
  simp only [F2Rep,F2HIso,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id_assoc]
  exact F2.pOpcyclesIso_hom_inv_id 3 2 (ChainComplex.prev ℕ 2) (F2_d 2)

theorem F2Rep_coord (r : ℤ) : F2HIso.hom (F2Rep (show F2.X 2 from r)) = r :=
  ConcreteCategory.congr_hom F2Rep_comp r

theorem F2Rep_natural (f : F2 ⟶ F2) : F2Rep ≫ homologyMap f 2 = f.f 2 ≫ F2Rep := by
  apply (cancel_mono (F2.isoHomologyι 2 1 (ChainComplex.next_nat_succ 1) (F2_d 1)).hom).1
  change (F2Rep ≫ homologyMap f 2) ≫ F2.homologyι 2 = (f.f 2 ≫ F2Rep) ≫ F2.homologyι 2
  rw [assoc,homologyι_naturality]
  change (F2Rep ≫ (F2.isoHomologyι 2 1 (ChainComplex.next_nat_succ 1) (F2_d 1)).hom) ≫ opcyclesMap f 2 =
    (f.f 2 ≫ F2Rep) ≫ (F2.isoHomologyι 2 1 (ChainComplex.next_nat_succ 1) (F2_d 1)).hom
  simp only [F2Rep,assoc,Iso.inv_hom_id,comp_id,p_opcyclesMap]

def freeBlock (t r s : ℤ) : F2 ⟶ F2 := iF 4 ≫ f46 t r s ≫ pF 6

theorem freeBlock_upper (t r s : ℤ) : (freeBlock t r s).f 2 = intMul t := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (1:ℤ)*(s*(0*(show ℤ from x))+t*(1*(show ℤ from x)))=t*(show ℤ from x)
  ring

theorem freeBlock_H2 (t r s : ℤ) :
    F2HIso.hom (homologyMap (freeBlock t r s) 2 (F2Rep (show F2.X 2 from (1:ℤ)))) = t := by
  have h := ConcreteCategory.congr_hom (F2Rep_natural (freeBlock t r s)) (show F2.X 2 from (1:ℤ))
  change homologyMap (freeBlock t r s) 2 (F2Rep (show F2.X 2 from (1:ℤ))) =
    F2Rep ((freeBlock t r s).f 2 (show F2.X 2 from (1:ℤ))) at h
  rw [h,freeBlock_upper]
  change F2HIso.hom (F2Rep (show F2.X 2 from t*1)) = t
  rw [F2Rep_coord]
  exact mul_one t

/-- The adjacent component from P1 to F2 is genuinely invisible on homology. -/
def ghostBlock (s : ℤ) : P1 4 ⟶ F2 := iP 4 ≫ f46 0 0 s ≫ pF 6

theorem ghostBlock_homology_zero (s : ℤ) (i : ℕ) : homologyMap (ghostBlock s) i = 0 := by
  apply p1_upper_homology_zero 4 (by decide) (ghostBlock s) _ i
  intro j hj
  rcases j with _|_|_|n
  · exact (isZero_zero Mod).eq_of_src _ _
  · exact (isZero_zero Mod).eq_of_tgt _ _
  · exact (hj rfl).elim
  · exact (isZero_zero Mod).eq_of_src _ _

theorem ghostBlock_factor (s : ℤ) : f46 0 0 s = pP 4 ≫ ghostBlock s ≫ iF 6 := by
  ext i : 1
  rcases i with _|_|_|i
  · exact (isZero_zero Mod).eq_of_src _ _
  · change intMul (3*0) = (𝟙 Z) ≫ (0 : Z ⟶ (0 : Mod)) ≫ (0 : (0 : Mod) ⟶ Z)
    simp [intMul_zero]
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let z : ℤ×ℤ := x
    change ((2*0)*z.1+0*z.2,s*z.1+0*z.2) =
      (0*(1*(s*(1*(1*z.1))+0*(0*(1*z.1)))),1*(1*(s*(1*(1*z.1))+0*(0*(1*z.1)))))
    ext <;> dsimp <;> ring
  · exact (isZero_zero Mod).eq_of_src _ _

theorem ghost_homology_zero (s : ℤ) (i : ℕ) : homologyMap (f46 0 0 s) i = 0 := by
  rw [ghostBlock_factor,homologyMap_comp,homologyMap_comp,ghostBlock_homology_zero]
  simp

theorem ghost_generator_nonzero : Q.map (f46 0 0 1) ≠ 0 := by
  rw [← actualIso_coordinates]
  apply actualIso.map_ne_zero_iff.mpr
  intro h
  have hh := congrArg (fun x : Residues => x.2.2) h
  exact (by decide : (1:ZMod 4)≠0) hh


/-- The torsion coordinate is the genuine (ℤ/6)[4] submodule, not just
an abstract two-element group. The gcd identification is reused. -/
abbrev KilledFour := LinearMap.ker ((4:ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6))

def killedFourIso : ZMod 2 ≃+ KilledFour := zmod_multiplication_kernel_gcd 4 6 (by decide)

theorem killedFourIso_cast (r : ℤ) :
    (killedFourIso (r : ZMod 2)).val = ((3*r : ℤ) : ZMod 6) :=
  zmod_multiplication_kernel_gcd_intCast 4 6 (by decide) r

theorem killedFour_values (x : ZMod 6) : (4:ℤ) • x=0 ↔ x=0 ∨ x=3 := by
  obtain ⟨r,hr⟩ := ZMod.intCast_surjective x
  rw [← hr,zsmul_eq_mul,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (6:ℤ) ∣ 4*r ↔ (r : ZMod 6)=((0:ℤ):ZMod 6) ∨ (r : ZMod 6)=((3:ℤ):ZMod 6)
  rw [ZMod.intCast_eq_intCast_iff' r 0 6,ZMod.intCast_eq_intCast_iff' r 3 6]
  omega

theorem torsionBlock_detected (t r s : ℤ) :
    (killedFourIso (r:ZMod 2)).val = (p1HIso 6 (by decide)).hom (homologyMap (torsionBlock t r s) 1
      (p1Rep 4 (show (P1 4).X 1 from (1:ℤ)))) := by
  rw [killedFourIso_cast,torsionBlock_H1]

/-- Among the three class coordinates, exactly the last is invisible on
all actual homology groups. This proves the stronger iff, not just that a
particular ghost generator has zero homology. -/
theorem f46_homology_zero_iff (t r s : ℤ) :
    (∀ i : ℕ, homologyMap (f46 t r s) i = 0) ↔ t=0 ∧ (2:ℤ)∣r := by
  constructor
  · intro h
    have hF : homologyMap (freeBlock t r s) 2 = 0 := by
      simp [freeBlock,homologyMap_comp,h]
    have hP : homologyMap (torsionBlock t r s) 1 = 0 := by
      simp [torsionBlock,homologyMap_comp,h]
    have ht := freeBlock_H2 t r s
    rw [hF] at ht
    change F2HIso.hom 0=t at ht
    rw [map_zero] at ht
    have hr := torsionBlock_H1 t r s
    rw [hP] at hr
    change (p1HIso 6 (by decide)).hom 0 = ((3*r:ℤ):ZMod 6) at hr
    rw [map_zero] at hr
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*r) 6).mp hr.symm
    exact ⟨ht.symm,by omega⟩
  · rintro ⟨rfl,⟨x,rfl⟩⟩ i
    have h := (f46Homotopy x 0).homologyMap_eq i
    have h' : homologyMap (f46 0 (2*x) 0) i = 0 := by simpa using h
    have e := paramLinear.map_add ((0,2*x,0):Params) ((0,0,s):Params)
    change f46 (0+0) (2*x+0) (0+s) = f46 0 (2*x) 0 + f46 0 0 s at e
    simp only [zero_add,add_zero] at e
    rw [e,homologyMap_add,h',ghost_homology_zero,add_zero]

end
end MathLibrary.HomologicalAlgebra.PIDDirectSumHomotopy
