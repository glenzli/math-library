import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.HeisenbergTwistedCohomology

open CategoryTheory Limits
open scoped Matrix
variable (k : Type*) [Field k]

def L := Fin 3 → k

instance heisAdd : AddCommGroup (L k) := inferInstanceAs (AddCommGroup (Fin 3 → k))
instance heisModule : Module k (L k) := inferInstanceAs (Module k (Fin 3 → k))

@[simp] theorem L_add_apply (u v : L k) (i : Fin 3) : (u+v) i = u i+v i := rfl
@[simp] theorem L_zero_apply (i : Fin 3) : (0 : L k) i = 0 := rfl
@[simp] theorem L_smul_apply (r : k) (u : L k) (i : Fin 3) : (r • u) i = r*u i := rfl

instance heisLieRing : LieRing (L k) where
  toAddCommGroup := inferInstance
  bracket u v := ![0,0,u 0*v 1-u 1*v 0]
  add_lie u v w := by
    funext i
    fin_cases i <;> simp <;> ring
  lie_add u v w := by
    funext i
    fin_cases i <;> simp <;> ring
  lie_self u := by
    funext i
    fin_cases i <;> simp <;> ring
  leibniz_lie u v w := by
    funext i
    fin_cases i <;> simp

theorem bracket_formula (u v : L k) : ⁅u,v⁆ = ![0,0,u 0*v 1-u 1*v 0] := rfl

instance heisLieAlgebra : LieAlgebra k (L k) where
  toModule := inferInstance
  lie_smul r u v := by
    rw [bracket_formula, bracket_formula]
    funext i
    fin_cases i <;> simp <;> ring

noncomputable def basis : Module.Basis (Fin 3) k (L k) := Pi.basisFun k (Fin 3)
def x : L k := ![1,0,0]
def y : L k := ![0,1,0]
def z : L k := ![0,0,1]

theorem basis_x : basis k 0 = x k := by
  change (Pi.basisFun k (Fin 3)) 0 = x k
  rw [Pi.basisFun_apply]
  funext j; fin_cases j <;> simp [x]
theorem basis_y : basis k 1 = y k := by
  change (Pi.basisFun k (Fin 3)) 1 = y k
  rw [Pi.basisFun_apply]
  funext j; fin_cases j <;> simp [y]
theorem basis_z : basis k 2 = z k := by
  change (Pi.basisFun k (Fin 3)) 2 = z k
  rw [Pi.basisFun_apply]
  funext j; fin_cases j <;> simp [z]

theorem bracket_xy : ⁅x k,y k⁆ = z k := by rw [bracket_formula]; simp [x,y,z]
theorem bracket_xz : ⁅x k,z k⁆ = 0 := by rw [bracket_formula]; funext i; fin_cases i <;> simp [x,z]
theorem bracket_yz : ⁅y k,z k⁆ = 0 := by rw [bracket_formula]; funext i; fin_cases i <;> simp [y,z]

def action (l : k) (u : L k) (m : k) : k := l*u 0*m

theorem action_x (l m : k) : action k l (x k) m = l*m := by simp [action,x]
theorem action_y (l m : k) : action k l (y k) m = 0 := by simp [action,y]
theorem action_z (l m : k) : action k l (z k) m = 0 := by simp [action,z]

abbrev scalarLieRingModule (l : k) : LieRingModule (L k) k where
  bracket := action k l
  add_lie a b m := by simp [action]; ring
  lie_add a m n := by simp [action]; ring
  leibniz_lie a b m := by simp [action, bracket_formula]; ring

theorem scalarLieModule (l : k) :
    letI := scalarLieRingModule k l
    LieModule k (L k) k := by
  letI := scalarLieRingModule k l
  constructor
  · intro r u m
    change action k l (r • u) m = r • action k l u m
    simp [action, smul_eq_mul]; ring
  · intro r u m
    change action k l u (r • m) = r • action k l u m
    simp [action, smul_eq_mul]; ring

abbrev W (n : ℕ) := ⋀[k]^n (L k)
abbrev Co (n : ℕ) := Module.Dual k (W k n)

instance heisFinite : FiniteDimensional k (L k) := Module.Finite.of_basis (basis k)

theorem ext_finrank (n : ℕ) : Module.finrank k (W k n) = Nat.choose 3 n := by
  rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis (basis k), Fintype.card_fin]

theorem co_finrank (n : ℕ) : Module.finrank k (Co k n) = Nat.choose 3 n := by
  rw [Subspace.dual_finrank_eq, ext_finrank]

def pairVec (i : Fin 3) : Fin 2 → L k :=
  ![![x k,y k], ![x k,z k], ![y k,z k]] i

noncomputable def eval2 : Co k 2 →ₗ[k] (Fin 3 → k) where
  toFun ω i := ω (exteriorPower.ιMulti k 2 (pairVec k i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def det2 (i j : Fin 3) : (L k) [⋀^Fin 2]→ₗ[k] k where
  toFun v := v 0 i*v 1 j-v 0 j*v 1 i
  map_update_add' v a u w := by
    fin_cases a <;> simp [Function.update] <;> ring
  map_update_smul' v a r u := by
    fin_cases a <;> simp [Function.update, smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v a b heq hne := by
    fin_cases a <;> fin_cases b <;> simp_all <;> ring

noncomputable def form2 (i j : Fin 3) : Co k 2 :=
  exteriorPower.alternatingMapLinearEquiv (det2 k i j)

theorem form2_eval (i j : Fin 3) (u v : L k) :
    form2 k i j (exteriorPower.ιMulti k 2 ![u,v]) = u i*v j-u j*v i := by
  rw [form2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

noncomputable def from2 (a : Fin 3 → k) : Co k 2 :=
  a 0 • form2 k 0 1 + a 1 • form2 k 0 2 + a 2 • form2 k 1 2

theorem eval2_from2 (a : Fin 3 → k) : eval2 k (from2 k a) = a := by
  funext i
  fin_cases i <;>
    simp [eval2, from2, pairVec, form2_eval, x,y,z, smul_eq_mul]

theorem eval2_bijective : Function.Bijective (eval2 k) := by
  have hsurj : Function.Surjective (eval2 k) := fun a => ⟨from2 k a, eval2_from2 k a⟩
  have hf : Module.finrank k (Co k 2) = Module.finrank k (Fin 3 → k) := by
    rw [co_finrank, Module.finrank_pi_fintype]
    simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mpr hsurj, hsurj⟩

noncomputable def coord2 : Co k 2 ≃ₗ[k] (Fin 3 → k) :=
  LinearEquiv.ofBijective (eval2 k) (eval2_bijective k)

theorem co2_formula (ω : Co k 2) (u v : L k) :
    ω (exteriorPower.ιMulti k 2 ![u,v]) =
      (coord2 k ω) 0*(u 0*v 1-u 1*v 0) +
      (coord2 k ω) 1*(u 0*v 2-u 2*v 0) +
      (coord2 k ω) 2*(u 1*v 2-u 2*v 1) := by
  have hh : ω = from2 k (coord2 k ω) :=
    (eval2_bijective k).injective ((eval2_from2 k _).symm)
  conv_lhs => rw [hh]
  simp [from2, form2_eval, smul_eq_mul]

noncomputable def eval0 : Co k 0 →ₗ[k] k where
  toFun ω := ω (exteriorPower.ιMulti k 0 (fun i => Fin.elim0 i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def from0 (a : k) : Co k 0 :=
  a • (exteriorPower.zeroEquiv k (L k)).toLinearMap

theorem eval0_from0 (a : k) : eval0 k (from0 k a) = a := by
  simp [eval0, from0, smul_eq_mul]

theorem eval0_bijective : Function.Bijective (eval0 k) := by
  have hs : Function.Surjective (eval0 k) := fun a => ⟨from0 k a, eval0_from0 k a⟩
  have hf : Module.finrank k (Co k 0) = Module.finrank k k := by
    rw [co_finrank,Module.finrank_self]; decide
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mpr hs,hs⟩

noncomputable def coord0 : Co k 0 ≃ₗ[k] k := LinearEquiv.ofBijective (eval0 k) (eval0_bijective k)

noncomputable def coord1 : Co k 1 ≃ₗ[k] (Fin 3 → k) :=
  ((exteriorPower.oneEquiv k (L k)).symm.dualMap).trans (basis k).dualBasis.equivFun

theorem co1_coord (ω : Co k 1) (i : Fin 3) :
    coord1 k ω i = ω (exteriorPower.ιMulti k 1 (fun _ => basis k i)) := by
  simp [coord1, Module.Basis.dualBasis_equivFun]
  rfl

theorem vec_expand (u : L k) : u = u 0 • x k + u 1 • y k + u 2 • z k := by
  funext i; fin_cases i <;> simp [x,y,z]

theorem co1_formula (ω : Co k 1) (u : L k) :
    ω (exteriorPower.ιMulti k 1 (fun _ => u)) =
    coord1 k ω 0 * u 0 + coord1 k ω 1 * u 1 + coord1 k ω 2 * u 2 := by
  rw [co1_coord, co1_coord, co1_coord, basis_x,basis_y,basis_z]
  change ω ((exteriorPower.oneEquiv k (L k)).symm u) = _
  conv_lhs => rw [vec_expand k u]
  simp [smul_eq_mul, mul_comm]
  rfl

noncomputable def form3 : Co k 3 :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating : (L k) [⋀^Fin 3]→ₗ[k] k)

noncomputable def eval3 : Co k 3 →ₗ[k] k where
  toFun ω := ω (exteriorPower.ιMulti k 3 ![x k,y k,z k])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem form3_eval (u v w : L k) :
    form3 k (exteriorPower.ιMulti k 3 ![u,v,w]) =
      u 0*v 1*w 2-u 0*v 2*w 1-u 1*v 0*w 2+u 1*v 2*w 0+u 2*v 0*w 1-u 2*v 1*w 0 := by
  rw [form3, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det ![u,v,w] = _
  rw [Matrix.det_fin_three]
  rfl

noncomputable def from3 (a : k) : Co k 3 := a • form3 k

theorem eval3_from3 (a : k) : eval3 k (from3 k a) = a := by
  simp [eval3,from3,form3_eval,x,y,z,smul_eq_mul]

theorem eval3_bijective : Function.Bijective (eval3 k) := by
  have hs : Function.Surjective (eval3 k) := fun a => ⟨from3 k a, eval3_from3 k a⟩
  have hf : Module.finrank k (Co k 3) = Module.finrank k k := by
    rw [co_finrank,Module.finrank_self]; decide
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mpr hs,hs⟩

noncomputable def coord3 : Co k 3 ≃ₗ[k] k := LinearEquiv.ofBijective (eval3 k) (eval3_bijective k)

theorem co3_formula (ω : Co k 3) (u v w : L k) :
    ω (exteriorPower.ιMulti k 3 ![u,v,w]) = coord3 k ω *
      (u 0*v 1*w 2-u 0*v 2*w 1-u 1*v 0*w 2+u 1*v 2*w 0+u 2*v 0*w 1-u 2*v 1*w 0) := by
  have hh : ω = from3 k (coord3 k ω) := (eval3_bijective k).injective ((eval3_from3 k _).symm)
  conv_lhs => rw [hh]
  simp [from3,form3_eval,smul_eq_mul]

def matD0 (l : k) : k →ₗ[k] (Fin 3 → k) where
  toFun a := ![l*a,0,0]
  map_add' a b := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' r a := by funext i; fin_cases i <;> simp [smul_eq_mul]; ring

def matD1 (l : k) : (Fin 3 → k) →ₗ[k] (Fin 3 → k) where
  toFun a := ![l*a 1-a 2,l*a 2,0]
  map_add' a b := by funext i; fin_cases i <;> simp [Pi.add_apply,mul_add] <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

def matD2 (l : k) : (Fin 3 → k) →ₗ[k] k where
  toFun a := l*a 2
  map_add' a b := by simp [Pi.add_apply,mul_add]
  map_smul' r a := by simp [Pi.smul_apply,smul_eq_mul]; ring

noncomputable def D0 (l : k) : Co k 0 →ₗ[k] Co k 1 :=
  (coord1 k).symm.toLinearMap.comp ((matD0 k l).comp (coord0 k).toLinearMap)

noncomputable def D1 (l : k) : Co k 1 →ₗ[k] Co k 2 :=
  (coord2 k).symm.toLinearMap.comp ((matD1 k l).comp (coord1 k).toLinearMap)

noncomputable def D2 (l : k) : Co k 2 →ₗ[k] Co k 3 :=
  (coord3 k).symm.toLinearMap.comp ((matD2 k l).comp (coord2 k).toLinearMap)

theorem D0_coord (l : k) (ω : Co k 0) :
    coord1 k (D0 k l ω) = ![l*coord0 k ω,0,0] := by
  simp [D0,matD0]

theorem D1_coord (l : k) (ω : Co k 1) :
    coord2 k (D1 k l ω) = ![l*coord1 k ω 1-coord1 k ω 2,l*coord1 k ω 2,0] := by
  simp [D1,matD1]

theorem D2_coord (l : k) (ω : Co k 2) :
    coord3 k (D2 k l ω) = l*coord2 k ω 2 := by
  simp [D2,matD2]

/-- The actual degree-zero CE formula with this scalar action. -/
theorem D0_formula (l : k) (ω : Co k 0) (u : L k) :
    D0 k l ω (exteriorPower.ιMulti k 1 (fun _ => u)) =
      action k l u (ω (exteriorPower.ιMulti k 0 (fun i => Fin.elim0 i))) := by
  rw [co1_formula,D0_coord]
  change (l * coord0 k ω)*u 0 + 0*u 1 + 0*u 2 = _
  change (l * coord0 k ω)*u 0 + 0*u 1 + 0*u 2 = l*u 0*coord0 k ω
  ring

/-- Degree-one CE formula on every actual exterior product. -/
theorem D1_formula (l : k) (ω : Co k 1) (u v : L k) :
    D1 k l ω (exteriorPower.ιMulti k 2 ![u,v]) =
      action k l u (ω (exteriorPower.ιMulti k 1 (fun _ => v))) -
      action k l v (ω (exteriorPower.ιMulti k 1 (fun _ => u))) -
      ω (exteriorPower.ιMulti k 1 (fun _ => ⁅u,v⁆)) := by
  rw [co2_formula,D1_coord]
  simp only [co1_formula,action,bracket_formula,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp
  ring

/-- Degree-two CE formula with every coefficient and bracket term, on an
arbitrary triple of actual Lie algebra vectors. -/
theorem D2_formula (l : k) (ω : Co k 2) (u v w : L k) :
    D2 k l ω (exteriorPower.ιMulti k 3 ![u,v,w]) =
      action k l u (ω (exteriorPower.ιMulti k 2 ![v,w])) -
      action k l v (ω (exteriorPower.ιMulti k 2 ![u,w])) +
      action k l w (ω (exteriorPower.ιMulti k 2 ![u,v])) -
      ω (exteriorPower.ιMulti k 2 ![⁅u,v⁆,w]) +
      ω (exteriorPower.ιMulti k 2 ![⁅u,w⁆,v]) -
      ω (exteriorPower.ιMulti k 2 ![⁅v,w⁆,u]) := by
  rw [co3_formula,D2_coord]
  simp only [co2_formula,action,bracket_formula,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp
  ring

theorem square01 (l : k) (ω : Co k 0) : D1 k l (D0 k l ω) = 0 := by
  apply (coord2 k).injective
  rw [D1_coord,D0_coord,map_zero]
  funext i; fin_cases i <;> simp

theorem square12 (l : k) (ω : Co k 1) : D2 k l (D1 k l ω) = 0 := by
  apply (coord3 k).injective
  rw [D2_coord,D1_coord,map_zero]
  simp

theorem D0_injective (l : k) (hl : l ≠ 0) : Function.Injective (D0 k l) := by
  intro a b h
  apply (coord0 k).injective
  have hh := congrArg (fun t => coord1 k t 0) h
  change coord1 k (D0 k l a) 0 = coord1 k (D0 k l b) 0 at hh
  rw [D0_coord,D0_coord] at hh
  exact mul_left_cancel₀ hl hh

theorem D2_surjective (l : k) (hl : l ≠ 0) : Function.Surjective (D2 k l) := by
  intro a
  refine ⟨(coord2 k).symm ![0,0,coord3 k a/l], (coord3 k).injective ?_⟩
  rw [D2_coord,LinearEquiv.apply_symm_apply]
  simp [mul_div_cancel₀,hl]

theorem exact01 (l : k) (hl : l ≠ 0) :
    (D0 k l).range = (D1 k l).ker := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact square01 k l b
  · intro h
    have hh := congrArg (coord2 k) (LinearMap.mem_ker.mp h)
    rw [D1_coord,map_zero] at hh
    have h2 : coord1 k a 2 = 0 := by
      have ht := congrFun hh 1
      change l * coord1 k a 2 = 0 at ht
      exact (mul_eq_zero.mp ht).resolve_left hl
    have h1 : coord1 k a 1 = 0 := by
      have ht := congrFun hh 0
      change l*coord1 k a 1 - coord1 k a 2 = 0 at ht
      rw [h2,sub_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left hl
    refine ⟨(coord0 k).symm (coord1 k a 0/l), (coord1 k).injective ?_⟩
    rw [D0_coord,LinearEquiv.apply_symm_apply]
    funext i; fin_cases i <;> simp [h1,h2,mul_div_cancel₀,hl]

theorem exact12 (l : k) (hl : l ≠ 0) :
    (D1 k l).range = (D2 k l).ker := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact square12 k l b
  · intro h
    have hh := congrArg (coord3 k) (LinearMap.mem_ker.mp h)
    rw [D2_coord,map_zero] at hh
    have h2 := (mul_eq_zero.mp hh).resolve_left hl
    refine ⟨(coord1 k).symm ![0,(coord2 k a 0+coord2 k a 1/l)/l,coord2 k a 1/l],
      (coord2 k).injective ?_⟩
    rw [D1_coord,LinearEquiv.apply_symm_apply]
    funext i; fin_cases i <;> simp [h2,mul_div_cancel₀,hl]

theorem rank_D0 (l : k) (hl : l ≠ 0) :
    Module.finrank k (D0 k l).range = 1 := by
  rw [LinearMap.finrank_range_of_inj (D0_injective k l hl),co_finrank]
  decide

theorem rank_D1 (l : k) (hl : l ≠ 0) :
    Module.finrank k (D1 k l).range = 2 := by
  have h := (D1 k l).finrank_range_add_finrank_ker
  rw [← exact01 k l hl,rank_D0 k l hl,co_finrank] at h
  norm_num at h
  omega

theorem rank_D2 (l : k) (hl : l ≠ 0) :
    Module.finrank k (D2 k l).range = 1 := by
  rw [LinearMap.range_eq_top.mpr (D2_surjective k l hl),finrank_top,co_finrank]
  decide

def Obj (n : ℕ) := ModuleCat.of k (Co k n)

noncomputable def d (l : k) : ∀ n : ℕ, Obj k n ⟶ Obj k (n+1)
  | 0 => ModuleCat.ofHom (D0 k l)
  | 1 => ModuleCat.ofHom (D1 k l)
  | 2 => ModuleCat.ofHom (D2 k l)
  | _ => 0

theorem d_square (l : k) (n : ℕ) : d k l n ≫ d k l (n+1) = 0 := by
  rcases n with _ | _ | _ | n
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact square01 k l
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact square12 k l
  · simp [d]
  · simp [d]

/-- Actual CE complex of the concrete Heisenberg algebra with its scalar
action. All three nonzero-degree candidates have been independently checked
on arbitrary tuples against the CE formula. -/
noncomputable def CE (l : k) : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (Obj k) (d k l) (d_square k l)

theorem CE_d_succ (l : k) (n : ℕ) : (CE k l).d n (n+1) = d k l n :=
  CochainComplex.of_d _ _ _ n

theorem CE_d0 (l : k) : (CE k l).d 0 (0+1) = ModuleCat.ofHom (D0 k l) := by rw [CE_d_succ]; rfl
theorem CE_d1 (l : k) : (CE k l).d 1 (1+1) = ModuleCat.ofHom (D1 k l) := by rw [CE_d_succ]; rfl
theorem CE_d2 (l : k) : (CE k l).d 2 (2+1) = ModuleCat.ofHom (D2 k l) := by rw [CE_d_succ]; rfl

theorem CE_higher_d_zero (l : k) (n : ℕ) (hn : 3 ≤ n) : (CE k l).d n (n+1) = 0 := by
  rw [CE_d_succ]
  rcases n with _ | _ | _ | n
  · omega
  · omega
  · omega
  · rfl

theorem H0_zero (l : k) (hl : l ≠ 0) : IsZero ((CE k l).homology 0) := by
  have hz : IsZero (((CE k l).sc' 0 0 1).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    have hf : ((CE k l).sc' 0 0 1).f = 0 := by
      change (CE k l).d 0 0 = 0
      exact CochainComplex.of_d_ne _ _ _ (by decide)
    apply (ShortComplex.exact_iff_mono _ hf).mpr
    change Mono ((CE k l).d 0 (0+1))
    rw [CE_d0]
    exact (ModuleCat.mono_iff_injective _).mpr (D0_injective k l hl)
  exact hz.of_iso ((CE k l).homologyIsoSc' 0 0 1 (by simp) (by simp))

theorem H1_zero (l : k) (hl : l ≠ 0) : IsZero ((CE k l).homology 1) := by
  have hz : IsZero (((CE k l).sc' 0 1 2).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change ((CE k l).d 0 (0+1)).hom.range = ((CE k l).d 1 (1+1)).hom.ker
    rw [CE_d0,CE_d1]
    exact exact01 k l hl
  exact hz.of_iso ((CE k l).homologyIsoSc' 0 1 2 (by simp) (by simp))

theorem H2_zero (l : k) (hl : l ≠ 0) : IsZero ((CE k l).homology 2) := by
  have hz : IsZero (((CE k l).sc' 1 2 3).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change ((CE k l).d 1 (1+1)).hom.range = ((CE k l).d 2 (2+1)).hom.ker
    rw [CE_d1,CE_d2]
    exact exact12 k l hl
  exact hz.of_iso ((CE k l).homologyIsoSc' 1 2 3 (by simp) (by simp))

theorem H3_zero (l : k) (hl : l ≠ 0) : IsZero ((CE k l).homology 3) := by
  have hz : IsZero (((CE k l).sc' 2 3 4).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    have hg : ((CE k l).sc' 2 3 4).g = 0 := CE_higher_d_zero k l 3 (by decide)
    apply (ShortComplex.exact_iff_epi _ hg).mpr
    change Epi ((CE k l).d 2 (2+1))
    rw [CE_d2]
    exact (ModuleCat.epi_iff_surjective _).mpr (D2_surjective k l hl)
  exact hz.of_iso ((CE k l).homologyIsoSc' 2 3 4 (by simp) (by simp))

theorem higher_zero (l : k) (n : ℕ) (hn : 3 < n) : IsZero ((CE k l).homology n) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (Co k n)
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [co_finrank, Nat.choose_eq_zero_of_lt hn]

theorem all_cohomology_zero (l : k) (hl : l ≠ 0) (n : ℕ) :
    IsZero ((CE k l).homology n) := by
  rcases n with _ | _ | _ | _ | n
  · exact H0_zero k l hl
  · exact H1_zero k l hl
  · exact H2_zero k l hl
  · exact H3_zero k l hl
  · exact higher_zero k l (n+4) (by omega)

end MathLibrary.HomologicalAlgebra.HeisenbergTwistedCohomology
