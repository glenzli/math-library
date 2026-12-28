import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # Genuine derived Tor of the two coordinate axes on the polynomial node -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject
namespace MathLibrary.HomologicalAlgebra.PolynomialNodeTor
noncomputable section
universe u
variable (k : Type u) [Field k]

/-- The concrete polynomial algebra k[x][y], with its ordinary
two-variable interpretation (y is the outer variable). -/
abbrev S := Polynomial (Polynomial k)
abbrev X := (Polynomial.C (Polynomial.X : Polynomial k) : S k)
abbrev Y := (Polynomial.X : S k)

/-- The standard Mathlib equivalence from the actual two-variable
polynomial algebra, naming variable 1 as x and variable 0 as y. -/
def innerEquiv : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
  (MvPolynomial.renameEquiv k (Equiv.ofUnique (Fin 1) (PUnit.{1}))).trans
    (MvPolynomial.pUnitAlgEquiv k)

def twoVariableEquiv : MvPolynomial (Fin 2) k ≃ₐ[k] S k :=
  (MvPolynomial.finSuccEquiv k 1).trans (Polynomial.mapAlgEquiv (innerEquiv k))

theorem twoVariable_y : twoVariableEquiv k (MvPolynomial.X 0)=Y k := by
  simp [twoVariableEquiv,MvPolynomial.finSuccEquiv_X_zero]

theorem twoVariable_x : twoVariableEquiv k (MvPolynomial.X 1)=X k := by
  change Polynomial.mapAlgEquiv (innerEquiv k)
    (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))))=_
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [innerEquiv,MvPolynomial.pUnitAlgEquiv_apply]

def I : Ideal (S k) := Ideal.span ({X k * Y k} : Set (S k))
abbrev R := S k ⧸ I k
local instance ringR : CommRing (R k) := Ideal.Quotient.commRing (I k)
abbrev red : S k →+* R k := Ideal.Quotient.mk (I k)
abbrev x : R k := red k (X k)
abbrev y : R k := red k (Y k)

/-- Transport of the actual MvPolynomial principal ideal to the chosen
iterated-polynomial coordinate model. -/
def bivariateIdeal : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span ({MvPolynomial.X (1 : Fin 2)*MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) k))

theorem bivariateIdeal_map :
    I k=(bivariateIdeal k).map (twoVariableEquiv k).toRingHom := by
  rw [bivariateIdeal,Ideal.map_span,Set.image_singleton]
  change I k=Ideal.span ({twoVariableEquiv k (MvPolynomial.X 1*MvPolynomial.X 0)} : Set (S k))
  rw [map_mul,twoVariable_x,twoVariable_y]
  rfl

def nodeEquiv : (MvPolynomial (Fin 2) k ⧸ bivariateIdeal k) ≃+* R k :=
  Ideal.quotientEquiv (bivariateIdeal k) (I k) (twoVariableEquiv k).toRingEquiv (bivariateIdeal_map k)

theorem nodeEquiv_x :
    nodeEquiv k (Ideal.Quotient.mk (bivariateIdeal k) (MvPolynomial.X 1))=x k := by
  change red k (twoVariableEquiv k (MvPolynomial.X 1))=x k
  rw [twoVariable_x]

theorem nodeEquiv_y :
    nodeEquiv k (Ideal.Quotient.mk (bivariateIdeal k) (MvPolynomial.X 0))=y k := by
  change red k (twoVariableEquiv k (MvPolynomial.X 0))=y k
  rw [twoVariable_y]

theorem XY_ne_zero : X k*Y k≠0 := mul_ne_zero
  (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero) Polynomial.X_ne_zero

theorem XY_regular (a : S k) (h : X k*Y k*a=0) : a=0 :=
  (mul_eq_zero.mp h).resolve_left (XY_ne_zero k)

theorem xy_zero : x k*y k=0 := by
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

def xIdeal : Ideal (R k) := Ideal.span ({x k} : Set (R k))
def yIdeal : Ideal (R k) := Ideal.span ({y k} : Set (R k))
abbrev M := R k ⧸ xIdeal k
abbrev N := R k ⧸ yIdeal k
local instance ringM : CommRing (M k) := Ideal.Quotient.commRing (xIdeal k)
local instance ringN : CommRing (N k) := Ideal.Quotient.commRing (yIdeal k)
abbrev mred : R k →+* M k := Ideal.Quotient.mk (xIdeal k)
abbrev nred : R k →+* N k := Ideal.Quotient.mk (yIdeal k)
abbrev regularObj := ModuleCat.of (R k) (R k)
abbrev mObj := ModuleCat.of (R k) (M k)
abbrev nObj := ModuleCat.of (R k) (N k)

theorem ann_x (p : R k) : x k*p=0 ↔ ∃ q : R k, p=y k*q := by
  constructor
  · intro h
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p
    change red k (X k) * red k P=0 at h
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,I,Ideal.mem_span_singleton] at h
    obtain ⟨T,hT⟩ := h
    have hP : P=Y k*T := mul_left_cancel₀
      (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero) (by rw [hT]; ring)
    exact ⟨red k T,by rw [hP,map_mul]⟩
  · rintro ⟨q,rfl⟩
    rw [← mul_assoc,xy_zero,zero_mul]

theorem ann_y (p : R k) : y k*p=0 ↔ ∃ q : R k, p=x k*q := by
  constructor
  · intro h
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p
    change red k (Y k) * red k P=0 at h
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,I,Ideal.mem_span_singleton] at h
    obtain ⟨T,hT⟩ := h
    have hP : P=X k*T := mul_left_cancel₀ Polynomial.X_ne_zero (by rw [hT]; ring)
    exact ⟨red k T,by rw [hP,map_mul]⟩
  · rintro ⟨q,rfl⟩
    rw [← mul_assoc,mul_comm (y k) (x k),xy_zero,zero_mul]

/-- Degree n+1 to n is x for even n, y for odd n. -/
def step (n : ℕ) : R k := if n%2=0 then x k else y k

theorem step_mul_next (n : ℕ) : step k n*step k (n+1)=0 := by
  by_cases h : n%2=0
  · have h' : (n+1)%2≠0 := by omega
    simp [step,h,h',xy_zero]
  · have h' : (n+1)%2=0 := by omega
    simp [step,h,h',mul_comm (y k) (x k),xy_zero]

def regularMul (r : R k) : R k →ₗ[R k] R k := r • (LinearMap.id : R k →ₗ[R k] R k)
def differential (n : ℕ) : regularObj k ⟶ regularObj k :=
  ModuleCat.ofHom (regularMul k (step k n))

theorem differential_comp (n : ℕ) : differential k (n+1) ≫ differential k n=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change step k n*(step k (n+1)*r)=0
  rw [← mul_assoc,step_mul_next,zero_mul]

theorem differential_exact (n : ℕ) :
    Function.Exact (ConcreteCategory.hom (differential k (n+1)))
      (ConcreteCategory.hom (differential k n)) := by
  intro p
  change step k n*p=0 ↔ ∃ q : R k, step k (n+1)*q=p
  by_cases h : n%2=0
  · have h' : (n+1)%2≠0 := by omega
    simp only [step,h,h',if_true,if_false,ann_x]
    exact exists_congr (fun q => eq_comm)
  · have h' : (n+1)%2=0 := by omega
    simp only [step,h,h',if_true,if_false,ann_y]
    exact exists_congr (fun q => eq_comm)

def complex : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (fun _ => regularObj k) (differential k) (differential_comp k)

theorem complex_d (n : ℕ) : (complex k).d (n+1) n=differential k n :=
  ChainComplex.of_d _ _ _ n

def augmentation : regularObj k ⟶ mObj k := ModuleCat.ofHom (xIdeal k).mkQ

theorem augmentation_exact :
    Function.Exact (ConcreteCategory.hom (differential k 0)) (ConcreteCategory.hom (augmentation k)) := by
  intro p
  change mred k p=0 ↔ ∃ q : R k, x k*q=p
  rw [Ideal.Quotient.eq_zero_iff_mem,xIdeal,Ideal.mem_span_singleton]
  exact exists_congr (fun q => eq_comm)

theorem augmentation_zero : differential k 0 ≫ augmentation k=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  exact (augmentation_exact k _).2 ⟨p,rfl⟩

/-- True projective resolution of the first coordinate axis R/(x). -/
def resolution : ProjectiveResolution (mObj k) := by
  let K := complex k
  let f := differential k 0
  let g := augmentation k
  let S' := ShortComplex.mk f g (augmentation_zero k)
  have hex : S'.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact augmentation_exact k
  have hep : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Ideal.Quotient.mk_surjective
  have hw : K.d 1 0 ≫ g=0 := by rw [complex_d]; exact augmentation_zero k
  let π := (ChainComplex.toSingle₀Equiv K (mObj k)).symm ⟨g,hw⟩
  have hπ : π.f 0=g := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  refine {complex:=K,projective:=fun _ => ?_,π:=π,quasiIso:=⟨?_⟩}
  · change Projective (ModuleCat.of (R k) (R k))
    exact ModuleCat.projective_of_free (Module.Basis.singleton (PUnit.{1}) (R k))
  · intro i
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex,hep⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by change (𝟙 S'.X₁) ≫ S'.f=K.d 1 0 ≫ 𝟙 S'.X₂
              rw [complex_d,Category.id_comp]
              exact (Category.comp_id f).symm)
          (by change (𝟙 S'.X₂) ≫ S'.g=π.f 0 ≫ 𝟙 S'.X₃
              rw [hπ,Category.id_comp]
              exact (Category.comp_id g).symm)
      all_goals rfl
    | succ i =>
      refine (quasiIsoAt_iff_exactAt' π (i+1) (ChainComplex.exactAt_succ_single_obj _ i)).2 ?_
      rw [HomologicalComplex.exactAt_iff' K (i+2) (i+1) i (by simp) (by simp),
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      let T := K.sc' (i+2) (i+1) i
      have hf : T.f=differential k (i+1) := complex_d k (i+1)
      have hg : T.g=differential k i := complex_d k i
      change Function.Exact (ConcreteCategory.hom T.f) (ConcreteCategory.hom T.g)
      rw [hf,hg]
      exact differential_exact k i

theorem resolution_d (n : ℕ) : (resolution k).complex.d (n+1) n=differential k n :=
  complex_d k n

/-- The second axis is exactly k[x], obtained by setting the outer
polynomial variable y to zero. -/
def evalR : R k →+* Polynomial k :=
  Ideal.Quotient.lift (I k) (Polynomial.evalRingHom 0) (by
    intro p hp
    rw [I,Ideal.mem_span_singleton] at hp
    obtain ⟨q,rfl⟩ := hp
    simp)

theorem evalR_x : evalR k (x k)=Polynomial.X := by
  change Polynomial.eval 0 (Polynomial.C (Polynomial.X : Polynomial k))=_
  simp

theorem evalR_y : evalR k (y k)=0 := by
  change Polynomial.eval 0 (Polynomial.X : S k)=_
  simp

def evalN : N k →+* Polynomial k :=
  Ideal.Quotient.lift (yIdeal k) (evalR k) (by
    intro p hp
    rw [yIdeal,Ideal.mem_span_singleton] at hp
    obtain ⟨q,rfl⟩ := hp
    simp [evalR_y])

def backN : Polynomial k →+* N k :=
  (nred k).comp ((red k).comp Polynomial.C)

theorem evalN_nred (p : R k) : evalN k (nred k p)=evalR k p := rfl

theorem evalN_backN (p : Polynomial k) : evalN k (backN k p)=p := by
  change Polynomial.eval 0 (Polynomial.C p)=p
  simp

theorem y_nred_zero : nred k (y k)=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem evalN_x : evalN k (nred k (x k))=Polynomial.X := evalR_x k

theorem backN_evalN (p : N k) : backN k (evalN k p)=p := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p
  let f := (backN k).comp (Polynomial.evalRingHom (0 : Polynomial k))
  let g := (nred k).comp (red k)
  have h : f=g := by
    apply Polynomial.ringHom_ext
    · intro a
      change backN k (Polynomial.eval 0 (Polynomial.C a))=nred k (red k (Polynomial.C a))
      rw [Polynomial.eval_C]
      rfl
    · change backN k (Polynomial.eval 0 (Polynomial.X : S k))=nred k (y k)
      rw [Polynomial.eval_X,map_zero,y_nred_zero]
  exact DFunLike.congr_fun h P

def nEquiv : N k ≃+* Polynomial k :=
  RingEquiv.ofRingHom (evalN k) (backN k)
    (RingHom.ext (evalN_backN k)) (RingHom.ext (backN_evalN k))

def nMul (r : R k) : N k →ₗ[R k] N k := r • (LinearMap.id : N k →ₗ[R k] N k)

theorem nMul_x_injective : Function.Injective (nMul k (x k)) := by
  intro a b h
  apply (nEquiv k).injective
  change nred k (x k)*a=nred k (x k)*b at h
  have H := congrArg (evalN k) h
  rw [map_mul,map_mul,evalN_x] at H
  exact mul_left_cancel₀ Polynomial.X_ne_zero H

theorem nMul_y_zero : nMul k (y k)=0 := by
  apply LinearMap.ext
  intro p
  change nred k (y k)*p=0
  rw [y_nred_zero,zero_mul]

def nMulHom (r : R k) : nObj k ⟶ nObj k := ModuleCat.ofHom (nMul k r)

theorem nMulHom_y_zero : nMulHom k (y k)=0 := by
  apply ModuleCat.hom_ext
  exact nMul_y_zero k

/-- Tensoring the actual regular-module differential with the axis,
then applying the genuine tensor unitor, is multiplication by the
same coefficient on N. -/
theorem tensor_mul_comm (r : R k) :
    (tensorRight (nObj k)).map (ModuleCat.ofHom (regularMul k r)) ≫ (λ_ (nObj k)).hom =
      (λ_ (nObj k)).hom ≫ nMulHom k r := by
  let F := tensorRight (nObj k)
  have hf : ModuleCat.ofHom (regularMul k r) = r • 𝟙 (regularObj k) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl
  rw [hf]
  change F.map (r • 𝟙 (regularObj k)) ≫ _ = _ ≫ (r • 𝟙 (nObj k))
  have hmap : F.map (r • 𝟙 (regularObj k)) = r • F.map (𝟙 (regularObj k)) :=
    F.map_smul r _
  rw [hmap, F.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change (λ_ (nObj k)).hom.hom (r • p)=r • (λ_ (nObj k)).hom.hom p
  exact (λ_ (nObj k)).hom.hom.map_smul r p

abbrev torObj (n : ℕ) := (((Tor' (ModuleCat (R k)) n).obj (mObj k)).obj (nObj k))
abbrev F := tensorRight (nObj k)
abbrev T := ((F k).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution k).complex

/-- Actual outgoing and incoming tensor differentials, simultaneously
identified via the unitor in the short complex of degree i+1. -/
def nShort (i : ℕ) : ShortComplex (ModuleCat (R k)) :=
  ShortComplex.mk (nMulHom k (step k (i+1))) (nMulHom k (step k i)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change nred k (step k i)*(nred k (step k (i+1))*p)=0
    rw [← mul_assoc,← map_mul,step_mul_next,map_zero,zero_mul])

def nShortIso (i : ℕ) : (T k).sc' (i+2) (i+1) i ≅ nShort k i :=
  ShortComplex.isoMk (λ_ (nObj k)) (λ_ (nObj k)) (λ_ (nObj k))
    (by
      change (λ_ (nObj k)).hom ≫ nMulHom k (step k (i+1)) =
        (F k).map ((resolution k).complex.d (i+2) (i+1)) ≫ (λ_ (nObj k)).hom
      rw [resolution_d]
      exact (tensor_mul_comm k _).symm)
    (by
      change (λ_ (nObj k)).hom ≫ nMulHom k (step k i) =
        (F k).map ((resolution k).complex.d (i+1) i) ≫ (λ_ (nObj k)).hom
      rw [resolution_d]
      exact (tensor_mul_comm k _).symm)

def positiveTorIso (i : ℕ) : torObj k (i+1) ≅ (nShort k i).homology :=
  (resolution k).isoLeftDerivedObj (F k) (i+1) ≪≫
    (T k).homologyIsoSc' (i+2) (i+1) i (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (nShortIso k i)

/-- Odd positive homology vanishes because the outgoing x map is injective,
not because the resolution is assumed acyclic after tensor. -/
theorem odd_short_exact (i : ℕ) (h : i%2=0) : (nShort k i).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro p
  have h' : (i+1)%2≠0 := by omega
  change nMul k (step k i) p=0 ↔ ∃ q : N k, nMul k (step k (i+1)) q=p
  simp only [step,h,h',if_true,if_false,nMul_y_zero,LinearMap.zero_apply]
  constructor
  · intro H
    have hp : p=0 := nMul_x_injective k (H.trans (map_zero (nMul k (x k))).symm)
    exact ⟨0,hp.symm⟩
  · rintro ⟨q,hq⟩
    rw [← hq,map_zero]

theorem oddTor_isZero (i : ℕ) (h : i%2=0) : IsZero (torObj k (i+1)) :=
  IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (odd_short_exact k i h)) (positiveTorIso k i)

/-- The degree-zero and positive-even cokernel really is the common
residue field, by evaluating x at zero on the second axis. -/
def residueR : R k →+* k := (Polynomial.evalRingHom 0).comp (evalR k)
local instance residueAction : Module (R k) k := Module.compHom k (residueR k)

def residueN : N k →ₗ[R k] k where
  toFun p := (evalN k p).eval 0
  map_add' := by intro p q; simp
  map_smul' r p := by
    change (evalN k (nred k r*p)).eval 0=residueR k r * (evalN k p).eval 0
    simp [evalN_nred,residueR]

theorem residueN_surj : Function.Surjective (residueN k) := by
  intro c
  refine ⟨backN k (Polynomial.C c),?_⟩
  change (evalN k (backN k (Polynomial.C c))).eval 0=c
  rw [evalN_backN,Polynomial.eval_C]

theorem residueN_ker : LinearMap.ker (residueN k)=LinearMap.range (nMul k (x k)) := by
  ext p
  change (evalN k p).eval 0=0 ↔ ∃ q : N k, nred k (x k)*q=p
  constructor
  · intro h
    have H : (Polynomial.X : Polynomial k) ∣ evalN k p := by
      rwa [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    obtain ⟨q,hq⟩ := H
    refine ⟨backN k q,(nEquiv k).injective ?_⟩
    change evalN k (nred k (x k)*backN k q)=evalN k p
    rw [map_mul,evalN_x,evalN_backN,hq]
  · rintro ⟨q,rfl⟩
    rw [map_mul,evalN_x,Polynomial.eval_mul,Polynomial.eval_X,zero_mul]

def axisCokernelEquiv : (N k ⧸ LinearMap.range (nMul k (x k))) ≃ₗ[R k] k :=
  (Submodule.quotEquivOfEq _ _ (residueN_ker k).symm).trans
    ((residueN k).quotKerEquivOfSurjective (residueN_surj k))

/-- Positive even Tor via the actual zero outgoing differential and
the cokernel of the actual incoming x map. -/
def evenTorEquiv (i : ℕ) (h : i%2≠0) : torObj k (i+1) ≃ₗ[R k] k := by
  have h' : (i+1)%2=0 := by omega
  let S' := nShort k i
  have hg : S'.g=0 := by
    change nMulHom k (step k i)=0
    rw [show step k i=y k by simp [step,h],nMulHom_y_zero]
  have hf : S'.f=nMulHom k (x k) := by
    change nMulHom k (step k (i+1))=_
    rw [show step k (i+1)=x k by simp [step,h']]
  let e : S'.opcycles ≅ cokernel (nMulHom k (x k)) :=
    S'.opcyclesIsoCokernel ≪≫ eqToIso (congrArg (fun f : nObj k ⟶ nObj k => cokernel f) hf)
  exact ((positiveTorIso k i ≪≫ S'.asIsoHomologyι hg ≪≫ e ≪≫
    ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv).trans (axisCokernelEquiv k)

/-- Degree zero separately uses the genuine rightmost homology cokernel. -/
def zeroTorEquiv : torObj k 0 ≃ₗ[R k] k := by
  let C := T k
  let E : C.opcycles 0 ≅ cokernel (C.d 1 0) :=
    IsColimit.coconePointUniqueUpToIso (C.opcyclesIsCokernel (i := 1) (j := 0) (by simp))
      (colimit.isColimit _)
  let e : cokernel (C.d 1 0) ≅ cokernel (nMulHom k (x k)) :=
    cokernel.mapIso _ _ (λ_ (nObj k)) (λ_ (nObj k)) (by
      change (F k).map ((resolution k).complex.d 1 0) ≫ (λ_ (nObj k)).hom =
        (λ_ (nObj k)).hom ≫ nMulHom k (x k)
      rw [resolution_d]
      exact tensor_mul_comm k _)
  exact ((resolution k).isoLeftDerivedObj (F k) 0 ≪≫
    ChainComplex.isoHomologyι₀ C ≪≫ E ≪≫ e ≪≫ ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.trans
      (axisCokernelEquiv k)

end
end MathLibrary.HomologicalAlgebra.PolynomialNodeTor
