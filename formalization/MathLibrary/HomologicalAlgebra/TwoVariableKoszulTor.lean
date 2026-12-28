import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Tactic

/-! The actual two-variable Koszul resolution of the residue field, and
its base change to the quotient by the first variable. -/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.TwoVariableKoszulTor
noncomputable section
variable (k : Type) [Field k]

abbrev P := Polynomial k
abbrev R := Polynomial (P k)
local instance (priority := 2000) selfModule : Module (R k) (R k) := Semiring.toModule

def x : R k := Polynomial.X
def y : R k := Polynomial.C Polynomial.X

def ix : Ideal (R k) := Ideal.span {x k}
abbrev S := R k ⧸ ix k

def SCoordinates : S k ≃ₐ[P k] P k :=
  (Ideal.quotientEquivAlgOfEq (P k) (by simp [ix,x] : ix k = Ideal.span {Polynomial.X - Polynomial.C 0})).trans
    (Polynomial.quotientSpanXSubCAlgEquiv 0)

theorem scoord_mk (r : R k) : SCoordinates k (Ideal.Quotient.mk (ix k) r) = r.eval 0 := by
  simp [SCoordinates]

def evalR : R k →+* k := (Polynomial.constantCoeff : P k →+* k).comp
  (Polynomial.constantCoeff : R k →+* P k)
local instance coeffAlgebra : Algebra (R k) k := (evalR k).toAlgebra

def aug : R k →ₗ[R k] k :=
  Algebra.linearMap (R k) k

theorem aug_apply (r : R k) : aug k r = (r.coeff 0).coeff 0 := rfl

theorem eval_x : evalR k (x k) = 0 := by simp [evalR,x]
theorem eval_y : evalR k (y k) = 0 := by simp [evalR,y]

def d1 : (R k × R k) →ₗ[R k] R k where
  toFun p := x k*p.1+y k*p.2
  map_add' a b := by simp; ring
  map_smul' r a := by change x k*(r*a.1)+y k*(r*a.2) = r*(x k*a.1+y k*a.2); ring

def d2 : R k →ₗ[R k] (R k × R k) where
  toFun r := (-y k*r,x k*r)
  map_add' a b := by
    apply Prod.ext
    · change -y k*(a+b)=(-y k*a)+(-y k*b); ring
    · change x k*(a+b)=x k*a+x k*b; ring
  map_smul' r a := by
    apply Prod.ext
    · change -y k*(r*a)=r*(-y k*a); ring
    · change x k*(r*a)=r*(x k*a); ring

theorem d1_d2 : (d1 k).comp (d2 k) = 0 := by
  apply LinearMap.ext
  intro r
  change x k * (-y k*r) + y k*(x k*r) = 0
  ring

theorem d2_injective : Function.Injective (d2 k) := by
  intro a b h
  have he := congrArg Prod.snd h
  change x k*a = x k*b at he
  exact mul_left_cancel₀ (Polynomial.X_ne_zero) he

theorem exact_middle : Function.Exact (d2 k) (d1 k) := by
  intro p
  constructor
  · intro hp
    change x k*p.1+y k*p.2=0 at hp
    have hc := congrArg Polynomial.constantCoeff hp
    have he : (Polynomial.X : P k) * p.2.coeff 0 = 0 := by
      simpa [x,y, Polynomial.constantCoeff_apply] using hc
    have hz := (mul_eq_zero.mp he).resolve_left Polynomial.X_ne_zero
    obtain ⟨c,hc⟩ := Polynomial.X_dvd_iff.mpr hz
    have hcx : p.2=x k*c := hc
    rw [hcx] at hp
    have h' : x k*(p.1+y k*c)=0 := by linear_combination hp
    have h'' := (mul_eq_zero.mp h').resolve_left Polynomial.X_ne_zero
    refine ⟨c,Prod.ext ?_ hcx.symm⟩
    change -y k*c=p.1
    calc
      -y k*c = -(y k*c) := by ring
      _ = p.1 := (eq_neg_of_add_eq_zero_left h'').symm
  · rintro ⟨r,rfl⟩
    change x k*(-y k*r)+y k*(x k*r)=0
    ring

theorem exact_aug : Function.Exact (d1 k) (aug k) := by
  intro r
  constructor
  · intro hr
    have hh : (r.coeff 0).coeff 0 = 0 := hr
    obtain ⟨b,hb⟩ := Polynomial.X_dvd_iff.mpr hh
    have hc : (r-y k*Polynomial.C b).coeff 0=0 := by
      have hp : Polynomial.constantCoeff (r-y k*Polynomial.C b)=0 := by
        rw [map_sub,map_mul]
        change r.coeff 0 - _=0
        simpa [y,Polynomial.constantCoeff_apply] using sub_eq_zero.mpr hb
      exact hp
    obtain ⟨a,ha⟩ := Polynomial.X_dvd_iff.mpr hc
    use (a,Polynomial.C b)
    change x k*a+y k*Polynomial.C b=r
    change r-y k*Polynomial.C b=x k*a at ha
    linear_combination -ha
  · rintro ⟨p,rfl⟩
    change evalR k (x k*p.1+y k*p.2)=0
    rw [map_add,map_mul,map_mul,eval_x,eval_y,zero_mul,zero_mul,add_zero]

theorem aug_surjective : Function.Surjective (aug k) := by
  intro a
  exact ⟨Polynomial.C (Polynomial.C a),by simp [aug_apply]⟩

def KObj : ℕ → ModuleCat (R k)
  | 0 => ModuleCat.of (R k) (R k)
  | 1 => ModuleCat.of (R k) (R k × R k)
  | 2 => ModuleCat.of (R k) (R k)
  | _ + 3 => 0

def KDiff : ∀ n, KObj k (n+1) ⟶ KObj k n
  | 0 => ModuleCat.ofHom (d1 k)
  | 1 => ModuleCat.ofHom (d2 k)
  | _ + 2 => 0

def koszul : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (KObj k) (KDiff k) (by
    intro n
    obtain (_ | _ | n) := n
    · apply ModuleCat.hom_ext; exact d1_d2 k
    · exact zero_comp
    · exact zero_comp)

theorem koszul_d (n : ℕ) : (koszul k).d (n+1) n = KDiff k n :=
  ChainComplex.of_d _ _ _ _

theorem koszul_exact_pos (n : ℕ) : (koszul k).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  obtain (_ | _ | n) := n
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact exact_middle k
  · refine (ShortComplex.exact_iff_mono (S := (koszul k).sc' 3 2 1) ?_).2 ?_
    · exact koszul_d k 2
    · change Mono ((koszul k).d 2 1)
      rw [koszul_d,ModuleCat.mono_iff_injective]
      exact d2_injective k
  · apply ShortComplex.exact_of_isZero_X₂
    change IsZero (0 : ModuleCat (R k))
    exact isZero_zero _

def augmented : koszul k ⟶ (ChainComplex.single₀ (ModuleCat (R k))).obj (ModuleCat.of (R k) k) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (aug k), by
    rw [koszul_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    exact (exact_aug k (d1 k p)).2 ⟨p,rfl⟩⟩

def resolution : ProjectiveResolution (ModuleCat.of (R k) k) where
  complex := koszul k
  projective n := by
    obtain (_ | _ | _ | n) := n
    · change Projective (ModuleCat.of (R k) (R k)); infer_instance
    · change Projective (ModuleCat.of (R k) (R k × R k)); infer_instance
    · change Projective (ModuleCat.of (R k) (R k)); infer_instance
    · change Projective (0 : ModuleCat (R k)); infer_instance
  π := augmented k
  quasiIso := ⟨fun i => by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine ⟨?_,?_⟩
        · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
          exact exact_aug k
        · rw [ModuleCat.epi_iff_surjective]
          exact aug_surjective k
      all_goals rfl
    | succ i =>
      rw [quasiIsoAt_iff_exactAt']
      · exact koszul_exact_pos k i
      · apply ChainComplex.exactAt_succ_single_obj⟩


def sy : S k := Ideal.Quotient.mk (ix k) (y k)

theorem sx_zero : algebraMap (R k) (S k) (x k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem sy_nonzero_mul : Function.Injective (fun z : S k => sy k*z) := by
  intro a b hh
  apply (SCoordinates k).injective
  have h := congrArg (SCoordinates k) hh
  simp only [map_mul] at h
  have hs : SCoordinates k (sy k) = Polynomial.X := by simp [sy,scoord_mk,y]
  rw [hs] at h
  exact mul_left_cancel₀ Polynomial.X_ne_zero h

def evalSAlg : S k →ₐ[R k] k :=
  Ideal.Quotient.liftₐ _ (Algebra.ofId (R k) k) (by
    intro a ha
    have hsub : ix k ≤ RingHom.ker (evalR k) := by
      apply Ideal.span_le.mpr
      intro b hb
      have hb' : b = x k := hb
      rw [hb']
      exact eval_x k
    exact hsub ha)

def evalS : S k →ₗ[R k] k := (evalSAlg k).toLinearMap

theorem evalS_coord (s : S k) : evalS k s = (SCoordinates k s).coeff 0 := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
  change evalR k r=(SCoordinates k (Ideal.Quotient.mk (ix k) r)).coeff 0
  rw [scoord_mk, ← Polynomial.coeff_zero_eq_eval_zero]
  rfl

theorem evalS_surjective : Function.Surjective (evalS k) := by
  intro a
  exact ⟨Ideal.Quotient.mk (ix k) (Polynomial.C (Polynomial.C a)), by simp [evalS_coord,scoord_mk]⟩

theorem evalS_exact (s : S k) : evalS k s=0 ↔ ∃ a : S k, sy k*a=s := by
  constructor
  · intro hs
    rw [evalS_coord] at hs
    obtain ⟨a,ha⟩ := Polynomial.X_dvd_iff.mpr hs
    refine ⟨(SCoordinates k).symm a,?_⟩
    apply (SCoordinates k).injective
    rw [map_mul,AlgEquiv.apply_symm_apply]
    change SCoordinates k (sy k)*a = _
    rw [show SCoordinates k (sy k)=Polynomial.X by simp [sy,scoord_mk,y]]
    exact ha.symm
  · rintro ⟨a,rfl⟩
    rw [evalS_coord,map_mul,show SCoordinates k (sy k)=Polynomial.X by simp [sy,scoord_mk,y]]
    simp

def b1 : (S k × S k) →ₗ[R k] S k where
  toFun p := sy k*p.2
  map_add' a b := by simp [mul_add]
  map_smul' a b := by
    change sy k*((algebraMap (R k) (S k) a)*b.2) = algebraMap (R k) (S k) a*(sy k*b.2)
    ring

def b2 : S k →ₗ[R k] (S k × S k) where
  toFun a := (-sy k*a,0)
  map_add' a b := by apply Prod.ext <;> simp [mul_add]
  map_smul' r a := by
    apply Prod.ext
    · change -sy k*(algebraMap (R k) (S k) r*a) = algebraMap (R k) (S k) r*(-sy k*a)
      ring
    · simp

theorem b2_injective : Function.Injective (b2 k) := by
  intro a b h
  have hh := congrArg Prod.fst h
  change -sy k*a = -sy k*b at hh
  apply sy_nonzero_mul k
  linear_combination -hh

theorem cycle_second_zero (p : (b1 k).ker) : p.val.2=0 := by
  apply sy_nonzero_mul k
  change sy k*p.val.2=sy k*0
  exact p.property.trans (mul_zero (sy k)).symm

def BObj : ℕ → ModuleCat (R k)
  | 0 => ModuleCat.of (R k) (S k)
  | 1 => ModuleCat.of (R k) (S k × S k)
  | 2 => ModuleCat.of (R k) (S k)
  | _+3 => 0

def BDiff : ∀ n, BObj k (n+1) ⟶ BObj k n
  | 0 => ModuleCat.ofHom (b1 k)
  | 1 => ModuleCat.ofHom (b2 k)
  | _+2 => 0

def baseComplex : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (BObj k) (BDiff k) (by
    intro n
    obtain (_ | _ | n) := n
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change sy k*(0 : S k)=(0 : S k)
      exact mul_zero (sy k)
    · exact zero_comp
    · exact zero_comp)

theorem base_d (n : ℕ) : (baseComplex k).d (n+1) n = BDiff k n :=
  ChainComplex.of_d _ _ _ _

def tensorKoszul : ChainComplex (ModuleCat (R k)) ℕ :=
  ((tensorLeft (ModuleCat.of (R k) (S k))).mapHomologicalComplex (ComplexShape.down ℕ)).obj (koszul k)

def tensorDegreeIso : ∀ n, (tensorKoszul k).X n ≅ (baseComplex k).X n
  | 0 => (TensorProduct.rid (R k) (S k)).toModuleIso
  | 1 => ((TensorProduct.prodRight (R k) (R k) (S k) (R k) (R k)).trans
      ((TensorProduct.rid (R k) (S k)).prodCongr (TensorProduct.rid (R k) (S k)))).toModuleIso
  | 2 => (TensorProduct.rid (R k) (S k)).toModuleIso
  | _+3 => IsZero.iso ((tensorLeft (ModuleCat.of (R k) (S k))).map_isZero (isZero_zero _))
        (isZero_zero _)

theorem tensor_d (n : ℕ) : (tensorKoszul k).d (n+1) n =
    (tensorLeft (ModuleCat.of (R k) (S k))).map (KDiff k n) := by
  change (tensorLeft (ModuleCat.of (R k) (S k))).map ((koszul k).d (n+1) n) = _
  rw [koszul_d]
  rfl

theorem base_comm1 (a : S k) (p : R k × R k) :
    sy k*(algebraMap (R k) (S k) p.2 * a) =
      algebraMap (R k) (S k) (x k*p.1+y k*p.2) * a := by
  rw [map_add,map_mul,map_mul,sx_zero]
  change sy k*(algebraMap (R k) (S k) p.2 * a) =
    ((0 : S k)*algebraMap (R k) (S k) p.1+sy k*algebraMap (R k) (S k) p.2) * a
  ring

theorem base_comm2fst (a : S k) (p : R k) :
    -sy k*(algebraMap (R k) (S k) p * a) = algebraMap (R k) (S k) (-y k*p)*a := by
  rw [map_mul,map_neg]
  change -sy k*(algebraMap (R k) (S k) p * a) = (-sy k*algebraMap (R k) (S k) p)*a
  ring

theorem base_comm2snd (a : S k) (p : R k) :
    (0 : S k) = algebraMap (R k) (S k) (x k*p)*a := by
  rw [map_mul,sx_zero]
  ring

def tensorIso : tensorKoszul k ≅ baseComplex k := by
  refine HomologicalComplex.Hom.isoOfComponents (tensorDegreeIso k) ?_
  intro i j hj
  change j+1=i at hj
  subst i
  rw [tensor_d,base_d]
  obtain (_ | _ | j) := j
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a p
    exact base_comm1 k a p
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a p
    apply Prod.ext
    · exact base_comm2fst k a p
    · exact base_comm2snd k a p
  · apply (tensorLeft (ModuleCat.of (R k) (S k))).map_isZero (isZero_zero _)|>.eq_of_src

def actualTor (n : ℕ) := (((Tor (ModuleCat (R k)) n).obj (ModuleCat.of (R k) (S k))).obj (ModuleCat.of (R k) k))

def torToBase (n : ℕ) : actualTor k n ≅ (baseComplex k).homology n :=
  (resolution k).isoLeftDerivedObj (tensorLeft (ModuleCat.of (R k) (S k))) n ≪≫
    HomologicalComplex.homologyMapIso (tensorIso k) n

def firstShort : ShortComplex (ModuleCat (R k)) :=
  (baseComplex k).sc' 2 1 0

def firstBoundary : S k →ₗ[R k] (b1 k).ker :=
  (b2 k).codRestrict _ (fun a => by change sy k*(0:S k)=0; exact mul_zero (sy k))

theorem firstBoundary_actual :
    (firstShort k).moduleCatToCycles = firstBoundary k := rfl

def firstDetection : (b1 k).ker →ₗ[R k] k :=
  (evalS k).comp ((LinearMap.fst (R k) (S k) (S k)).comp (b1 k).ker.subtype)

theorem firstDetection_surjective : Function.Surjective (firstDetection k) := by
  intro a
  obtain ⟨s,hs⟩ := evalS_surjective k a
  exact ⟨⟨(s,0),by change sy k*(0 : S k)=0; exact mul_zero (sy k)⟩,hs⟩

theorem firstDetection_ker :
    (firstDetection k).ker = LinearMap.range (firstBoundary k) := by
  ext p
  change evalS k p.val.1 = 0 ↔ ∃ s : S k, firstBoundary k s = p
  rw [evalS_exact]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨-a,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change -sy k*(-a)=p.val.1
      calc
        -sy k*(-a) = sy k*a := by ring
        _ = p.val.1 := ha
    · exact (cycle_second_zero k p).symm
  · rintro ⟨a,ha⟩
    refine ⟨-a,?_⟩
    have hp := congrArg (fun z : (b1 k).ker => z.val.1) ha
    change -sy k*a=p.val.1 at hp
    calc
      sy k*(-a) = -sy k*a := by ring
      _ = p.val.1 := hp

local instance firstCycleQuotient : HasQuotient (↥((b1 k).ker)) (Submodule (R k) ↥((b1 k).ker)) :=
  Submodule.hasQuotient (R := R k) (M := ↥((b1 k).ker))

def firstQuotientEquiv :
    (↥((b1 k).ker) ⧸ LinearMap.range (firstBoundary k)) ≃ₗ[R k] k :=
  (Submodule.quotEquivOfEq _ _ (firstDetection_ker k).symm).trans
    ((firstDetection k).quotKerEquivOfSurjective (firstDetection_surjective k))

def firstHomologyIso :
    (firstShort k).homology ≅ ModuleCat.of (R k) k := by
  refine (firstShort k).moduleCatHomologyIso ≪≫ ?_
  change ModuleCat.of (R k) (↥((b1 k).ker) ⧸ (firstBoundary k).range) ≅ ModuleCat.of (R k) k
  exact (firstQuotientEquiv k).toModuleIso

def torOne : actualTor k 1 ≅ ModuleCat.of (R k) k :=
  torToBase k 1 ≪≫ (baseComplex k).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ firstHomologyIso k

def zeroShort : ShortComplex (ModuleCat (R k)) :=
  (baseComplex k).sc' 1 0 0

theorem evalS_ker : (evalS k).ker = (b1 k).range := by
  ext s
  change evalS k s=0 ↔ ∃ p : S k × S k, sy k*p.2=s
  rw [evalS_exact]
  constructor
  · rintro ⟨a,ha⟩; exact ⟨(0,a),ha⟩
  · rintro ⟨p,hp⟩; exact ⟨p.2,hp⟩

def torZero : actualTor k 0 ≅ ModuleCat.of (R k) k := by
  let S := zeroShort k
  have hz : S.g=0 := (baseComplex k).shape 0 0 (by decide)
  exact torToBase k 0 ≪≫ (baseComplex k).homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofHasCokernel S hz).left.homologyIso ≪≫
    ModuleCat.cokernelIsoRangeQuotient S.f ≪≫
    (((Submodule.quotEquivOfEq _ _ (evalS_ker k).symm).trans
      ((evalS k).quotKerEquivOfSurjective (evalS_surjective k))).toModuleIso)

theorem torHigher (n : ℕ) : IsZero (actualTor k (n+2)) := by
  apply IsZero.of_iso _ (torToBase k (n+2))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ (n+3) (n+2) (n+1) (by simp) (by simp)]
  cases n with
  | zero =>
    refine (ShortComplex.exact_iff_mono (S := (baseComplex k).sc' 3 2 1) (base_d k 2)).2 ?_
    change Mono ((baseComplex k).d 2 1)
    rw [base_d, ModuleCat.mono_iff_injective]
    exact b2_injective k
  | succ n =>
    apply ShortComplex.exact_of_isZero_X₂
    change IsZero (0 : ModuleCat (R k))
    exact isZero_zero _

end
end MathLibrary.HomologicalAlgebra.TwoVariableKoszulTor
