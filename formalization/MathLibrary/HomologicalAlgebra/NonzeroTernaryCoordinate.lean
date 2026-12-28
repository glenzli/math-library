import MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti
import MathLibrary.HomologicalAlgebra.TransportedHochschildClass
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! # An actual nonzero Hochschild boundary obtained by a change of minimal coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open scoped TensorProduct DirectSum BigOperators
open Module PiTensorProduct

set_option linter.unusedSimpArgs false
namespace MathLibrary.HomologicalAlgebra.NonzeroTernaryCoordinate
noncomputable section
universe u
variable (k : Type u) [Field k]
open MathLibrary.HomologicalAlgebra.LeadingArityInvariance (Pos TC Pow word incl)
open MathLibrary.HomologicalAlgebra.TransportedHochschildClass (eval2 eval3 D2raw D2_eval)
abbrev Q := MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.R k
abbrev S := TrivSqZeroExt k (Fin 2 → k)
abbrev E := ExteriorAlgebra k k
abbrev U := TrivSqZeroExt k k

/-- The exterior algebra on one genuine generator is the rank-two square-zero extension. -/
def exteriorToU : E k →ₐ[k] U k := ExteriorAlgebra.toTrivSqZeroExt

theorem exterior_generators_zero (a b : k) :
    ExteriorAlgebra.ι k a * ExteriorAlgebra.ι k b = 0 := by
  have ha : a = a • (1:k) := by simp
  have hb : b = b • (1:k) := by simp
  rw [ha,hb,map_smul,map_smul,smul_mul_assoc,mul_smul_comm,ExteriorAlgebra.ι_sq_zero,smul_zero,smul_zero]

def uToExterior : U k →ₐ[k] E k :=
  TrivSqZeroExt.liftEquivOfComm ⟨ExteriorAlgebra.ι k,exterior_generators_zero k⟩

theorem uToExterior_inr (a : k) :
    uToExterior k (TrivSqZeroExt.inr a)=ExteriorAlgebra.ι k a := by
  rw [uToExterior,TrivSqZeroExt.liftEquivOfComm_apply,TrivSqZeroExt.lift_apply_inr]

def exteriorEquiv : E k ≃ₐ[k] U k :=
  AlgEquiv.ofAlgHom (exteriorToU k) (uToExterior k)
    (by
      apply TrivSqZeroExt.algHom_ext
      intro a
      change exteriorToU k (uToExterior k (TrivSqZeroExt.inr a))=_
      rw [uToExterior_inr]
      exact ExteriorAlgebra.toTrivSqZeroExt_ι a)
    (by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro a
      change uToExterior k (exteriorToU k (ExteriorAlgebra.ι k a))=_
      rw [exteriorToU,ExteriorAlgebra.toTrivSqZeroExt_ι,uToExterior_inr]
      rfl)

abbrev A := S k ⊗[k] U k
def algebraIdentification : (Q k ⊗[k] E k) ≃ₐ[k] A k :=
  Algebra.TensorProduct.congr (MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.coords k) (exteriorEquiv k)

abbrev I := Unit ⊕ Fin 2
abbrev J := Unit ⊕ Unit
abbrev Letter := I × J
def oneI : I := .inl ()
def oneJ : J := .inl ()
def oddJ : J := .inr ()
def x : Letter := (.inr 0,oneJ)
def y : Letter := (.inr 1,oneJ)
def uletter : Letter := (oneI,oddJ)
def uy : Letter := (.inr 1,oddJ)

def rBasis : Module.Basis I k (S k) :=
  (Module.Basis.singleton Unit k).prod (Pi.basisFun k (Fin 2))

def uBasis : Module.Basis J k (U k) :=
  (Module.Basis.singleton Unit k).prod (Module.Basis.singleton Unit k)

def e : Module.Basis Letter k (A k) := (rBasis k).tensorProduct (uBasis k)

@[simp] theorem rBasis_one : rBasis k (.inl ())=TrivSqZeroExt.inl 1 := by
  change (Module.Basis.singleton Unit k).prod (Pi.basisFun k (Fin 2)) (.inl ())=(1,0)
  simp
@[simp] theorem rBasis_var (i : Fin 2) : rBasis k (.inr i)=TrivSqZeroExt.inr ((Pi.basisFun k (Fin 2)) i) := by
  change (Module.Basis.singleton Unit k).prod (Pi.basisFun k (Fin 2)) (.inr i)=(0,(Pi.basisFun k (Fin 2)) i)
  simp
@[simp] theorem uBasis_one : uBasis k (.inl ())=TrivSqZeroExt.inl 1 := by
  change (Module.Basis.singleton Unit k).prod (Module.Basis.singleton Unit k) (.inl ())=(1,0)
  simp
@[simp] theorem uBasis_odd : uBasis k (.inr ())=TrivSqZeroExt.inr 1 := by
  change (Module.Basis.singleton Unit k).prod (Module.Basis.singleton Unit k) (.inr ())=(0,1)
  simp

theorem e_apply (a : Letter) : e k a = rBasis k a.1 ⊗ₜ[k] uBasis k a.2 :=
  Module.Basis.tensorProduct_apply (rBasis k) (uBasis k) a.1 a.2

def degA (a : Letter) : ℤ := if a.2=oddJ then -1 else 0
def degW (a : Letter) : ℤ := degA a-1
def odd (a : Letter) : Prop := a.2=oddJ
instance instDecidableOdd (a : Letter) : Decidable (odd a) := inferInstanceAs (Decidable (a.2=oddJ))

def parity (a : Letter) : k := if odd a then 1 else -1
def origSign (a : Letter) : k := -parity k a
def parityOp : A k →ₗ[k] A k := (e k).constr k (fun a => parity k a • e k a)
theorem parityOp_basis (a : Letter) : parityOp k (e k a)=parity k a • e k a :=
  Module.Basis.constr_basis _ _ _ _

def mulI : I → I → I
  | .inl _, b => b
  | a, .inl _ => a
  | _, _ => oneI
def mulJ : J → J → J
  | .inl _, b => b
  | a, .inl _ => a
  | _, _ => oneJ
def coI : I → I → k
  | .inr _,.inr _ => 0
  | _,_ => 1
def coJ : J → J → k
  | .inr _,.inr _ => 0
  | _,_ => 1

def out2 (a b : Letter) : Letter := (mulI a.1 b.1,mulJ a.2 b.2)
def coeff2 (a b : Letter) : k := origSign k a * coI k a.1 b.1 * coJ k a.2 b.2

theorem rBasis_mul (a b : I) :
    rBasis k a * rBasis k b=coI k a b • rBasis k (mulI a b) := by
  rcases a with a|a <;> rcases b with b|b
  · cases a; cases b
    simp [oneI,rBasis_one,coI,mulI,TrivSqZeroExt.inl_mul_inl]
  · cases a
    simp [oneI,rBasis_one,rBasis_var,coI,mulI,TrivSqZeroExt.inl_mul_inr]
  · cases b
    simp [oneI,rBasis_one,rBasis_var,coI,mulI,TrivSqZeroExt.inr_mul_inl]
  · simp [rBasis_var,coI,TrivSqZeroExt.inr_mul_inr]
theorem uBasis_mul (a b : J) :
    uBasis k a * uBasis k b=coJ k a b • uBasis k (mulJ a b) := by
  rcases a with a|a <;> rcases b with b|b <;> cases a <;> cases b
  · simp [oneJ,uBasis_one,coJ,mulJ,TrivSqZeroExt.inl_mul_inl]
  · simp [oneJ,oddJ,uBasis_one,uBasis_odd,coJ,mulJ,TrivSqZeroExt.inl_mul_inr]
  · simp [oneJ,oddJ,uBasis_one,uBasis_odd,coJ,mulJ,TrivSqZeroExt.inr_mul_inl]
  · simp [oddJ,uBasis_odd,coJ,TrivSqZeroExt.inr_mul_inr]

theorem e_mul (a b : Letter) :
    e k a * e k b=(coI k a.1 b.1 * coJ k a.2 b.2) • e k (out2 a b) := by
  rw [e_apply,e_apply,Algebra.TensorProduct.tmul_mul_tmul,rBasis_mul,uBasis_mul,e_apply]
  simp [out2,TensorProduct.smul_tmul,TensorProduct.tmul_smul,smul_smul,mul_comm]

abbrev ML (n : ℕ) := MultilinearMap k (fun _ : Fin n => A k) (A k)
def tensorBasis (n : ℕ) : Module.Basis (Fin n → Letter) k (Pow k (A k) n) :=
  Basis.piTensorProduct (fun _ => e k)
def fromBasis (n : ℕ) (f : (Fin n → Letter) → A k) : ML k n :=
  PiTensorProduct.lift.symm ((tensorBasis k n).constr k f)
theorem fromBasis_apply (n : ℕ) (f : (Fin n → Letter) → A k) (p : Fin n → Letter) :
    fromBasis k n f (fun i => e k (p i))=f p := by
  change (tensorBasis k n).constr k f (PiTensorProduct.tprod k (fun i => e k (p i)))=_
  rw [← Basis.piTensorProduct_apply (fun _ : Fin n => e k)]
  exact Module.Basis.constr_basis _ _ _ _

def b2 : ML k 2 :=
  fromBasis k 2 (fun p => coeff2 k (p 0) (p 1) • e k (out2 (p 0) (p 1)))
def h : ML k 2 :=
  fromBasis k 2 (fun p => if p 0=x ∧ p 1=x then e k uletter else 0)

theorem b2_basis (a b : Letter) : eval2 k (b2 k) (e k a) (e k b) =
    coeff2 k a b • e k (out2 a b) := by
  change b2 k ![e k a,e k b]=_
  have hv : ![e k a,e k b]=(fun i => e k (![a,b] i)) := by funext i; fin_cases i <;> rfl
  rw [hv,b2,fromBasis_apply]
  rfl

theorem h_basis (a b : Letter) : eval2 k (h k) (e k a) (e k b) =
    if a=x ∧ b=x then e k uletter else 0 := by
  change h k ![e k a,e k b]=_
  have hv : ![e k a,e k b]=(fun i => e k (![a,b] i)) := by funext i; fin_cases i <;> rfl
  rw [hv,h,fromBasis_apply]
  rfl

theorem b2_is_suspended_mul (a b : Letter) :
    eval2 k (b2 k) (e k a) (e k b)=origSign k a • (e k a * e k b) := by
  rw [b2_basis,e_mul,smul_smul]
  simp [coeff2,mul_assoc]

theorem uy_nonzero : e k uy ≠ 0 := (e k).ne_zero uy


theorem x_x_zero : eval2 k (b2 k) (e k x) (e k x)=0 := by
  rw [b2_basis]
  simp [coeff2,x,coI]
theorem x_y_zero : eval2 k (b2 k) (e k x) (e k y)=0 := by
  rw [b2_basis]
  simp [coeff2,x,y,coI]
theorem u_y_value : eval2 k (b2 k) (e k uletter) (e k y) = -e k uy := by
  rw [b2_basis]
  simp [coeff2,origSign,parity,odd,uletter,y,uy,out2,coI,coJ,mulI,mulJ,oneI,oneJ,oddJ,neg_one_smul]
  exact neg_one_smul k (e k (.inr 1,.inr ()))
theorem h_x_x : eval2 k (h k) (e k x) (e k x)=e k uletter := by simp [h_basis]
theorem h_x_y : eval2 k (h k) (e k x) (e k y)=0 := by
  have hne : y≠x := by decide
  simp [h_basis,hne]

/-- The Hochschild differential is the genuine projected tensor commutator. -/
theorem delta_value : eval3 k (D2raw k (parityOp k) (b2 k) (h k))
    (e k x) (e k x) (e k y) = -e k uy := by
  rw [D2_eval,h_x_x,h_x_y,x_x_zero,x_y_zero,parityOp_basis]
  rw [u_y_value]
  have zright (f : ML k 2) (a : A k) : eval2 k f a 0=0 := f.map_coord_zero (1:Fin 2) rfl
  have zleft (f : ML k 2) (a : A k) : eval2 k f 0 a=0 := f.map_coord_zero (0:Fin 2) rfl
  rw [zright,zleft,zright]; simp

theorem delta_nonzero : eval3 k (D2raw k (parityOp k) (b2 k) (h k))
    (e k x) (e k x) (e k y) ≠0 := by
  rw [delta_value,neg_ne_zero]
  exact uy_nonzero k

theorem h_degree : degW uletter=degW x+degW x := by decide
theorem b2_degree (a b : Letter) (hne : coeff2 k a b ≠0) :
    degW (out2 a b)=degW a+degW b+1 := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩
  rcases a' with a'|a' <;> rcases b' with b'|b' <;> cases a' <;> cases b'
  all_goals
    simp [coeff2,coJ] at hne
  all_goals simp [degW,degA,out2,mulJ,oneJ,oddJ]

theorem parity_mul (a b : Letter) :
    coeff2 k a b * (parity k (out2 a b)+parity k a*parity k b)=0 := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩
  rcases a' with a'|a' <;> rcases b' with b'|b' <;> cases a' <;> cases b'
  all_goals simp [coeff2,coJ,parity,origSign,odd,out2,mulJ,oneJ,oddJ]

/-- Genuine signed word operators on the free vector space with basis all finite
words. Empty words serve only as auxiliary recursion and are removed below. -/
abbrev L := List Letter →₀ k
def sgl (w : List Letter) : L k := Finsupp.single w 1

def pre (a : Letter) : L k →ₗ[k] L k := Finsupp.lmapDomain k k (List.cons a)
@[simp] theorem pre_sgl (a : Letter) (w : List Letter) :
    pre k a (sgl k w)=sgl k (a::w) := by
  simp [pre,sgl,Finsupp.mapDomain_single]

def extend (f : List Letter → L k) : L k →ₗ[k] L k := Finsupp.linearCombination k f
@[simp] theorem extend_sgl (f : List Letter → L k) (w : List Letter) :
    extend k f (sgl k w)=f w := by simp [extend,sgl,Finsupp.linearCombination_single]

theorem word_ext {N : Type*} [AddCommMonoid N] [Module k N]
    (f g : L k →ₗ[k] N) (he : ∀ w, f (sgl k w)=g (sgl k w)) : f=g := by
  apply Finsupp.lhom_ext
  intro w r
  have hw : Finsupp.single w r=r • sgl k w := by simp [sgl,Finsupp.smul_single]
  rw [hw,map_smul,map_smul,he]

def head (a : Letter) : List Letter → L k
  | [] => 0
  | b::w => coeff2 k a b • sgl k (out2 a b::w)
def H (a : Letter) : L k →ₗ[k] L k := extend k (head k a)
@[simp] theorem H_sgl (a : Letter) (w : List Letter) : H k a (sgl k w)=head k a w :=
  extend_sgl k _ _

def step : List Letter → L k
  | [] => 0
  | a::w => head k a w + parity k a • pre k a (step w)
def D : L k →ₗ[k] L k := extend k (step k)
@[simp] theorem D_sgl (w : List Letter) : D k (sgl k w)=step k w := extend_sgl k _ _

theorem H_pre (a b : Letter) (v : L k) : H k a (pre k b v)=
    coeff2 k a b • pre k (out2 a b) v := by
  have eq : (H k a).comp (pre k b)=coeff2 k a b • pre k (out2 a b) := by
    apply word_ext k
    intro w
    simp [head]
  exact LinearMap.congr_fun eq v

theorem D_pre (a : Letter) (v : L k) : D k (pre k a v)=H k a v + parity k a • pre k a (D k v) := by
  have eq : (D k).comp (pre k a)=H k a + parity k a • (pre k a).comp (D k) := by
    apply word_ext k
    intro w
    simp [step]
  exact LinearMap.congr_fun eq v

/-- Two overlapping suspended binary multiplications cancel. Finite
basis products are the actual products of the six monomials of A. -/
theorem head_assoc (a b c : Letter) (v : L k) :
    coeff2 k a b • (coeff2 k (out2 a b) c • pre k (out2 (out2 a b) c) v)+
    parity k a • (coeff2 k b c • (coeff2 k a (out2 b c) • pre k (out2 a (out2 b c)) v))=0 := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩; rcases c with ⟨c,c'⟩
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  all_goals rcases a' with a'|a' <;> rcases b' with b'|b' <;> rcases c' with c'|c'
  all_goals cases a' <;> cases b' <;> cases c'
  all_goals
    simp [coeff2,origSign,parity,odd,out2,mulI,mulJ,coI,coJ,oneI,oneJ,oddJ,smul_smul,neg_smul]



theorem local_cancellation (a : Letter) (v : L k) :
    D k (H k a v)+parity k a • H k a (D k v)=0 := by
  have eq : (D k).comp (H k a)+parity k a • (H k a).comp (D k)=0 := by
    apply word_ext k
    intro w
    cases w with
    | nil => simp [head,step]
    | cons b t =>
      rw [show sgl k (b::t)=pre k b (sgl k t) from (pre_sgl k b t).symm]
      simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.zero_apply]
      rw [H_pre,map_smul,D_pre,D_pre,map_add,map_smul,H_pre,smul_add,smul_add]
      simp only [smul_smul]
      have hd : coeff2 k a b * parity k (out2 a b)+parity k a*(parity k b*coeff2 k a b)=0 := by
        rw [show coeff2 k a b * parity k (out2 a b)+parity k a*(parity k b*coeff2 k a b)=
          coeff2 k a b*(parity k (out2 a b)+parity k a*parity k b) by ring]
        exact parity_mul k a b
      have hn : coeff2 k a b • H k (out2 a b) (sgl k t)+parity k a • H k a (H k b (sgl k t))=0 := by
        cases t with
        | nil => simp [head]
        | cons c z =>
          rw [show sgl k (c::z)=pre k c (sgl k z) from (pre_sgl k c z).symm,
            H_pre,H_pre,map_smul,H_pre]
          exact head_assoc k a b c _
      calc
        _ = (coeff2 k a b • H k (out2 a b) (sgl k t)+parity k a • H k a (H k b (sgl k t)))+
             (coeff2 k a b * parity k (out2 a b)+parity k a*(parity k b*coeff2 k a b)) • pre k (out2 a b) (D k (sgl k t)) := by
              rw [add_smul]; abel
        _ = 0 := by rw [hd,hn,zero_smul,add_zero]
  exact LinearMap.congr_fun eq v

/-- Square-zero is proved on all finite words by overlapping cancellation
and opposite Koszul signs on disjoint insertions. -/
theorem D_squared_word (w : List Letter) : D k (D k (sgl k w))=0 := by
  induction w with
  | nil => simp [step]
  | cons a w ih =>
    rw [show sgl k (a::w)=pre k a (sgl k w) from (pre_sgl k a w).symm,D_pre,map_add,map_smul,D_pre,ih,map_zero,smul_zero,add_zero]
    exact local_cancellation k a (sgl k w)

theorem D_squared : (D k).comp (D k)=0 := by
  apply word_ext k
  intro w
  exact D_squared_word k w


def dropX : L k →ₗ[k] L k :=
  extend k (fun w => match w with
    | a::t => if a=x then sgl k t else 0
    | [] => 0)
@[simp] theorem dropX_nil : dropX k (sgl k [])=0 := by simp [dropX]
theorem dropX_pre (a : Letter) (v : L k) :
    dropX k (pre k a v)=if a=x then v else 0 := by
  have he : (dropX k).comp (pre k a)= if a=x then LinearMap.id else 0 := by
    apply word_ext k
    intro w
    by_cases ha : a=x <;> simp [dropX,ha]
  have hv := LinearMap.congr_fun he v
  by_cases ha : a=x <;> simpa [ha] using hv

def coordStep (r : k) : List Letter → L k
  | [] => sgl k []
  | [a] => sgl k [a]
  | a::b::w => pre k a (coordStep r (b::w))+
      (if a=x ∧ b=x then r • pre k uletter (coordStep r w) else 0)

def C (r : k) : L k →ₗ[k] L k := extend k (coordStep k r)
theorem C_sgl (r : k) (w : List Letter) : C k r (sgl k w)=coordStep k r w := extend_sgl k _ _
@[simp] theorem C_nil (r : k) : C k r (sgl k [])=sgl k [] := by rw [C_sgl]; rfl
@[simp] theorem C_one (r : k) (a : Letter) : C k r (sgl k [a])=sgl k [a] := by rw [C_sgl]; rfl

theorem C_pre (r : k) (a : Letter) (v : L k) :
    C k r (pre k a v)=pre k a (C k r v)+
      (if a=x then r • pre k uletter (C k r (dropX k v)) else 0) := by
  have he : (C k r).comp (pre k a)=(pre k a).comp (C k r)+
      (if a=x then r • (pre k uletter).comp ((C k r).comp (dropX k)) else 0) := by
    apply word_ext k
    intro w
    cases w with
    | nil =>
      by_cases ha : a=x <;> simp [ha]
    | cons b w =>
      by_cases ha : a=x <;> by_cases hb : b=x <;> simp [ha,hb,C_sgl,coordStep,dropX]
  have hv := LinearMap.congr_fun he v
  by_cases ha : a=x <;> simpa [ha] using hv

theorem u_ne_x : uletter≠x := by decide

theorem dropX_C (r : k) (v : L k) : dropX k (C k r v)=C k r (dropX k v) := by
  have he : (dropX k).comp (C k r)=(C k r).comp (dropX k) := by
    apply word_ext k
    intro w
    cases w with
    | nil => simp
    | cons a w =>
      rw [show sgl k (a::w)=pre k a (sgl k w) from (pre_sgl k a w).symm]
      simp only [LinearMap.comp_apply,C_pre,dropX_pre,map_add]
      by_cases ha : a=x <;> simp [ha,dropX_pre,u_ne_x]
  exact LinearMap.congr_fun he v

theorem C_zero_word (w : List Letter) : C k 0 (sgl k w)=sgl k w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [show sgl k (a::w)=pre k a (sgl k w) from (pre_sgl k a w).symm,C_pre,ih]
    by_cases ha : a=x <;> simp [ha]
theorem C_zero : C k 0=LinearMap.id := by
  apply word_ext k
  exact C_zero_word k

theorem C_add_word (r s : k) (w : List Letter) :
    C k r (C k s (sgl k w))=C k (r+s) (sgl k w) := by
  induction w using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b w ih ih' =>
    have htail : C k r (C k s (sgl k (b::w)))=C k (r+s) (sgl k (b::w)) := ih' b
    have hdrop : dropX k (sgl k (b::w))=if b=x then sgl k w else 0 := by
      rw [← pre_sgl,dropX_pre]
    rw [← pre_sgl k a (b::w)]
    by_cases ha : a=x
    · simp only [C_pre,ha,if_pos,map_add,map_smul]
      rw [htail,dropX_C,hdrop]
      by_cases hb : b=x
      · simp only [hb,if_pos,C_pre,u_ne_x,if_false,add_zero,ih]
        rw [add_smul]
        abel
      · simp [hb]
    · simp only [C_pre,ha,if_false,add_zero,htail]
theorem C_add (r s : k) : (C k r).comp (C k s)=C k (r+s) := by
  apply word_ext k
  exact C_add_word k r s

/-- Explicit inverse for every word length, including positive characteristic. -/
def coordinateEquiv : L k ≃ₗ[k] L k :=
  LinearEquiv.ofLinear (C k 1) (C k (-1))
    (by rw [C_add,add_neg_cancel,C_zero])
    (by rw [C_add,neg_add_cancel,C_zero])

def Pstep : List Letter → k
  | [] => 1
  | a::w => parity k a * Pstep w
def P : L k →ₗ[k] L k := extend k (fun w => Pstep k w • sgl k w)
@[simp] theorem P_sgl (w : List Letter) : P k (sgl k w)=Pstep k w • sgl k w := extend_sgl k _ _

theorem P_pre (a : Letter) (v : L k) : P k (pre k a v)=parity k a • pre k a (P k v) := by
  have he : (P k).comp (pre k a)=parity k a • (pre k a).comp (P k) := by
    apply word_ext k
    intro w
    simp [Pstep,smul_smul]
  exact LinearMap.congr_fun he v

theorem parity_x : parity k x = -1 := by simp [parity,odd,x,oneJ,oddJ]
theorem parity_u : parity k uletter=1 := by simp [parity,odd,uletter]

theorem P_C_word (r : k) (w : List Letter) : P k (C k r (sgl k w))=C k r (P k (sgl k w)) := by
  induction w using List.twoStepInduction with
  | nil => simp [Pstep]
  | singleton a => simp [Pstep]
  | cons_cons a b w ih ih' =>
    have hi := ih' b
    have hdrop : dropX k (sgl k (b::w))=if b=x then sgl k w else 0 := by
      rw [← pre_sgl,dropX_pre]
    have hpdrop : dropX k (P k (sgl k (b::w))) =
        if b=x then parity k b • P k (sgl k w) else 0 := by
      rw [← pre_sgl k b w,P_pre,map_smul,dropX_pre]
      by_cases hb : b=x <;> simp [hb]
    rw [← pre_sgl k a (b::w)]
    by_cases ha : a=x
    · simp only [C_pre,ha,if_pos,P_pre,map_add,map_smul,hi]
      rw [hpdrop,hdrop]
      by_cases hb : b=x
      · simp [hb,parity_x,parity_u,ih,map_smul,smul_smul]
      · simp [hb]
    · simp only [C_pre,ha,if_false,add_zero,P_pre,map_smul,hi]
theorem P_C (r : k) : (P k).comp (C k r)=(C k r).comp (P k) := by
  apply word_ext k
  exact P_C_word k r


/-- Actual deconcatenation on all finite tensor words, represented with a
basis. The two counital endpoints are removed in the positive-length part. -/
abbrev LL := L k ⊗[k] L k
abbrev idL := LinearMap.id (R:=k) (M:=L k)
def deconcatStep : List Letter → LL k
  | [] => sgl k [] ⊗ₜ[k] sgl k []
  | a::w => sgl k [] ⊗ₜ[k] sgl k (a::w)+
      TensorProduct.map (pre k a) (idL k) (deconcatStep w)
def Δ : L k →ₗ[k] LL k := Finsupp.linearCombination k (deconcatStep k)
theorem Δ_sgl (w : List Letter) : Δ k (sgl k w)=deconcatStep k w := by
  simp [Δ,sgl,Finsupp.linearCombination_single]
@[simp] theorem Δ_nil : Δ k (sgl k [])=sgl k [] ⊗ₜ[k] sgl k [] := by rw [Δ_sgl]; rfl

def tmulHead : L k →ₗ[k] LL k := TensorProduct.mk k (L k) (L k) (sgl k [])
theorem Δ_pre (a : Letter) (v : L k) :
    Δ k (pre k a v)=sgl k [] ⊗ₜ[k] pre k a v+TensorProduct.map (pre k a) (idL k) (Δ k v) := by
  have he : (Δ k).comp (pre k a)=(tmulHead k).comp (pre k a)+
      (TensorProduct.map (pre k a) (idL k)).comp (Δ k) := by
    apply word_ext k
    intro w
    simp [tmulHead,Δ_sgl,deconcatStep]
  exact LinearMap.congr_fun he v

theorem Δ_dropX (v : L k) : Δ k (dropX k v)=TensorProduct.map (dropX k) (idL k) (Δ k v) := by
  have he : (Δ k).comp (dropX k)=(TensorProduct.map (dropX k) (idL k)).comp (Δ k) := by
    apply word_ext k
    intro w
    cases w with
    | nil => simp
    | cons a w =>
      rw [← pre_sgl]
      simp only [LinearMap.comp_apply,Δ_pre,dropX_pre,map_add,TensorProduct.map_tmul,dropX_nil,
        TensorProduct.zero_tmul,zero_add,TensorProduct.map_map,LinearMap.id_comp]
      have hd : (dropX k).comp (pre k a)=if a=x then idL k else 0 := by
        apply LinearMap.ext
        intro z
        by_cases h : a=x <;> simp [dropX_pre,h]
      rw [hd]
      by_cases ha : a=x <;> simp [ha,TensorProduct.map_zero_left,TensorProduct.map_id]
  exact LinearMap.congr_fun he v

theorem Δ_H (a : Letter) (v : L k) :
    Δ k (H k a v)=sgl k [] ⊗ₜ[k] H k a v+TensorProduct.map (H k a) (idL k) (Δ k v) := by
  have he : (Δ k).comp (H k a)=(tmulHead k).comp (H k a)+
      (TensorProduct.map (H k a) (idL k)).comp (Δ k) := by
    apply word_ext k
    intro w
    cases w with
    | nil => simp [head,tmulHead]
    | cons b w =>
      rw [← pre_sgl]
      simp only [LinearMap.add_apply,LinearMap.comp_apply,H_pre,map_smul,Δ_pre,smul_add,tmulHead,
        TensorProduct.mk_apply,TensorProduct.tmul_smul,map_add,TensorProduct.map_tmul,
        LinearMap.id_apply,TensorProduct.map_map,LinearMap.id_comp]
      have hzero : H k a (sgl k [])=0 := by simp [head]
      rw [hzero,TensorProduct.zero_tmul,zero_add]
      have heq : (H k a).comp (pre k b)=coeff2 k a b • pre k (out2 a b) := by
        apply LinearMap.ext
        intro z
        simp [H_pre]
      rw [heq,TensorProduct.map_smul_left,LinearMap.smul_apply]
  exact LinearMap.congr_fun he v

theorem coordCoalgebra_pre (r : k) (a : Letter) (v : L k)
    (hv : Δ k (C k r v)=TensorProduct.map (C k r) (C k r) (Δ k v))
    (hd : Δ k (C k r (dropX k v))=TensorProduct.map (C k r) (C k r) (Δ k (dropX k v))) :
    Δ k (C k r (pre k a v))=TensorProduct.map (C k r) (C k r) (Δ k (pre k a v)) := by
  have hf : (C k r).comp (pre k a)=(pre k a).comp (C k r)+
      (if a=x then r • (pre k uletter).comp ((C k r).comp (dropX k)) else 0) := by
    apply LinearMap.ext
    intro z
    by_cases ha : a=x <;> simp [C_pre,ha]
  rw [Δ_pre, map_add,TensorProduct.map_tmul,C_nil,TensorProduct.map_map,LinearMap.comp_id,hf,C_pre,
    TensorProduct.map_add_left,LinearMap.add_apply]
  by_cases ha : a=x
  · simp only [ha,if_pos,map_add,map_smul,Δ_pre,hv,hd,smul_add,TensorProduct.map_map,
      LinearMap.id_comp,TensorProduct.tmul_add,TensorProduct.tmul_smul,TensorProduct.map_smul_left,LinearMap.smul_apply]
    rw [Δ_dropX,TensorProduct.map_map,LinearMap.comp_id]
    simp only [LinearMap.comp_assoc]
    abel
  · simp only [ha,if_false,add_zero,Δ_pre,hv,TensorProduct.map_map,LinearMap.id_comp,
      TensorProduct.map_zero_left,LinearMap.zero_apply]

theorem coordCoalgebra_word (r : k) (w : List Letter) :
    Δ k (C k r (sgl k w))=TensorProduct.map (C k r) (C k r) (Δ k (sgl k w)) := by
  induction w using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    rw [← pre_sgl k a []]
    apply coordCoalgebra_pre
    · simp
    · simp
  | cons_cons a b w ih ih' =>
    rw [← pre_sgl k a (b::w)]
    apply coordCoalgebra_pre
    · exact ih' b
    · rw [← pre_sgl k b w,dropX_pre]
      by_cases hb : b=x <;> simp [hb,ih]
theorem coordCoalgebra (r : k) :
    (Δ k).comp (C k r)=(TensorProduct.map (C k r) (C k r)).comp (Δ k) := by
  apply word_ext k
  exact coordCoalgebra_word k r

/-- The actual signed tensor coderivation identity for strict multiplication. -/
theorem D_coderivation_word (w : List Letter) :
    Δ k (D k (sgl k w))=
    TensorProduct.map (D k) (idL k) (Δ k (sgl k w))+
    TensorProduct.map (P k) (D k) (Δ k (sgl k w)) := by
  induction w with
  | nil => simp [step,Pstep]
  | cons a w ih =>
    rw [← pre_sgl k a w,D_pre,map_add,Δ_H,map_smul,Δ_pre,Δ_pre]
    have h0 : D k (sgl k [])=0 := by simp [step]
    have p0 : P k (sgl k [])=sgl k [] := by simp [Pstep]
    simp only [map_add,TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.map_map,
      LinearMap.id_comp,LinearMap.comp_id,h0,p0,TensorProduct.zero_tmul,zero_add]
    have hd : (D k).comp (pre k a)=H k a+parity k a • (pre k a).comp (D k) := by
      ext z
      simp [D_pre]
    have hp : (P k).comp (pre k a)=parity k a • (pre k a).comp (P k) := by
      ext z
      simp [P_pre]
    rw [hd,hp,TensorProduct.map_add_left,TensorProduct.map_smul_left,TensorProduct.map_smul_left]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,TensorProduct.map_map]
    rw [ih,map_add,smul_add,D_pre,TensorProduct.tmul_add,TensorProduct.tmul_smul]
    simp only [TensorProduct.map_map,LinearMap.id_comp,smul_add]
    abel

theorem D_coderivation : (Δ k).comp (D k)=
    (TensorProduct.map (D k) (idL k)+TensorProduct.map (P k) (D k)).comp (Δ k) := by
  apply word_ext k
  exact D_coderivation_word k

/-- Genuine strict square-zero operator pulled back by the coordinate isomorphism. -/
def Bpull : L k →ₗ[k] L k := (C k (-1)).comp ((D k).comp (C k 1))
theorem C_inverse_at (v : L k) : C k 1 (C k (-1) v)=v :=
  LinearMap.congr_fun (show (C k 1).comp (C k (-1))=LinearMap.id by rw [C_add,add_neg_cancel,C_zero]) v
theorem Bpull_morphism : (C k 1).comp (Bpull k)=(D k).comp (C k 1) := by
  apply LinearMap.ext
  intro v
  change C k 1 (C k (-1) (D k (C k 1 v)))=D k (C k 1 v)
  exact C_inverse_at k _
theorem Bpull_squared : (Bpull k).comp (Bpull k)=0 := by
  apply LinearMap.ext
  intro v
  change C k (-1) (D k (C k 1 (C k (-1) (D k (C k 1 v)))))=0
  rw [C_inverse_at,show D k (D k (C k 1 v))=0 from LinearMap.congr_fun (D_squared k) _,map_zero]

theorem coordCoalgebra_at (r : k) (v : L k) :
    Δ k (C k r v)=TensorProduct.map (C k r) (C k r) (Δ k v) :=
  LinearMap.congr_fun (coordCoalgebra k r) v
theorem D_coderivation_at (v : L k) :
    Δ k (D k v)=TensorProduct.map (D k) (idL k) (Δ k v)+
      TensorProduct.map (P k) (D k) (Δ k v) := LinearMap.congr_fun (D_coderivation k) v

theorem Bpull_coderivation_at (v : L k) :
    Δ k (Bpull k v)=TensorProduct.map (Bpull k) (idL k) (Δ k v)+
      TensorProduct.map (P k) (Bpull k) (Δ k v) := by
  change Δ k (C k (-1) (D k (C k 1 v)))=_
  rw [coordCoalgebra_at,D_coderivation_at,map_add,coordCoalgebra_at]
  simp only [TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
  have hi : (C k (-1)).comp (C k 1)=idL k := by rw [C_add,neg_add_cancel,C_zero]
  have hp : (C k (-1)).comp ((P k).comp (C k 1))=P k := by
    rw [P_C,← LinearMap.comp_assoc,hi,LinearMap.id_comp]
  rw [show (C k (-1)).comp ((D k).comp (C k 1))=Bpull k from rfl,hi,hp]

theorem Bpull_coderivation : (Δ k).comp (Bpull k)=
    (TensorProduct.map (Bpull k) (idL k)+TensorProduct.map (P k) (Bpull k)).comp (Δ k) := by
  apply LinearMap.ext
  intro v
  exact Bpull_coderivation_at k v

theorem C_two (r : k) (a b : Letter) : C k r (sgl k [a,b])=
    sgl k [a,b]+(if a=x ∧ b=x then r • sgl k [uletter] else 0) := by
  rw [C_sgl,coordStep]
  by_cases ha : a=x <;> by_cases hb : b=x <;> simp [ha,hb,coordStep]
theorem D_one (a : Letter) : D k (sgl k [a])=0 := by simp [step,head]
theorem D_two (a b : Letter) :
    D k (sgl k [a,b])=coeff2 k a b • sgl k [out2 a b] := by simp [step,head]
theorem Bpull_one (a : Letter) : Bpull k (sgl k [a])=0 := by
  change C k (-1) (D k (C k 1 (sgl k [a])))=0
  rw [C_one,D_one,map_zero]
theorem Bpull_two (a b : Letter) :
    Bpull k (sgl k [a,b])=coeff2 k a b • sgl k [out2 a b] := by
  change C k (-1) (D k (C k 1 (sgl k [a,b])))=_
  rw [C_two,map_add,D_two]
  by_cases hxy : a=x ∧ b=x <;> simp [hxy,D_one,step,head]
theorem C_xxy : C k 1 (sgl k [x,x,y])=sgl k [x,x,y]+sgl k [uletter,y] := by
  rw [C_sgl]
  have hne : y≠x := by decide
  simp [coordStep,hne]
theorem D_xxy : D k (sgl k [x,x,y])=0 := by
  simp [step,head,coeff2,x,y,coI]
theorem D_uy : D k (sgl k [uletter,y])= -sgl k [uy] := by
  rw [D_two]
  simp [coeff2,origSign,parity,odd,uletter,y,uy,out2,coI,coJ,mulI,mulJ,oneI,oneJ,oddJ]
theorem Bpull_xxy : Bpull k (sgl k [x,x,y])= -sgl k [uy] := by
  change C k (-1) (D k (C k 1 (sgl k [x,x,y])))=_
  rw [C_xxy,map_add,D_xxy,D_uy,zero_add,map_neg,C_one]


def ε : L k →ₗ[k] k := Finsupp.lapply []
@[simp] theorem eps_nil : ε k (sgl k [])=1 := by simp [ε,sgl]
@[simp] theorem eps_cons (a : Letter) (w : List Letter) : ε k (sgl k (a::w))=0 := by simp [ε,sgl]
theorem eps_pre (a : Letter) (v : L k) : ε k (pre k a v)=0 := by
  have he : (ε k).comp (pre k a)=0 := by
    apply word_ext k
    intro w
    simp
  exact LinearMap.congr_fun he v
theorem eps_H (a : Letter) (v : L k) : ε k (H k a v)=0 := by
  have he : (ε k).comp (H k a)=0 := by
    apply word_ext k
    intro w
    cases w <;> simp [head]
  exact LinearMap.congr_fun he v
theorem eps_D (v : L k) : ε k (D k v)=0 := by
  have he : (ε k).comp (D k)=0 := by
    apply word_ext k
    intro w
    cases w with
    | nil => simp [step]
    | cons a w =>
      rw [← pre_sgl]
      change ε k (D k (pre k a (sgl k w)))=0
      rw [D_pre,map_add,map_smul,eps_H,eps_pre,smul_zero,zero_add]
  exact LinearMap.congr_fun he v
theorem eps_C (r : k) (v : L k) : ε k (C k r v)=ε k v := by
  have he : (ε k).comp (C k r)=ε k := by
    apply word_ext k
    intro w
    cases w with
    | nil => simp
    | cons a w =>
      rw [← pre_sgl]
      simp only [LinearMap.comp_apply,C_pre,map_add,eps_pre]
      by_cases ha : a=x <;> simp [ha,eps_pre]
  exact LinearMap.congr_fun he v
theorem eps_P (v : L k) : ε k (P k v)=ε k v := by
  have he : (ε k).comp (P k)=ε k := by
    apply word_ext k
    intro w
    cases w <;> simp [Pstep]
  exact LinearMap.congr_fun he v

def Positive := LinearMap.ker (ε k)
abbrev LP := ↥(Positive k)
def ip : LP k →ₗ[k] L k := (Positive k).subtype
def cut : L k →ₗ[k] L k := LinearMap.id - (ε k).smulRight (sgl k [])
theorem cut_apply (v : L k) : cut k v=v-ε k v • sgl k [] := rfl
theorem eps_cut (v : L k) : ε k (cut k v)=0 := by rw [cut_apply,map_sub,map_smul,eps_nil]; simp
def pp : L k →ₗ[k] LP k := (cut k).codRestrict (Positive k) (eps_cut k)
theorem pp_ip (v : LP k) : pp k (ip k v)=v := by
  apply Subtype.ext
  change cut k v.val=v.val
  rw [cut_apply,show ε k v.val=0 from v.property,zero_smul,sub_zero]

def Cp (r : k) : LP k →ₗ[k] LP k :=
  ((C k r).comp (ip k)).codRestrict (Positive k) (fun v => by
    change ε k (C k r v.val)=0
    rw [eps_C]; exact v.property)
def Dp : LP k →ₗ[k] LP k :=
  ((D k).comp (ip k)).codRestrict (Positive k) (fun v => eps_D k v.val)
def Pp : LP k →ₗ[k] LP k :=
  ((P k).comp (ip k)).codRestrict (Positive k) (fun v => by
    change ε k (P k v.val)=0
    rw [eps_P]; exact v.property)
def Bp : LP k →ₗ[k] LP k := (Cp k (-1)).comp ((Dp k).comp (Cp k 1))
theorem ip_Cp (r : k) : (ip k).comp (Cp k r)=(C k r).comp (ip k) := rfl
theorem ip_Dp : (ip k).comp (Dp k)=(D k).comp (ip k) := rfl
theorem ip_Pp : (ip k).comp (Pp k)=(P k).comp (ip k) := rfl
theorem ip_Bp : (ip k).comp (Bp k)=(Bpull k).comp (ip k) := rfl

theorem pp_C (r : k) : (pp k).comp (C k r)=(Cp k r).comp (pp k) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change cut k (C k r v)=C k r (cut k v)
  rw [cut_apply,cut_apply,eps_C,map_sub,map_smul,C_nil]
theorem pp_D : (pp k).comp (D k)=(Dp k).comp (pp k) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change cut k (D k v)=D k (cut k v)
  rw [cut_apply,cut_apply,eps_D,map_sub,map_smul]
  simp [step]
theorem pp_P : (pp k).comp (P k)=(Pp k).comp (pp k) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change cut k (P k v)=P k (cut k v)
  rw [cut_apply,cut_apply,eps_P,map_sub,map_smul]
  simp [Pstep]
theorem pp_B : (pp k).comp (Bpull k)=(Bp k).comp (pp k) := by
  apply LinearMap.ext
  intro v
  change pp k (C k (-1) (D k (C k 1 v)))=Cp k (-1) (Dp k (Cp k 1 (pp k v)))
  have hc (r : k) (z : L k) : pp k (C k r z)=Cp k r (pp k z) := LinearMap.congr_fun (pp_C k r) z
  have hd (z : L k) : pp k (D k z)=Dp k (pp k z) := LinearMap.congr_fun (pp_D k) z
  rw [hc,hd,hc]

def posCoord : LP k ≃ₗ[k] LP k :=
  LinearEquiv.ofLinear (Cp k 1) (Cp k (-1))
    (by
      apply LinearMap.ext; intro v; apply Subtype.ext
      change C k 1 (C k (-1) v.val)=v.val
      exact LinearMap.congr_fun (show (C k 1).comp (C k (-1))=LinearMap.id by rw [C_add,add_neg_cancel,C_zero]) _)
    (by
      apply LinearMap.ext; intro v; apply Subtype.ext
      change C k (-1) (C k 1 v.val)=v.val
      exact LinearMap.congr_fun (show (C k (-1)).comp (C k 1)=LinearMap.id by rw [C_add,neg_add_cancel,C_zero]) _)

theorem Dp_squared : (Dp k).comp (Dp k)=0 := by
  apply LinearMap.ext; intro v; apply Subtype.ext
  exact LinearMap.congr_fun (D_squared k) v.val
theorem Bp_squared : (Bp k).comp (Bp k)=0 := by
  apply LinearMap.ext; intro v; apply Subtype.ext
  exact LinearMap.congr_fun (Bpull_squared k) v.val
theorem Bp_morphism : (Cp k 1).comp (Bp k)=(Dp k).comp (Cp k 1) := by
  apply LinearMap.ext; intro v; apply Subtype.ext
  exact LinearMap.congr_fun (Bpull_morphism k) v.val

/-- Reduced deconcatenation on the actual positive-word subspace. -/
def Δp : LP k →ₗ[k] (LP k ⊗[k] LP k) :=
  (TensorProduct.map (pp k) (pp k)).comp ((Δ k).comp (ip k))
theorem Δp_Cp (r : k) (v : LP k) :
    Δp k (Cp k r v)=TensorProduct.map (Cp k r) (Cp k r) (Δp k v) := by
  change TensorProduct.map (pp k) (pp k) (Δ k (C k r v.val))=
    TensorProduct.map (Cp k r) (Cp k r) (TensorProduct.map (pp k) (pp k) (Δ k v.val))
  rw [coordCoalgebra_at,TensorProduct.map_map,pp_C,TensorProduct.map_map]
theorem Δp_Dp (v : LP k) :
    Δp k (Dp k v)=TensorProduct.map (Dp k) (LinearMap.id) (Δp k v)+
      TensorProduct.map (Pp k) (Dp k) (Δp k v) := by
  change TensorProduct.map (pp k) (pp k) (Δ k (D k v.val))=_
  rw [D_coderivation_at,map_add,TensorProduct.map_map,TensorProduct.map_map,pp_D,pp_P,LinearMap.comp_id]
  simp only [Δp,LinearMap.comp_apply,TensorProduct.map_map,LinearMap.id_comp,ip]
  rfl
theorem Δp_Bp (v : LP k) :
    Δp k (Bp k v)=TensorProduct.map (Bp k) (LinearMap.id) (Δp k v)+
      TensorProduct.map (Pp k) (Bp k) (Δp k v) := by
  change TensorProduct.map (pp k) (pp k) (Δ k (Bpull k v.val))=_
  rw [Bpull_coderivation_at,map_add,TensorProduct.map_map,TensorProduct.map_map,pp_B,pp_P,LinearMap.comp_id]
  simp only [Δp,LinearMap.comp_apply,TensorProduct.map_map,LinearMap.id_comp,ip]
  rfl


def wordDeg : List Letter → ℤ
  | [] => 0
  | a::w => degW a+wordDeg w

def homSpace (d : ℤ) : Submodule k (L k) :=
  Submodule.span k {v | ∃ w : List Letter, wordDeg w=d ∧ v=sgl k w}
theorem hom_sgl (w : List Letter) : sgl k w∈homSpace k (wordDeg w) :=
  Submodule.subset_span ⟨w,rfl,rfl⟩

theorem pre_hom (a : Letter) (d : ℤ) (v : L k) (hv : v∈homSpace k d) :
    pre k a v∈homSpace k (degW a+d) := by
  have hle : homSpace k d ≤ (homSpace k (degW a+d)).comap (pre k a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change pre k a (sgl k w)∈homSpace k (degW a+d)
    rw [pre_sgl,← hw]
    exact hom_sgl k (a::w)
  exact hle hv

theorem head_hom (a : Letter) (w : List Letter) :
    head k a w∈homSpace k (degW a+wordDeg w+1) := by
  cases w with
  | nil => exact (homSpace k _).zero_mem
  | cons b w =>
    change coeff2 k a b • sgl k (out2 a b::w)∈_
    by_cases hn : coeff2 k a b=0
    · rw [hn,zero_smul]; exact (homSpace k _).zero_mem
    · apply (homSpace k _).smul_mem
      rw [show degW a+wordDeg (b::w)+1=wordDeg (out2 a b::w) by
        simp only [wordDeg,b2_degree k a b hn]; ring]
      exact hom_sgl k _
theorem D_hom_sgl (w : List Letter) : D k (sgl k w)∈homSpace k (wordDeg w+1) := by
  induction w with
  | nil => simp [step]
  | cons a w ih =>
    rw [D_sgl,step]
    apply (homSpace k _).add_mem (head_hom k a w)
    apply (homSpace k _).smul_mem
    rw [show degW a+wordDeg w+1=degW a+(wordDeg w+1) by ring]
    exact pre_hom k a _ _ (by simpa only [D_sgl] using ih)
theorem D_hom (d : ℤ) (v : L k) (hv : v∈homSpace k d) :
    D k v∈homSpace k (d+1) := by
  have hle : homSpace k d ≤ (homSpace k (d+1)).comap (D k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change D k (sgl k w)∈homSpace k (d+1)
    rw [← hw]
    exact D_hom_sgl k w
  exact hle hv

theorem C_hom_sgl (r : k) (w : List Letter) : C k r (sgl k w)∈homSpace k (wordDeg w) := by
  induction w using List.twoStepInduction with
  | nil => rw [C_nil]; exact hom_sgl k []
  | singleton a => rw [C_one]; exact hom_sgl k [a]
  | cons_cons a b w ih ih' =>
    have htail := ih' b
    rw [← pre_sgl k a (b::w),C_pre]
    apply (homSpace k _).add_mem (pre_hom k a _ _ htail)
    by_cases ha : a=x
    · rw [if_pos ha,← pre_sgl k b w,dropX_pre]
      by_cases hb : b=x
      · rw [if_pos hb]
        apply (homSpace k _).smul_mem
        rw [ha,hb,show degW x+wordDeg (x::w)=degW uletter+wordDeg w by
          simp only [wordDeg,h_degree]; ring]
        exact pre_hom k uletter _ _ ih
      · rw [if_neg hb,map_zero,map_zero,smul_zero]
        exact (homSpace k _).zero_mem
    · rw [if_neg ha]; exact (homSpace k _).zero_mem
theorem C_hom (r : k) (d : ℤ) (v : L k) (hv : v∈homSpace k d) :
    C k r v∈homSpace k d := by
  have hle : homSpace k d ≤ (homSpace k d).comap (C k r) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change C k r (sgl k w)∈homSpace k d
    rw [← hw]
    exact C_hom_sgl k r w
  exact hle hv

/-- The pulled-back operator has the required degree one, not merely parity one. -/
theorem Bpull_hom (d : ℤ) (v : L k) (hv : v∈homSpace k d) :
    Bpull k v∈homSpace k (d+1) :=
  C_hom k (-1) (d+1) _ (D_hom k d _ (C_hom k 1 d v hv))

def prOne : L k →ₗ[k] A k := Finsupp.linearCombination k
  (fun w => match w with | [a] => e k a | _ => 0)
theorem prOne_sgl (w : List Letter) : prOne k (sgl k w)=
    (match w with | [a] => e k a | _ => 0) := by simp [prOne,sgl,Finsupp.linearCombination_single]
@[simp] theorem prOne_one (a : Letter) : prOne k (sgl k [a])=e k a := prOne_sgl k [a]
theorem prOne_pre (a : Letter) (v : L k) : prOne k (pre k a v)=ε k v • e k a := by
  have he : (prOne k).comp (pre k a)=(ε k).smulRight (e k a) := by
    apply word_ext k; intro w
    cases w <;> simp [prOne_sgl]
  exact LinearMap.congr_fun he v

/-- All length-one projections of C are precisely F1=id, F2=h, and F_j=0
for j≥3. This is derived from the actual word operator, not imposed. -/
theorem C_prOne (r : k) (a : Letter) (v : L k) :
    prOne k (C k r (pre k a v))=ε k v • e k a+
      (if a=x then r • (ε k (dropX k v) • e k uletter) else 0) := by
  rw [C_pre,map_add,prOne_pre,eps_C]
  by_cases ha : a=x <;> simp [ha,prOne_pre,eps_C]
theorem C_higher_prOne (r : k) (a b c : Letter) (w : List Letter) :
    prOne k (C k r (sgl k (a::b::c::w)))=0 := by
  rw [← pre_sgl k a,C_prOne,eps_cons,zero_smul,zero_add,← pre_sgl k b,dropX_pre]
  by_cases ha : a=x <;> by_cases hb : b=x <;> simp [ha,hb]
theorem C_two_prOne (a b : Letter) :
    prOne k (C k 1 (sgl k [a,b]))=eval2 k (h k) (e k a) (e k b) := by
  rw [C_two,h_basis,map_add,prOne_sgl]
  by_cases hab : a=x ∧ b=x <;> simp [hab,prOne_sgl]
theorem C_one_prOne (a : Letter) : prOne k (C k 1 (sgl k [a]))=e k a := by rw [C_one,prOne_one]

theorem Bpull_nonzero_ternary :
    prOne k (Bpull k (sgl k [x,x,y]))=
       eval3 k (D2raw k (parityOp k) (b2 k) (h k)) (e k x) (e k x) (e k y) := by
  rw [Bpull_xxy,map_neg,prOne_one,delta_value]
theorem Bpull_nonzero_reading : prOne k (Bpull k (sgl k [x,x,y])) ≠0 := by
  rw [Bpull_nonzero_ternary]; exact delta_nonzero k


/-- The positive word basis model is canonically the genuine nonempty direct
sum of tensor powers, rather than an unrelated free-vector-space surrogate. -/
def actualTensorWord (w : List Letter) : TC k (A k) :=
  if h : 0<w.length then word k ⟨w.length,h⟩ (fun i => e k (w.get i)) else 0
theorem actualTensorWord_ofFn (n : Pos) (p : Fin n.val → Letter) :
    actualTensorWord k (List.ofFn p)=word k n (fun i => e k (p i)) := by
  unfold actualTensorWord
  have hp : 0<(List.ofFn p).length := by simpa using n.property
  rw [dif_pos hp]
  have eq : (⟨(List.ofFn p).length,hp⟩ : Pos)=n := by
    apply Subtype.ext; simp
  apply MathLibrary.HomologicalAlgebra.LeadingArityInvariance.word_congr k eq
  intro i
  congr 1
  rw [List.get_ofFn]
def wordInclusion : L k →ₗ[k] TC k (A k) := Finsupp.linearCombination k (actualTensorWord k)
theorem wordInclusion_sgl (w : List Letter) :
    wordInclusion k (sgl k w)=actualTensorWord k w := by
  simp [wordInclusion,sgl,Finsupp.linearCombination_single]
def tensorToWords : TC k (A k) →ₗ[k] L k :=
  DirectSum.toModule k Pos (L k)
    (fun n => (tensorBasis k n.val).constr k (fun p => sgl k (List.ofFn p)))
theorem tensorToWords_basis (n : Pos) (p : Fin n.val → Letter) :
    tensorToWords k (incl k n (tensorBasis k n.val p))=sgl k (List.ofFn p) := by
  unfold tensorToWords incl
  rw [DirectSum.toModule_lof]
  exact Module.Basis.constr_basis _ _ _ _
theorem tensor_basis_word (n : Pos) (p : Fin n.val → Letter) :
    incl k n (tensorBasis k n.val p)=word k n (fun i => e k (p i)) := by
  simp [tensorBasis,MathLibrary.HomologicalAlgebra.LeadingArityInvariance.word,Basis.piTensorProduct_apply]

theorem inclusion_toWords : (wordInclusion k).comp (tensorToWords k)=LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply (tensorBasis k n.val).ext
  intro p
  change wordInclusion k (tensorToWords k (incl k n (tensorBasis k n.val p)))=incl k n (tensorBasis k n.val p)
  rw [tensorToWords_basis,wordInclusion_sgl,actualTensorWord_ofFn,tensor_basis_word]

theorem toWords_inclusion : (tensorToWords k).comp (wordInclusion k)=cut k := by
  apply word_ext k
  intro w
  rw [LinearMap.comp_apply,wordInclusion_sgl,cut_apply]
  by_cases h : 0<w.length
  · have hw : w≠[] := by intro h0; simp [h0] at h
    unfold actualTensorWord
    rw [dif_pos h,← tensor_basis_word k ⟨w.length,h⟩ (fun i => w.get i),tensorToWords_basis]
    rw [List.ofFn_get]
    cases w with
    | nil => contradiction
    | cons a w => simp
  · have hw : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simp [actualTensorWord]

theorem tensorToWords_positive (v : TC k (A k)) : ε k (tensorToWords k v)=0 := by
  have he : (ε k).comp (tensorToWords k)=0 := by
    apply DirectSum.linearMap_ext
    intro n
    apply (tensorBasis k n.val).ext
    intro p
    change ε k (tensorToWords k (incl k n (tensorBasis k n.val p)))=0
    rw [tensorToWords_basis]
    cases h : List.ofFn p with
    | nil => have hh := congrArg List.length h; simp at hh; omega
    | cons a w => simp
  exact LinearMap.congr_fun he v

def tensorToPos : TC k (A k) →ₗ[k] LP k :=
  (tensorToWords k).codRestrict (Positive k) (tensorToWords_positive k)
def posToTensor : LP k →ₗ[k] TC k (A k) := (wordInclusion k).comp (ip k)
def trueWordEquiv : TC k (A k) ≃ₗ[k] LP k :=
  LinearEquiv.ofLinear (tensorToPos k) (posToTensor k)
    (by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change tensorToWords k (wordInclusion k v.val)=v.val
      rw [show tensorToWords k (wordInclusion k v.val)=cut k v.val from LinearMap.congr_fun (toWords_inclusion k) _]
      rw [cut_apply,show ε k v.val=0 from v.property,zero_smul,sub_zero])
    (by apply LinearMap.ext; intro v; exact LinearMap.congr_fun (inclusion_toWords k) v)


theorem algebraIdentification_x :
    algebraIdentification k (MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.x k 0 ⊗ₜ[k] (1:E k))=e k x := by
  rw [algebraIdentification,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,e_apply]
  change MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.toSq k
      (MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.x k 0) ⊗ₜ[k] (exteriorEquiv k 1)=_
  rw [MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.toSq_x,map_one]
  simp [x,oneJ,MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.eps,
    MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.e,TrivSqZeroExt.inl_one]
theorem algebraIdentification_y :
    algebraIdentification k (MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.x k 1 ⊗ₜ[k] (1:E k))=e k y := by
  rw [algebraIdentification,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,e_apply]
  change MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.toSq k
      (MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.x k 1) ⊗ₜ[k] (exteriorEquiv k 1)=_
  rw [MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.toSq_x,map_one]
  simp [y,oneJ,MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.eps,
    MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.e,TrivSqZeroExt.inl_one]
theorem algebraIdentification_u :
    algebraIdentification k ((1:Q k) ⊗ₜ[k] ExteriorAlgebra.ι k (1:k))=e k uletter := by
  rw [algebraIdentification,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,e_apply,map_one]
  change (1:S k) ⊗ₜ[k] (exteriorToU k (ExteriorAlgebra.ι k 1))=_
  rw [exteriorToU,ExteriorAlgebra.toTrivSqZeroExt_ι]
  simp [uletter,oneI,oddJ,TrivSqZeroExt.inl_one]
theorem algebraIdentification_uy :
    algebraIdentification k (MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.x k 1 ⊗ₜ[k]
      ExteriorAlgebra.ι k (1:k))=e k uy := by
  rw [algebraIdentification,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,e_apply]
  change MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.toSq k
      (MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.x k 1) ⊗ₜ[k] (exteriorToU k (ExteriorAlgebra.ι k 1))=_
  rw [MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.toSq_x,exteriorToU,ExteriorAlgebra.toTrivSqZeroExt_ι]
  simp [uy,oddJ,MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.eps,MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti.e]

/-- This really is deconcatenation at every cut of each finite tensor word. -/
theorem deconcat_cuts (w : List Letter) : Δ k (sgl k w)=
    ∑ j ∈ Finset.range (w.length+1), sgl k (w.take j) ⊗ₜ[k] sgl k (w.drop j) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [← pre_sgl,Δ_pre,ih,map_sum]
    simp only [List.length_cons,Finset.sum_range_succ',List.take_succ_cons,List.drop_succ_cons,
      TensorProduct.map_tmul,pre_sgl,LinearMap.id_apply,List.take_zero,List.drop_zero]
    rw [add_comm]

theorem reduced_deconcat_cuts (w : List Letter) : Δp k (pp k (sgl k w))=
    ∑ j ∈ Finset.range (w.length+1), pp k (sgl k (w.take j)) ⊗ₜ[k] pp k (sgl k (w.drop j)) := by
  cases w with
  | nil =>
    have h0 : pp k (sgl k [])=0 := by
      apply Subtype.ext
      change cut k (sgl k [])=0
      simp [cut_apply]
    simp [h0]
  | cons a w =>
    have he : ip k (pp k (sgl k (a::w)))=sgl k (a::w) := by
      change cut k (sgl k (a::w))=sgl k (a::w)
      simp [cut_apply]
    rw [Δp,LinearMap.comp_apply,LinearMap.comp_apply,he,deconcat_cuts,map_sum]
    simp only [TensorProduct.map_tmul]


theorem parity_sign (a : Letter) : parity k a=(-1:k)^(degW a) := by
  rcases a with ⟨a,b⟩
  rcases b with b|b <;> cases b <;> norm_num [parity,odd,degW,degA,oddJ,Sum.inl_ne_inr]
theorem original_sign (a : Letter) : origSign k a=(-1:k)^(degA a) := by
  rcases a with ⟨a,b⟩
  rcases b with b|b <;> cases b <;> norm_num [origSign,parity,odd,degA,oddJ,Sum.inl_ne_inr]

theorem Pstep_sign (w : List Letter) : Pstep k w=(-1:k)^(wordDeg w) := by
  induction w with
  | nil => simp [wordDeg,Pstep]
  | cons a w ih =>
    rw [Pstep,wordDeg,parity_sign,ih,zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]


theorem D_prOne_two (a b : Letter) :
    prOne k (D k (sgl k [a,b]))=eval2 k (b2 k) (e k a) (e k b) := by
  rw [D_two,map_smul,prOne_one,b2_basis]
theorem D_higher_prOne (a b c : Letter) (w : List Letter) :
    prOne k (D k (sgl k (a::b::c::w)))=0 := by
  rw [← pre_sgl k a,D_pre,map_add,map_smul,prOne_pre,eps_D,zero_smul,smul_zero,add_zero,
    H_sgl]
  change prOne k (coeff2 k a b • sgl k (out2 a b::c::w))=0
  rw [map_smul,prOne_sgl,smul_zero]

theorem Bp_reading :
    prOne k (ip k (Bp k (pp k (sgl k [x,x,y]))))= -e k uy := by
  change prOne k (Bpull k (cut k (sgl k [x,x,y])))=_
  rw [cut_apply,eps_cons,zero_smul,sub_zero,Bpull_xxy,map_neg,prOne_one]

theorem actual_nonzero_minimal_example :
    (Bp k).comp (Bp k)=0 ∧
    (Cp k 1).comp (Bp k)=(Dp k).comp (Cp k 1) ∧
    (∀ v, Δp k (Bp k v)=TensorProduct.map (Bp k) LinearMap.id (Δp k v)+
      TensorProduct.map (Pp k) (Bp k) (Δp k v)) ∧
    prOne k (ip k (Bp k (pp k (sgl k [x,x,y]))))=
      eval3 k (D2raw k (parityOp k) (b2 k) (h k)) (e k x) (e k x) (e k y) ∧
    prOne k (ip k (Bp k (pp k (sgl k [x,x,y]))))≠0 := by
  refine ⟨Bp_squared k,Bp_morphism k,Δp_Bp k,?_,?_⟩
  · rw [Bp_reading,delta_value]
  · rw [Bp_reading,neg_ne_zero]; exact uy_nonzero k

end
end MathLibrary.HomologicalAlgebra.NonzeroTernaryCoordinate
