import MathLibrary.HomologicalAlgebra.LeadingArityInvariance
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! # A concrete ternary operation on a three-generator graded space -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped DirectSum TensorProduct BigOperators
namespace MathLibrary.HomologicalAlgebra.ThreeGeneratorTernaryObstruction
open MathLibrary.HomologicalAlgebra.LeadingArityInvariance (Pos TC Pow word incl)
noncomputable section
universe u
variable (k : Type u) [Field k]

inductive Letter
  | x | y | z
  deriving DecidableEq, Fintype
open Letter
abbrev W := Letter → k
def e := Pi.basisFun k Letter
abbrev L := List Letter →₀ k
def singleton (w : List Letter) : L k := Finsupp.single w 1
def pre (a : Letter) : L k →ₗ[k] L k := Finsupp.lmapDomain k k (List.cons a)
@[simp] theorem prefix_singleton (a : Letter) (w : List Letter) :
    pre k a (singleton k w)=singleton k (a::w) := by
  simp [pre,singleton,Finsupp.mapDomain_single]

def deg : Letter → ℕ
  | x => 0 | y => 1 | z => 2
def parity : Letter → k
  | x => 1 | y => -1 | z => 1
theorem parity_degree (a : Letter) : parity k a=(-1:k)^deg a := by cases a <;> simp [parity,deg]

variable (A B C : k)
def coeff3 : Letter → Letter → Letter → k
  | x,x,x => 1
  | y,x,x => A
  | x,y,x => B
  | x,x,y => C
  | _,_,_ => 0
def out3 : Letter → Letter → Letter → Letter
  | x,x,x => y
  | _,_,_ => z

/-- Actual nonzero output has the source's degree increase one. -/
theorem homogeneous3 (a b c : Letter) (h : coeff3 k A B C a b c≠0) :
    deg (out3 a b c)=deg a+deg b+deg c+1 := by
  cases a <;> cases b <;> cases c <;> simp_all [coeff3,out3,deg]

/-- The degree-one Koszul sign is the exact sign needed for disjoint insertion cancellation. -/
theorem parity_coeff (a b c : Letter) :
    coeff3 k A B C a b c * (parity k (out3 a b c)+parity k a*parity k b*parity k c)=0 := by
  cases a <;> cases b <;> cases c <;> simp [coeff3,out3,parity]

def emit (a b c : Letter) : L k →ₗ[k] L k :=
  coeff3 k A B C a b c • pre k (out3 a b c)

theorem emit_singleton (a b c : Letter) (w : List Letter) :
    emit k A B C a b c (singleton k w) =
      coeff3 k A B C a b c • singleton k (out3 a b c::w) := by
  simp [emit]

def head (a : Letter) : List Letter → L k
  | b::c::t => emit k A B C a b c (singleton k t)
  | _ => 0

def H (a : Letter) : L k →ₗ[k] L k :=
  Finsupp.linearCombination k (head k A B C a)
@[simp] theorem H_singleton (a : Letter) (w : List Letter) :
    H k A B C a (singleton k w)=head k A B C a w := by
  simp [H,singleton,Finsupp.linearCombination_single]

/-- Finite signed insertion on words, taking the first insertion or
passing the first letter with its homogeneous Koszul sign. -/
def step : List Letter → L k
  | [] => 0
  | a::w => head k A B C a w + parity k a • pre k a (step w)

def D : L k →ₗ[k] L k :=
  Finsupp.linearCombination k (step k A B C)

@[simp] theorem D_singleton (w : List Letter) :
    D k A B C (singleton k w)=step k A B C w := by
  simp [D,singleton,Finsupp.linearCombination_single]

theorem D_prefix (a : Letter) (v : L k) :
    D k A B C (pre k a v) =
      H k A B C a v + parity k a • pre k a (D k A B C v) := by
  have eq : (D k A B C).comp (pre k a) =
      H k A B C a + parity k a • ((pre k a).comp (D k A B C)) := by
    apply Finsupp.lhom_ext
    intro w c
    have hw : Finsupp.single w c=c • singleton k w := by
      simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,map_smul]
    congr 1
    simp [step]
  exact LinearMap.congr_fun eq v

theorem H_prefix_prefix (a b c : Letter) (v : L k) :
    H k A B C a (pre k b (pre k c v))=emit k A B C a b c v := by
  have eq : (H k A B C a).comp ((pre k b).comp (pre k c))=emit k A B C a b c := by
    apply Finsupp.lhom_ext
    intro w q
    have hw : Finsupp.single w q=q • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,map_smul]
    congr 1
    simp [head]
  exact LinearMap.congr_fun eq v

/-- Exhaustive 3^5 basis computation: only the all-x five-letter sequence can
contribute to a nested insertion. A following tail is entirely arbitrary. -/
theorem nested_five_basis (a b c d f : Letter) (w : List Letter) :
    coeff3 k A B C a b c • H k A B C (out3 a b c) (singleton k (d::f::w)) +
      parity k a • H k A B C a (H k A B C b (pre k c (singleton k (d::f::w)))) +
      (parity k a*parity k b) • H k A B C a (pre k b (H k A B C c (singleton k (d::f::w)))) =
        if a=x ∧ b=x ∧ c=x ∧ d=x ∧ f=x then (A+B+C) • singleton k (z::w) else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;>
    simp [head,emit,coeff3,out3,parity,map_smul,smul_smul,← add_smul,add_assoc]

/-- The actual three nested insertion positions on the five leading basis letters.
The remaining tail is arbitrary. The proof checks every one of the 3^5 choices. -/
theorem nested_cancellation (h : A+B+C=0) (a b c : Letter) (v : L k) :
    coeff3 k A B C a b c • H k A B C (out3 a b c) v +
      parity k a • H k A B C a (H k A B C b (pre k c v)) +
      (parity k a*parity k b) • H k A B C a (pre k b (H k A B C c v))=0 := by
  have eq :
      coeff3 k A B C a b c • H k A B C (out3 a b c) +
      parity k a • ((H k A B C a).comp ((H k A B C b).comp (pre k c))) +
      (parity k a*parity k b) • ((H k A B C a).comp ((pre k b).comp (H k A B C c)))=0 := by
    apply Finsupp.lhom_ext
    intro w q
    have hw : Finsupp.single w q=q • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul]
    suffices h0 :
        ((coeff3 k A B C a b c • H k A B C (out3 a b c) +
          parity k a • ((H k A B C a).comp ((H k A B C b).comp (pre k c))) +
          (parity k a*parity k b) • ((H k A B C a).comp ((pre k b).comp (H k A B C c)))) : L k →ₗ[k] L k)
          (singleton k w)=0 by rw [h0]; simp
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply]
    cases w with
    | nil => simp [head]
    | cons d tail =>
      cases tail with
      | nil => simp [head,emit,map_smul]
      | cons f tail =>
        rw [nested_five_basis]
        split_ifs <;> simp [h]
  exact LinearMap.congr_fun eq v

/-- Verify that disjoint insertions cancel by the concrete degree parity,
and the nested positions cancel by the exhaustive five-letter computation. -/
theorem local_cancellation (h : A+B+C=0) (a : Letter) (v : L k) :
    D k A B C (H k A B C a v) +
      parity k a • H k A B C a (D k A B C v)=0 := by
  have eq : (D k A B C).comp (H k A B C a) +
      parity k a • ((H k A B C a).comp (D k A B C))=0 := by
    apply Finsupp.lhom_ext
    intro w q
    have hw : Finsupp.single w q=q • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul]
    suffices h0 :
        ((D k A B C).comp (H k A B C a) +
        parity k a • ((H k A B C a).comp (D k A B C))) (singleton k w)=0 by rw [h0]; simp
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply]
    cases w with
    | nil => simp [head,step]
    | cons b w =>
      cases w with
      | nil => simp [head,step]
      | cons c w =>
        let v := singleton k w
        have e1 : singleton k (b::c::w)=pre k b (pre k c v) := by simp [v]
        rw [e1,H_prefix_prefix,D_prefix,D_prefix]
        simp only [map_add,map_smul,emit,LinearMap.smul_apply,smul_add]
        rw [D_prefix]
        simp only [smul_add,smul_smul]
        rw [H_prefix_prefix]
        have e2 := nested_cancellation k A B C h a b c v
        have e3 := parity_coeff k A B C a b c
        -- The two tail terms have opposite total coefficients.
        simp only [emit,LinearMap.smul_apply,smul_smul]
        calc
          _ = (coeff3 k A B C a b c • H k A B C (out3 a b c) v +
              parity k a • H k A B C a (H k A B C b (pre k c v)) +
              (parity k a*parity k b) • H k A B C a (pre k b (H k A B C c v))) +
              (coeff3 k A B C a b c * (parity k (out3 a b c) + parity k a*parity k b*parity k c)) •
                pre k (out3 a b c) (D k A B C v) := by module
          _ = 0 := by rw [e2,e3]; simp
  exact LinearMap.congr_fun eq v

/-- Direct all-word induction, using the concrete nested and disjoint
cancellation and not the general coderivation-square theorem. -/
theorem step_square (h : A+B+C=0) (w : List Letter) :
    D k A B C (step k A B C w)=0 := by
  induction w with
  | nil => simp [step]
  | cons a w ih =>
    rw [step,map_add,map_smul,D_prefix,ih,map_zero,smul_zero,add_zero]
    have hh := local_cancellation k A B C h a (singleton k w)
    simpa using hh

/-- The genuine tensor basis derived from the true basis of k³. -/
def tensorBasis (n : ℕ) :
    Module.Basis (Fin n → Letter) k (Pow k (W k) n) :=
  Basis.piTensorProduct (fun _ => e k)

theorem tensor_basis_word (n : Pos) (p : Fin n.val → Letter) :
    incl k n (tensorBasis k n.val p)=word k n (fun i => e k (p i)) := by
  simp [tensorBasis,LeadingArityInvariance.word,Basis.piTensorProduct_apply]

/-- The actual degree-one trilinear operation, obtained by extension from the stated 27 basis tensors. -/
def b3Lin : Pow k (W k) 3 →ₗ[k] W k :=
  (tensorBasis k 3).constr k (fun p => coeff3 k A B C (p 0) (p 1) (p 2) • e k (out3 (p 0) (p 1) (p 2)))

def b3 : MultilinearMap k (fun _ : Fin 3 => W k) (W k) :=
  PiTensorProduct.lift.symm (b3Lin k A B C)

theorem b3_basis (p : Fin 3 → Letter) :
    b3 k A B C (fun i => e k (p i)) =
      coeff3 k A B C (p 0) (p 1) (p 2) • e k (out3 (p 0) (p 1) (p 2)) := by
  change (b3Lin k A B C) (PiTensorProduct.tprod k (fun i => e k (p i)))=_
  rw [← Basis.piTensorProduct_apply (fun _ : Fin 3 => e k)]
  exact Module.Basis.constr_basis (tensorBasis k 3) k _ p

/-- A genuine pure tensor word in the nonempty direct sum. Empty is an auxiliary
list-recursion zero, excluded from the actual nonempty tensor coalgebra. -/
def tensorWord (w : List Letter) : TC k (W k) :=
  if h : 0<w.length then
    word k ⟨w.length,h⟩ (fun i => e k (w.get i))
  else 0

@[simp] theorem tensorWord_nil : tensorWord k []=0 := by simp [tensorWord]

theorem tensorWord_ofFn (n : Pos) (p : Fin n.val → Letter) :
    tensorWord k (List.ofFn p)=incl k n (tensorBasis k n.val p) := by
  rw [tensor_basis_word]
  unfold tensorWord
  have h : 0<(List.ofFn p).length := by simpa using n.property
  rw [dif_pos h]
  have eq : (⟨(List.ofFn p).length,h⟩ : Pos)=n := by
    apply Subtype.ext; simp
  apply LeadingArityInvariance.word_congr k eq
  intro i
  congr 1
  rw [List.get_ofFn]

def fromList : L k →ₗ[k] TC k (W k) :=
  Finsupp.linearCombination k (tensorWord k)

@[simp] theorem fromList_singleton (w : List Letter) :
    fromList k (singleton k w)=tensorWord k w := by
  simp [fromList,singleton,Finsupp.linearCombination_single]

/-- The signed insertion extension into the true tensor coalgebra, by genuine
tensor bases, for any family of basis-word insertion coefficients. -/
def tensorExt (s : List Letter → L k) : TC k (W k) →ₗ[k] TC k (W k) :=
  DirectSum.toModule k Pos (TC k (W k)) (fun n =>
    (tensorBasis k n.val).constr k (fun p => fromList k (s (List.ofFn p))))

theorem tensorExt_basis (s : List Letter → L k) (n : Pos) (p : Fin n.val → Letter) :
    tensorExt k s (incl k n (tensorBasis k n.val p))=fromList k (s (List.ofFn p)) := by
  simp [tensorExt,LeadingArityInvariance.incl,DirectSum.toModule_lof]

theorem tensorExt_word (s : List Letter → L k) (hs : s []=0) (w : List Letter) :
    tensorExt k s (tensorWord k w)=fromList k (s w) := by
  by_cases h : 0<w.length
  · let n : Pos := ⟨w.length,h⟩
    let p : Fin n.val → Letter := w.get
    have e : List.ofFn p=w := List.ofFn_get w
    rw [← e,tensorWord_ofFn,tensorExt_basis]
  · have e : w=[] := List.length_eq_zero_iff.mp (by omega)
    rw [e,tensorWord_nil,hs,map_zero,map_zero]

def listExt (s : List Letter → L k) : L k →ₗ[k] L k :=
  Finsupp.linearCombination k s

@[simp] theorem listExt_singleton (s : List Letter → L k) (w : List Letter) :
    listExt k s (singleton k w)=s w := by
  simp [listExt,singleton,Finsupp.linearCombination_single]

theorem tensorExt_fromList (s : List Letter → L k) (hs : s []=0) (v : L k) :
    tensorExt k s (fromList k v)=fromList k (listExt k s v) := by
  have eq : (tensorExt k s).comp (fromList k)=(fromList k).comp (listExt k s) := by
    apply Finsupp.lhom_ext
    intro w q
    have hw : Finsupp.single w q=q • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,map_smul]
    congr 1
    simp [tensorExt_word,hs]
  exact LinearMap.congr_fun eq v

def ternaryDifferential : TC k (W k) →ₗ[k] TC k (W k) :=
  tensorExt k (step k A B C)

/-- Sufficient condition: the actual nonempty tensor differential with only the
given ternary coefficient squares to zero on all genuine tensor basis words, and hence all tensors. -/
theorem ternary_square_zero (h : A+B+C=0) :
    (ternaryDifferential k A B C).comp (ternaryDifferential k A B C)=0 := by
  apply DirectSum.linearMap_ext
  intro n
  apply (tensorBasis k n.val).ext
  intro p
  change tensorExt k (step k A B C) (tensorExt k (step k A B C)
      (incl k n (tensorBasis k n.val p)))=0
  rw [tensorExt_basis,tensorExt_fromList k _ rfl]
  change fromList k (D k A B C (step k A B C (List.ofFn p)))=0
  rw [step_square k A B C h,map_zero]

/-- Every true collection of higher arity multilinear maps may be specified.
No assumption about the values or higher corrections is made. -/
abbrev Higher := LeadingArityInvariance.Ops k (W k) (W k)

def higherTerm (f : Higher k) (m : ℕ) (w : List Letter) : L k :=
  if h : m≤w.length then
    ∑ a : Letter,
      f m (fun i => e k (w.get ⟨i.val,lt_of_lt_of_le i.isLt h⟩)) a • singleton k (a::w.drop m)
  else 0

def higherHead (f : Higher k) (w : List Letter) : L k :=
  ∑ m ∈ Finset.range (w.length+1), if 4≤m then higherTerm k f m w else 0

/-- The remaining arbitrary (arity ≥ 4) insertions, enumerated by actual
consecutive first blocks and signed recursion through the pre. -/
def higherStep (f : Higher k) : List Letter → L k
  | [] => 0
  | a::w => higherHead k f (a::w) + parity k a • pre k a (higherStep f w)

def totalStep (f : Higher k) (w : List Letter) : L k :=
  step k A B C w + higherStep k f w

def totalDifferential (f : Higher k) : TC k (W k) →ₗ[k] TC k (W k) :=
  tensorExt k (totalStep k A B C f)

def T (f : Higher k) : L k →ₗ[k] L k := listExt k (totalStep k A B C f)

theorem higherHead_short (f : Higher k) (w : List Letter) (h : w.length<4) :
    higherHead k f w=0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have hm' := Finset.mem_range.mp hm
  rw [if_neg (by omega)]

theorem higherStep_short (f : Higher k) (w : List Letter) (h : w.length<4) :
    higherStep k f w=0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [higherStep]
    rw [higherHead_short k f _ h,ih (by simp at h; omega),map_zero,smul_zero,add_zero]

theorem step_short (w : List Letter) (h : w.length<3) : step k A B C w=0 := by
  cases w with
  | nil => rfl
  | cons a t => cases t with
    | nil => simp [step,head]
    | cons b t => cases t with
      | nil => simp [step,head]
      | cons c t => simp at h; omega

theorem T_short (f : Higher k) (w : List Letter) (h : w.length<3) :
    T k A B C f (singleton k w)=0 := by
  rw [T,listExt_singleton,totalStep,step_short k A B C w h,higherStep_short k f w (by omega),add_zero]

theorem T_emit_higher (f : Higher k) (m : ℕ) (w : List Letter)
    (h : m≤w.length) (hs : w.length-m<2) :
    T k A B C f (higherTerm k f m w)=0 := by
  rw [higherTerm,dif_pos h,map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [map_smul,T_short k A B C f]
  · simp
  · simp; omega

theorem T_pre_emit_higher (f : Higher k) (a : Letter) (m : ℕ) (w : List Letter)
    (h : m≤w.length) (hs : w.length=m) :
    T k A B C f (pre k a (higherTerm k f m w))=0 := by
  rw [higherTerm,dif_pos h,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [map_smul,map_smul,prefix_singleton,T_short k A B C f]
  · simp
  · simp [hs]

theorem higher_on_five_x (f : Higher k) :
    higherStep k f [x,x,x,x,x] =
    higherTerm k f 4 [x,x,x,x,x]+higherTerm k f 5 [x,x,x,x,x] +
      pre k x (higherTerm k f 4 [x,x,x,x]) := by
  simp only [higherStep,parity,one_smul,map_add,map_zero]
  simp [higherHead,Finset.sum_range_succ,add_assoc]

theorem step_five_x :
    step k A B C [x,x,x,x,x] =
      singleton k [y,x,x]+singleton k [x,y,x]+singleton k [x,x,y] := by
  simp [step,head,emit,coeff3,out3,parity,add_assoc]

/-- Higher terms do not contribute on the five-input square: their intermediate outputs
have fewer than three letters and the arbitrary full differential annihilates them. -/
theorem total_square_five (f : Higher k) :
    T k A B C f (totalStep k A B C f [x,x,x,x,x])=
      (A+B+C) • singleton k [z] := by
  rw [totalStep,step_five_x,higher_on_five_x]
  simp only [map_add]
  rw [T_emit_higher k A B C f 4 _ (by decide) (by decide),
      T_emit_higher k A B C f 5 _ (by decide) (by decide),
      T_pre_emit_higher k A B C f x 4 _ (by decide) (by decide)]
  unfold T
  simp [totalStep,step,head,emit,coeff3,out3,parity,higherStep_short,← add_smul]

theorem zword_nonzero : tensorWord k [z]≠0 := by
  intro h
  have hh := congrArg (LeadingArityInvariance.projectOne k) h
  have h1 : tensorWord k [z]=LeadingArityInvariance.wordOne k (e k z) := by
    unfold tensorWord LeadingArityInvariance.wordOne
    rw [dif_pos (by decide)]
    apply LeadingArityInvariance.word_congr k
      (by apply Subtype.ext; rfl)
    intro i
    have hi' : i.val<1 := i.isLt
    have hi : i.val=0 := by omega
    have eq : i=0 := Fin.ext hi
    rw [eq]
    rfl
  rw [h1,LeadingArityInvariance.project_wordOne,map_zero] at hh
  exact (e k).ne_zero z hh

/-- Necessity with truly arbitrary higher multilinear components: the actual
tensor differential square of x⁵ has coefficient A+B+C on the actual length-one z. -/
theorem necessity (f : Higher k)
    (hz : (totalDifferential k A B C f).comp (totalDifferential k A B C f)=0) :
    A+B+C=0 := by
  have e := LinearMap.congr_fun hz (tensorWord k [x,x,x,x,x])
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,totalDifferential] at e
  have hs : totalStep k A B C f []=0 := by simp [totalStep,step,higherStep]
  rw [tensorExt_word k _ hs,tensorExt_fromList k _ hs] at e
  change fromList k (T k A B C f (totalStep k A B C f [x,x,x,x,x]))=0 at e
  rw [total_square_five,map_smul,fromList_singleton,smul_eq_zero] at e
  exact e.resolve_right (zword_nonzero k)

/-- The exact if-and-only-if of the exercise, with all higher components
allowed in the necessary direction and all set to zero in the sufficient direction. -/
theorem extension_iff :
    (∃ f : Higher k, (totalDifferential k A B C f).comp (totalDifferential k A B C f)=0)
      ↔ A+B+C=0 := by
  constructor
  · rintro ⟨f,h⟩
    exact necessity k A B C f h
  · intro h
    let f : Higher k := fun _ => 0
    have hf : ∀ w, higherStep k f w=0 := by
      intro w
      induction w with
      | nil => rfl
      | cons a w ih =>
        have hh : higherHead k f (a::w)=0 := by
          apply Finset.sum_eq_zero
          intro m hm
          simp [f,higherTerm]
        simp [higherStep,hh,ih]
    have e : totalStep k A B C f=step k A B C := by
      funext w
      simp [totalStep,hf]
    refine ⟨f,?_⟩
    unfold totalDifferential
    rw [e]
    exact ternary_square_zero k A B C h

end
end MathLibrary.HomologicalAlgebra.ThreeGeneratorTernaryObstruction
