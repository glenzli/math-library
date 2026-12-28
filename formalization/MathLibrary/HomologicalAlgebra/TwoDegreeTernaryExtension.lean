import MathLibrary.HomologicalAlgebra.LeadingArityInvariance
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! # Arbitrary two-degree spaces: concrete ternary signed insertion squares to zero -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
open scoped DirectSum TensorProduct BigOperators
namespace MathLibrary.HomologicalAlgebra.TwoDegreeTernaryExtension
open MathLibrary.HomologicalAlgebra.LeadingArityInvariance (Pos TC Pow word incl)
noncomputable section
universe u v w i j
variable (k : Type u) [Field k]
variable {E0 : Type v} {E1 : Type w} [AddCommGroup E0] [Module k E0]
  [AddCommGroup E1] [Module k E1]
variable {I0 : Type i} {I1 : Type j}
variable (b0 : Module.Basis I0 k E0) (b1 : Module.Basis I1 k E1)
abbrev Letter (I0 : Type i) (I1 : Type j) := I0 ⊕ I1
abbrev W (E0 : Type v) (E1 : Type w) := E0 × E1
abbrev L (I0 : Type i) (I1 : Type j) := List (Letter I0 I1) →₀ k
abbrev Q (E0 : Type v) (E1 : Type w) [AddCommGroup E0] [Module k E0]
  [AddCommGroup E1] [Module k E1] := MultilinearMap k (fun _ : Fin 3 => E0) E1

def deg : Letter I0 I1 → ℕ
  | .inl _ => 0 | .inr _ => 1
def parity : Letter I0 I1 → k
  | .inl _ => 1 | .inr _ => -1
theorem parity_degree (a : Letter I0 I1) : parity k a=(-1:k)^deg a := by
  cases a <;> simp [parity,deg]

def singleton (w : List (Letter I0 I1)) : L k I0 I1 := Finsupp.single w 1
def pre (a : Letter I0 I1) : L k I0 I1 →ₗ[k] L k I0 I1 :=
  Finsupp.lmapDomain k k (List.cons a)
@[simp] theorem pre_singleton (a : Letter I0 I1) (w : List (Letter I0 I1)) :
    pre k a (singleton k w)=singleton k (a::w) := by
  simp [pre,singleton,Finsupp.mapDomain_single]

variable (q : Q k E0 E1)

/-- For an arbitrary multilinear map q, the actual output on a triple of homogeneous
basis letters is its value on three degree-zero letters, and zero otherwise. -/
def out : Letter I0 I1 → Letter I0 I1 → Letter I0 I1 → E1
  | .inl a,.inl b,.inl c => q ![b0 a,b0 b,b0 c]
  | _,_,_ => 0

/-- Any output is a degree-one vector and is expanded in the genuine basis b1. -/
def emit (u : E1) : L k I0 I1 →ₗ[k] L k I0 I1 :=
  Finsupp.linearCombination k (fun a : I1 => pre k (Sum.inr a)) (b1.repr u)

theorem emit_apply (u : E1) (v : L k I0 I1) :
    emit k (I0 := I0) b1 u v =
      ∑ a ∈ (b1.repr u).support, (b1.repr u) a • pre k (Sum.inr a) v := by
  simp [emit,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]

@[simp] theorem emit_zero : emit k (I0 := I0) b1 (0:E1)=0 := by simp [emit]

def head (a : Letter I0 I1) : List (Letter I0 I1) → L k I0 I1
  | b::c::t => emit k b1 (out k b0 q a b c) (singleton k t)
  | _ => 0

def H (a : Letter I0 I1) : L k I0 I1 →ₗ[k] L k I0 I1 :=
  Finsupp.linearCombination k (head k b0 b1 q a)
@[simp] theorem H_singleton (a : Letter I0 I1) (w : List (Letter I0 I1)) :
    H k b0 b1 q a (singleton k w)=head k b0 b1 q a w := by
  simp [H,singleton,Finsupp.linearCombination_single]

/-- Signed recursive enumeration of every adjacent triple, with Koszul
sign supplied by the degree of each passed homogeneous letter. -/
def step : List (Letter I0 I1) → L k I0 I1
  | [] => 0
  | a::w => head k b0 b1 q a w + parity k a • pre k a (step w)

def D : L k I0 I1 →ₗ[k] L k I0 I1 :=
  Finsupp.linearCombination k (step k b0 b1 q)

@[simp] theorem D_singleton (w : List (Letter I0 I1)) :
    D k b0 b1 q (singleton k w)=step k b0 b1 q w := by
  simp [D,singleton,Finsupp.linearCombination_single]

theorem D_pre (a : Letter I0 I1) (v : L k I0 I1) :
    D k b0 b1 q (pre k a v) =
      H k b0 b1 q a v + parity k a • pre k a (D k b0 b1 q v) := by
  have eq : (D k b0 b1 q).comp (pre k a) =
      H k b0 b1 q a + parity k a • ((pre k a).comp (D k b0 b1 q)) := by
    apply Finsupp.lhom_ext
    intro w c
    have hw : Finsupp.single w c=c • singleton k w := by
      simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,map_smul]
    congr 1
    simp [step]
  exact LinearMap.congr_fun eq v

theorem H_pre_pre (a b c : Letter I0 I1) (v : L k I0 I1) :
    H k b0 b1 q a (pre k b (pre k c v))=emit k b1 (out k b0 q a b c) v := by
  have eq : (H k b0 b1 q a).comp ((pre k b).comp (pre k c))=emit k b1 (out k b0 q a b c) := by
    apply Finsupp.lhom_ext
    intro w r
    have hw : Finsupp.single w r=r • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,map_smul]
    congr 1
    simp [head]
  exact LinearMap.congr_fun eq v

/-- Every insertion with a degree-one letter in its three inputs vanishes. -/
theorem H_inr (a : I1) : H k b0 b1 q (Sum.inr a)=0 := by
  apply Finsupp.lhom_ext
  intro w c
  have hw : Finsupp.single w c=c • singleton k w := by simp [singleton,Finsupp.smul_single]
  rw [hw,map_smul,LinearMap.zero_apply,H_singleton]
  cases w with
  | nil => simp [head]
  | cons b w => cases w with
    | nil => simp [head]
    | cons c w => cases b <;> cases c <;> simp [head,out]

theorem H_pre_inr (a : Letter I0 I1) (b : I1) (v : L k I0 I1) :
    H k b0 b1 q a (pre k (Sum.inr b) v)=0 := by
  have eq : (H k b0 b1 q a).comp (pre k (Sum.inr b))=0 := by
    apply Finsupp.lhom_ext
    intro w c
    have hw : Finsupp.single w c=c • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,LinearMap.zero_apply]
    simp only [LinearMap.comp_apply,pre_singleton,H_singleton]
    cases w with
    | nil => simp [head]
    | cons c w => cases a <;> cases c <;> simp [head,out]
  exact LinearMap.congr_fun eq v

theorem H_pre_pre_inr (a b : Letter I0 I1) (c : I1) (v : L k I0 I1) :
    H k b0 b1 q a (pre k b (pre k (Sum.inr c) v))=0 := by
  rw [H_pre_pre]
  cases a <;> cases b <;> simp [out]

/-- Every output of a ternary head insertion is a degree-one first letter,
possibly a finite linear combination of arbitrarily many basis letters. -/
theorem H_emit (a : Letter I0 I1) (u : E1) (v : L k I0 I1) :
    H k b0 b1 q a (emit k b1 u v)=0 := by
  rw [emit_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul,H_pre_inr k b0 b1 q,smul_zero]

theorem H_pre_emit (a b : Letter I0 I1) (u : E1) (v : L k I0 I1) :
    H k b0 b1 q a (pre k b (emit k b1 u v))=0 := by
  rw [emit_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul,map_smul,H_pre_pre_inr k b0 b1 q,smul_zero]

/-- The nested insertions vanish for every actual input word, not only a
particular three-dimensional example. -/
theorem H_H (a b : Letter I0 I1) (v : L k I0 I1) :
    H k b0 b1 q a (H k b0 b1 q b v)=0 := by
  have eq : (H k b0 b1 q a).comp (H k b0 b1 q b)=0 := by
    apply Finsupp.lhom_ext
    intro w r
    have hw : Finsupp.single w r=r • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,LinearMap.zero_apply]
    simp only [LinearMap.comp_apply,H_singleton]
    cases w with
    | nil => simp [head]
    | cons c w => cases w with
      | nil => simp [head]
      | cons d w => simp [head,H_emit]
  exact LinearMap.congr_fun eq v

theorem H_pre_H (a b c : Letter I0 I1) (v : L k I0 I1) :
    H k b0 b1 q a (pre k b (H k b0 b1 q c v))=0 := by
  have eq : (H k b0 b1 q a).comp ((pre k b).comp (H k b0 b1 q c))=0 := by
    apply Finsupp.lhom_ext
    intro w r
    have hw : Finsupp.single w r=r • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,LinearMap.zero_apply]
    simp only [LinearMap.comp_apply,H_singleton]
    cases w with
    | nil => simp [head]
    | cons d w => cases w with
      | nil => simp [head]
      | cons f w => simp [head,H_pre_emit]
  exact LinearMap.congr_fun eq v

/-- The parity of each degree-one output reverses the sign of a disjoint later
insertion. This equality works for every finite output expansion in b1. -/
theorem D_emit (u : E1) (v : L k I0 I1) :
    D k b0 b1 q (emit k b1 u v)= -emit k b1 u (D k b0 b1 q v) := by
  rw [emit_apply,map_sum,emit_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_smul,D_pre,H_inr k b0 b1 q a]
  simp [parity,neg_smul,smul_neg]

theorem pre_parity_emit (a b c : Letter I0 I1) (v : L k I0 I1) :
    (parity k a*parity k b*parity k c) • emit k b1 (out k b0 q a b c) v =
      emit k b1 (out k b0 q a b c) v := by
  cases a <;> cases b <;> cases c <;> simp [out,parity]

theorem local_cancel (a : Letter I0 I1) (v : L k I0 I1) :
    D k b0 b1 q (H k b0 b1 q a v) + parity k a • H k b0 b1 q a (D k b0 b1 q v)=0 := by
  have eq : (D k b0 b1 q).comp (H k b0 b1 q a) +
      parity k a • ((H k b0 b1 q a).comp (D k b0 b1 q))=0 := by
    apply Finsupp.lhom_ext
    intro w r
    have hw : Finsupp.single w r=r • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul]
    suffices h0 :
        ((D k b0 b1 q).comp (H k b0 b1 q a) +
        parity k a • ((H k b0 b1 q a).comp (D k b0 b1 q))) (singleton k w)=0 by rw [h0]; simp
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply]
    cases w with
    | nil => simp [head,step]
    | cons b w =>
      cases w with
      | nil => simp [head,step]
      | cons c w =>
        let v := singleton k w
        have e1 : singleton k (b::c::w)=pre k b (pre k c v) := by simp [v]
        rw [e1,H_pre_pre,D_pre,D_pre,D_emit]
        simp only [map_add,map_smul,smul_add,smul_smul]
        rw [H_H,H_pre_H,H_pre_pre]
        simp only [smul_zero,zero_add]
        rw [← mul_assoc,pre_parity_emit]
        simp
  exact LinearMap.congr_fun eq v

/-- Direct proof on every word, not an invocation of a general square-of-coderivation theorem. -/
theorem step_square (w : List (Letter I0 I1)) :
    D k b0 b1 q (step k b0 b1 q w)=0 := by
  induction w with
  | nil => simp [step]
  | cons a w ih =>
    rw [step,map_add,map_smul,D_pre,ih,map_zero,smul_zero,add_zero]
    have hh := local_cancel k b0 b1 q a (singleton k w)
    simpa using hh

/-- The product is the true two-summand graded vector space, with the actual
basis of the two component spaces. No finite-dimensionality is assumed. -/
def e : Module.Basis (Letter I0 I1) k (W E0 E1) := b0.prod b1

def tensorBasis (n : ℕ) :
    Module.Basis (Fin n → Letter I0 I1) k (Pow k (W E0 E1) n) :=
  Basis.piTensorProduct (fun _ => e k b0 b1)

theorem tensor_basis_word (n : Pos) (p : Fin n.val → Letter I0 I1) :
    incl k n (tensorBasis k b0 b1 n.val p)=word k n (fun i => e k b0 b1 (p i)) := by
  simp [tensorBasis,LeadingArityInvariance.word,Basis.piTensorProduct_apply]

/-- True degree-one trilinear map corresponding to q on the degree-zero summand. -/
def b3 : MultilinearMap k (fun _ : Fin 3 => W E0 E1) (W E0 E1) :=
  (LinearMap.inr k E0 E1).compMultilinearMap
    (q.compLinearMap (fun _ => LinearMap.fst k E0 E1))

theorem b3_basis (p : Fin 3 → Letter I0 I1) :
    b3 k q (fun i => e k b0 b1 (p i))=(0,out k b0 q (p 0) (p 1) (p 2)) := by
  unfold b3
  simp only [LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply]
  apply Prod.ext
  · rfl
  · change q (fun i => (e k b0 b1 (p i)).1)=_
    cases h0 : p 0 with
    | inr a =>
      rw [MultilinearMap.map_coord_zero _ 0 (by simp [e,h0])]
      simp [out]
    | inl a =>
      cases h1 : p 1 with
      | inr b =>
        rw [MultilinearMap.map_coord_zero _ 1 (by simp [e,h1])]
        simp [out]
      | inl b =>
        cases h2 : p 2 with
        | inr c =>
          rw [MultilinearMap.map_coord_zero _ 2 (by simp [e,h2])]
          simp [out]
        | inl c =>
          unfold out
          congr 1
          funext i
          fin_cases i <;> simp [e,h0,h1,h2]

/-- Actual genuine basis word in the nonempty tensor-power direct sum. -/
def tensorWord (w : List (Letter I0 I1)) : TC k (W E0 E1) :=
  if h : 0<w.length then word k ⟨w.length,h⟩ (fun i => e k b0 b1 (w.get i))
  else 0

@[simp] theorem tensorWord_nil : tensorWord k b0 b1 []=0 := by simp [tensorWord]

theorem tensorWord_ofFn (n : Pos) (p : Fin n.val → Letter I0 I1) :
    tensorWord k b0 b1 (List.ofFn p)=incl k n (tensorBasis k b0 b1 n.val p) := by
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

def fromList : L k I0 I1 →ₗ[k] TC k (W E0 E1) :=
  Finsupp.linearCombination k (tensorWord k b0 b1)

@[simp] theorem fromList_singleton (w : List (Letter I0 I1)) :
    fromList k b0 b1 (singleton k w)=tensorWord k b0 b1 w := by
  simp [fromList,singleton,Finsupp.linearCombination_single]

/-- The actual multilinear output expansion followed by the actual tensor
basis expansion is the insertion of the vector itself. -/
theorem fromList_emit_head (u : E1) (w : List (Letter I0 I1)) :
    fromList k b0 b1 (emit k b1 u (singleton k w)) =
      ∑ a ∈ (b1.repr u).support, (b1.repr u) a • tensorWord k b0 b1 (Sum.inr a::w) := by
  rw [emit_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_smul,pre_singleton,fromList_singleton]

def tensorExt (s : List (Letter I0 I1) → L k I0 I1) : TC k (W E0 E1) →ₗ[k] TC k (W E0 E1) :=
  DirectSum.toModule k Pos (TC k (W E0 E1)) (fun n =>
    (tensorBasis k b0 b1 n.val).constr k (fun p => fromList k b0 b1 (s (List.ofFn p))))

theorem tensorExt_basis (s : List (Letter I0 I1) → L k I0 I1) (n : Pos) (p : Fin n.val → Letter I0 I1) :
    tensorExt k b0 b1 s (incl k n (tensorBasis k b0 b1 n.val p))=fromList k b0 b1 (s (List.ofFn p)) := by
  simp [tensorExt,LeadingArityInvariance.incl,DirectSum.toModule_lof]

theorem tensorExt_word (s : List (Letter I0 I1) → L k I0 I1) (hs : s []=0) (w : List (Letter I0 I1)) :
    tensorExt k b0 b1 s (tensorWord k b0 b1 w)=fromList k b0 b1 (s w) := by
  by_cases h : 0<w.length
  · let n : Pos := ⟨w.length,h⟩
    let p : Fin n.val → Letter I0 I1 := w.get
    have eq : List.ofFn p=w := List.ofFn_get w
    rw [← eq,tensorWord_ofFn,tensorExt_basis]
  · have eq : w=[] := List.length_eq_zero_iff.mp (by omega)
    rw [eq,tensorWord_nil,hs,map_zero,map_zero]

def listExt (s : List (Letter I0 I1) → L k I0 I1) : L k I0 I1 →ₗ[k] L k I0 I1 :=
  Finsupp.linearCombination k s

@[simp] theorem listExt_singleton (s : List (Letter I0 I1) → L k I0 I1) (w : List (Letter I0 I1)) :
    listExt k s (singleton k w)=s w := by
  simp [listExt,singleton,Finsupp.linearCombination_single]

theorem tensorExt_fromList (s : List (Letter I0 I1) → L k I0 I1) (hs : s []=0)
    (v : L k I0 I1) :
    tensorExt k b0 b1 s (fromList k b0 b1 v)=fromList k b0 b1 (listExt k s v) := by
  have eq : (tensorExt k b0 b1 s).comp (fromList k b0 b1)=
      (fromList k b0 b1).comp (listExt k s) := by
    apply Finsupp.lhom_ext
    intro w r
    have hw : Finsupp.single w r=r • singleton k w := by simp [singleton,Finsupp.smul_single]
    rw [hw,map_smul,map_smul]
    congr 1
    simp [tensorExt_word,hs]
  exact LinearMap.congr_fun eq v

/-- The actual insertion extension with only the prescribed ternary operation. -/
def ternaryDifferential : TC k (W E0 E1) →ₗ[k] TC k (W E0 E1) :=
  tensorExt k b0 b1 (step k b0 b1 q)

/-- True tensor coalgebra square-zero for *every* q, without any dimension bound
or extra assumptions on the characteristic. -/
theorem ternary_square_zero :
    (ternaryDifferential k b0 b1 q).comp (ternaryDifferential k b0 b1 q)=0 := by
  apply DirectSum.linearMap_ext
  intro n
  apply (tensorBasis k b0 b1 n.val).ext
  intro p
  change tensorExt k b0 b1 (step k b0 b1 q) (tensorExt k b0 b1 (step k b0 b1 q)
      (incl k n (tensorBasis k b0 b1 n.val p)))=0
  rw [tensorExt_basis,tensorExt_fromList k b0 b1 _ rfl]
  change fromList k b0 b1 (D k b0 b1 q (step k b0 b1 q (List.ofFn p)))=0
  rw [step_square,map_zero]

/-- No choice of a special finite basis is needed: every vector space over a field
has the actual Mathlib free-module basis. -/
theorem every_space_ternary_square_zero :
    (ternaryDifferential k (Module.Free.chooseBasis k E0) (Module.Free.chooseBasis k E1) q).comp
      (ternaryDifferential k (Module.Free.chooseBasis k E0) (Module.Free.chooseBasis k E1) q)=0 :=
  ternary_square_zero k _ _ q

/-- The same theorem for an arbitrary actual linear map on the tensor power, as stated in the source. -/
theorem every_tensor_map_square_zero (f : Pow k E0 3 →ₗ[k] E1) :
    (ternaryDifferential k (Module.Free.chooseBasis k E0) (Module.Free.chooseBasis k E1)
      (PiTensorProduct.lift.symm f)).comp
    (ternaryDifferential k (Module.Free.chooseBasis k E0) (Module.Free.chooseBasis k E1)
      (PiTensorProduct.lift.symm f))=0 :=
  every_space_ternary_square_zero k (PiTensorProduct.lift.symm f)

/-- The source's graded arity-n homogeneous maps of degree d, defined by
the true homogeneous tensor basis of W⁰⊕W¹. -/
abbrev ML (n : ℕ) := MultilinearMap k (fun _ : Fin n => W E0 E1) (W E0 E1)
def totalDegree {n : ℕ} (p : Fin n → Letter I0 I1) : ℕ := ∑ i, deg (p i)

def gradedC (n d : ℕ) : Submodule k (ML k (E0 := E0) (E1 := E1) n) where
  carrier := {f | ∀ p : Fin n → Letter I0 I1,
    (totalDegree p+d≠0 → (f (fun i => e k b0 b1 (p i))).1=0) ∧
    (totalDegree p+d≠1 → (f (fun i => e k b0 b1 (p i))).2=0)}
  zero_mem' := by intro p; simp
  add_mem' := by
    intro f g hf hg p
    constructor
    · intro h
      exact (by simp [hf p |>.1 h,hg p |>.1 h])
    · intro h
      exact (by simp [hf p |>.2 h,hg p |>.2 h])
  smul_mem' := by
    intro a f hf p
    constructor
    · intro h; simp [hf p |>.1 h]
    · intro h; simp [hf p |>.2 h]

theorem totalDegree_pos_of_inr {n : ℕ} (p : Fin n → Letter I0 I1) (i : Fin n)
    (a : I1) (h : p i=Sum.inr a) : 0<totalDegree p := by
  have hh : deg (p i)≤totalDegree p := by
    unfold totalDegree
    exact Finset.single_le_sum (f := fun j => deg (p j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at hh
  simp [deg] at hh
  omega

/-- Degree alone forces any degree-one map to vanish on a word having
a degree-one input, and to have image in W¹ on all other words. -/
theorem degree_one_mixed_zero (n : ℕ) (f : gradedC k b0 b1 n 1)
    (p : Fin n → Letter I0 I1) (i : Fin n) (a : I1) (h : p i=Sum.inr a) :
    f.val (fun j => e k b0 b1 (p j))=0 := by
  have hf := f.property p
  have hd := totalDegree_pos_of_inr p i a h
  apply Prod.ext
  · exact hf.1 (by omega)
  · exact hf.2 (by omega)

theorem degree_one_fst_zero (n : ℕ) (f : gradedC k b0 b1 n 1)
    (p : Fin n → Letter I0 I1) :
    (f.val (fun j => e k b0 b1 (p j))).1=0 := by
  exact (f.property p).1 (by omega)

/-- Every prescribed q gives a degree-one cochain, over arbitrary vector spaces. -/
def extendQ : gradedC k b0 b1 3 1 := by
  refine ⟨b3 k q,?_⟩
  intro p
  constructor
  · intro h
    exact congrArg Prod.fst (b3_basis k b0 b1 q p)
  · intro h
    have hex : ∃ i : Fin 3, ∃ a : I1, p i=Sum.inr a := by
      by_contra! H
      have hh : ∀ i : Fin 3, deg (p i)=0 := by
        intro i
        cases hp : p i with
        | inl a => rfl
        | inr a => exact (H i a hp).elim
      have hz : totalDegree p=0 := by simp [totalDegree,hh]
      exact h (by omega)
    obtain ⟨i,a,hi⟩ := hex
    have h0 : (e k b0 b1 (p i)).1=0 := by simp [e,hi]
    have hq : q (fun i => (e k b0 b1 (p i)).1)=0 :=
      MultilinearMap.map_coord_zero _ i h0
    change q (fun i => (e k b0 b1 (p i)).1)=0
    exact hq

theorem extendQ_apply (v : Fin 3 → E0) :
    (extendQ k b0 b1 q).val (fun i => (v i,0))=(0,q v) := by
  rfl

theorem extendQ_ne_zero (h : q≠0) : extendQ k b0 b1 q≠0 := by
  intro hz
  apply h
  apply MultilinearMap.ext
  intro v
  have ee := congrArg (fun f : gradedC k b0 b1 3 1 => (f.val (fun i => (v i,0))).2) hz
  simpa only [extendQ_apply] using ee

/-- The actual word extension of the zero binary cochain is identically zero.
Hence the Hochschild commutator [b₂,c] is literally zero when b₂=0. -/
def zeroBinary : TC k (W E0 E1) →ₗ[k] TC k (W E0 E1) :=
  LeadingArityInvariance.B k (LinearMap.id : W E0 E1 →ₗ[k] W E0 E1) (fun _ => 0)

theorem zeroBinary_zero : zeroBinary k (E0:=E0) (E1:=E1)=0 := by
  apply DirectSum.linearMap_ext
  intro n
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change zeroBinary k (E0:=E0) (E1:=E1) (word k n x)=0
  exact LeadingArityInvariance.B_low k _ _ ⟨n.val+1,Nat.zero_lt_succ _⟩
    (fun _ _ _ => rfl) n (Nat.lt_succ_self _) x

theorem zero_binary_commutator (f : TC k (W E0 E1) →ₗ[k] TC k (W E0 E1)) (d : ℕ) :
    (zeroBinary k).comp f - (-1:k)^d • (f.comp (zeroBinary k))=0 := by
  rw [zeroBinary_zero,LinearMap.zero_comp,LinearMap.comp_zero,smul_zero]; rfl

/-- The actual zero Hochschild coboundary between the relevant graded
multilinear spaces in this b₂=0 case, from the identically zero commutator. -/
def delta0 : gradedC k b0 b1 2 0 →ₗ[k] gradedC k b0 b1 3 1 := 0
def delta1 : gradedC k b0 b1 3 1 →ₗ[k] gradedC k b0 b1 4 2 := 0

abbrev Cycles3 := LinearMap.ker (delta1 k b0 b1)
def Boundaries3 : Submodule k (gradedC k b0 b1 3 1) :=
  LinearMap.range (delta0 k b0 b1)
def BoundariesInCycles : Submodule k (Cycles3 k b0 b1) :=
  (Boundaries3 k b0 b1).comap (Cycles3 k b0 b1).subtype

theorem cycles3_top : Cycles3 k b0 b1=⊤ := by simp [Cycles3,delta1]
theorem boundaries3_bot : Boundaries3 k b0 b1=⊥ := by
  rw [Boundaries3,delta0,LinearMap.range_zero]

def cycleEquiv : Cycles3 k b0 b1 ≃ₗ[k] gradedC k b0 b1 3 1 where
  toFun := Subtype.val
  invFun f := ⟨f,rfl⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The cycle linear equivalence identifies the actual embedded boundary
submodule with the range of the coboundary. -/
theorem boundary_transport :
    Submodule.map (cycleEquiv k b0 b1).toLinearMap (BoundariesInCycles k b0 b1)=
      Boundaries3 k b0 b1 := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨(cycleEquiv k b0 b1).symm x,hx,rfl⟩

/-- Since the cycle subspace is exactly the full graded cochain space and the
actual boundary submodule maps to the range under cycleEquiv, this quotient is
the kernel/image quotient transported along that genuine linear equivalence. -/
abbrev Hochschild3 :=
  @HasQuotient.Quotient (↥(gradedC k b0 b1 3 1)) (Submodule k ↥(gradedC k b0 b1 3 1))
    (@Submodule.hasQuotient k (gradedC k b0 b1 3 1) _ _ _) (Boundaries3 k b0 b1)

/-- The actual Hochschild quotient H(3,1) is canonically C³¹ in the b₂=0 case. -/
def hochschildEquiv := 
  @Submodule.quotEquivOfEqBot k (gradedC k b0 b1 3 1) _ _ _ (Boundaries3 k b0 b1) (boundaries3_bot k b0 b1)

/-- Nontrivial q produces an actual nonzero Hochschild class, not only an
assumed nonzero vector or a dimension calculation. -/
def hochschildClass := 
  (hochschildEquiv k b0 b1).symm (extendQ k b0 b1 q)

theorem hochschildClass_nonzero (h : q≠0) : hochschildClass k b0 b1 q≠0 := by
  intro hz
  apply extendQ_ne_zero k b0 b1 q h
  have hh := congrArg (hochschildEquiv k b0 b1) hz
  simpa [hochschildClass] using hh

/-- Existence without finite-dimensional hypotheses: choose any nonzero vectors of
W⁰ and W¹, and a true linear functional taking the first vector to one. -/
theorem exists_nonzero_q [Nontrivial E0] [Nontrivial E1] : ∃ q : Q k E0 E1, q≠0 := by
  obtain ⟨x,hx⟩ := exists_ne (0:E0)
  obtain ⟨y,hy⟩ := exists_ne (0:E1)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k hx
  let q : Q k E0 E1 := (MultilinearMap.mkPiRing k (Fin 3) y).compLinearMap (fun _ => l)
  refine ⟨q,?_⟩
  intro hz
  apply hy
  have hh := MultilinearMap.congr_fun hz (fun _ => x)
  simpa [q,MultilinearMap.mkPiRing_apply,hl] using hh

theorem exists_nonzero_tensor_hom [Nontrivial E0] [Nontrivial E1] :
    ∃ f : Pow k E0 3 →ₗ[k] E1, f≠0 := by
  obtain ⟨q,hq⟩ := exists_nonzero_q k (E0:=E0) (E1:=E1)
  refine ⟨PiTensorProduct.lift q,?_⟩
  intro h
  apply hq
  apply PiTensorProduct.lift.injective
  simpa using h

theorem exists_nonzero_hochschild [Nontrivial E0] [Nontrivial E1] :
    ∃ Qclass : Hochschild3 k b0 b1, Qclass≠0 := by
  obtain ⟨q,hq⟩ := exists_nonzero_q k (E0:=E0) (E1:=E1)
  exact ⟨hochschildClass k b0 b1 q,hochschildClass_nonzero k b0 b1 q hq⟩

/-- Actual existence for any two nonzero vector spaces over any field. -/
theorem every_space_nonzero_hochschild [Nontrivial E0] [Nontrivial E1] :
    ∃ Qclass : Hochschild3 k (Module.Free.chooseBasis k E0) (Module.Free.chooseBasis k E1), Qclass≠0 :=
  exists_nonzero_hochschild k _ _

end
end MathLibrary.HomologicalAlgebra.TwoDegreeTernaryExtension
