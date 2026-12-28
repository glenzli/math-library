import MathLibrary.HomologicalAlgebra.AlternatingWordMixedOrbit

/-! Actual normalized mixed homology of the two homogeneous blocks x³
and x⁴ of the free algebra on one generator, in characteristic three. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.SingleLetterCharThreeMixed
open MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher
open MathLibrary.HomologicalAlgebra.LengthFourMixedOrbits
open Module

def weight : Bool→ℕ | false=>3 | true=>4
abbrev half : Bool→ℕ | false=>4 | true=>8
abbrev I (w : Bool) := Fin (half w)
def cutShape : (w : Bool) → Bool → I w → List ℕ
  | false,false,i=> ![[3],[0,1,2],[0,2,1],[1,1,1]] i
  | false,true,i=> ![[0,3],[1,2],[2,1],[0,1,1,1]] i
  | true,false,i=> ![[4],[0,1,3],[0,2,2],[1,1,2],[0,3,1],[1,2,1],[2,1,1],[0,1,1,1,1]] i
  | true,true,i=> ![[0,4],[1,3],[2,2],[3,1],[0,1,1,2],[0,1,2,1],[0,2,1,1],[1,1,1,1]] i
def barDeg (w p : Bool) (i : I w) := (cutShape w p i).tail.length
theorem cutShape_inj (w p : Bool) : Function.Injective (cutShape w p) := by cases w <;> cases p <;> decide
theorem cutShape_parity (w p : Bool) (i : I w) :
    barDeg w p i%2=if p then 1 else 0 := by cases w <;> cases p <;> decide +revert
theorem cutShape_legal (w p : Bool) (i : I w) :
    (cutShape w p i).sum=weight w ∧ cutShape w p i≠[] ∧
      ∀ a∈(cutShape w p i).tail,0<a := by cases w <;> cases p <;> decide +revert

def word (n : ℕ) : List Unit := List.replicate n ()
theorem word_unique (u : List Unit) : u=word u.length := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    cases a
    change ()::t=()::word t.length
    rw [← ih]

def chain (w p : Bool) (i : I w) : ChainIndex Unit :=
  let s:=cutShape w p i
  (word s.head!,s.tail.filterMap (fun n=>if h:n>0 then some ⟨word n,by
    intro he
    have H := congrArg List.length he
    simp [word] at H
    omega⟩ else none))
def chainShape (c : ChainIndex Unit) : List ℕ := c.1.length::c.2.map (fun z=>z.val.length)
def chainWeight (c : ChainIndex Unit) : ℕ := c.1.length+(c.2.map (fun z=>z.val.length)).sum
theorem chainShape_exact (w p : Bool) (i : I w) :
    chainShape (chain w p i)=cutShape w p i := by cases w <;> cases p <;> decide +revert
theorem chain_degree (w p : Bool) (i : I w) :
    (chain w p i).2.length=barDeg w p i := by cases w <;> cases p <;> decide +revert
theorem chain_weight (w p : Bool) (i : I w) : chainWeight (chain w p i)=weight w := by cases w <;> cases p <;> decide +revert
theorem chain_inj (w p : Bool) : Function.Injective (chain w p) := by
  intro i j h
  apply cutShape_inj w p
  rw [← chainShape_exact,← chainShape_exact,h]
theorem chainShape_inj : Function.Injective chainShape := by
  intro a b hab
  rcases a with ⟨u,ws⟩
  rcases b with ⟨v,zs⟩
  have h := List.cons.inj hab
  refine Prod.ext ?_ ?_
  · rw [word_unique u,word_unique v,h.1]
  · apply (List.map_injective_iff (f:=fun z : NEWord Unit=>z.val.length)).mpr ?_ h.2
    intro x y hxy
    apply Subtype.ext
    change x.val.length=y.val.length at hxy
    rw [word_unique x.val,word_unique y.val,hxy]
theorem shape3_surj (n : ℕ) (l : List ℕ) (hs : n+l.sum=3)
    (hl : ∀ a∈l,0<a) : ∃ (p:Bool) (i:I false), cutShape false p i=n::l := by
  have hlen : l.length≤l.sum := List.length_le_sum_of_one_le _ (fun a ha=>by have := hl a ha; omega)
  rcases l with _|⟨a,l⟩
  · simp at hs; subst n; exact ⟨false,0,rfl⟩
  have ha : 0<a := hl a (by simp)
  rcases l with _|⟨b,l⟩
  · simp at hs
    have hcases : (n=0 ∧ a=3) ∨ (n=1 ∧ a=2) ∨ (n=2 ∧ a=1) := by omega
    rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨true,0,rfl⟩
    · exact ⟨true,1,rfl⟩
    · exact ⟨true,2,rfl⟩
  have hb : 0<b := hl b (by simp)
  rcases l with _|⟨c,l⟩
  · simp at hs
    have hcases : (n=0 ∧ a=1 ∧ b=2) ∨ (n=0 ∧ a=2 ∧ b=1) ∨ (n=1 ∧ a=1 ∧ b=1) := by omega
    rcases hcases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨false,1,rfl⟩
    · exact ⟨false,2,rfl⟩
    · exact ⟨false,3,rfl⟩
  have hc : 0<c := hl c (by simp)
  rcases l with _|⟨d,l⟩
  · simp at hs
    have hc' : n=0 ∧ a=1 ∧ b=1 ∧ c=1 := by omega
    rcases hc' with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨true,3,rfl⟩
  have hd : 0<d := hl d (by simp)
  simp at hs
  omega

theorem shape4_surj (n : ℕ) (l : List ℕ) (hs : n+l.sum=4)
    (hl : ∀ a∈l,0<a) : ∃ (p:Bool) (i:I true), cutShape true p i=n::l := by
  obtain ⟨j,hj⟩ := shape_surj n l hs hl
  have H : ∀ j : Fin 16, ∃ (p:Bool) (i:I true), cutShape true p i=shape j := by decide
  obtain ⟨p,i,hi⟩ := H j
  exact ⟨p,i,hi.trans hj⟩
/-- Every true normalized length-three/four tensor-bar index is one of
these cuts; no independent basis vector is omitted. -/
theorem chain_exhaustive (w p : Bool) (c : ChainIndex Unit) (hc : chainWeight c=weight w)
    (hp : c.2.length%2=if p then 1 else 0) : ∃ i:I w, chain w p i=c := by
  have hs (a : ℕ) (ha : a∈c.2.map (fun z=>z.val.length)) : 0<a := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact List.length_pos_iff_ne_nil.mpr v.property
  have H : ∃ (p':Bool) (i:I w), cutShape w p' i=chainShape c := by
    cases w
    · exact shape3_surj _ _ hc hs
    · exact shape4_surj _ _ hc hs
  obtain ⟨p',i,hi⟩ := H
  have he : chain w p' i=c := chainShape_inj (by rw [chainShape_exact,hi])
  have hh := cutShape_parity w p' i
  rw [← chain_degree,he,hp] at hh
  have hpp : p'=p := by cases p' <;> cases p <;> simp_all
  subst p'
  exact ⟨i,he⟩

/-- Normalized Connes rotations on actual one-generator bar words. The
outer empty word contributes zero, as every rotated tensor has an internal unit. -/
def connesFaces (c : ChainIndex Unit) : List (ChainIndex Unit) :=
  if h:c.1≠[] then
    let ws := (⟨c.1,h⟩ : NEWord Unit)::c.2
    (List.range ws.length).map (fun i=>([],ws.rotate i))
  else []
def altCoeff (q : ChainIndex Unit) : List (ChainIndex Unit) → ℤ
  | [] => 0
  | a::as => (if a=q then 1 else 0)-altCoeff q as
def unsignedCoeff (q : ChainIndex Unit) (fs : List (ChainIndex Unit)) : ℤ :=
  fs.countP (fun a=>decide (a=q))
def bCoeff (c q : ChainIndex Unit) : ℤ := altCoeff q (faces Unit c.1 c.2)
def BCoeff (c q : ChainIndex Unit) : ℤ :=
  if c.2.length%2=0 then unsignedCoeff q (connesFaces c) else altCoeff q (connesFaces c)
def dCoeff (c q : ChainIndex Unit) : ℤ := bCoeff c q+BCoeff c q
def primeMatrix (w p : Bool) : Matrix (I w) (I w) (ZMod 3) :=
  fun i j=>(dCoeff (chain w p j) (chain w (!p) i):ℤ)
theorem b_faces_inside (w p : Bool) (j : I w) :
    (faces Unit (chain w p j).1 (chain w p j).2).all
      (fun q=>decide (∃ i:I w, chain w (!p) i=q))=true := by cases w <;> cases p <;> decide +revert
theorem B_faces_inside (w p : Bool) (j : I w) :
    (connesFaces (chain w p j)).all
      (fun q=>decide (∃ i:I w, chain w (!p) i=q))=true := by cases w <;> cases p <;> decide +revert
theorem altCoeff_zero (q : ChainIndex Unit) (fs : List (ChainIndex Unit)) (h:q∉fs) :
    altCoeff q fs=0 := by
  induction fs with
  | nil=>rfl
  | cons a as ih=>
    have ha : a≠q := fun he=>h (by simp [he])
    have hb : q∉as := fun he=>h (by simp [he])
    simp [altCoeff,ha,ih hb]
theorem unsignedCoeff_zero (q : ChainIndex Unit) (fs : List (ChainIndex Unit)) (h:q∉fs) :
    unsignedCoeff q fs=0 := by
  unfold unsignedCoeff
  have hz : fs.countP (fun a=>decide (a=q))=0 := by
    apply List.countP_eq_zero.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    intro he
    exact h (he ▸ ha)
  rw [hz]; rfl
theorem dCoeff_outside (w p : Bool) (j : I w) (q : ChainIndex Unit)
    (h:¬∃ i:I w, chain w (!p) i=q) : dCoeff (chain w p j) q=0 := by
  have hb : q∉faces Unit (chain w p j).1 (chain w p j).2 := by
    intro hq
    exact h (of_decide_eq_true (List.all_eq_true.mp (b_faces_inside w p j) q hq))
  have hB : q∉connesFaces (chain w p j) := by
    intro hq
    exact h (of_decide_eq_true (List.all_eq_true.mp (B_faces_inside w p j) q hq))
  simp [dCoeff,bCoeff,BCoeff,altCoeff_zero _ _ hb,altCoeff_zero _ _ hB,unsignedCoeff_zero _ _ hB]

noncomputable section
variable (k : Type*) [Field k] [CharP k 3]
def scalarHom3 : ZMod 3 →+* k := ZMod.castHom (dvd_refl 3) k
def matrixD (w p : Bool) : Matrix (I w) (I w) k := (primeMatrix w p).map (scalarHom3 k)
theorem coeff_symbol (c q : ChainIndex Unit) :
    symbol k Unit c.1 c.2 q=(if c=q then 1 else 0) := by
  rcases c with ⟨a,ws⟩; simp [symbol,Finsupp.single_apply,eq_comm]
theorem alternating_coeff (fs : List (ChainIndex Unit)) (q : ChainIndex Unit) :
    alternating_sum k Unit fs q=(altCoeff q fs:k) := by
  induction fs with
  | nil=>simp [alternating_sum,altCoeff]
  | cons a as ih=>
    change symbol k Unit a.1 a.2 q-alternating_sum k Unit as q=_
    rw [coeff_symbol,ih,altCoeff,Int.cast_sub]
    split <;> simp [*]
theorem unsigned_coeff (fs : List (ChainIndex Unit)) (q : ChainIndex Unit) :
    ((fs.map (fun a=>symbol k Unit a.1 a.2)).sum : WordChain k Unit) q=(unsignedCoeff q fs:k) := by
  induction fs with
  | nil=>simp [unsignedCoeff]
  | cons a as ih=>
    change symbol k Unit a.1 a.2 q+((as.map (fun a=>symbol k Unit a.1 a.2)).sum : WordChain k Unit) q=_
    rw [coeff_symbol,ih]
    unfold unsignedCoeff
    rw [List.countP_cons]
    by_cases h:a=q <;> simp [h,add_comm]

def signedConnes : WordChain k Unit →ₗ[k] WordChain k Unit :=
  Finsupp.linearCombination k (fun c=>
    if c.2.length%2=0 then ((connesFaces c).map (fun q=>symbol k Unit q.1 q.2)).sum
    else alternating_sum k Unit (connesFaces c))
theorem Connes_symbol (c : ChainIndex Unit) :
    signedConnes k (symbol k Unit c.1 c.2) =
      if c.2.length%2=0 then ((connesFaces c).map (fun q=>symbol k Unit q.1 q.2)).sum
      else alternating_sum k Unit (connesFaces c) := by
  rcases c with ⟨a,ws⟩
  simp [signedConnes,symbol,Finsupp.linearCombination_single]
theorem Connes_coeff (c q : ChainIndex Unit) :
    signedConnes k (symbol k Unit c.1 c.2) q=(BCoeff c q:k) := by
  rw [Connes_symbol,BCoeff]
  split <;> simp [*,unsigned_coeff,alternating_coeff]
def trueD : WordChain k Unit →ₗ[k] WordChain k Unit := boundary k Unit+signedConnes k
theorem trueD_coeff (c q : ChainIndex Unit) :
    trueD k (symbol k Unit c.1 c.2) q=(dCoeff c q:k) := by
  change boundary k Unit (symbol k Unit c.1 c.2) q+
    signedConnes k (symbol k Unit c.1 c.2) q=_
  rw [boundary_alternating_faces,alternating_coeff,Connes_coeff,dCoeff,bCoeff,Int.cast_add]

def read (w p : Bool) : WordChain k Unit →ₗ[k] (I w→k) where
  toFun v i := v (chain w p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def embed (w p : Bool) : (I w→k) →ₗ[k] WordChain k Unit :=
  (Pi.basisFun k (I w)).constr k (fun i=>symbol k Unit (chain w p i).1 (chain w p i).2)
theorem embed_basis (w p : Bool) (i : I w) :
    embed k w p ((Pi.basisFun k (I w)) i)=symbol k Unit (chain w p i).1 (chain w p i).2 := by
  simp [embed]
theorem read_embed (w p : Bool) : (read k w p).comp (embed k w p)=LinearMap.id := by
  apply (Pi.basisFun k (I w)).ext
  intro i
  rw [LinearMap.comp_apply,embed_basis]
  funext j
  change symbol k Unit (chain w p i).1 (chain w p i).2 (chain w p j)=_
  rw [coeff_symbol]
  simp [Pi.basisFun_apply,Pi.single_apply,(chain_inj w p).eq_iff,eq_comm]

theorem matrix_actual_read (w p : Bool) :
    (read k w (!p)).comp ((trueD k).comp (embed k w p))=(matrixD k w p).mulVecLin := by
  apply (Pi.basisFun k (I w)).ext
  intro j
  funext i
  change trueD k (embed k w p ((Pi.basisFun k (I w)) j)) (chain w (!p) i)=_
  rw [embed_basis,trueD_coeff]
  simp [matrixD,primeMatrix,Matrix.mulVec,dotProduct,Pi.basisFun_apply,Pi.single_apply,map_intCast]

theorem embed_outside (w p : Bool) (v:I w→k) (q:ChainIndex Unit)
    (h:¬∃ i:I w,chain w p i=q) : embed k w p v q=0 := by
  have hx : (Finsupp.lapply q).comp (embed k w p)=0 := by
    apply (Pi.basisFun k (I w)).ext
    intro i
    rw [LinearMap.comp_apply,embed_basis]
    change symbol k Unit (chain w p i).1 (chain w p i).2 q=0
    have he : chain w p i≠q := fun he=>h ⟨i,he⟩
    simp [coeff_symbol,he]
  exact LinearMap.congr_fun hx v
theorem actual_transport (w p : Bool) :
    (trueD k).comp (embed k w p)=(embed k w (!p)).comp (matrixD k w p).mulVecLin := by
  apply (Pi.basisFun k (I w)).ext
  intro j
  ext q
  by_cases h : ∃ i:I w,chain w (!p) i=q
  · obtain ⟨i,rfl⟩:=h
    have h1:=congrFun (LinearMap.congr_fun (matrix_actual_read k w p) ((Pi.basisFun k (I w)) j)) i
    have h2:=congrFun (LinearMap.congr_fun (read_embed k w (!p))
      ((matrixD k w p).mulVecLin ((Pi.basisFun k (I w)) j))) i
    exact h1.trans h2.symm
  · rw [LinearMap.comp_apply,embed_basis,trueD_coeff,dCoeff_outside w p j q h,Int.cast_zero]
    symm
    exact embed_outside k w (!p) _ q h

def actualSpace (w p : Bool) : Submodule k (WordChain k Unit) :=
  Finsupp.supported k k (Set.range (chain w p))
def actualEquiv (w p : Bool) : (I w→k) ≃ₗ[k] actualSpace k w p := by
  let e : (I w→k) →ₗ[k] actualSpace k w p :=
    (embed k w p).codRestrict (actualSpace k w p) (fun v=>by
      rw [actualSpace,Finsupp.mem_supported]
      intro q hq
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hq) (embed_outside k w p v q hn))
  apply LinearEquiv.ofBijective e
  constructor
  · intro a b hab
    have H:=congrArg (read k w p) (congrArg Subtype.val hab)
    change read k w p (embed k w p a)=read k w p (embed k w p b) at H
    simpa only [← LinearMap.comp_apply,read_embed,LinearMap.id_apply] using H
  · intro v
    refine ⟨read k w p v.val,?_⟩
    apply Subtype.ext
    ext q
    change embed k w p (read k w p v.val) q=v.val q
    by_cases h:∃ i:I w,chain w p i=q
    · obtain ⟨i,rfl⟩:=h
      exact congrFun (LinearMap.congr_fun (read_embed k w p) (read k w p v.val)) i
    · rw [embed_outside k w p _ q h]
      have hv : (↑v.val.support : Set (ChainIndex Unit)) ⊆ Set.range (chain w p) := by
        have H:=v.property
        change v.val∈Finsupp.supported k k (Set.range (chain w p)) at H
        rw [Finsupp.mem_supported] at H
        exact H
      exact (Finsupp.notMem_support_iff.mp (fun hq=>h (hv hq))).symm

abbrev Free := FreeAlgebra k Unit
def freeBasis : Basis (List Unit) k (Free k) :=
  MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution.algebra_word_basis k Unit
theorem real_unit : freeBasis k []=1 := by
  have h : LinearMap.mulLeft k (freeBasis k [])=LinearMap.id := by
    apply (freeBasis k).ext
    intro w
    change freeBasis k [] * freeBasis k w=freeBasis k w
    exact MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution.algebra_word_basis_mul k Unit [] w
  simpa using LinearMap.congr_fun h (1:Free k)
def tensorBasis (n : ℕ) : Basis (GradeIndex Unit n) k (BarTensor k (Free k) n) :=
  bar_tensor_basis k Unit (Free k) (freeBasis k) (real_unit k) n
def tensorEquiv (n : ℕ) : BarTensor k (Free k) n ≃ₗ[k] grade k Unit n :=
  bar_tensor_equiv k Unit (Free k) (freeBasis k) (real_unit k) n
theorem tensorBasis_word (n : ℕ) (c : GradeIndex Unit n) :
    (tensorEquiv k n (tensorBasis k n c)).val=symbol k Unit c.val.1 c.val.2 := by
  rw [tensorBasis,tensorEquiv,bar_tensor_equiv_basis,grade_basis_symbol]

theorem connes_degree (c q : ChainIndex Unit) (hq:q∈connesFaces c) :
    q.2.length=c.2.length+1 := by
  unfold connesFaces at hq
  split at hq
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    simp
  · simp at hq
theorem Connes_grade (n : ℕ) {v : WordChain k Unit} (hv:v∈grade k Unit n) :
    signedConnes k v∈grade k Unit (n+1) := by
  apply grade_map_of_symbols k Unit (signedConnes k) n (n+1) _ hv
  intro u ws hn
  rw [show signedConnes k (symbol k Unit u ws)=_ from Connes_symbol k (u,ws)]
  have hs (q : ChainIndex Unit) (hq : q∈connesFaces (u,ws)) :
      symbol k Unit q.1 q.2∈grade k Unit (n+1) := by
    have h:=connes_degree (u,ws) q hq
    change q.2.length=ws.length+1 at h
    rw [hn] at h
    simpa only [h] using symbol_grade k Unit q.1 q.2
  have hsum (fs : List (ChainIndex Unit)) (hh:∀ q∈fs,symbol k Unit q.1 q.2∈grade k Unit (n+1)) :
      (fs.map (fun q=>symbol k Unit q.1 q.2)).sum∈grade k Unit (n+1) := by
    induction fs with
    | nil=>exact (grade k Unit (n+1)).zero_mem
    | cons q qs ih=>exact Submodule.add_mem _ (hh q (by simp)) (ih (fun t ht=>hh t (by simp [ht])))
  have halt (fs : List (ChainIndex Unit)) (hh:∀ q∈fs,symbol k Unit q.1 q.2∈grade k Unit (n+1)) :
      alternating_sum k Unit fs∈grade k Unit (n+1) := by
    induction fs with
    | nil=>exact (grade k Unit (n+1)).zero_mem
    | cons q qs ih=>exact Submodule.sub_mem _ (hh q (by simp)) (ih (fun t ht=>hh t (by simp [ht])))
  split
  · exact hsum _ hs
  · exact halt _ hs

def tensorConnes (n : ℕ) : BarTensor k (Free k) n →ₗ[k] BarTensor k (Free k) (n+1) :=
  (tensorEquiv k (n+1)).symm.toLinearMap.comp
    ((((signedConnes k).comp (grade k Unit n).subtype).codRestrict
      (grade k Unit (n+1)) (fun v=>Connes_grade k n v.property)).comp
      (tensorEquiv k n).toLinearMap)
theorem tensorConnes_formula (n : ℕ) (c : GradeIndex Unit n) :
    (tensorEquiv k (n+1) (tensorConnes k n (tensorBasis k n c))).val=
      if c.val.2.length%2=0 then ((connesFaces c.val).map (fun q=>symbol k Unit q.1 q.2)).sum
      else alternating_sum k Unit (connesFaces c.val) := by
  unfold tensorConnes
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  change signedConnes k (tensorEquiv k n (tensorBasis k n c)).val=_
  rw [tensorBasis_word,Connes_symbol]
end

def parity (n : ℤ) : Bool := decide (n%2=1)
theorem parity_prev (n : ℤ) : parity (n-1)= !(parity n) := by
  unfold parity
  by_cases h:n%2=1
  · have hh : (n-1)%2≠1 := by omega
    simp [h,hh]
  · have hh : (n-1)%2=1 := by omega
    simp [h,hh]
theorem parity_next (n : ℤ) : parity (n+1)= !(parity n) := by
  have H := parity_prev (n+1)
  rw [show n+1-1=n by omega] at H
  cases hn:parity n <;> cases hn':parity (n+1) <;> simp_all

/-- Each total-degree parity uses the genuine unique Laurent exponent. -/
theorem periodic_powers (w : Bool) (n:ℤ) (i:I w) :
    ∃! j : ℤ,(barDeg w (parity n) i:ℤ)-2*j=n := by
  apply (degree_laurent n _).mp
  have h := cutShape_parity w (parity n) i
  have h' : (barDeg w (parity n) i:ℤ)%2=if parity n then 1 else 0 := by exact_mod_cast h
  rw [h']
  unfold parity
  split <;> simp_all <;> omega

def allowed (w : Bool) (n:ℤ) (i:I w) : Prop := n≤(barDeg w (parity n) i:ℤ)
instance (w:Bool) (n:ℤ) : DecidablePred (allowed w n) := fun i=>inferInstanceAs (Decidable (_≤_))
theorem negative_powers (w:Bool) (n j:ℤ) (i:I w)
    (h:(barDeg w (parity n) i:ℤ)-2*j=n) : 0≤j ↔ allowed w n i := by
  unfold allowed
  omega
theorem degree_bound (w p : Bool) (i:I w) : barDeg w p i≤4 := by cases w <;> cases p <;> decide +revert
theorem odd_positive (w : Bool) (i : I w) : 1≤barDeg w true i := by cases w <;> decide +revert
theorem all_allowed (w : Bool) (n : ℤ) (hn:n≤1) (i:I w) : allowed w n i := by
  unfold allowed
  by_cases h:parity n=true
  · rw [h]
    have H:=odd_positive w i
    omega
  · have hp : parity n=false := by cases h':parity n <;> simp_all
    have H : n%2≠1 := by unfold parity at hp; simpa using hp
    have hh : n≤0 := by omega
    have hd : 0≤(barDeg w (parity n) i:ℤ) := by positivity
    omega
theorem none_allowed (w : Bool) (n : ℤ) (hn:5≤n) (i:I w) : ¬allowed w n i := by
  unfold allowed
  have h:=degree_bound w (parity n) i
  omega

/-- A nonzero actual differential coefficient connects a valid output
bar degree to the original bar degree minus at most one. -/
theorem degree_control (w p:Bool) (i j:I w)
    (h:primeMatrix w p i j≠0) : barDeg w p j≤barDeg w (!p) i+1 := by
  cases w <;> cases p <;> decide +revert

def padded (w:Bool) (n:ℤ) : Matrix (I w) (I w) (ZMod 3) :=
  fun i j=>if allowed w n j then primeMatrix w (parity n) i j else 0
theorem padded_all (w:Bool) (n:ℤ) (hn:n≤1) : padded w n=primeMatrix w (parity n) := by
  ext i j
  simp [padded,all_allowed w n hn j]
theorem padded_none (w:Bool) (n:ℤ) (hn:5≤n) : padded w n=0 := by
  ext i j
  simp [padded,none_allowed w n hn j]

noncomputable section
variable (k:Type*) [Field k] [CharP k 3]

/-- The actual nonnegative-power subspace; excluded u exponents are absent,
not counted as zero differential coordinates. -/
def NegSpace (w:Bool) (n:ℤ) : Submodule k (I w→k) where
  carrier := {v | ∀ i,¬allowed w n i→v i=0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    change a i+b i=0
    rw [ha i hi,hb i hi,add_zero]
  smul_mem' := by
    intro r a ha i hi
    change r • a i=0
    rw [ha i hi,smul_zero]

def cut (w:Bool) (n:ℤ) : (I w→k) →ₗ[k] NegSpace k w n where
  toFun v:=⟨fun i=>if allowed w n i then v i else 0,fun i hi=>if_neg hi⟩
  map_add' a b:=by
    apply Subtype.ext
    funext i
    by_cases h:allowed w n i <;> simp [h]
  map_smul' r a:=by
    apply Subtype.ext
    funext i
    by_cases h:allowed w n i <;> simp [h]
theorem cut_apply (w:Bool) (n:ℤ) (v:I w→k) (i:I w) :
    (cut k w n v).val i=if allowed w n i then v i else 0 := rfl
theorem cut_surj (w:Bool) (n:ℤ) : Function.Surjective (cut k w n) := by
  intro v
  refine ⟨v.val,Subtype.ext ?_⟩
  funext i
  rw [cut_apply]
  by_cases h:allowed w n i
  · simp [h]
  · simp [h,v.property i h]

theorem neg_support (w:Bool) (n:ℤ) (v:NegSpace k w n) :
    (matrixD k w (parity n)).mulVecLin v.val∈NegSpace k w (n-1) := by
  intro i hi
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj:allowed w n j
  · have hz : primeMatrix w (parity n) i j=0 := by
      by_contra hn
      have hc:=degree_control w (parity n) i j hn
      rw [← parity_prev] at hc
      unfold allowed at hi hj
      omega
    change scalarHom3 k (primeMatrix w (parity n) i j)*v.val j=0
    rw [hz,map_zero,zero_mul]
  · rw [v.property j hj,mul_zero]

def negativeD (w:Bool) (n:ℤ) : NegSpace k w n →ₗ[k] NegSpace k w (n-1) :=
  (((matrixD k w (parity n)).mulVecLin).comp (NegSpace k w n).subtype).codRestrict
    (NegSpace k w (n-1)) (fun v=>neg_support k w n v)

theorem negative_actual (w:Bool) (n:ℤ) (v:NegSpace k w n) :
    embed k w (parity (n-1)) (negativeD k w n v).val=trueD k (embed k w (parity n) v.val) := by
  rw [parity_prev]
  exact (LinearMap.congr_fun (actual_transport k w (parity n)) v.val).symm

def paddedD (w:Bool) (n:ℤ) : Matrix (I w) (I w) k := (padded w n).map (scalarHom3 k)
theorem padded_actual (w:Bool) (n:ℤ) :
    (paddedD k w n).mulVecLin=(NegSpace k w (n-1)).subtype.comp ((negativeD k w n).comp (cut k w n)) := by
  apply LinearMap.ext
  intro v
  funext i
  change (paddedD k w n).mulVecLin v i=(matrixD k w (parity n)).mulVecLin (cut k w n v).val i
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [cut_apply]
  change scalarHom3 k (padded w n i j)*v j=scalarHom3 k (primeMatrix w (parity n) i j)*_
  by_cases h:allowed w n j <;> simp [padded,h]

theorem negative_rank (w:Bool) (n:ℤ) :
    finrank k (negativeD k w n).range=(paddedD k w n).rank := by
  change _=finrank k (paddedD k w n).mulVecLin.range
  rw [padded_actual,LinearMap.range_comp]
  have htop : (cut k w n).range=⊤ := LinearMap.range_eq_top.mpr (cut_surj k w n)
  rw [LinearMap.range_comp_of_range_eq_top _ htop]
  exact (Submodule.equivMapOfInjective (NegSpace k w (n-1)).subtype Subtype.val_injective
    (negativeD k w n).range).finrank_eq

def activeEquiv (w:Bool) (n:ℤ) : NegSpace k w n ≃ₗ[k] ({i:I w // allowed w n i}→k) := by
  let e : NegSpace k w n →ₗ[k] ({i:I w // allowed w n i}→k) :=
    {toFun:=fun v i=>v.val i.val,map_add' _ _:=rfl,map_smul' _ _:=rfl}
  apply LinearEquiv.ofBijective e
  constructor
  · intro a b h
    apply Subtype.ext
    funext i
    by_cases hi:allowed w n i
    · exact congrFun h ⟨i,hi⟩
    · rw [a.property i hi,b.property i hi]
  · intro g
    refine ⟨⟨fun i=>if hi:allowed w n i then g ⟨i,hi⟩ else 0,?_⟩,?_⟩
    · intro i hi; exact dif_neg hi
    · funext i
      simp [e,i.property]
theorem active_dim (w:Bool) (n:ℤ) :
    finrank k (NegSpace k w n)=Fintype.card {i:I w // allowed w n i} := by
  rw [(activeEquiv k w n).finrank_eq,Module.finrank_fintype_fun_eq_card]
theorem active_dim_all (w:Bool) (n:ℤ) (hn:n≤1) : finrank k (NegSpace k w n)=half w := by
  rw [active_dim]
  classical
  let e : {i:I w // allowed w n i} ≃ I w :=
    ⟨Subtype.val,fun i=>⟨i,all_allowed w n hn i⟩,fun i=>Subtype.ext rfl,fun _=>rfl⟩
  rw [Fintype.card_congr e,Fintype.card_fin]
theorem active_dim_none (w:Bool) (n:ℤ) (hn:5≤n) : finrank k (NegSpace k w n)=0 := by
  rw [active_dim]
  haveI : IsEmpty {i:I w // allowed w n i} := ⟨fun i=>none_allowed w n hn i.val i.property⟩
  exact Fintype.card_eq_zero
end
def m3p0 : Matrix (I false) (I false) (ZMod 3) := !![1,2,2,0;0,1,1,2;0,1,1,2;0,0,0,0]
theorem m3p0_exact : primeMatrix false false=m3p0 := by decide
def m3p1 : Matrix (I false) (I false) (ZMod 3) := !![0,0,0,0;0,1,2,1;0,2,1,2;0,0,0,0]
theorem m3p1_exact : primeMatrix false true=m3p1 := by decide
def m3n2 : Matrix (I false) (I false) (ZMod 3) := !![0,2,2,0;0,1,1,2;0,1,1,2;0,0,0,0]
theorem m3n2_exact : padded false 2=m3n2 := by decide
def m3n3 : Matrix (I false) (I false) (ZMod 3) := !![0,0,0,0;0,0,0,1;0,0,0,2;0,0,0,0]
theorem m3n3_exact : padded false 3=m3n3 := by decide
def m3n4 : Matrix (I false) (I false) (ZMod 3) := !![0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0]
theorem m3n4_exact : padded false 4=m3n4 := by decide
def m4p0 : Matrix (I true) (I true) (ZMod 3) := !![1,2,2,0,2,0,0,0;0,1,0,2,1,2,0,0;0,0,2,1,0,1,2,0;0,1,0,1,1,1,2,0;0,0,0,1,0,1,1,2;0,0,0,1,0,1,1,1;0,0,0,1,0,1,1,2;0,0,0,0,0,0,0,2]
theorem m4p0_exact : primeMatrix true false=m4p0 := by decide
def m4p1 : Matrix (I true) (I true) (ZMod 3) := !![0,0,0,0,0,0,0,0;0,1,0,2,1,1,0,0;0,0,0,0,2,0,1,0;0,0,0,0,1,2,0,1;0,2,0,1,0,2,2,0;0,0,0,0,0,1,2,2;0,0,0,0,2,0,1,0;0,0,0,0,0,0,0,0]
theorem m4p1_exact : primeMatrix true true=m4p1 := by decide
def m4n2 : Matrix (I true) (I true) (ZMod 3) := !![0,2,2,0,2,0,0,0;0,1,0,2,1,2,0,0;0,0,2,1,0,1,2,0;0,1,0,1,1,1,2,0;0,0,0,1,0,1,1,2;0,0,0,1,0,1,1,1;0,0,0,1,0,1,1,2;0,0,0,0,0,0,0,2]
theorem m4n2_exact : padded true 2=m4n2 := by decide
def m4n3 : Matrix (I true) (I true) (ZMod 3) := !![0,0,0,0,0,0,0,0;0,0,0,0,1,1,0,0;0,0,0,0,2,0,1,0;0,0,0,0,1,2,0,1;0,0,0,0,0,2,2,0;0,0,0,0,0,1,2,2;0,0,0,0,2,0,1,0;0,0,0,0,0,0,0,0]
theorem m4n3_exact : padded true 3=m4n3 := by decide
def m4n4 : Matrix (I true) (I true) (ZMod 3) := !![0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,2;0,0,0,0,0,0,0,1;0,0,0,0,0,0,0,2;0,0,0,0,0,0,0,2]
theorem m4n4_exact : padded true 4=m4n4 := by decide

theorem prime_composites (w p:Bool) : primeMatrix w (!p)*primeMatrix w p=0 := by
  cases w <;> cases p <;> simp only [Bool.not_true,Bool.not_false]
  · rw [m3p1_exact,m3p0_exact]; decide
  · rw [m3p0_exact,m3p1_exact]; decide
  · rw [m4p1_exact,m4p0_exact]; decide
  · rw [m4p0_exact,m4p1_exact]; decide

noncomputable section
variable (k:Type*) [Field k] [CharP k 3]
theorem d_squared (w p:Bool) : (matrixD k w (!p)).mulVecLin.comp (matrixD k w p).mulVecLin=0 := by
  rw [← Matrix.mulVecLin_mul,matrixD,matrixD,← Matrix.map_mul,prime_composites,
    Matrix.map_zero _ (map_zero _),Matrix.mulVecLin_zero]

/-- Certificates over the true prime field F₃.  Exact U,V,L,R products
are checked by the kernel and the rank inequalities hold over every
field of characteristic three. -/
theorem rank_certificate3 {n r:ℕ} (A:Matrix (Fin n) (Fin n) (ZMod 3))
    (U:Matrix (Fin n) (Fin r) (ZMod 3)) (V:Matrix (Fin r) (Fin n) (ZMod 3))
    (L:Matrix (Fin r) (Fin n) (ZMod 3)) (R:Matrix (Fin n) (Fin r) (ZMod 3))
    (hUV:U*V=A) (hLU:L*U=1) (hVR:V*R=1) :
    (A.map (scalarHom3 k)).rank=r := by
  have hUVk : U.map (scalarHom3 k)*V.map (scalarHom3 k)=A.map (scalarHom3 k) := by
    rw [← Matrix.map_mul,hUV]
  have hLUk : L.map (scalarHom3 k)*U.map (scalarHom3 k)=1 := by
    rw [← Matrix.map_mul,hLU,Matrix.map_one _ (map_zero _) (map_one _)]
  have hVRk : V.map (scalarHom3 k)*R.map (scalarHom3 k)=1 := by
    rw [← Matrix.map_mul,hVR,Matrix.map_one _ (map_zero _) (map_one _)]
  have hlow : (L.map (scalarHom3 k)*A.map (scalarHom3 k))*R.map (scalarHom3 k)=1 := by
    rw [← hUVk,← Matrix.mul_assoc,Matrix.mul_assoc (L.map (scalarHom3 k)*U.map (scalarHom3 k)),hLUk,hVRk,mul_one]
  apply Nat.le_antisymm
  · rw [← hUVk]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (U.map (scalarHom3 k)))
  · have he := (Matrix.rank_mul_le_left (L.map (scalarHom3 k)*A.map (scalarHom3 k)) (R.map (scalarHom3 k))).trans
        (Matrix.rank_mul_le_right (L.map (scalarHom3 k)) (A.map (scalarHom3 k)))
    rw [hlow,Matrix.rank_one,Fintype.card_fin] at he
    exact he

theorem rank_m3p0 : (matrixD k false false).rank=2 := by
  let U : Matrix (I false) (Fin 2) (ZMod 3) := !![1,2;0,1;0,1;0,0]
  let V : Matrix (Fin 2) (I false) (ZMod 3) := !![1,0,0,2;0,1,1,2]
  let L : Matrix (Fin 2) (I false) (ZMod 3) := !![1,1,0,0;0,1,0,0]
  let R : Matrix (I false) (Fin 2) (ZMod 3) := !![1,0;0,1;0,0;0,0]
  have h1 : U*V=m3p0 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [matrixD,m3p0_exact]
  exact rank_certificate3 k m3p0 U V L R h1 h2 h3

theorem rank_m3p1 : (matrixD k false true).rank=1 := by
  let U : Matrix (I false) (Fin 1) (ZMod 3) := !![0;1;2;0]
  let V : Matrix (Fin 1) (I false) (ZMod 3) := !![0,1,2,1]
  let L : Matrix (Fin 1) (I false) (ZMod 3) := !![0,1,0,0]
  let R : Matrix (I false) (Fin 1) (ZMod 3) := !![0;1;0;0]
  have h1 : U*V=m3p1 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [matrixD,m3p1_exact]
  exact rank_certificate3 k m3p1 U V L R h1 h2 h3

theorem rank_m3n2 : (paddedD k false 2).rank=2 := by
  let U : Matrix (I false) (Fin 2) (ZMod 3) := !![2,0;1,2;1,2;0,0]
  let V : Matrix (Fin 2) (I false) (ZMod 3) := !![0,1,1,0;0,0,0,1]
  let L : Matrix (Fin 2) (I false) (ZMod 3) := !![2,0,0,0;2,2,0,0]
  let R : Matrix (I false) (Fin 2) (ZMod 3) := !![0,0;1,0;0,0;0,1]
  have h1 : U*V=m3n2 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [paddedD,m3n2_exact]
  exact rank_certificate3 k m3n2 U V L R h1 h2 h3

theorem rank_m3n3 : (paddedD k false 3).rank=1 := by
  let U : Matrix (I false) (Fin 1) (ZMod 3) := !![0;1;2;0]
  let V : Matrix (Fin 1) (I false) (ZMod 3) := !![0,0,0,1]
  let L : Matrix (Fin 1) (I false) (ZMod 3) := !![0,1,0,0]
  let R : Matrix (I false) (Fin 1) (ZMod 3) := !![0;0;0;1]
  have h1 : U*V=m3n3 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [paddedD,m3n3_exact]
  exact rank_certificate3 k m3n3 U V L R h1 h2 h3

theorem rank_m3n4 : (paddedD k false 4).rank=0 := by
  rw [paddedD,m3n4_exact]
  have h : m3n4=0 := by decide
  rw [h,Matrix.map_zero _ (map_zero _),Matrix.rank_zero]

theorem rank_m4p0 : (matrixD k true false).rank=5 := by
  let U : Matrix (I true) (Fin 5) (ZMod 3) := !![1,2,2,0,0;0,1,0,2,0;0,0,2,1,0;0,1,0,1,0;0,0,0,1,2;0,0,0,1,1;0,0,0,1,2;0,0,0,0,2]
  let V : Matrix (Fin 5) (I true) (ZMod 3) := !![1,0,0,0,0,0,0,0;0,1,0,0,1,0,1,0;0,0,1,0,0,0,2,0;0,0,0,1,0,1,1,0;0,0,0,0,0,0,0,1]
  let L : Matrix (Fin 5) (I true) (ZMod 3) := !![1,0,2,1,0,0,0,0;0,2,0,2,0,0,0,0;0,1,2,2,0,0,0,0;0,1,0,2,0,0,0,0;0,1,0,2,2,0,0,0]
  let R : Matrix (I true) (Fin 5) (ZMod 3) := !![1,0,0,0,0;0,1,0,0,0;0,0,1,0,0;0,0,0,1,0;0,0,0,0,0;0,0,0,0,0;0,0,0,0,0;0,0,0,0,1]
  have h1 : U*V=m4p0 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [matrixD,m4p0_exact]
  exact rank_certificate3 k m4p0 U V L R h1 h2 h3

theorem rank_m4p1 : (matrixD k true true).rank=3 := by
  let U : Matrix (I true) (Fin 3) (ZMod 3) := !![0,0,0;1,1,1;0,2,0;0,1,2;2,0,2;0,0,1;0,2,0;0,0,0]
  let V : Matrix (Fin 3) (I true) (ZMod 3) := !![0,1,0,2,0,0,2,1;0,0,0,0,1,0,2,0;0,0,0,0,0,1,2,2]
  let L : Matrix (Fin 3) (I true) (ZMod 3) := !![0,1,2,1,0,0,0,0;0,0,2,0,0,0,0,0;0,0,2,2,0,0,0,0]
  let R : Matrix (I true) (Fin 3) (ZMod 3) := !![0,0,0;1,0,0;0,0,0;0,0,0;0,1,0;0,0,1;0,0,0;0,0,0]
  have h1 : U*V=m4p1 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [matrixD,m4p1_exact]
  exact rank_certificate3 k m4p1 U V L R h1 h2 h3

theorem rank_m4n2 : (paddedD k true 2).rank=4 := by
  let U : Matrix (I true) (Fin 4) (ZMod 3) := !![2,2,0,0;1,0,2,0;0,2,1,0;1,0,1,0;0,0,1,2;0,0,1,1;0,0,1,2;0,0,0,2]
  let V : Matrix (Fin 4) (I true) (ZMod 3) := !![0,1,0,0,1,0,1,0;0,0,1,0,0,0,2,0;0,0,0,1,0,1,1,0;0,0,0,0,0,0,0,1]
  let L : Matrix (Fin 4) (I true) (ZMod 3) := !![1,2,2,0,0,0,0,0;1,1,1,0,0,0,0,0;1,1,2,0,0,0,0,0;1,1,2,0,2,0,0,0]
  let R : Matrix (I true) (Fin 4) (ZMod 3) := !![0,0,0,0;1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,1]
  have h1 : U*V=m4n2 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [paddedD,m4n2_exact]
  exact rank_certificate3 k m4n2 U V L R h1 h2 h3

theorem rank_m4n3 : (paddedD k true 3).rank=3 := by
  let U : Matrix (I true) (Fin 3) (ZMod 3) := !![0,0,0;1,1,0;2,0,1;1,2,0;0,2,2;0,1,2;2,0,1;0,0,0]
  let V : Matrix (Fin 3) (I true) (ZMod 3) := !![0,0,0,0,1,0,0,2;0,0,0,0,0,1,0,1;0,0,0,0,0,0,1,2]
  let L : Matrix (Fin 3) (I true) (ZMod 3) := !![0,2,0,2,0,0,0,0;0,2,0,1,0,0,0,0;0,2,1,2,0,0,0,0]
  let R : Matrix (I true) (Fin 3) (ZMod 3) := !![0,0,0;0,0,0;0,0,0;0,0,0;1,0,0;0,1,0;0,0,1;0,0,0]
  have h1 : U*V=m4n3 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [paddedD,m4n3_exact]
  exact rank_certificate3 k m4n3 U V L R h1 h2 h3

theorem rank_m4n4 : (paddedD k true 4).rank=1 := by
  let U : Matrix (I true) (Fin 1) (ZMod 3) := !![0;0;0;0;2;1;2;2]
  let V : Matrix (Fin 1) (I true) (ZMod 3) := !![0,0,0,0,0,0,0,1]
  let L : Matrix (Fin 1) (I true) (ZMod 3) := !![0,0,0,0,2,0,0,0]
  let R : Matrix (I true) (Fin 1) (ZMod 3) := !![0;0;0;0;0;0;0;1]
  have h1 : U*V=m4n4 := by decide
  have h2 : L*U=1 := by decide
  have h3 : V*R=1 := by decide
  rw [paddedD,m4n4_exact]
  exact rank_certificate3 k m4n4 U V L R h1 h2 h3


def periodRank (w p:Bool) : ℕ := if w then (if p then 3 else 5) else (if p then 1 else 2)
theorem period_rank (w p:Bool) : (matrixD k w p).rank=periodRank w p := by
  cases w <;> cases p
  · exact rank_m3p0 k
  · exact rank_m3p1 k
  · exact rank_m4p0 k
  · exact rank_m4p1 k

def negRank (w:Bool) (n:ℤ) : ℕ :=
  if n≤1 then periodRank w (parity n)
  else if n=2 then (if w then 4 else 2)
  else if n=3 then (if w then 3 else 1)
  else if n=4 then (if w then 1 else 0)
  else 0
theorem padded_rank (w:Bool) (n:ℤ) : (paddedD k w n).rank=negRank w n := by
  unfold negRank
  by_cases h:n≤1
  · rw [if_pos h,paddedD,padded_all w n h]
    exact period_rank k w (parity n)
  rw [if_neg h]
  by_cases h2:n=2
  · subst n
    cases w
    · exact rank_m3n2 k
    · exact rank_m4n2 k
  rw [if_neg h2]
  by_cases h3:n=3
  · subst n
    cases w
    · exact rank_m3n3 k
    · exact rank_m4n3 k
  rw [if_neg h3]
  by_cases h4:n=4
  · subst n
    cases w
    · exact rank_m3n4 k
    · exact rank_m4n4 k
  rw [if_neg h4,paddedD,padded_none w n (by omega),Matrix.map_zero _ (map_zero _),Matrix.rank_zero]

def negDim (w:Bool) (n:ℤ) : ℕ :=
  if n≤1 then half w
  else if n=2 then (if w then 7 else 3)
  else if n=3 then (if w then 4 else 1)
  else if n=4 then (if w then 1 else 0)
  else 0
theorem active_dim_cases (w:Bool) (n:ℤ) : finrank k (NegSpace k w n)=negDim w n := by
  unfold negDim
  by_cases h:n≤1
  · rw [if_pos h]; exact active_dim_all k w n h
  rw [if_neg h]
  by_cases h2:n=2
  · subst n; rw [if_pos rfl,active_dim]
    cases w <;> decide
  rw [if_neg h2]
  by_cases h3:n=3
  · subst n; rw [if_pos rfl,active_dim]
    cases w <;> decide
  rw [if_neg h3]
  by_cases h4:n=4
  · subst n; rw [if_pos rfl,active_dim]
    cases w <;> decide
  rw [if_neg h4]; exact active_dim_none k w n (by omega)

/-- Incoming negative differential with the exact degree n codomain. -/
def negativeIn (w:Bool) (n:ℤ) : NegSpace k w (n+1) →ₗ[k] NegSpace k w n :=
  (((matrixD k w (parity (n+1))).mulVecLin).comp (NegSpace k w (n+1)).subtype).codRestrict
    (NegSpace k w n) (fun v=>by
      have H:=neg_support k w (n+1) v
      simpa only [show n+1-1=n by omega] using H)
theorem negativeIn_actual (w:Bool) (n:ℤ) (v:NegSpace k w (n+1)) :
    embed k w (parity n) (negativeIn k w n v).val=trueD k (embed k w (parity (n+1)) v.val) := by
  have hp : (!(parity (n+1)))=parity n := by rw [← parity_prev,show n+1-1=n by omega]
  change embed k w (parity n) ((matrixD k w (parity (n+1))).mulVecLin v.val)=
    trueD k (embed k w (parity (n+1)) v.val)
  have H:=(LinearMap.congr_fun (actual_transport k w (parity (n+1))) v.val).symm
  change embed k w (!(parity (n+1))) ((matrixD k w (parity (n+1))).mulVecLin v.val)=
    trueD k (embed k w (parity (n+1)) v.val) at H
  rw [hp] at H
  exact H
theorem negativeIn_squared (w:Bool) (n:ℤ) :
    (negativeD k w n).comp (negativeIn k w n)=0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (matrixD k w (parity n)).mulVecLin ((matrixD k w (parity (n+1))).mulVecLin v.val)=0
  have he := LinearMap.congr_fun (d_squared k w (parity (n+1))) v.val
  change (matrixD k w (!(parity (n+1)))).mulVecLin ((matrixD k w (parity (n+1))).mulVecLin v.val)=0 at he
  rw [← parity_prev,show n+1-1=n by omega] at he
  exact he
theorem padded_actual_in (w:Bool) (n:ℤ) :
    (paddedD k w (n+1)).mulVecLin=(NegSpace k w n).subtype.comp ((negativeIn k w n).comp (cut k w (n+1))) := by
  apply LinearMap.ext
  intro v
  funext i
  change (paddedD k w (n+1)).mulVecLin v i=(matrixD k w (parity (n+1))).mulVecLin (cut k w (n+1) v).val i
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [cut_apply]
  change scalarHom3 k (padded w (n+1) i j)*v j=scalarHom3 k (primeMatrix w (parity (n+1)) i j)*_
  by_cases h:allowed w (n+1) j <;> simp [padded,h]
theorem negativeIn_rank (w:Bool) (n:ℤ) :
    finrank k (negativeIn k w n).range=(paddedD k w (n+1)).rank := by
  change _=finrank k (paddedD k w (n+1)).mulVecLin.range
  rw [padded_actual_in,LinearMap.range_comp]
  have htop : (cut k w (n+1)).range=⊤ := LinearMap.range_eq_top.mpr (cut_surj k w (n+1))
  rw [LinearMap.range_comp_of_range_eq_top _ htop]
  exact (Submodule.equivMapOfInjective (NegSpace k w n).subtype Subtype.val_injective
    (negativeIn k w n).range).finrank_eq

def periodicSq (w p:Bool) :
    (matrixD k w p).mulVecLin.comp (matrixD k w (!p)).mulVecLin=0 := by
  have h:=d_squared k w (!p)
  simpa using h

abbrev Periodic (w p:Bool) := ActualHomology k (matrixD k w p).mulVecLin (matrixD k w (!p)).mulVecLin (periodicSq k w p)
abbrev HP (w:Bool) (n:ℤ) := Periodic k w (parity n)
abbrev HCminus (w:Bool) (n:ℤ) := ActualHomology k (negativeD k w n) (negativeIn k w n) (negativeIn_squared k w n)

theorem period_dim (w p:Bool) : finrank k (Periodic k w p)=if w then 0 else 1 := by
  have H:=MathLibrary.HomologicalAlgebra.AlternatingWordMixedOrbit.actual_dim_sum k
    (matrixD k w p).mulVecLin (matrixD k w (!p)).mulVecLin (periodicSq k w p)
  change finrank k (Periodic k w p)+(matrixD k w (!p)).rank+(matrixD k w p).rank=finrank k (I w→k) at H
  rw [period_rank,period_rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at H
  cases w <;> cases p <;> norm_num [periodRank,half] at H ⊢ <;> omega
theorem HP_dimension (w:Bool) (n:ℤ) : finrank k (HP k w n)=if w then 0 else 1 :=
  period_dim k w (parity n)

theorem neg_dim_sum (w:Bool) (n:ℤ) :
    finrank k (HCminus k w n)+negRank w (n+1)+negRank w n=negDim w n := by
  have H:=MathLibrary.HomologicalAlgebra.AlternatingWordMixedOrbit.actual_dim_sum k
    (negativeD k w n) (negativeIn k w n) (negativeIn_squared k w n)
  change finrank k (HCminus k w n)+finrank k (negativeIn k w n).range+
    finrank k (negativeD k w n).range=finrank k (NegSpace k w n) at H
  rw [negativeIn_rank,negative_rank,padded_rank,padded_rank,active_dim_cases] at H
  exact H
theorem HCminus_dimension (w:Bool) (n:ℤ) :
    finrank k (HCminus k w n)= if (if w then n=1 else n≤1) then 1 else 0 := by
  have H:=neg_dim_sum k w n
  by_cases hn:n≤0
  · have hn1:n+1≤1:=by omega
    simp only [negRank,negDim,if_pos hn1,if_pos (show n≤1 by omega),parity_next] at H
    cases w <;> cases hp:parity n <;> simp [periodRank,half,hp] at H
    · simp [show n≤1 by omega]; omega
    · simp [show n≤1 by omega]; omega
    · simp [show n≠1 by omega]; omega
    · simp [show n≠1 by omega]; omega
  by_cases h1:n=1
  · subst n
    cases w <;> norm_num [negRank,negDim,periodRank,parity,half] at H ⊢ <;> omega
  by_cases h2:n=2
  · subst n
    cases w <;> norm_num [negRank,negDim,periodRank,parity,half] at H ⊢ <;> omega
  by_cases h3:n=3
  · subst n
    cases w <;> norm_num [negRank,negDim,periodRank,parity,half] at H ⊢ <;> omega
  by_cases h4:n=4
  · subst n
    cases w <;> norm_num [negRank,negDim,periodRank,parity,half] at H ⊢ <;> omega
  have ha:5≤n:=by omega
  have h0:negDim w n=0 := by simp [negDim,show ¬n≤1 by omega,h2,h3,h4]
  rw [h0] at H
  cases w <;> simp [show ¬n≤1 by omega,show n≠1 by omega] <;> omega
end

theorem one_word_rotation (m i:ℕ) : (word m).rotate i=word m := by
  rw [word_unique ((word m).rotate i),List.length_rotate]
  simp [word]

/-- Marked last-letter compression on the single actual word: each
interior letter contributes exactly one copy of the sole rotation.
For even parity take its actual degree-zero coefficient. -/
def projectPrime (w p:Bool) : Matrix (Fin 1) (I w) (ZMod 3) := fun _ j=>
  if p then
    match (chain w p j).2 with
    | [a] => a.val.length
    | _ => 0
  else if (chain w p j).2=[] then 1 else 0

def threePrime (p:Bool) : I false→ZMod 3 :=
  if p then ![0,2,0,1] else ![1,1,0,1]
def fourPrime : I true→ZMod 3 := ![1,0,0,0,0,0,0,0]

theorem three_cycle_prime (p:Bool) :
    (primeMatrix false p).mulVec (threePrime p)=0 := by cases p <;> decide
theorem four_cycle_prime : (primeMatrix true true).mulVec fourPrime=0 := by decide
theorem three_project_prime (p:Bool) :
    (projectPrime false p).mulVec (threePrime p)=![1] := by cases p <;> decide
theorem four_project_prime : (projectPrime true true).mulVec fourPrime=![1] := by decide
theorem three_annihilate_prime (p:Bool) :
    projectPrime false p * primeMatrix false (!p)=0 := by cases p <;> decide
theorem four_negative_annihilate_prime : projectPrime true true * padded true 2=0 := by decide

/-- True marked rotation norm from the actual degree-zero Connes arrow. -/
theorem norm_actual_prime (w:Bool) :
    (projectPrime w true * primeMatrix w false) 0 ⟨0,by cases w <;> decide⟩=(weight w:ZMod 3) := by
  cases w <;> decide
theorem norm_prime_values :
    (weight false:ZMod 3)=0 ∧ (weight true:ZMod 3)=1 := by decide

noncomputable section
variable (k:Type*) [Field k] [CharP k 3]
def projection (w p:Bool) : (I w→k) →ₗ[k] (Fin 1→k) :=
  ((projectPrime w p).map (scalarHom3 k)).mulVecLin
def threeCycle (p:Bool) : I false→k := fun i=>scalarHom3 k (threePrime p i)
def fourCycle : I true→k := fun i=>scalarHom3 k (fourPrime i)
theorem mapped_mulVec {m n:Type*} [Fintype n]
    (A:Matrix m n (ZMod 3)) (v:n→ZMod 3) :
    (A.map (scalarHom3 k)).mulVec (fun i=>scalarHom3 k (v i))=
      fun i=>scalarHom3 k (A.mulVec v i) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul]
theorem cycle3 (p:Bool) : (matrixD k false p).mulVecLin (threeCycle k p)=0 := by
  change ((primeMatrix false p).map (scalarHom3 k)).mulVec (fun i=>scalarHom3 k (threePrime p i))=0
  rw [mapped_mulVec,three_cycle_prime]
  funext i; simp
theorem cycle4 : (matrixD k true true).mulVecLin (fourCycle k)=0 := by
  change ((primeMatrix true true).map (scalarHom3 k)).mulVec (fun i=>scalarHom3 k (fourPrime i))=0
  rw [mapped_mulVec,four_cycle_prime]
  funext i; simp
theorem project3 (p:Bool) : projection k false p (threeCycle k p)=![1] := by
  change ((projectPrime false p).map (scalarHom3 k)).mulVec (fun i=>scalarHom3 k (threePrime p i))=_
  rw [mapped_mulVec,three_project_prime]
  funext i
  fin_cases i
  simp
theorem project4 : projection k true true (fourCycle k)=![1] := by
  change ((projectPrime true true).map (scalarHom3 k)).mulVec (fun i=>scalarHom3 k (fourPrime i))=_
  rw [mapped_mulVec,four_project_prime]
  funext i
  fin_cases i
  simp

theorem matrix_map_zero {a b c:Type*} [Fintype b]
    (A:Matrix a b (ZMod 3)) (B:Matrix b c (ZMod 3)) (h:A*B=0) :
    A.map (scalarHom3 k)*B.map (scalarHom3 k)=0 := by
  rw [← Matrix.map_mul,h,Matrix.map_zero _ (map_zero _)]
theorem project3_annihilates (p:Bool) :
    (projection k false p).comp (matrixD k false (!p)).mulVecLin=0 := by
  rw [projection,matrixD,← Matrix.mulVecLin_mul,
    matrix_map_zero k _ _ (three_annihilate_prime p),Matrix.mulVecLin_zero]
theorem project4_annihilates :
    (projection k true true).comp (paddedD k true 2).mulVecLin=0 := by
  rw [projection,paddedD,← Matrix.mulVecLin_mul,
    matrix_map_zero k _ _ four_negative_annihilate_prime,Matrix.mulVecLin_zero]

/-- Algebra-basis word of length m is the genuine generator's m-th power. -/
theorem freeBasis_power (m:ℕ) : freeBasis k (word m)=(FreeAlgebra.ι k ())^m := by
  induction m with
  | zero=>exact real_unit k
  | succ m ih=>
    have hw : word (m+1)=word m++[()] := by simp [word,List.replicate_add]
    rw [hw]
    change MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution.algebra_word_basis k Unit (word m++[()])=_
    rw [← MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution.algebra_word_basis_mul,
      MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution.algebra_word_basis_singleton]
    change freeBasis k (word m)*FreeAlgebra.ι k ()=_
    rw [ih,pow_succ]

theorem three_even_vector :
    threeCycle k false=Pi.basisFun k (I false) 0+Pi.basisFun k (I false) 1+Pi.basisFun k (I false) 3 := by
  funext i
  fin_cases i <;> simp [threeCycle,threePrime,Pi.basisFun_apply,Pi.single_apply,Fin.ext_iff]
theorem three_odd_vector :
    threeCycle k true=(2:k) • Pi.basisFun k (I false) 1+Pi.basisFun k (I false) 3 := by
  funext i
  fin_cases i <;> simp [threeCycle,threePrime,Pi.basisFun_apply,Pi.single_apply,map_ofNat,Fin.ext_iff]
theorem four_vector : fourCycle k=Pi.basisFun k (I true) 0 := by
  funext i
  fin_cases i <;> simp [fourCycle,fourPrime,Pi.basisFun_apply]
/-- In even total degrees, the actual x³ representative has one degree-0
term and two degree-2 correction terms (with one extra power of u). -/
theorem three_even_actual :
    embed k false false (threeCycle k false)=
      symbol k Unit (word 3) []+
      symbol k Unit [] [⟨word 1,by decide⟩,⟨word 2,by decide⟩]+
      symbol k Unit (word 1) [⟨word 1,by decide⟩,⟨word 1,by decide⟩] := by
  rw [three_even_vector,map_add,map_add,embed_basis,embed_basis,embed_basis]
  rfl
/-- In odd total degrees, its actual representative contains 2x[x²]
and the degree-3 correction 1[x|x|x], which carry the appropriate u powers. -/
theorem three_odd_actual :
    embed k false true (threeCycle k true)=
      (2:k) • symbol k Unit (word 1) [⟨word 2,by decide⟩]+
      symbol k Unit [] [⟨word 1,by decide⟩,⟨word 1,by decide⟩,⟨word 1,by decide⟩] := by
  rw [three_odd_vector,map_add,map_smul,embed_basis,embed_basis]
  rfl
/-- The actual negative-degree-one x⁴ cycle is 1[x⁴], whose marked
projection is 4=1 times x⁴ in characteristic three. -/
theorem four_actual :
    embed k true true (fourCycle k)=symbol k Unit [] [⟨word 4,by decide⟩] := by
  rw [four_vector,embed_basis]
  rfl

def periodicClass3 (p:Bool) : Periodic k false p :=
  Submodule.Quotient.mk ⟨threeCycle k p,LinearMap.mem_ker.mpr (cycle3 k p)⟩
theorem periodicClass3_nonzero (p:Bool) : periodicClass3 k p≠0 := by
  intro h
  unfold periodicClass3 at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩:=h
  have he : (matrixD k false (!p)).mulVecLin v=threeCycle k p := congrArg Subtype.val hv
  have hz:=LinearMap.congr_fun (project3_annihilates k p) v
  change projection k false p ((matrixD k false (!p)).mulVecLin v)=0 at hz
  rw [he,project3] at hz
  exact one_ne_zero (congrFun hz 0)

def negativeVector3 (n:ℤ) (hn:n≤1) : NegSpace k false n :=
  ⟨threeCycle k (parity n),fun i hi=>False.elim (hi (all_allowed false n hn i))⟩
theorem negativeCycle3 (n:ℤ) (hn:n≤1) : negativeD k false n (negativeVector3 k n hn)=0 := by
  apply Subtype.ext
  change (matrixD k false (parity n)).mulVecLin (threeCycle k (parity n))=0
  exact cycle3 k (parity n)
def negativeClass3 (n:ℤ) (hn:n≤1) : HCminus k false n :=
  Submodule.Quotient.mk ⟨negativeVector3 k n hn,LinearMap.mem_ker.mpr (negativeCycle3 k n hn)⟩
theorem negativeClass3_nonzero (n:ℤ) (hn:n≤1) : negativeClass3 k n hn≠0 := by
  intro h
  unfold negativeClass3 at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩:=h
  have he : (matrixD k false (parity (n+1))).mulVecLin v.val=threeCycle k (parity n) :=
    congrArg Subtype.val (congrArg Subtype.val hv)
  have hz:=LinearMap.congr_fun (project3_annihilates k (parity n)) v.val
  change projection k false (parity n) ((matrixD k false (!(parity n))).mulVecLin v.val)=0 at hz
  rw [← parity_next,he,project3] at hz
  exact one_ne_zero (congrFun hz 0)

def negativeVector4 : NegSpace k true 1 :=
  ⟨fourCycle k,fun i hi=>False.elim (hi (all_allowed true 1 (by omega) i))⟩
theorem negativeCycle4 : negativeD k true 1 (negativeVector4 k)=0 := by
  apply Subtype.ext
  change (matrixD k true true).mulVecLin (fourCycle k)=0
  exact cycle4 k
def negativeClass4 : HCminus k true 1 :=
  Submodule.Quotient.mk ⟨negativeVector4 k,LinearMap.mem_ker.mpr (negativeCycle4 k)⟩
theorem negativeClass4_nonzero : negativeClass4 k≠0 := by
  intro h
  unfold negativeClass4 at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩:=h
  have he : (negativeIn k true 1 v).val=fourCycle k :=
    congrArg Subtype.val (congrArg Subtype.val hv)
  obtain ⟨z,hz⟩:=cut_surj k true 2 v
  have H:=LinearMap.congr_fun (project4_annihilates k) z
  change projection k true true ((paddedD k true (1+1)).mulVecLin z)=0 at H
  rw [padded_actual_in k true 1] at H
  change projection k true true (negativeIn k true 1 (cut k true 2 z)).val=0 at H
  rw [hz,he,project4] at H
  exact one_ne_zero (congrFun H 0)

theorem full_weight_three (n:ℤ) :
    finrank k (HP k false n)=1 ∧ periodicClass3 k (parity n)≠0 ∧
    finrank k (HCminus k false n)=(if n≤1 then 1 else 0) ∧
    ∀ hn:n≤1,negativeClass3 k n hn≠0 := by
  refine ⟨HP_dimension k false n,periodicClass3_nonzero k (parity n),?_,?_⟩
  · exact HCminus_dimension k false n
  · exact negativeClass3_nonzero k n

theorem full_weight_four (n:ℤ) :
    finrank k (HP k true n)=0 ∧
    finrank k (HCminus k true n)=(if n=1 then 1 else 0) ∧ negativeClass4 k≠0 :=
  ⟨HP_dimension k true n,HCminus_dimension k true n,negativeClass4_nonzero k⟩

end
end MathLibrary.HomologicalAlgebra.SingleLetterCharThreeMixed
