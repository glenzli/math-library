import MathLibrary.HomologicalAlgebra.LengthFourMixedOrbits

/-! The single genuine alternating length-four normalized mixed-bar block,
with signed coefficients in every characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.AlternatingWordMixedOrbit
open MathLibrary.HomologicalAlgebra.LengthFourMixedOrbits
open MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher
open Module

abbrev orbit : Fin 6 := 3
def orbitWord (i : Fin 2) := rotWord ⟨orbit,i⟩
theorem orbit_words :
    orbitWord 0=[false,true,false,true] ∧ orbitWord 1=[true,false,true,false] := by decide

theorem rotation_norm_list :
    ((List.range 4).map (fun i => (orbitWord 0).rotate i)) =
      [orbitWord 0,orbitWord 1,orbitWord 0,orbitWord 1] := by decide

noncomputable section
variable (k : Type*) [Field k]

def normVector : Fin 2 → k :=
  fun i => (((List.range 4).countP (fun j => (orbitWord 0).rotate j == orbitWord i)):ℕ)
theorem rotation_norm : normVector k=![2,2] := by
  funext i
  fin_cases i <;> rfl
theorem norm_charZero [CharZero k] : normVector k ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [rotation_norm] at h0
  norm_num at h0
theorem norm_charTwo [CharP k 2] : normVector k=0 := by
  rw [rotation_norm]
  funext i
  fin_cases i <;> exact CharP.cast_eq_zero k 2

end

abbrev Idx := Fin 16
def orbitChain (p : Bool) (i : Idx) : ChainIndex Bool :=
  decode (parityCode orbit p i)
theorem orbitChain_inj (p : Bool) : Function.Injective (orbitChain p) := by decide +revert
theorem orbitChain_parity (p : Bool) (i : Idx) :
    (orbitChain p i).2.length%2=if p then 1 else 0 := by decide +revert
theorem orbitChain_length (p : Bool) (i : Idx) : totalLength (orbitChain p i)=4 :=
  decode_length _
/-- This is the complete actual orbit basis, not just 16 selected chains. -/
theorem orbitChain_exhaustive (p : Bool) (c : ChainIndex Bool)
    (hc : totalLength c=4)
    (hw : ∃ i : Fin 2, (rawOfChain c).flatten=orbitWord i)
    (hp : c.2.length%2=if p then 1 else 0) :
    ∃ i : Idx, orbitChain p i=c := by
  obtain ⟨a,rfl⟩ := decode_surj c hc
  obtain ⟨j,hj⟩ := hw
  rw [decode_raw_exact,rawDecode_word] at hj
  have he := rot_inj hj
  have ha : a.1.1=orbit := congrArg (fun q : RotIndex=>q.1) he
  rw [decode_degree] at hp
  have H : ∀ (a : Code) (p : Bool),
      a.1.1=orbit → (barDegree a.2%2=if p then 1 else 0) →
      ∃ i : Idx, parityCode orbit p i=a := by decide
  obtain ⟨i,hi⟩ := H a p ha hp
  exact ⟨i,congrArg decode hi⟩

/-- Signed coefficients of the actual alternating Hochschild face sum. -/
def altCoeff (q : ChainIndex Bool) : List (ChainIndex Bool) → ℤ
  | [] => 0
  | a::as => (if a=q then 1 else 0)-altCoeff q as

def unsignedCoeff (q : ChainIndex Bool) (fs : List (ChainIndex Bool)) : ℤ :=
  fs.countP (fun a=>decide (a=q))

def bCoeff (c q : ChainIndex Bool) : ℤ := altCoeff q (faces Bool c.1 c.2)

def BCoeff (c q : ChainIndex Bool) : ℤ :=
  if c.2.length%2=0 then unsignedCoeff q (actualConnesFaces c)
  else altCoeff q (actualConnesFaces c)

def dCoeff (c q : ChainIndex Bool) : ℤ := bCoeff c q+BCoeff c q

def signedMatrix (p : Bool) : Matrix Idx Idx ℤ := fun i j =>
  dCoeff (orbitChain p j) (orbitChain (!p) i)
def negMatrix : Matrix Idx Idx ℤ := fun i j =>
  if colShape 2 false j=0 then 0 else signedMatrix false i j

noncomputable section
variable (k : Type*) [Field k]
theorem coeff_symbol (c q : ChainIndex Bool) :
    symbol k Bool c.1 c.2 q=(if c=q then 1 else 0) := by
  rcases c with ⟨a,w⟩
  simp [symbol,Finsupp.single_apply,eq_comm]
theorem alternating_coeff (fs : List (ChainIndex Bool)) (q : ChainIndex Bool) :
    alternating_sum k Bool fs q=(altCoeff q fs : k) := by
  induction fs with
  | nil => simp [alternating_sum,altCoeff]
  | cons a as ih =>
    change symbol k Bool a.1 a.2 q-alternating_sum k Bool as q=_
    rw [coeff_symbol,ih,altCoeff,Int.cast_sub]
    split <;> simp [*]
theorem unsigned_coeff (fs : List (ChainIndex Bool)) (q : ChainIndex Bool) :
    ((fs.map (fun a=>symbol k Bool a.1 a.2)).sum : WordChain k Bool) q =
      (unsignedCoeff q fs:k) := by
  induction fs with
  | nil => simp [unsignedCoeff]
  | cons a as ih =>
    change symbol k Bool a.1 a.2 q+
      ((as.map (fun a=>symbol k Bool a.1 a.2)).sum : WordChain k Bool) q=_
    rw [coeff_symbol,ih]
    unfold unsignedCoeff
    rw [List.countP_cons]
    by_cases h:a=q <;> simp [h,add_comm]
/-- Connes B is the sum of all rotations with sign (-1)^(ni). In even
bar degree every sign is positive; in odd degree they alternate.
Internal units have already been removed by actualConnesFaces. -/
def signedConnes : WordChain k Bool →ₗ[k] WordChain k Bool :=
  Finsupp.linearCombination k (fun c=>
    if c.2.length%2=0 then ((actualConnesFaces c).map (fun q=>symbol k Bool q.1 q.2)).sum
    else alternating_sum k Bool (actualConnesFaces c))
theorem signedConnes_symbol (c : ChainIndex Bool) :
    signedConnes k (symbol k Bool c.1 c.2) =
      if c.2.length%2=0 then ((actualConnesFaces c).map (fun q=>symbol k Bool q.1 q.2)).sum
      else alternating_sum k Bool (actualConnesFaces c) := by
  rcases c with ⟨a,w⟩
  simp [signedConnes,symbol,Finsupp.linearCombination_single]
theorem signedConnes_coeff (c q : ChainIndex Bool) :
    signedConnes k (symbol k Bool c.1 c.2) q=(BCoeff c q:k) := by
  rw [signedConnes_symbol,BCoeff]
  split <;> simp [*,unsigned_coeff,alternating_coeff]

def trueD : WordChain k Bool →ₗ[k] WordChain k Bool := boundary k Bool+signedConnes k
theorem trueD_coeff (c q : ChainIndex Bool) :
    trueD k (symbol k Bool c.1 c.2) q=(dCoeff c q:k) := by
  change boundary k Bool (symbol k Bool c.1 c.2) q+
    signedConnes k (symbol k Bool c.1 c.2) q=_
  rw [boundary_alternating_faces,alternating_coeff,signedConnes_coeff,dCoeff,bCoeff,Int.cast_add]

def matrixD (p : Bool) : Matrix Idx Idx k := (signedMatrix p).map (Int.castRingHom k)
def matrixNeg : Matrix Idx Idx k := negMatrix.map (Int.castRingHom k)

def orbitRead (p : Bool) : WordChain k Bool →ₗ[k] (Idx→k) where
  toFun v i := v (orbitChain p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def orbitEmbed (p : Bool) : (Idx→k) →ₗ[k] WordChain k Bool :=
  (Pi.basisFun k Idx).constr k (fun i=>symbol k Bool (orbitChain p i).1 (orbitChain p i).2)
theorem orbitEmbed_basis (p : Bool) (i : Idx) :
    orbitEmbed k p ((Pi.basisFun k Idx) i)=symbol k Bool (orbitChain p i).1 (orbitChain p i).2 := by simp [orbitEmbed]
theorem orbitRead_embed (p : Bool) :
    (orbitRead k p).comp (orbitEmbed k p)=LinearMap.id := by
  apply (Pi.basisFun k Idx).ext
  intro i
  rw [LinearMap.comp_apply,orbitEmbed_basis]
  funext j
  change symbol k Bool (orbitChain p i).1 (orbitChain p i).2 (orbitChain p j)=_
  rw [coeff_symbol]
  simp [Pi.basisFun_apply,Pi.single_apply, (orbitChain_inj p).eq_iff,eq_comm]

theorem signedMatrix_actual_read (p : Bool) :
    (orbitRead k (!p)).comp ((trueD k).comp (orbitEmbed k p))=(matrixD k p).mulVecLin := by
  apply (Pi.basisFun k Idx).ext
  intro j
  funext i
  change ((trueD k) (orbitEmbed k p ((Pi.basisFun k Idx) j))) (orbitChain (!p) i)=_
  rw [orbitEmbed_basis,trueD_coeff]
  simp [matrixD,signedMatrix,Matrix.mulVec, dotProduct,Pi.basisFun_apply,Pi.single_apply]

end

theorem orbit_b_faces (p : Bool) (j : Idx) :
    (faces Bool (orbitChain p j).1 (orbitChain p j).2).all
      (fun q=>decide (∃ i : Idx, orbitChain (!p) i=q))=true := by decide +revert
theorem orbit_B_faces (p : Bool) (j : Idx) :
    (actualConnesFaces (orbitChain p j)).all
      (fun q=>decide (∃ i : Idx, orbitChain (!p) i=q))=true := by decide +revert
theorem altCoeff_zero (q : ChainIndex Bool) (fs : List (ChainIndex Bool))
    (h : q∉fs) : altCoeff q fs=0 := by
  induction fs with
  | nil => rfl
  | cons a as ih =>
    have ha : a≠q := fun he=>h (by simp [he])
    have hb : q∉as := fun he=>h (by simp [he])
    simp [altCoeff,ha,ih hb]
theorem unsignedCoeff_zero (q : ChainIndex Bool) (fs : List (ChainIndex Bool))
    (h : q∉fs) : unsignedCoeff q fs=0 := by
  unfold unsignedCoeff
  have hz : fs.countP (fun a => decide (a=q))=0 := by
    apply List.countP_eq_zero.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    intro he
    exact h (he ▸ ha)
  rw [hz]
  rfl

theorem dCoeff_outside (p : Bool) (j : Idx) (q : ChainIndex Bool)
    (h : ¬ ∃ i : Idx, orbitChain (!p) i=q) : dCoeff (orbitChain p j) q=0 := by
  have hb : q∉faces Bool (orbitChain p j).1 (orbitChain p j).2 := by
    intro hq
    have H := List.all_eq_true.mp (orbit_b_faces p j) q hq
    exact h (of_decide_eq_true H)
  have hB : q∉actualConnesFaces (orbitChain p j) := by
    intro hq
    have H := List.all_eq_true.mp (orbit_B_faces p j) q hq
    exact h (of_decide_eq_true H)
  simp [dCoeff,bCoeff,BCoeff,altCoeff_zero _ _ hb,altCoeff_zero _ _ hB,unsignedCoeff_zero _ _ hB]

noncomputable section
variable (k : Type*) [Field k]

theorem embed_outside (p : Bool) (v : Idx→k) (q : ChainIndex Bool)
    (h : ¬ ∃ i : Idx, orbitChain p i=q) : orbitEmbed k p v q=0 := by
  have hx : (Finsupp.lapply q).comp (orbitEmbed k p)=0 := by
    apply (Pi.basisFun k Idx).ext
    intro i
    rw [LinearMap.comp_apply,orbitEmbed_basis]
    change symbol k Bool (orbitChain p i).1 (orbitChain p i).2 q=0
    have he : orbitChain p i≠q := fun he=>h ⟨i,he⟩
    simp [coeff_symbol,he]
  exact LinearMap.congr_fun hx v

/-- Equality on actual chains, not merely projected coefficients. -/
theorem actual_transport (p : Bool) :
    (trueD k).comp (orbitEmbed k p)=
      (orbitEmbed k (!p)).comp (matrixD k p).mulVecLin := by
  apply (Pi.basisFun k Idx).ext
  intro j
  ext q
  by_cases h : ∃ i : Idx, orbitChain (!p) i=q
  · obtain ⟨i,rfl⟩ := h
    have h1 := congrFun (LinearMap.congr_fun (signedMatrix_actual_read k p) ((Pi.basisFun k Idx) j)) i
    have h2 := congrFun (LinearMap.congr_fun (orbitRead_embed k (!p))
      ((matrixD k p).mulVecLin ((Pi.basisFun k Idx) j))) i
    exact h1.trans h2.symm
  · rw [LinearMap.comp_apply,orbitEmbed_basis,trueD_coeff,dCoeff_outside p j q h,Int.cast_zero]
    symm
    exact embed_outside k (!p) _ q h

/-- True supported subspace of normalized chains on this orbit.
The coordinate map is an isomorphism onto precisely that space. -/
def actualOrbit (p : Bool) : Submodule k (WordChain k Bool) :=
  Finsupp.supported k k (Set.range (orbitChain p))
def orbitLinearEquiv (p : Bool) : (Idx→k) ≃ₗ[k] actualOrbit k p := by
  let e : (Idx→k) →ₗ[k] actualOrbit k p :=
    (orbitEmbed k p).codRestrict (actualOrbit k p) (fun v=> by
      rw [actualOrbit,Finsupp.mem_supported]
      intro q hq
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hq) (embed_outside k p v q hn))
  apply LinearEquiv.ofBijective e
  constructor
  · intro a b hab
    have H := congrArg (orbitRead k p) (congrArg Subtype.val hab)
    change orbitRead k p (orbitEmbed k p a)=orbitRead k p (orbitEmbed k p b) at H
    simpa only [← LinearMap.comp_apply,orbitRead_embed,LinearMap.id_apply] using H
  · intro v
    refine ⟨orbitRead k p v.val,?_⟩
    apply Subtype.ext
    ext q
    change orbitEmbed k p (orbitRead k p v.val) q=v.val q
    by_cases h : ∃ i : Idx, orbitChain p i=q
    · obtain ⟨i,rfl⟩ := h
      exact congrFun (LinearMap.congr_fun (orbitRead_embed k p) (orbitRead k p v.val)) i
    · rw [embed_outside k p _ q h]
      have hv : (↑v.val.support : Set (ChainIndex Bool)) ⊆ Set.range (orbitChain p) := by
        have H := v.property
        change v.val∈Finsupp.supported k k (Set.range (orbitChain p)) at H
        rw [Finsupp.mem_supported] at H
        exact H
      exact Finsupp.notMem_support_iff.mp (fun hq=>h (hv hq)) |>.symm

/-- Identify normalized tensor chains of the real unital associative free
algebra over any field; the tensor basis is the word-bar basis. -/
abbrev Free := FreeAlgebra k Bool
def realBasis : Basis (List Bool) k (Free k) :=
  MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution.algebra_word_basis k Bool
theorem real_unit : realBasis k []=1 :=
  MathLibrary.HomologicalAlgebra.HochschildMarkedLetterExample.empty_word k
def tensorBasis (n : ℕ) : Basis (GradeIndex Bool n) k (BarTensor k (Free k) n) :=
  bar_tensor_basis k Bool (Free k) (realBasis k) (real_unit k) n
def tensorEquiv (n : ℕ) : BarTensor k (Free k) n ≃ₗ[k] grade k Bool n :=
  bar_tensor_equiv k Bool (Free k) (realBasis k) (real_unit k) n
theorem tensorBasis_word (n : ℕ) (c : GradeIndex Bool n) :
    (tensorEquiv k n (tensorBasis k n c)).val=symbol k Bool c.val.1 c.val.2 := by
  rw [tensorBasis,tensorEquiv,bar_tensor_equiv_basis,grade_basis_symbol]

theorem signedConnes_grade (n : ℕ) {v : WordChain k Bool} (hv : v∈grade k Bool n) :
    signedConnes k v∈grade k Bool (n+1) := by
  apply grade_map_of_symbols k Bool (signedConnes k) n (n+1) _ hv
  intro u ws hn
  rw [show signedConnes k (symbol k Bool u ws)=_ from signedConnes_symbol k (u,ws)]
  have hs (q : ChainIndex Bool) (hq : q∈actualConnesFaces (u,ws)) :
      symbol k Bool q.1 q.2∈grade k Bool (n+1) := by
    have h := actualConnes_degree (u,ws) q hq
    change q.2.length=ws.length+1 at h
    rw [hn] at h
    simpa only [h] using symbol_grade k Bool q.1 q.2
  have hsum (fs : List (ChainIndex Bool)) (hh : ∀ q∈fs, symbol k Bool q.1 q.2∈grade k Bool (n+1)) :
      (fs.map (fun q=>symbol k Bool q.1 q.2)).sum∈grade k Bool (n+1) := by
    induction fs with
    | nil => exact (grade k Bool (n+1)).zero_mem
    | cons q qs ih =>
      exact Submodule.add_mem _ (hh q (by simp)) (ih (fun t ht=>hh t (by simp [ht])))
  have halt (fs : List (ChainIndex Bool)) (hh : ∀ q∈fs, symbol k Bool q.1 q.2∈grade k Bool (n+1)) :
      alternating_sum k Bool fs∈grade k Bool (n+1) := by
    induction fs with
    | nil => exact (grade k Bool (n+1)).zero_mem
    | cons q qs ih =>
      exact Submodule.sub_mem _ (hh q (by simp)) (ih (fun t ht=>hh t (by simp [ht])))
  split
  · exact hsum _ hs
  · exact halt _ hs

/-- Actual signed Connes linear map on the tensor groups. -/
def signedTensorConnes (n : ℕ) : BarTensor k (Free k) n →ₗ[k] BarTensor k (Free k) (n+1) :=
  (tensorEquiv k (n+1)).symm.toLinearMap.comp
    ((((signedConnes k).comp (grade k Bool n).subtype).codRestrict
      (grade k Bool (n+1)) (fun v=>signedConnes_grade k n v.property)).comp
      (tensorEquiv k n).toLinearMap)
theorem tensorConnes_formula (n : ℕ) (c : GradeIndex Bool n) :
    (tensorEquiv k (n+1) (signedTensorConnes k n (tensorBasis k n c))).val =
      if c.val.2.length%2=0 then ((actualConnesFaces c.val).map (fun q=>symbol k Bool q.1 q.2)).sum
      else alternating_sum k Bool (actualConnesFaces c.val) := by
  unfold signedTensorConnes
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  change signedConnes k (tensorEquiv k n (tensorBasis k n c)).val=_
  rw [tensorBasis_word,signedConnes_symbol]

end
def evenZ : Matrix Idx Idx ℤ := !![1,(-1),(-1),0,(-1),0,0,0,0,0,0,0,0,0,0,0;0,1,0,(-1),0,(-1),0,0,0,0,0,0,1,0,0,0;0,0,2,1,0,0,(-1),0,0,0,0,0,0,1,0,0;0,0,0,1,1,1,1,0,0,1,0,0,0,0,1,0;0,0,0,1,0,0,1,(-1),0,0,0,0,0,1,0,0;0,0,0,0,0,1,0,1,0,0,0,1,0,0,1,0;0,0,0,1,0,0,1,(-1),0,0,0,0,0,1,0,0;0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1;0,0,0,0,0,0,0,0,1,(-1),(-1),0,(-1),0,0,0;0,0,0,0,1,0,0,0,0,1,0,(-1),0,(-1),0,0;0,0,0,0,0,1,0,0,0,0,2,1,0,0,(-1),0;0,1,0,0,0,0,1,0,0,0,0,1,1,1,1,0;0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,(-1);0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,1;0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,(-1);0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1]
theorem evenZ_exact : signedMatrix false=evenZ := by decide
def oddZ : Matrix Idx Idx ℤ := !![0,1,0,1,0,0,0,0,0,(-1),0,(-1),0,0,0,0;0,1,0,0,1,1,0,0,0,0,0,(-1),0,0,0,0;0,0,0,0,(-1),0,1,0,0,0,0,0,0,0,0,0;0,0,0,0,1,0,0,1,0,0,0,0,0,(-1),0,0;0,0,0,1,0,(-1),(-1),0,0,(-1),0,0,0,0,0,0;0,0,0,0,0,1,0,(-1),0,0,0,0,0,0,(-1),0;0,0,0,0,(-1),0,1,1,0,0,0,0,0,0,0,(-1);0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,(-2);0,(-1),0,(-1),0,0,0,0,0,1,0,1,0,0,0,0;0,0,0,(-1),0,0,0,0,0,1,0,0,1,1,0,0;0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,1,0;0,0,0,0,0,(-1),0,0,0,0,0,0,1,0,0,1;0,(-1),0,0,0,0,0,0,0,0,0,1,0,(-1),(-1),0;0,0,0,0,0,0,(-1),0,0,0,0,0,0,1,0,(-1);0,0,0,0,0,0,0,(-1),0,0,0,0,(-1),0,1,1;0,0,0,0,0,0,0,(-2),0,0,0,0,0,0,0,2]
theorem oddZ_exact : signedMatrix true=oddZ := by decide
def negZ : Matrix Idx Idx ℤ := !![0,(-1),(-1),0,(-1),0,0,0,0,0,0,0,0,0,0,0;0,1,0,(-1),0,(-1),0,0,0,0,0,0,1,0,0,0;0,0,2,1,0,0,(-1),0,0,0,0,0,0,1,0,0;0,0,0,1,1,1,1,0,0,1,0,0,0,0,1,0;0,0,0,1,0,0,1,(-1),0,0,0,0,0,1,0,0;0,0,0,0,0,1,0,1,0,0,0,1,0,0,1,0;0,0,0,1,0,0,1,(-1),0,0,0,0,0,1,0,0;0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1;0,0,0,0,0,0,0,0,0,(-1),(-1),0,(-1),0,0,0;0,0,0,0,1,0,0,0,0,1,0,(-1),0,(-1),0,0;0,0,0,0,0,1,0,0,0,0,2,1,0,0,(-1),0;0,1,0,0,0,0,1,0,0,0,0,1,1,1,1,0;0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,(-1);0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,1;0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,(-1);0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1]
theorem negZ_exact : negMatrix=negZ := by decide

theorem signed_composites :
    signedMatrix true * signedMatrix false=0 ∧
    signedMatrix false * signedMatrix true=0 ∧
    signedMatrix true * negMatrix=0 := by
  rw [evenZ_exact,oddZ_exact,negZ_exact]
  refine ⟨?_,?_,?_⟩ <;> decide

theorem neg_zero_columns (i j : Idx) (hj : colShape 2 false j=0) :
    negMatrix i j=0 := by simp [negMatrix,hj]

noncomputable section
variable (k : Type*) [Field k]

theorem zero_map_product (A B : Matrix Idx Idx ℤ) (h : A*B=0) :
    A.map (Int.castRingHom k)*B.map (Int.castRingHom k)=0 := by
  rw [← Matrix.map_mul,h]
  ext i j
  simp

theorem d_squared (p : Bool) : (matrixD k (!p)).mulVecLin.comp (matrixD k p).mulVecLin=0 := by
  rw [← Matrix.mulVecLin_mul]
  have h : matrixD k (!p)*matrixD k p=0 := by
    cases p
    · exact zero_map_product k _ _ signed_composites.1
    · exact zero_map_product k _ _ signed_composites.2.1
  rw [h]
  simp

abbrev NegSpace := ActiveSpace k 2 false (fun s=>s≠0)
def negIn : NegSpace k →ₗ[k] (Idx→k) :=
  (matrixNeg k).mulVecLin.comp (NegSpace k).subtype

theorem neg_range : (negIn k).range=(matrixNeg k).mulVecLin.range := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨cutActive k 2 false (fun s=>s≠0) x,?_⟩
    funext i
    change (matrixNeg k).mulVecLin (cutActive k 2 false (fun s=>s≠0) x).val i = (matrixNeg k).mulVecLin x i
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change matrixNeg k i j * (cutActive k 2 false (fun s=>s≠0) x).val j =_
    have hcut : (cutActive k 2 false (fun s=>s≠0) x).val j =
        if colShape 2 false j≠0 then x j else 0 := by
      classical
      by_cases he : colShape 2 false j≠0 <;> simp [cutActive,he]
    rw [hcut]
    by_cases hj : colShape 2 false j=0
    · have hz : matrixNeg k i j=0 := by
        change ((negMatrix i j:ℤ):k)=0
        rw [neg_zero_columns _ _ hj,Int.cast_zero]
      simp [hz]
    · simp [hj]

theorem negative_true (v : NegSpace k) :
    orbitEmbed k true (negIn k v)=trueD k (orbitEmbed k false v.val) := by
  have h : (matrixNeg k).mulVecLin v.val=(matrixD k false).mulVecLin v.val := by
    funext i
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : colShape 2 false j=0
    · have hv := v.property j (not_not.mpr hj)
      simp [hv]
    · simp [matrixNeg,matrixD,negMatrix,hj]
  change orbitEmbed k true ((matrixNeg k).mulVecLin v.val)=_
  rw [h]
  exact (LinearMap.congr_fun (actual_transport k false) v.val).symm

theorem neg_squared : (matrixD k true).mulVecLin.comp (negIn k)=0 := by
  have h : matrixD k true * matrixNeg k=0 :=
    zero_map_product k _ _ signed_composites.2.2
  rw [negIn,← LinearMap.comp_assoc,← Matrix.mulVecLin_mul,h]
  simp

abbrev HPzero := ActualHomology k (matrixD k false).mulVecLin (matrixD k true).mulVecLin (d_squared k true)
abbrev HCnegativeOne := ActualHomology k (matrixD k true).mulVecLin (negIn k) (neg_squared k)

/-- The kernel/image dimension identity is valid for either characteristic. -/
theorem actual_dim_sum {V E W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup E] [Module k E] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] [FiniteDimensional k E]
    (dout : E →ₗ[k] W) (din : V →ₗ[k] E) (h : dout.comp din=0) :
    finrank k (ActualHomology k dout din h)+finrank k din.range+finrank k dout.range=finrank k E := by
  have hker : (boundaries k dout din h).ker=din.ker := by
    ext v
    change (boundaries k dout din h v=0) ↔ (din v=0)
    constructor
    · intro h0; exact congrArg Subtype.val h0
    · intro h0; exact Subtype.ext h0
  have hr : finrank k (boundaries k dout din h).range=finrank k din.range := by
    have a := LinearMap.finrank_range_add_finrank_ker (boundaries k dout din h)
    have b := LinearMap.finrank_range_add_finrank_ker din
    rw [hker] at a
    omega
  have h1 := Submodule.finrank_quotient_add_finrank (boundaries k dout din h).range
  have h2 := LinearMap.finrank_range_add_finrank_ker dout
  rw [hr] at h1
  change finrank k (ActualHomology k dout din h)+finrank k din.range=finrank k dout.ker at h1
  omega

theorem orbit_dim : finrank k (Idx→k)=16 := by simp

theorem dimensions_of_ranks (a b c : ℕ)
    (ha : (matrixD k false).rank=a) (hb : (matrixD k true).rank=b)
    (hc : (matrixNeg k).rank=c) :
    finrank k (HPzero k)+a+b=16 ∧ finrank k (HCnegativeOne k)+b+c=16 := by
  have he := actual_dim_sum k (matrixD k false).mulVecLin (matrixD k true).mulVecLin (d_squared k true)
  have hn := actual_dim_sum k (matrixD k true).mulVecLin (negIn k) (neg_squared k)
  rw [orbit_dim] at he hn
  rw [neg_range] at hn
  change finrank k (HPzero k)+(matrixD k true).rank+(matrixD k false).rank=16 at he
  change finrank k (HCnegativeOne k)+(matrixNeg k).rank+(matrixD k true).rank=16 at hn
  rw [ha,hb] at he
  rw [hb,hc] at hn
  omega

theorem d_eq_zmod [CharP k 2] (p : Bool) :
    matrixD k p = kMatrix k 2 (parityKind p) := by
  have h : (signedMatrix p).map (Int.castRingHom (ZMod 2))=fullMatrix 2 (parityKind p) := by
    cases p
    · rw [evenZ_exact]; decide
    · rw [oddZ_exact]; decide
  rw [kMatrix,← h]
  ext i j
  change ((signedMatrix p i j:ℤ):k)=scalarHom k ((signedMatrix p i j:ℤ):ZMod 2)
  rw [map_intCast]
theorem neg_eq_zmod [CharP k 2] : matrixNeg k=kMatrix k 2 .negIncoming := by
  have h : negMatrix.map (Int.castRingHom (ZMod 2))=fullMatrix 2 .negIncoming := by
    rw [negZ_exact]; decide
  rw [kMatrix,← h]
  ext i j
  change ((negMatrix i j:ℤ):k)=scalarHom k ((negMatrix i j:ℤ):ZMod 2)
  rw [map_intCast]

theorem characteristic_two_dimensions [CharP k 2] :
    finrank k (HPzero k)=1 ∧ finrank k (HCnegativeOne k)=1 := by
  have he : (matrixD k false).rank=8 := by rw [d_eq_zmod]; exact rank_2_evenOdd k
  have ho : (matrixD k true).rank=7 := by rw [d_eq_zmod]; exact rank_2_oddEven k
  have hn : (matrixNeg k).rank=8 := by rw [neg_eq_zmod]; exact rank_2_negIncoming k
  have H := dimensions_of_ranks k 8 7 8 he ho hn
  omega


/-- Integral certificates with denominator at most two: after genuine
field transport, divide by two to get left and right inverses. -/
theorem integral_rank [CharZero k] {r : ℕ} (A : Matrix Idx Idx ℤ)
    (U : Matrix Idx (Fin r) ℤ) (V : Matrix (Fin r) Idx ℤ)
    (L : Matrix (Fin r) Idx ℤ) (R : Matrix Idx (Fin r) ℤ)
    (hUV : U*V=A+A) (hLU : L*U=1+1) (hVR : V*R=1+1) :
    Matrix.rank (A.map (Int.castRingHom k))=r := by
  let f := Int.castRingHom k
  have htwo : (2:k)≠0 := by norm_num
  have hUVk : U.map f*V.map f=(2:k) • A.map f := by
    rw [← Matrix.map_mul,hUV,Matrix.map_add f (map_add f),two_smul]
  have hLUk : L.map f*U.map f=(2:k) • (1:Matrix (Fin r) (Fin r) k) := by
    rw [← Matrix.map_mul,hLU,Matrix.map_add f (map_add f),Matrix.map_one _ (map_zero _) (map_one _),two_smul]
  have hVRk : V.map f*R.map f=(2:k) • (1:Matrix (Fin r) (Fin r) k) := by
    rw [← Matrix.map_mul,hVR,Matrix.map_add f (map_add f),Matrix.map_one _ (map_zero _) (map_one _),two_smul]
  let Vk := (2:k)⁻¹ • V.map f
  let Lk := (2:k)⁻¹ • L.map f
  have hv : U.map f*Vk=A.map f := by
    dsimp [Vk]; rw [Matrix.mul_smul,hUVk,smul_smul,inv_mul_cancel₀ htwo,one_smul]
  have hl : Lk*U.map f=1 := by
    dsimp [Lk]; rw [Matrix.smul_mul,hLUk,smul_smul,inv_mul_cancel₀ htwo,one_smul]
  have hr : Vk*R.map f=1 := by
    dsimp [Vk]; rw [Matrix.smul_mul,hVRk,smul_smul,inv_mul_cancel₀ htwo,one_smul]
  have hlow : (Lk*A.map f)*R.map f=1 := by
    rw [← hv,← Matrix.mul_assoc,Matrix.mul_assoc (Lk*U.map f),hl,hr,mul_one]
  apply Nat.le_antisymm
  · rw [← hv]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (U.map f))
  · have he := (Matrix.rank_mul_le_left (Lk*A.map f) (R.map f)).trans
        (Matrix.rank_mul_le_right Lk (A.map f))
    rw [hlow,Matrix.rank_one,Fintype.card_fin] at he
    exact he

theorem rank_zero_even [CharZero k] : (matrixD k false).rank=9 := by
  let U : Matrix Idx (Fin 9) ℤ := !![1,(-1),(-1),0,(-1),0,0,0,0;0,1,0,(-1),0,(-1),0,0,0;0,0,2,1,0,0,0,0,0;0,0,0,1,1,1,0,0,0;0,0,0,1,0,0,(-1),0,0;0,0,0,0,0,1,1,0,0;0,0,0,1,0,0,(-1),0,0;0,0,0,0,0,0,1,0,0;0,0,0,0,0,0,0,1,(-1);0,0,0,0,1,0,0,0,0;0,0,0,0,0,1,0,0,2;0,1,0,0,0,0,0,0,0;0,0,0,0,0,1,0,0,0;0,0,0,1,0,0,0,0,0;0,0,0,0,0,1,0,0,0;0,0,0,0,0,0,1,0,0]
  let V : Matrix (Fin 9) Idx ℤ := !![2,0,0,0,0,0,0,0,0,2,0,0,2,0,2,(-1);0,2,0,0,0,0,2,0,0,0,0,2,2,2,2,0;0,0,2,0,0,0,(-2),0,0,0,0,0,0,0,0,(-1);0,0,0,2,0,0,2,0,0,0,0,0,0,2,0,2;0,0,0,0,2,0,0,0,0,2,0,(-2),0,(-2),0,0;0,0,0,0,0,2,0,0,0,0,0,2,0,0,2,(-2);0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2;0,0,0,0,0,0,0,0,2,(-2),0,0,(-2),0,(-2),1;0,0,0,0,0,0,0,0,0,0,2,0,0,0,(-2),1]
  let L : Matrix (Fin 9) Idx ℤ := !![2,2,1,2,(-1),0,0,(-1),0,0,0,0,0,0,0,0;0,2,0,0,2,2,0,0,0,0,0,0,0,0,0,0;0,0,1,0,(-1),0,0,(-1),0,0,0,0,0,0,0,0;0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0;0,0,0,2,(-2),(-2),0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,2,0,(-2),0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0;0,0,0,0,0,(-1),0,1,2,0,1,0,0,0,0,0;0,0,0,0,0,(-1),0,1,0,0,1,0,0,0,0,0]
  let R : Matrix Idx (Fin 9) ℤ := !![1,0,0,0,0,0,0,0,0;0,1,0,0,0,0,0,0,0;0,0,1,0,0,0,0,0,0;0,0,0,1,0,0,0,0,0;0,0,0,0,1,0,0,0,0;0,0,0,0,0,1,0,0,0;0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,1,0,0;0,0,0,0,0,0,0,1,0;0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,1;0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0]
  have h1 : U*V=evenZ+evenZ := by decide
  have h2 : L*U=1+1 := by decide
  have h3 : V*R=1+1 := by decide
  rw [matrixD,evenZ_exact]
  exact integral_rank k evenZ U V L R h1 h2 h3

theorem rank_zero_odd [CharZero k] : (matrixD k true).rank=7 := by
  let U : Matrix Idx (Fin 7) ℤ := !![1,1,0,0,0,0,0;1,0,1,1,0,0,0;0,0,(-1),0,1,0,0;0,0,1,0,0,1,0;0,1,0,(-1),(-1),0,0;0,0,0,1,0,(-1),0;0,0,(-1),0,1,1,0;0,0,0,0,0,2,0;(-1),(-1),0,0,0,0,0;0,(-1),0,0,0,0,1;0,0,0,0,0,0,(-1);0,0,0,(-1),0,0,1;(-1),0,0,0,0,0,0;0,0,0,0,(-1),0,0;0,0,0,0,0,(-1),(-1);0,0,0,0,0,(-2),0]
  let V : Matrix (Fin 7) Idx ℤ := !![0,2,0,0,0,0,0,0,0,0,0,(-2),0,2,2,0;0,0,0,2,0,0,0,0,0,(-2),0,0,0,(-2),(-2),0;0,0,0,0,2,0,0,0,0,0,0,0,0,(-2),0,2;0,0,0,0,0,2,0,0,0,0,0,0,0,0,(-2),(-2);0,0,0,0,0,0,2,0,0,0,0,0,0,(-2),0,2;0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,(-2);0,0,0,0,0,0,0,0,0,0,0,0,2,0,(-2),0]
  let L : Matrix (Fin 7) Idx ℤ := !![0,2,0,(-2),0,(-2),0,0,0,0,0,0,0,0,0,0;2,(-2),0,2,0,2,0,0,0,0,0,0,0,0,0,0;0,0,2,2,0,0,(-2),0,0,0,0,0,0,0,0,0;0,0,(-2),0,0,2,2,0,0,0,0,0,0,0,0,0;0,0,4,2,0,0,(-2),0,0,0,0,0,0,0,0,0;0,0,(-2),0,0,0,2,0,0,0,0,0,0,0,0,0;2,(-2),0,2,0,2,0,0,0,2,0,0,0,0,0,0]
  let R : Matrix Idx (Fin 7) ℤ := !![0,0,0,0,0,0,0;1,0,0,0,0,0,0;0,0,0,0,0,0,0;0,1,0,0,0,0,0;0,0,1,0,0,0,0;0,0,0,1,0,0,0;0,0,0,0,1,0,0;0,0,0,0,0,1,0;0,0,0,0,0,0,0;0,0,0,0,0,0,0;0,0,0,0,0,0,0;0,0,0,0,0,0,0;0,0,0,0,0,0,1;0,0,0,0,0,0,0;0,0,0,0,0,0,0;0,0,0,0,0,0,0]
  have h1 : U*V=oddZ+oddZ := by decide
  have h2 : L*U=1+1 := by decide
  have h3 : V*R=1+1 := by decide
  rw [matrixD,oddZ_exact]
  exact integral_rank k oddZ U V L R h1 h2 h3

theorem rank_zero_neg [CharZero k] : (matrixNeg k).rank=8 := by
  let U : Matrix Idx (Fin 8) ℤ := !![(-1),(-1),0,(-1),0,0,0,0;1,0,(-1),0,(-1),0,0,0;0,2,1,0,0,0,0,0;0,0,1,1,1,0,1,0;0,0,1,0,0,(-1),0,0;0,0,0,0,1,1,0,0;0,0,1,0,0,(-1),0,0;0,0,0,0,0,1,0,0;0,0,0,0,0,0,(-1),(-1);0,0,0,1,0,0,1,0;0,0,0,0,1,0,0,2;1,0,0,0,0,0,0,0;0,0,0,0,1,0,0,0;0,0,1,0,0,0,0,0;0,0,0,0,1,0,0,0;0,0,0,0,0,1,0,0]
  let V : Matrix (Fin 8) Idx ℤ := !![0,2,0,0,0,0,2,0,0,0,0,2,2,2,2,0;0,0,2,0,0,0,(-2),0,0,0,0,0,0,0,0,(-1);0,0,0,2,0,0,2,0,0,0,0,0,0,2,0,2;0,0,0,0,2,0,0,0,0,0,0,(-2),(-2),(-2),(-2),1;0,0,0,0,0,2,0,0,0,0,0,2,0,0,2,(-2);0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2;0,0,0,0,0,0,0,0,0,2,0,0,2,0,2,(-1);0,0,0,0,0,0,0,0,0,0,2,0,0,0,(-2),1]
  let L : Matrix (Fin 8) Idx ℤ := !![0,2,0,0,2,2,0,0,0,0,0,0,0,0,0,0;0,0,1,0,(-1),0,0,(-1),0,0,0,0,0,0,0,0;0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0;(-2),(-2),(-1),0,(-1),(-2),0,1,0,0,0,0,0,0,0,0;0,0,0,0,0,2,0,(-2),0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0;2,2,1,2,(-1),0,0,(-1),0,0,0,0,0,0,0,0;(-2),(-2),(-1),(-2),1,0,0,1,(-2),0,0,0,0,0,0,0]
  let R : Matrix Idx (Fin 8) ℤ := !![0,0,0,0,0,0,0,0;1,0,0,0,0,0,0,0;0,1,0,0,0,0,0,0;0,0,1,0,0,0,0,0;0,0,0,1,0,0,0,0;0,0,0,0,1,0,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,1,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,0,1,0;0,0,0,0,0,0,0,1;0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0]
  have h1 : U*V=negZ+negZ := by decide
  have h2 : L*U=1+1 := by decide
  have h3 : V*R=1+1 := by decide
  rw [matrixNeg,negZ_exact]
  exact integral_rank k negZ U V L R h1 h2 h3

theorem characteristic_zero_dimensions [CharZero k] :
    finrank k (HPzero k)=0 ∧ finrank k (HCnegativeOne k)=1 := by
  have H := dimensions_of_ranks k 9 7 8 (rank_zero_even k) (rank_zero_odd k) (rank_zero_neg k)
  omega

end

/-- Each actual normalized degree-one tensor contributes one rotation per
letter of its interior word, marking that letter last as in (26.5).
Other odd degrees have zero projection. -/
def markCoeff (i : Fin 2) (c : ChainIndex Bool) : ℤ :=
  match c.2 with
  | [w] => (List.range w.val.length).countP (fun j =>
      (rawOfChain c).flatten.rotate (c.1.length+j+1)==orbitWord i)
  | _ => 0
def markMatrix : Matrix (Fin 2) Idx ℤ := fun i j=>markCoeff i (orbitChain true j)
def markZ : Matrix (Fin 2) Idx ℤ :=
  !![2,2,1,1,0,0,0,0,2,1,1,0,0,0,0,0;
     2,1,1,0,0,0,0,0,2,2,1,1,0,0,0,0]
theorem markZ_exact : markMatrix=markZ := by decide

/-- Augmentation of the actual zero-degree component, descending to the
word orbit coinvariants. -/
def augmentMatrix : Matrix (Fin 1) Idx ℤ := fun _ j=>
  if (orbitChain false j).2=[] then 1 else 0
def augmentZ : Matrix (Fin 1) Idx ℤ := !![1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
theorem augmentZ_exact : augmentMatrix=augmentZ := by decide
theorem mark_neg_zero : markMatrix*negMatrix=0 := by
  rw [markZ_exact,negZ_exact]; decide
theorem augment_boundaries_zero : augmentMatrix*signedMatrix true=0 := by
  rw [augmentZ_exact,oddZ_exact]; decide
/-- The projection of actual B on degree-zero xyxy is precisely its
four-term marked rotation norm, with multiplicities retained. -/
theorem actual_rotation_norm_Z (i : Fin 2) :
    (markMatrix*signedMatrix false) i 0=2 := by decide +revert
theorem zero_word_basis :
    orbitChain false 0=([false,true,false,true],[]) := by decide
theorem bar_two_basis :
    orbitChain false 2=([],[⟨[false,true],by decide⟩,⟨[false,true],by decide⟩]) := by decide
theorem bar_one_basis :
    orbitChain true 2=([false,true],[⟨[false,true],by decide⟩]) := by decide

/-- The finite degree indexing is the actual Laurent exponent rule, not
a two-term-model comparison. Every relevant term has its unique u power. -/
theorem periodic_total_degree (p : Bool) (i : Idx) (n : ℤ)
    (hn : n%2=if p then 1 else 0) :
    ∃! j : ℤ, ((orbitChain p i).2.length:ℤ)-2*j=n := by
  apply (degree_laurent n _).mp
  have h := orbitChain_parity p i
  have h' : ((orbitChain p i).2.length:ℤ)%2=if p then 1 else 0 := by
    exact_mod_cast h
  rw [hn,h']
theorem negative_one_all (i : Idx) (j : ℤ)
    (h : ((orbitChain true i).2.length:ℤ)-2*j=1) : 0≤j := by
  have ha0 : ∀ i : Idx, 1≤(orbitChain true i).2.length := by decide
  have ha := ha0 i
  omega
theorem negative_two_exact (i : Idx) (j : ℤ)
    (h : ((orbitChain false i).2.length:ℤ)-2*j=2) :
    0≤j ↔ colShape 2 false i≠0 := by
  have H : ∀ i : Idx, 2≤(orbitChain false i).2.length ↔ colShape 2 false i≠0 := by decide
  rw [← H]
  omega

noncomputable section
variable (k : Type*) [Field k]

def markProjection : (Idx→k) →ₗ[k] (Fin 2→k) :=
  (markMatrix.map (Int.castRingHom k)).mulVecLin
def augmentProjection : (Idx→k) →ₗ[k] (Fin 1→k) :=
  (augmentMatrix.map (Int.castRingHom k)).mulVecLin

theorem map_matrix_zero {m n t : Type*} [Fintype n]
    (A : Matrix m n ℤ) (B : Matrix n t ℤ) (h : A*B=0) :
    A.map (Int.castRingHom k)*B.map (Int.castRingHom k)=0 := by
  rw [← Matrix.map_mul,h,Matrix.map_zero _ (map_zero _)]

theorem mark_annihilates : (markProjection k).comp (negIn k)=0 := by
  rw [markProjection,negIn,← LinearMap.comp_assoc,← Matrix.mulVecLin_mul,matrixNeg,
    map_matrix_zero k markMatrix negMatrix mark_neg_zero]
  simp
theorem augment_annihilates : (augmentProjection k).comp (matrixD k true).mulVecLin=0 := by
  rw [augmentProjection,← Matrix.mulVecLin_mul,matrixD,
    map_matrix_zero k augmentMatrix (signedMatrix true) augment_boundaries_zero]
  simp

theorem actual_norm_projection :
    markProjection k ((matrixD k false).mulVecLin (Pi.single 0 1))=normVector k := by
  rw [markProjection,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,matrixD,← Matrix.map_mul]
  rw [Matrix.mulVec_single]
  funext i
  rw [rotation_norm]
  simp only [MulOpposite.op_one,one_smul,Matrix.col_apply,Matrix.map_apply]
  change (((markMatrix*signedMatrix false) i 0:ℤ):k)=_
  rw [actual_rotation_norm_Z]
  fin_cases i <;> norm_num

def hpVector : Idx→k := Pi.single 0 1+Pi.single 2 1
def negVector : Idx→k := Pi.single 2 1

theorem negative_cycle : (matrixD k true).mulVecLin (negVector k)=0 := by
  rw [negVector,Matrix.mulVecLin_apply,Matrix.mulVec_single]
  funext i
  have hz : oddZ i 2=0 := by decide +revert
  simp [matrixD,oddZ_exact,Matrix.col,hz]

theorem periodic_cycle [CharP k 2] : (matrixD k false).mulVecLin (hpVector k)=0 := by
  rw [hpVector,map_add,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single,Matrix.mulVec_single]
  have hz : ∀ i : Idx, evenZ i 0+evenZ i 2=if i=2 then 2 else 0 := by decide
  funext i
  simp only [MulOpposite.op_one,one_smul,Pi.add_apply,Pi.zero_apply,Matrix.col_apply,matrixD,evenZ_exact,Matrix.map_apply]
  change (((evenZ i 0:ℤ):k)+((evenZ i 2:ℤ):k))=0
  rw [← Int.cast_add,hz]
  by_cases h:i=2
  · rw [if_pos h,Int.cast_ofNat]
    exact CharP.cast_eq_zero k 2
  · simp [h]

/-- Explicitly these cycles are xy[xy] and, in the periodic totalization,
xyxy + u 1[xy|xy]. The latter has bottom coinvariant [xyxy]. -/
theorem negative_representative :
    orbitEmbed k true (negVector k)=symbol k Bool [false,true] [⟨[false,true],by decide⟩] := by
  rw [negVector,← Pi.basisFun_apply,orbitEmbed_basis,bar_one_basis]
theorem periodic_representative :
    orbitEmbed k false (hpVector k)=symbol k Bool [false,true,false,true] []+
      symbol k Bool [] [⟨[false,true],by decide⟩,⟨[false,true],by decide⟩] := by
  rw [hpVector,map_add,← Pi.basisFun_apply,orbitEmbed_basis,zero_word_basis,
    ← Pi.basisFun_apply,orbitEmbed_basis,bar_two_basis]

theorem negative_projects_sigma : markProjection k (negVector k)=![1,1] := by
  rw [markProjection,negVector,Matrix.mulVecLin_apply,Matrix.mulVec_single]
  funext i
  fin_cases i <;> simp [markZ_exact,markZ,Matrix.col]

theorem periodic_projects_coinvariant : augmentProjection k (hpVector k)=![1] := by
  rw [augmentProjection,hpVector,map_add,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_single,Matrix.mulVec_single]
  funext i
  fin_cases i
  simp [augmentZ_exact,augmentZ,Matrix.col]

def negativeClass : HCnegativeOne k :=
  Submodule.Quotient.mk ⟨negVector k,LinearMap.mem_ker.mpr (negative_cycle k)⟩
def periodicClass [CharP k 2] : HPzero k :=
  Submodule.Quotient.mk ⟨hpVector k,LinearMap.mem_ker.mpr (periodic_cycle k)⟩

theorem negative_class_nonzero : negativeClass k≠0 := by
  intro h
  unfold negativeClass at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩ := h
  have he : negIn k v=negVector k := congrArg Subtype.val hv
  have hz := LinearMap.congr_fun (mark_annihilates k) v
  change markProjection k (negIn k v)=0 at hz
  rw [he,negative_projects_sigma] at hz
  exact one_ne_zero (congrFun hz 0)
theorem periodic_class_nonzero [CharP k 2] : periodicClass k≠0 := by
  intro h
  unfold periodicClass at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩ := h
  have he : (matrixD k true).mulVecLin v=hpVector k := congrArg Subtype.val hv
  have hz := LinearMap.congr_fun (augment_annihilates k) v
  change augmentProjection k ((matrixD k true).mulVecLin v)=0 at hz
  rw [he,periodic_projects_coinvariant] at hz
  exact one_ne_zero (congrFun hz 0)

theorem full_char_zero [CharZero k] :
    finrank k (HPzero k)=0 ∧ finrank k (HCnegativeOne k)=1 ∧
      negativeClass k≠0 ∧ markProjection k (negVector k)=![1,1] :=
  ⟨(characteristic_zero_dimensions k).1,(characteristic_zero_dimensions k).2,
    negative_class_nonzero k,negative_projects_sigma k⟩

theorem full_char_two [CharP k 2] :
    finrank k (HPzero k)=1 ∧ finrank k (HCnegativeOne k)=1 ∧
      periodicClass k≠0 ∧ negativeClass k≠0 ∧
      augmentProjection k (hpVector k)=![1] ∧ markProjection k (negVector k)=![1,1] :=
  ⟨(characteristic_two_dimensions k).1,(characteristic_two_dimensions k).2,
    periodic_class_nonzero k,negative_class_nonzero k,periodic_projects_coinvariant k,negative_projects_sigma k⟩

end
end MathLibrary.HomologicalAlgebra.AlternatingWordMixedOrbit
