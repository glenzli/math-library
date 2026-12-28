import MathLibrary.HomologicalAlgebra.CyclicOrbitHomology
import MathLibrary.HomologicalAlgebra.AlternatingWordMixedOrbit

/-! Exercise 27.4: the actual degreewise Laurent quotient of the
two-term mixed orbit model. No assertion of general bar-to-small-model
mixed quasi-isomorphism is made here. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.OrdinaryOrbitLaurentQuotient
open MathLibrary.HomologicalAlgebra.CyclicOrbitHomology
open MathLibrary.HomologicalAlgebra.LengthFourMixedOrbits (ActualHomology boundaries)
open Module Set
universe u

noncomputable section
variable (k : Type u) [Field k] {α : Type u} (w : List α) (hw : 0<w.length)

abbrev Coeff := wordOrbit w → k
def wordB : Coeff k w →ₗ[k] Coeff k w := LinearMap.id-wordRotateLinear k w 1
def augmentation : Coeff k w →ₗ[k] k :=
  (epsilon k (wordOrbitIndex w hw)).comp (wordVectorEquiv k w hw).toLinearMap
def orbitSum : k →ₗ[k] Coeff k w :=
  (wordVectorEquiv k w hw).symm.toLinearMap.comp (sigma k (wordOrbitIndex w hw))
theorem b_coord (v : Coeff k w) :
    wordVectorEquiv k w hw (wordB k w v)=
      boundary k (wordOrbitIndex w hw) (wordVectorEquiv k w hw v) := by
  change wordVectorEquiv k w hw (v-wordRotateLinear k w 1 v)=_
  rw [map_sub,wordVectorEquiv_rotation]
  rfl

theorem augmentation_surj : Function.Surjective (augmentation k w hw) :=
  (epsilon_surjective k (wordOrbitIndex w hw)).comp (wordVectorEquiv k w hw).surjective
theorem orbitSum_apply (a:k) (o:wordOrbit w) : orbitSum k w hw a o=a := rfl
theorem orbitSum_inj : Function.Injective (orbitSum k w hw) := by
  intro a b h
  let o : wordOrbit w := ⟨w,⟨0,by simp⟩⟩
  exact congrFun h o

theorem wordB_range :
    (wordB k w).range=(augmentation k w hw).ker := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    change epsilon k (wordOrbitIndex w hw) (wordVectorEquiv k w hw (wordB k w x))=0
    rw [b_coord]
    exact LinearMap.congr_fun (epsilon_boundary k (wordOrbitIndex w hw)) _
  · intro hv
    have he : wordVectorEquiv k w hw v ∈ (boundary k (wordOrbitIndex w hw)).range := by
      rw [boundary_image]
      exact hv
    obtain ⟨x,hx⟩ := he
    refine ⟨(wordVectorEquiv k w hw).symm x,(wordVectorEquiv k w hw).injective ?_⟩
    rwa [b_coord,LinearEquiv.apply_symm_apply]
theorem wordB_kernel : (wordB k w).ker=(orbitSum k w hw).range := by
  ext v
  constructor
  · intro hv
    have he : wordVectorEquiv k w hw v ∈ (boundary k (wordOrbitIndex w hw)).ker := by
      change boundary k (wordOrbitIndex w hw) (wordVectorEquiv k w hw v)=0
      rw [← b_coord,show wordB k w v=0 from hv,map_zero]
    rw [boundary_kernel] at he
    obtain ⟨a,ha⟩ := he
    refine ⟨a,(wordVectorEquiv k w hw).injective ?_⟩
    change (wordVectorEquiv k w hw) ((wordVectorEquiv k w hw).symm (sigma k (wordOrbitIndex w hw) a))=_
    rwa [LinearEquiv.apply_symm_apply]
  · rintro ⟨a,rfl⟩
    change wordB k w (orbitSum k w hw a)=0
    apply (wordVectorEquiv k w hw).injective
    rw [b_coord,map_zero]
    change boundary k (wordOrbitIndex w hw) ((wordVectorEquiv k w hw) ((wordVectorEquiv k w hw).symm _))=0
    rw [LinearEquiv.apply_symm_apply]
    have h : sigma k (wordOrbitIndex w hw) a ∈ (boundary k (wordOrbitIndex w hw)).ker := by
      rw [boundary_kernel]
      exact ⟨a,rfl⟩
    exact h

theorem norm_actual (v : Coeff k w) :
    actualWordNorm k w v=orbitSum k w hw ((wordRepetitions w hw:k)*augmentation k w hw v) := by
  apply (wordVectorEquiv k w hw).injective
  rw [actualWordNorm_coordinates]
  funext i
  rw [norm_apply]
  change _ = ((wordVectorEquiv k w hw) ((wordVectorEquiv k w hw).symm _)) i
  rw [LinearEquiv.apply_symm_apply]
  rfl
theorem wordNorm_kernel (hs : (wordRepetitions w hw:k)≠0) :
    (actualWordNorm k w).ker=(augmentation k w hw).ker := by
  ext v
  change actualWordNorm k w v=0 ↔ augmentation k w hw v=0
  rw [norm_actual,← map_zero (orbitSum k w hw),(orbitSum_inj k w hw).eq_iff,mul_eq_zero]
  exact or_iff_right hs
include hw in
theorem wordB_norm : (wordB k w).comp (actualWordNorm k w)=0 := by
  apply LinearMap.ext
  intro v
  change wordB k w (actualWordNorm k w v)=0
  rw [norm_actual k w hw]
  have h : orbitSum k w hw ((wordRepetitions w hw:k)*augmentation k w hw v) ∈ (wordB k w).ker := by
    rw [wordB_kernel k w hw]
    exact ⟨_,rfl⟩
  exact h
include hw in
theorem wordNorm_B : (actualWordNorm k w).comp (wordB k w)=0 := by
  apply LinearMap.ext
  intro v
  change actualWordNorm k w (wordB k w v)=0
  rw [norm_actual k w hw]
  have h : wordB k w v ∈ (augmentation k w hw).ker := by rw [← wordB_range];exact ⟨v,rfl⟩
  rw [show augmentation k w hw (wordB k w v)=0 from h,mul_zero,map_zero]

/-- Each actual basis is a particular distinct rotated word, not σ. -/
def wordBasis (o:wordOrbit w) : Coeff k w := by
  classical
  exact fun t=>if t=o then 1 else 0
theorem basis_augmentation (o:wordOrbit w) : augmentation k w hw (wordBasis k w o)=1 := by
  classical
  let j:Fin (wordOrbitIndex w hw+1) := (wordEnumeration w hw).symm o
  change epsilon k (wordOrbitIndex w hw) (wordVectorEquiv k w hw (wordBasis k w o))=1
  rw [epsilon_apply,Finset.sum_eq_single j]
  · change wordBasis k w o (wordEnumeration w hw j)=1
    simp [wordBasis,j]
  · intro i _ hi
    change wordBasis k w o (wordEnumeration w hw i)=0
    have he : wordEnumeration w hw i≠o := by
      intro h
      apply hi
      apply (wordEnumeration w hw).injective
      rw [h,show wordEnumeration w hw j=o by simp [j]]
    simp [wordBasis,he]
  · simp

end

/-- A genuine homogeneous term of M((u)): the chain degree is 0 or 1,
and the integer exponent satisfies d-2j=n. -/
@[ext] structure Layer (n:ℤ) where
  d : ℤ
  exponent : ℤ
  degree_mem : d=0 ∨ d=1
  total_degree : d-2*exponent=n

def canonical (n:ℤ) : Layer n :=
  ⟨n%2,-(n/2),by omega,by omega⟩
theorem layer_unique (n:ℤ) (a b:Layer n) : a=b := by
  apply Layer.ext
  · have ha:=a.total_degree
    have hb:=b.total_degree
    rcases a.degree_mem with h|h <;> rcases b.degree_mem with h'|h' <;> omega
  · have ha:=a.total_degree
    have hb:=b.total_degree
    rcases a.degree_mem with h|h <;> rcases b.degree_mem with h'|h' <;> omega
instance layerSubsingleton (n:ℤ) : Subsingleton (Layer n) := ⟨layer_unique n⟩
instance layerInhabited (n:ℤ) : Inhabited (Layer n) := ⟨canonical n⟩
theorem canonical_d (n:ℤ) : (canonical n).d=n%2 := rfl
theorem canonical_exponent (n:ℤ) : (canonical n).exponent=-(n/2) := rfl
theorem canonical_even_prev (n:ℤ) (h:n%2=0) :
    (canonical n).d=0 ∧ (canonical (n-1)).d=1 ∧
      (canonical (n-1)).exponent=(canonical n).exponent+1 := by
  simp only [canonical_d,canonical_exponent]
  omega
theorem canonical_odd_prev (n:ℤ) (h:n%2≠0) :
    (canonical n).d=1 ∧ (canonical (n-1)).d=0 ∧
      (canonical (n-1)).exponent=(canonical n).exponent := by
  simp only [canonical_d,canonical_exponent]
  omega
theorem exponent_nondec (n:ℤ) :
    (canonical n).exponent≤(canonical (n-1)).exponent := by
  by_cases h:n%2=0
  · rw [(canonical_even_prev n h).2.2];omega
  · rw [(canonical_odd_prev n h).2.2]
theorem bottom_degrees :
    (canonical 0).d=0 ∧ (canonical 0).exponent=0 ∧
    (canonical 1).d=1 ∧ (canonical 1).exponent=0 ∧
    (canonical (-1)).d=1 ∧ (canonical (-1)).exponent=1 := by decide

noncomputable section
variable (k : Type u) [Field k] {α : Type u} (w : List α) (hw : 0<w.length)
open Classical

/-- Homogeneous Laurent coefficients on actual exponent-degree labels.
As M has only degrees 0 and 1 there is exactly one such label per degree. -/
abbrev LaurentSpace (n:ℤ) := Layer n →₀ Coeff k w
def laurentCoord (n:ℤ) : LaurentSpace k w n ≃ₗ[k] Coeff k w where
  toFun v := v (canonical n)
  invFun v := Finsupp.single (canonical n) v
  left_inv v := by
    ext i
    have h : i=canonical n := Subsingleton.elim _ _
    subst i
    simp
  right_inv v := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual subspace uM[[u]] is the finitely supported coefficient
subspace with strictly positive u exponent. -/
def positivePowers (n:ℤ) : Submodule k (LaurentSpace k w n) :=
  Finsupp.supported (Coeff k w) k (fun i : Layer n => 0 < i.exponent)

theorem positive_bot (n:ℤ) (h:(canonical n).exponent≤0) :
    positivePowers k w n=⊥ := by
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  apply Finsupp.ext
  intro i
  change v i=0
  have he : i=canonical n := Subsingleton.elim _ _
  have H := (Finsupp.mem_supported k v).mp hv
  have hn : i∉v.support := by
    intro hi
    have hpos := H hi
    change 0 < i.exponent at hpos
    rw [he] at hpos
    omega
  exact (Finsupp.notMem_support_iff.mp hn)

theorem positive_top (n:ℤ) (h:0<(canonical n).exponent) :
    positivePowers k w n=⊤ := by
  apply top_unique
  intro v _
  apply (Finsupp.mem_supported k v).mpr
  intro i _
  have he : i=canonical n := Subsingleton.elim _ _
  change 0 < i.exponent
  rwa [he]

def actualArrow (n:ℤ) : Coeff k w →ₗ[k] Coeff k w :=
  if n%2=0 then actualWordNorm k w else wordB k w

/-- Real homogeneous d=b+uB': b retains the exponent from chain degree 1;
uB' adds one to it from chain degree 0. -/
def laurentD (n:ℤ) : LaurentSpace k w n →ₗ[k] LaurentSpace k w (n-1) :=
  (laurentCoord k w (n-1)).symm.toLinearMap.comp
    ((actualArrow k w n).comp (laurentCoord k w n).toLinearMap)
theorem laurentD_coord (n:ℤ) (v:LaurentSpace k w n) :
    laurentCoord k w (n-1) (laurentD k w n v)=actualArrow k w n (laurentCoord k w n v) := by
  simp [laurentD]
theorem laurentD_monomial (n:ℤ) (v:Coeff k w) :
    laurentD k w n (Finsupp.single (canonical n) v)=
      Finsupp.single (canonical (n-1)) (actualArrow k w n v) := by
  apply (laurentCoord k w (n-1)).injective
  rw [laurentD_coord]
  simp [laurentCoord]
include hw in
theorem arrow_square (n:ℤ) : (actualArrow k w (n-1)).comp (actualArrow k w n)=0 := by
  unfold actualArrow
  by_cases h:n%2=0
  · have hh : (n-1)%2≠0 := by omega
    rw [if_pos h,if_neg hh]
    exact wordB_norm k w hw
  · have hh : (n-1)%2=0 := by omega
    rw [if_neg h,if_pos hh]
    exact wordNorm_B k w hw
include hw in
theorem laurentD_square (n:ℤ) : (laurentD k w (n-1)).comp (laurentD k w n)=0 := by
  apply LinearMap.ext
  intro v
  apply (laurentCoord k w (n-1-1)).injective
  change laurentCoord k w (n-1-1) (laurentD k w (n-1) (laurentD k w n v))=_
  rw [laurentD_coord,laurentD_coord,← LinearMap.comp_apply,arrow_square k w hw]
  simp

theorem positive_closed (n:ℤ) :
    positivePowers k w n ≤ (positivePowers k w (n-1)).comap (laurentD k w n) := by
  intro v hv
  by_cases h:0<(canonical n).exponent
  · have h' : 0<(canonical (n-1)).exponent := h.trans_le (exponent_nondec n)
    change laurentD k w n v∈positivePowers k w (n-1)
    rw [positive_top k w _ h']
    trivial
  · have hz : v=0 := by
      rw [positive_bot k w _ (by omega)] at hv
      exact hv
    subst v
    change laurentD k w n 0∈positivePowers k w (n-1)
    rw [map_zero]
    exact Submodule.zero_mem _

/-- Ordinary cyclic totalization is literally the degreewise quotient
M((u))/uM[[u]], not merely a complex declared zero below degree zero. -/
abbrev Ordinary (n:ℤ) := LaurentSpace k w n ⧸ positivePowers k w n
def ordinaryD (n:ℤ) : Ordinary k w n →ₗ[k] Ordinary k w (n-1) :=
  (positivePowers k w n).mapQ (positivePowers k w (n-1)) (laurentD k w n) (positive_closed k w n)
theorem ordinaryD_mk (n:ℤ) (v:LaurentSpace k w n) :
    ordinaryD k w n (Submodule.Quotient.mk v)=Submodule.Quotient.mk (laurentD k w n v) :=
  Submodule.mapQ_apply _ _ _ _
theorem ordinary_negative_zero : Subsingleton (Ordinary k w (-1)) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  exact positive_top k w (-1) (by decide)

def ordinaryCoord (n:ℤ) (h:(canonical n).exponent≤0) : Ordinary k w n ≃ₗ[k] Coeff k w :=
  ((positivePowers k w n).quotEquivOfEqBot (positive_bot k w n h)).trans (laurentCoord k w n)
theorem ordinaryCoord_mk (n:ℤ) (h:(canonical n).exponent≤0) (v:LaurentSpace k w n) :
    ordinaryCoord k w n h (Submodule.Quotient.mk v)=laurentCoord k w n v := by
  simp [ordinaryCoord,Submodule.quotEquivOfEqBot_apply_mk]
abbrev q0 := ordinaryCoord k w 0 (by decide)
abbrev q1 := ordinaryCoord k w 1 (by decide)

theorem laurentD1_coord (v:LaurentSpace k w 1) :
    laurentCoord k w 0 (laurentD k w 1 v)=wordB k w (laurentCoord k w 1 v) := by
  simpa [actualArrow] using laurentD_coord k w 1 v
theorem laurentD0_coord (v:LaurentSpace k w 0) :
    laurentCoord k w (-1) (laurentD k w 0 v)=actualWordNorm k w (laurentCoord k w 0 v) := by
  simpa [actualArrow] using laurentD_coord k w 0 v

theorem ordinaryD1_coord (v:Ordinary k w 1) :
    q0 k w (ordinaryD k w 1 v)=wordB k w (q1 k w v) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (positivePowers k w 1) v
  rw [ordinaryD_mk]
  change ordinaryCoord k w 0 _ (Submodule.Quotient.mk (laurentD k w 1 x))=
    wordB k w (ordinaryCoord k w 1 _ (Submodule.Quotient.mk x))
  rw [ordinaryCoord_mk,ordinaryCoord_mk]
  exact laurentD1_coord k w x
theorem ordinaryD0_zero : ordinaryD k w 0=0 := by
  haveI : Subsingleton (Ordinary k w (0-1)) := by
    simpa only [show (0:ℤ)-1=(-1) by decide] using ordinary_negative_zero k w
  apply LinearMap.ext
  intro v
  exact Subsingleton.elim _ _
theorem ordinary_square1 : (ordinaryD k w 0).comp (ordinaryD k w 1)=0 := by
  apply LinearMap.ext
  intro v
  change ordinaryD k w 0 (ordinaryD k w 1 v)=0
  rw [ordinaryD0_zero]
  rfl

/-- Genuine augmentation on the degree-zero ordinary quotient. -/
def ordinaryAug : Ordinary k w 0 →ₗ[k] k :=
  (augmentation k w hw).comp (q0 k w).toLinearMap
theorem ordinaryAug_surj : Function.Surjective (ordinaryAug k w hw) :=
  (augmentation_surj k w hw).comp (q0 k w).surjective
theorem ordinary_image : (ordinaryD k w 1).range=(ordinaryAug k w hw).ker := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    change augmentation k w hw (q0 k w (ordinaryD k w 1 x))=0
    rw [ordinaryD1_coord]
    have H : wordB k w (q1 k w x)∈(augmentation k w hw).ker := by
      rw [← wordB_range k w hw]
      exact ⟨_,rfl⟩
    exact H
  · intro hv
    have H : q0 k w v∈(wordB k w).range := by
      rw [wordB_range k w hw]
      exact hv
    obtain ⟨y,hy⟩:=H
    refine ⟨(q1 k w).symm y,(q0 k w).injective ?_⟩
    rwa [ordinaryD1_coord,LinearEquiv.apply_symm_apply]
/-- Actual ordinary H₀ is the kernel/image quotient of the two bottom
arrows, using the literal Laurent quotient. -/
abbrev OrdinaryH0 := ActualHomology k (ordinaryD k w 0) (ordinaryD k w 1) (ordinary_square1 k w)
def cycleAug : (ordinaryD k w 0).ker →ₗ[k] k :=
  (ordinaryAug k w hw).comp (ordinaryD k w 0).ker.subtype
theorem cycleAug_surj : Function.Surjective (cycleAug k w hw) := by
  intro a
  obtain ⟨v,hv⟩ := ordinaryAug_surj k w hw a
  exact ⟨⟨v,by rw [ordinaryD0_zero,LinearMap.ker_zero];trivial⟩,hv⟩
theorem boundaries_eq_kernel :
    (boundaries k (ordinaryD k w 0) (ordinaryD k w 1) (ordinary_square1 k w)).range=
      (cycleAug k w hw).ker := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    change ordinaryAug k w hw (ordinaryD k w 1 z)=0
    have H : ordinaryD k w 1 z∈(ordinaryAug k w hw).ker := by
      rw [← ordinary_image k w hw]
      exact ⟨z,rfl⟩
    exact H
  · intro hv
    have H : v.val∈(ordinaryD k w 1).range := by
      rw [ordinary_image k w hw]
      exact hv
    obtain ⟨z,hz⟩:=H
    exact ⟨z,Subtype.ext hz⟩

def ordinaryH0Equiv : OrdinaryH0 k w ≃ₗ[k] k :=
  (Submodule.quotEquivOfEq _ _ (boundaries_eq_kernel k w hw)).trans
    ((cycleAug k w hw).quotKerEquivOfSurjective (cycleAug_surj k w hw))
include hw in
theorem ordinary_one_dim : finrank k (OrdinaryH0 k w)=1 := by
  rw [(ordinaryH0Equiv k w hw).finrank_eq,Module.finrank_self]

/-- The image of any individual distinct rotated word is a representative
of the single ordinary H₀ generator, even if the orbit length is zero in k. -/
def ordinaryClass (o:wordOrbit w) : OrdinaryH0 k w :=
  Submodule.Quotient.mk ⟨(q0 k w).symm (wordBasis k w o),
    by rw [ordinaryD0_zero,LinearMap.ker_zero];trivial⟩
theorem ordinaryClass_value (o:wordOrbit w) :
    ordinaryH0Equiv k w hw (ordinaryClass k w o)=1 := by
  unfold ordinaryH0Equiv ordinaryClass
  rw [LinearEquiv.trans_apply]
  change (cycleAug k w hw).quotKerEquivOfSurjective (cycleAug_surj k w hw)
    (Submodule.Quotient.mk ⟨_,?_⟩)=1
  rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
  change augmentation k w hw (q0 k w ((q0 k w).symm (wordBasis k w o)))=1
  rw [LinearEquiv.apply_symm_apply,basis_augmentation]
include hw in
theorem ordinaryClass_nonzero (o:wordOrbit w) : ordinaryClass k w o≠0 := by
  intro h
  have H:=ordinaryClass_value k w hw o
  rw [h,map_zero] at H
  exact zero_ne_one H

include hw in
theorem laurent_square1 : (laurentD k w 0).comp (laurentD k w 1)=0 :=
  laurentD_square k w hw 1
abbrev PeriodicH0 := ActualHomology k (laurentD k w 0) (laurentD k w 1) (laurent_square1 k w hw)

/-- At periodic degree zero, a cycle is exactly an element of the kernel
of the actual word rotation norm. If s ≠ 0 this is exactly im b. -/
theorem periodic_cycle_augmentation (hs:(wordRepetitions w hw:k)≠0)
    (v:(laurentD k w 0).ker) : augmentation k w hw (laurentCoord k w 0 v.val)=0 := by
  have h : laurentD k w 0 v.val=0 := v.property
  have H:=laurentD0_coord k w v.val
  rw [h] at H
  have hz : actualWordNorm k w (laurentCoord k w 0 v.val)=0 := by
    rw [← H]
    simp [laurentCoord]
    rfl
  have H' : laurentCoord k w 0 v.val∈(actualWordNorm k w).ker := hz
  rw [wordNorm_kernel k w hw hs] at H'
  exact H'

theorem periodic_boundaries_top (hs:(wordRepetitions w hw:k)≠0) :
    (boundaries k (laurentD k w 0) (laurentD k w 1) (laurent_square1 k w hw)).range=⊤ := by
  apply top_unique
  intro v _
  have H : laurentCoord k w 0 v.val∈(wordB k w).range := by
    rw [wordB_range k w hw]
    exact periodic_cycle_augmentation k w hw hs v
  obtain ⟨y,hy⟩:=H
  refine ⟨(laurentCoord k w 1).symm y,Subtype.ext ?_⟩
  apply (laurentCoord k w 0).injective
  change laurentCoord k w 0 (laurentD k w 1 ((laurentCoord k w 1).symm y))=_
  rwa [laurentD1_coord,LinearEquiv.apply_symm_apply]
theorem periodic_zero (hs:(wordRepetitions w hw:k)≠0) : Subsingleton (PeriodicH0 k w hw) :=
  Submodule.Quotient.subsingleton_iff.mpr (periodic_boundaries_top k w hw hs)

/-- No lift of the nonzero ordinary generator is a periodic cycle; this
rules out merely changing the representative by an incoming boundary. -/
theorem no_periodic_lift (hs:(wordRepetitions w hw:k)≠0)
    (v:LaurentSpace k w 0) (ha:augmentation k w hw (laurentCoord k w 0 v)≠0) :
    laurentD k w 0 v≠0 := by
  intro h
  exact ha (periodic_cycle_augmentation k w hw hs ⟨v,h⟩)
theorem ordinary_basis_not_periodic (hs:(wordRepetitions w hw:k)≠0) (o:wordOrbit w) :
    laurentD k w 0 ((laurentCoord k w 0).symm (wordBasis k w o))≠0 := by
  apply no_periodic_lift k w hw hs
  rw [LinearEquiv.apply_symm_apply,basis_augmentation]
  exact one_ne_zero

theorem full_exercise :
    finrank k (OrdinaryH0 k w)=1 ∧
      (∀ o:wordOrbit w, ordinaryH0Equiv k w hw (ordinaryClass k w o)=1) ∧
      ((wordRepetitions w hw:k)≠0 → Subsingleton (PeriodicH0 k w hw)) :=
  ⟨ordinary_one_dim k w hw,ordinaryClass_value k w hw,periodic_zero k w hw⟩

end
end MathLibrary.HomologicalAlgebra.OrdinaryOrbitLaurentQuotient
