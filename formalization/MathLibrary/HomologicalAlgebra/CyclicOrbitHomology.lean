import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The mixed two-term complex of a cyclic word orbit

A nonempty orbit of length L is indexed by Fin L, with the cyclic
rotation acting by translation. The length of the entire word is s L;
its norm sums over every starting position, not just distinct words.
-/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Finset
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.CyclicOrbitHomology
noncomputable section
universe u
variable (k : Type u) [Field k] (l : ℕ)

local notation "L" => l+1
abbrev E := Fin (l+1) → k

def epsilon : E k l →ₗ[k] k := ∑ i : Fin L, LinearMap.proj i

def sigma : k →ₗ[k] E k l where
  toFun v := fun _ => v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem epsilon_apply (v : E k l) : epsilon k l v = ∑ i, v i := by
  simp [epsilon,LinearMap.sum_apply]

@[simp] theorem sigma_apply (a : k) (i : Fin L) : sigma k l a i = a := rfl

theorem sigma_injective : Function.Injective (sigma k l) := fun _ _ h => congrFun h 0

theorem epsilon_surjective : Function.Surjective (epsilon k l) := by
  intro v
  refine ⟨fun i => if i=0 then v else 0,?_⟩
  rw [epsilon_apply,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Rotation on orbit coefficients. Number the words in reverse order of
physical rotation, so shifting the coefficient index forward implements
rotation on basis words. -/
def rotateBy (j : ℕ) : E k l →ₗ[k] E k l where
  toFun v := fun i => v (i + Fin.ofNat L j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rotateBy_apply (j : ℕ) (v : E k l) (i : Fin L) :
    rotateBy k l j v i = v (i + Fin.ofNat L j) := rfl

def boundary : E k l →ₗ[k] E k l := LinearMap.id - rotateBy k l 1

@[simp] theorem boundary_apply (v : E k l) (i : Fin L) :
    boundary k l v i = v i - v (i+1) := rfl

/-- Sum over all m starting positions of the word. -/
def rotationNorm (m : ℕ) : E k l →ₗ[k] E k l :=
  ∑ j : Fin m, rotateBy k l j.val

@[simp] theorem rotateBy_sum (j : ℕ) (v : E k l) :
    epsilon k l (rotateBy k l j v) = epsilon k l v := by
  rw [epsilon_apply,epsilon_apply]
  exact Fintype.sum_equiv (Equiv.addRight (Fin.ofNat L j)) _ _ (fun _ => rfl)

/-- Repeated rotations contribute exactly s copies of every orbit word,
regardless of whether the orbit length vanishes in the field. -/
theorem rotationNorm_multiple (s : ℕ) :
    rotationNorm k l (s*L) = (s:k) • (sigma k l).comp (epsilon k l) := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [rotationNorm,LinearMap.sum_apply,Finset.sum_apply,rotateBy_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,Pi.smul_apply,sigma_apply,smul_eq_mul,epsilon_apply]
  have h := Fintype.sum_equiv (finProdFinEquiv : Fin s × Fin L ≃ Fin (s*L))
    (fun j => v (i+j.2)) (fun j => v (i+Fin.ofNat L j.val)) (by
      intro j
      change v (i+j.2) = v (i+Fin.ofNat L (finProdFinEquiv j).val)
      apply congrArg v
      apply congrArg (fun x : Fin L => i+x)
      apply Fin.ext
      simp [finProdFinEquiv, Fin.ofNat, Nat.add_mod, Nat.mod_eq_of_lt j.2.isLt])
  rw [← h, Fintype.sum_prod_type]
  have hsum : (∑ j : Fin L, v (i+j)) = ∑ j, v j :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  simp [hsum]

/-- The rotation difference has zero coefficient sum. -/
theorem epsilon_boundary : (epsilon k l).comp (boundary k l) = 0 := by
  apply LinearMap.ext
  intro v
  change epsilon k l (v - rotateBy k l 1 v) = 0
  rw [map_sub,rotateBy_sum,sub_self]

/-- A vector fixed by the one-step rotation has constant coefficients. -/
theorem boundary_kernel_constant (v : E k l) (h : boundary k l v = 0) :
    ∀ i, v i = v 0 := by
  have hs : ∀ i, v i = v (i+1) := by
    intro i
    exact sub_eq_zero.mp (congrFun h i)
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hstep : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      simp [Fin.add_def,Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
    rw [← hstep]
    exact (hs i.castSucc).symm.trans ih

theorem boundary_kernel : LinearMap.ker (boundary k l) = LinearMap.range (sigma k l) := by
  ext v
  constructor
  · intro hv
    refine ⟨v 0,?_⟩
    funext i
    exact (boundary_kernel_constant k l v hv i).symm
  · rintro ⟨r,rfl⟩
    change boundary k l (sigma k l r) = 0
    funext i
    simp

/-- An explicit primitive for a sum-zero vector. -/
def prefixPrimitive (v : E k l) : E k l :=
  fun i => -(∑ j ∈ range i.val, v (Fin.ofNat L j))

theorem boundary_prefix (v : E k l) (hv : epsilon k l v = 0) :
    boundary k l (prefixPrimitive k l v) = v := by
  funext i
  rw [boundary_apply]
  by_cases hi : i = Fin.last l
  · subst i
    rw [← finRotate_succ_apply, finRotate_last]
    have hv' : (∑ j ∈ range L, v (Fin.ofNat L j)) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      rw [epsilon_apply] at hv
      convert hv using 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [Finset.sum_range_succ] at hv'
    unfold prefixPrimitive
    simp only [Fin.val_last,Fin.val_zero,range_zero,sum_empty,neg_zero,sub_zero]
    have h : Fin.ofNat L l = Fin.last l := by
      apply Fin.ext
      simp [Fin.ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_self l)]
    rw [h] at hv'
    exact neg_eq_of_add_eq_zero_left (by simpa [add_comm] using hv')
  · have he : (i+1).val = i.val+1 := by
      rw [← finRotate_succ_apply,coe_finRotate,if_neg hi]
    unfold prefixPrimitive
    rw [he,Finset.sum_range_succ]
    have he' : Fin.ofNat L i.val = i := by
      apply Fin.ext
      simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
    rw [he']
    ring

theorem boundary_image : LinearMap.range (boundary k l) = LinearMap.ker (epsilon k l) := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact LinearMap.congr_fun (epsilon_boundary k l) w
  · intro hv
    exact ⟨prefixPrimitive k l v,boundary_prefix k l v hv⟩

/-- The mixed-complex second operator indexed by repetition number. -/
def norm (s : ℕ) := rotationNorm k l (s*L)

lemma norm_apply (s : ℕ) (v : E k l) (i : Fin L) :
    norm k l s v i = (s:k) * epsilon k l v := by
  rw [norm,rotationNorm_multiple]
  rfl

lemma norm_zero (s : ℕ) (h : (s:k)=0) : norm k l s = 0 := by
  rw [norm,rotationNorm_multiple,h,zero_smul]

lemma boundary_norm (s : ℕ) : (boundary k l).comp (norm k l s) = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  change boundary k l (norm k l s v) i = 0
  rw [boundary_apply,norm_apply,norm_apply,sub_self]

lemma norm_boundary (s : ℕ) : (norm k l s).comp (boundary k l) = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  change norm k l s (boundary k l v) i = 0
  rw [norm_apply]
  have := LinearMap.congr_fun (epsilon_boundary k l) v
  change epsilon k l (boundary k l v) = 0 at this
  rw [this,mul_zero]

lemma norm_kernel (s : ℕ) (h : (s:k)≠0) :
    LinearMap.ker (norm k l s) = LinearMap.ker (epsilon k l) := by
  ext v
  constructor
  · intro hv
    have hv0 := congrFun (show norm k l s v = 0 from hv) 0
    rw [norm_apply] at hv0
    exact (mul_eq_zero.mp hv0).resolve_left h
  · intro hv
    change norm k l s v = 0
    funext i
    rw [norm_apply,show epsilon k l v = 0 from hv,mul_zero]
    rfl

lemma norm_image (s : ℕ) (h : (s:k)≠0) :
    LinearMap.range (norm k l s) = LinearMap.range (sigma k l) := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨(s:k)*epsilon k l w,?_⟩
    funext i
    exact (norm_apply k l s w i).symm
  · rintro ⟨c,rfl⟩
    obtain ⟨w,hw⟩ := epsilon_surjective k l ((s:k)⁻¹*c)
    refine ⟨w,?_⟩
    funext i
    rw [norm_apply,hw,sigma_apply,← mul_assoc,mul_inv_cancel₀ h,one_mul]

/-- The kernel of b is identified with the orbit-sum line. -/
def kernelBoundaryEquiv : k ≃ₗ[k] LinearMap.ker (boundary k l) := by
  let f : k →ₗ[k] LinearMap.ker (boundary k l) := (sigma k l).codRestrict _ (by
    intro a
    rw [boundary_kernel]
    exact ⟨a,rfl⟩)
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    exact sigma_injective k l (congrArg Subtype.val hab)
  · intro v
    have hv := v.2
    have hv' : v.val ∈ LinearMap.range (sigma k l) := (boundary_kernel k l) ▸ hv
    obtain ⟨c,hc⟩ := hv'
    exact ⟨c,Subtype.ext hc⟩

/-- The cokernel of b is identified with k by coefficient sum, not by the
orbit sum (which can have zero coefficient sum in finite characteristic). -/
def cokernelBoundaryEquiv :
    (E k l ⧸ LinearMap.range (boundary k l)) ≃ₗ[k] k :=
  (Submodule.quotEquivOfEq _ _ (boundary_image k l)).trans
    ((epsilon k l).quotKerEquivOfSurjective (epsilon_surjective k l))

abbrev EObj := ModuleCat.of k (E k l)

def bHom : EObj k l ⟶ EObj k l := ModuleCat.ofHom (boundary k l)
def nHom (s : ℕ) : EObj k l ⟶ EObj k l := ModuleCat.ofHom (norm k l s)

def arrow (s : ℕ) (p : Bool) : EObj k l ⟶ EObj k l := if p then bHom k l else nHom k l s

lemma adjacent_zero (s : ℕ) (p : Bool) : arrow k l s (!p) ≫ arrow k l s p = 0 := by
  cases p with
  | true =>
    change nHom k l s ≫ bHom k l = 0
    apply ModuleCat.hom_ext
    exact boundary_norm k l s
  | false =>
    change bHom k l ≫ nHom k l s = 0
    apply ModuleCat.hom_ext
    exact norm_boundary k l s

/-- The local two-arrow piece of the total complex. p=true means physical
odd degree (outgoing b), p=false means physical even degree (outgoing uB). -/
def interiorShort (s : ℕ) (p : Bool) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (arrow k l s (!p)) (arrow k l s p) (adjacent_zero k l s p)

lemma interiorShort_exact (s : ℕ) (p : Bool) (hs : (s:k)≠0) :
    (interiorShort k l s p).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  cases p with
  | true =>
    change Function.Exact (norm k l s) (boundary k l)
    rw [LinearMap.exact_iff,norm_image k l s hs,boundary_kernel]
  | false =>
    change Function.Exact (boundary k l) (norm k l s)
    rw [LinearMap.exact_iff,boundary_image,norm_kernel k l s hs]

lemma interiorShort_isZero (s : ℕ) (p : Bool) (hs : (s:k)≠0) :
    IsZero (interiorShort k l s p).homology :=
  (ShortComplex.exact_iff_isZero_homology _).1 (interiorShort_exact k l s p hs)

/-- If the repetition count is zero in the field, every interior position
has precisely one copy of k. The two parities have different representatives. -/
def interiorShortEquiv (s : ℕ) (p : Bool) (hs : (s:k)=0) :
    (interiorShort k l s p).homology ≃ₗ[k] k := by
  let S := interiorShort k l s p
  cases p with
  | true =>
    have hf : (interiorShort k l s true).f = 0 := by
      apply ModuleCat.hom_ext
      exact norm_zero k l s hs
    haveI := ShortComplex.isIso_homologyπ (interiorShort k l s true) hf
    exact ((asIso (interiorShort k l s true).homologyπ).symm ≪≫
      (interiorShort k l s true).cyclesIsoKernel ≪≫
      ModuleCat.kernelIsoKer (bHom k l)).toLinearEquiv.trans (kernelBoundaryEquiv k l).symm
  | false =>
    have hg : (interiorShort k l s false).g = 0 := by
      apply ModuleCat.hom_ext
      exact norm_zero k l s hs
    haveI := ShortComplex.isIso_homologyι (interiorShort k l s false) hg
    exact (asIso (interiorShort k l s false).homologyι ≪≫
      (interiorShort k l s false).opcyclesIsoCokernel ≪≫
      ModuleCat.cokernelIsoRangeQuotient (bHom k l)).toLinearEquiv.trans (cokernelBoundaryEquiv k l)

open ComplexShape ZeroObject

def oddInt (n : ℤ) : Bool := decide (n%2=1)

lemma oddInt_next (n : ℤ) : oddInt (n+1) = !(oddInt n) := by
  unfold oddInt
  by_cases h : n%2=1
  · simp [h,show (n+1)%2≠1 by omega]
  · simp [h,show (n+1)%2=1 by omega]

lemma oddInt_prev (n : ℤ) : oddInt (n-1) = !(oddInt n) := by
  unfold oddInt
  by_cases h : n%2=1
  · simp [h,show (n-1)%2≠1 by omega]
  · simp [h,show (n-1)%2=1 by omega]

/-- The actual periodic totalization of the two-term orbit mixed model.
Cochain degree t is physical homological degree -t. For each total degree
there is exactly one u-layer. Odd degrees have outgoing b; even degrees
have outgoing uB (the norm). -/
def periodic (s : ℕ) : CochainComplex (ModuleCat k) ℤ :=
  CochainComplex.of (fun _ : ℤ => EObj k l) (fun n => arrow k l s (oddInt n)) (by
    intro n
    change arrow k l s (oddInt n) ≫ arrow k l s (oddInt (n+1)) = 0
    rw [oddInt_next]
    simpa only [Bool.not_not] using adjacent_zero k l s (!(oddInt n)))

lemma periodic_d (s : ℕ) (t : ℤ) :
    (periodic k l s).d t (t+1) = arrow k l s (oddInt t) := CochainComplex.of_d _ _ _ t

lemma periodic_d_prev (s : ℕ) (t : ℤ) :
    (periodic k l s).d (t-1) t = arrow k l s (!(oddInt t)) := by
  have h : t-1+1=t := by omega
  have hd := periodic_d k l s (t-1)
  rw [h,oddInt_prev] at hd
  exact hd

def periodicHomologyIso (s : ℕ) (t : ℤ) :
    (periodic k l s).homology t ≅ (interiorShort k l s (oddInt t)).homology := by
  let K := periodic k l s
  let e : K.sc' (t-1) t (t+1) ≅ interiorShort k l s (oddInt t) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change (𝟙 _) ≫ arrow k l s (!(oddInt t)) = K.d (t-1) t ≫ (𝟙 _)
        rw [Category.id_comp,Category.comp_id,periodic_d_prev])
      (by
        change (𝟙 _) ≫ arrow k l s (oddInt t) = K.d t (t+1) ≫ (𝟙 _)
        rw [Category.id_comp,Category.comp_id,periodic_d])
  exact K.homologyIsoSc' (t-1) t (t+1) (by simp) (by simp) ≪≫ ShortComplex.homologyMapIso e

/-- Negative and ordinary totalizations are the actual two brutal
truncations of the periodic complex, on the opposite respective sides. -/
def negative (s : ℕ) : CochainComplex (ModuleCat k) ℤ :=
  (periodic k l s).stupidTrunc (embeddingUpIntGE (-1))

def ordinary (s : ℕ) : CochainComplex (ModuleCat k) ℤ :=
  (periodic k l s).stupidTrunc embeddingDownNat

abbrev HP (s : ℕ) (n : ℤ) := (periodic k l s).homology (-n)
abbrev HCminus (s : ℕ) (n : ℤ) := (negative k l s).homology (-n)
abbrev HC (s : ℕ) (n : ℤ) := (ordinary k l s).homology (-n)

/-- The periodic totalization is acyclic whenever the repetition count
is nonzero in the field, including in characteristics dividing L. -/
theorem periodic_isZero (s : ℕ) (n : ℤ) (hs : (s:k)≠0) : IsZero (HP k l s n) :=
  IsZero.of_iso (interiorShort_isZero k l s _ hs) (periodicHomologyIso k l s (-n))

/-- If the repetition count vanishes in the field, each total degree has
one copy of k. -/
def periodicEquiv (s : ℕ) (n : ℤ) (hs : (s:k)=0) : HP k l s n ≃ₗ[k] k :=
  (periodicHomologyIso k l s (-n)).toLinearEquiv.trans (interiorShortEquiv k l s _ hs)

/-- The only removed map at the highest negative-cyclic degree is the
incoming norm. Its actual homology is the kernel of b. -/
def negativeTopCycleEquiv (s : ℕ) : HCminus k l s 1 ≃ₗ[k] LinearMap.ker (boundary k l) := by
  let K := periodic k l s
  let e := embeddingUpIntGE (-1)
  let C := K.restriction e
  let E : (negative k l s).homology (-1) ≅ C.homology 0 :=
    C.extendHomologyIso e (j := 0) (j' := -1) (by simp [e])
  let F : C.cycles 0 ≅ kernel (C.d 0 1) :=
    IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel (i := 0) (j := 1) (by simp))
      (limit.isLimit _)
  have hd : C.d 0 1 = bHom k l := by
    change K.d (-1) (-1+1) = bHom k l
    rw [periodic_d]
    rfl
  exact (E ≪≫ (CochainComplex.isoHomologyπ₀ C).symm ≪≫ F ≪≫
    kernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by simpa only [Iso.refl_hom,Category.id_comp,Category.comp_id] using hd) ≪≫
    ModuleCat.kernelIsoKer (bHom k l)).toLinearEquiv

def negativeTopEquiv (s : ℕ) : HCminus k l s 1 ≃ₗ[k] k :=
  (negativeTopCycleEquiv k l s).trans (kernelBoundaryEquiv k l).symm

/-- All lower negative-cyclic positions retain both adjacent maps. -/
def negativeInteriorIso (s j : ℕ) : HCminus k l s (-(j:ℤ)) ≅ HP k l s (-(j:ℤ)) := by
  let K := periodic k l s
  let e := embeddingUpIntGE (-1)
  let C := K.restriction e
  let E : (negative k l s).homology (-(-(j:ℤ))) ≅ C.homology (j+1) :=
    C.extendHomologyIso e (j := j+1) (by simp [e])
  let F : C.homology (j+1) ≅ K.homology (-(-(j:ℤ))) :=
    K.restrictionHomologyIso e j (j+1) (j+2) (by simp) (by simp)
      (i' := (j:ℤ)-1) (j' := -(-(j:ℤ))) (k' := (j:ℤ)+1)
      (by simp [e]; omega) (by simp [e]) (by simp [e]; omega)
      (by simp) (by simp)
  exact E ≪≫ F

lemma negativeOutside (s : ℕ) (n : ℤ) (hn : 1<n) : IsZero (HCminus k l s n) := by
  change IsZero ((negative k l s).homology (-n))
  apply ShortComplex.isZero_homology_of_isZero_X₂
  apply HomologicalComplex.isZero_stupidTrunc_X
  intro i hi
  simp at hi
  omega

/-- The outgoing norm is removed at the lowest ordinary cyclic degree.
Its actual homology is the cokernel of b. -/
def ordinaryBottomCokernelEquiv (s : ℕ) :
    HC k l s 0 ≃ₗ[k] (E k l ⧸ LinearMap.range (boundary k l)) := by
  let K := periodic k l s
  let e := embeddingDownNat
  let C := K.restriction e
  let E : (ordinary k l s).homology 0 ≅ C.homology 0 :=
    C.extendHomologyIso e (j := 0) (j' := 0) (by simp [e])
  let F : C.opcycles 0 ≅ cokernel (C.d 1 0) :=
    IsColimit.coconePointUniqueUpToIso (C.opcyclesIsCokernel (i := 1) (j := 0) (by simp))
      (colimit.isColimit _)
  have hd : C.d 1 0 = bHom k l := by
    change K.d (-1) (-1+1) = bHom k l
    rw [periodic_d]
    rfl
  exact (E ≪≫ ChainComplex.isoHomologyι₀ C ≪≫ F ≪≫
    cokernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by simpa only [Iso.refl_hom,Category.id_comp,Category.comp_id] using hd) ≪≫
    ModuleCat.cokernelIsoRangeQuotient (bHom k l)).toLinearEquiv

def ordinaryBottomEquiv (s : ℕ) : HC k l s 0 ≃ₗ[k] k :=
  (ordinaryBottomCokernelEquiv k l s).trans (cokernelBoundaryEquiv k l)

/-- Every positive position in ordinary cyclic homology retains both arrows. -/
def ordinaryInteriorIso (s j : ℕ) : HC k l s (↑(j+1):ℤ) ≅ HP k l s (↑(j+1):ℤ) := by
  let K := periodic k l s
  let e := embeddingDownNat
  let C := K.restriction e
  let E : (ordinary k l s).homology (-(↑(j+1):ℤ)) ≅ C.homology (j+1) :=
    C.extendHomologyIso e (j := j+1) rfl
  let F : C.homology (j+1) ≅ K.homology (-(↑(j+1):ℤ)) :=
    K.restrictionHomologyIso e (j+2) (j+1) j (by simp) (by simp)
      (i' := -(↑(j+2):ℤ)) (j' := -(↑(j+1):ℤ)) (k' := -(j:ℤ))
      rfl rfl rfl (by simp; omega) (by simp)
  exact E ≪≫ F

lemma ordinaryOutside (s : ℕ) (n : ℤ) (hn : n<0) : IsZero (HC k l s n) := by
  change IsZero ((ordinary k l s).homology (-n))
  apply ShortComplex.isZero_homology_of_isZero_X₂
  apply HomologicalComplex.isZero_stupidTrunc_X
  intro i hi
  simp at hi
  omega

/-- All lower positions of negative cyclic homology vanish when s≠0. -/
theorem negativeBelow_isZero (s : ℕ) (n : ℤ) (hn : n≤0) (hs : (s:k)≠0) :
    IsZero (HCminus k l s n) := by
  let j := (-n).toNat
  have he : n=-(j:ℤ) := by dsimp [j]; omega
  rw [he]
  exact IsZero.of_iso (periodic_isZero k l s _ hs) (negativeInteriorIso k l s j)

def negativeBelowEquiv (s : ℕ) (n : ℤ) (hn : n≤0) (hs : (s:k)=0) :
    HCminus k l s n ≃ₗ[k] k := by
  let j := (-n).toNat
  have he : n=-(j:ℤ) := by dsimp [j]; omega
  rw [he]
  exact (negativeInteriorIso k l s j).toLinearEquiv.trans (periodicEquiv k l s _ hs)

/-- All positive ordinary-cyclic positions vanish when s≠0. -/
theorem ordinaryAbove_isZero (s : ℕ) (n : ℤ) (hn : 0<n) (hs : (s:k)≠0) :
    IsZero (HC k l s n) := by
  let j := (n-1).toNat
  have he : n=(↑(j+1):ℤ) := by dsimp [j]; omega
  rw [he]
  exact IsZero.of_iso (periodic_isZero k l s _ hs) (ordinaryInteriorIso k l s j)

def ordinaryAboveEquiv (s : ℕ) (n : ℤ) (hn : 0<n) (hs : (s:k)=0) :
    HC k l s n ≃ₗ[k] k := by
  let j := (n-1).toNat
  have he : n=(↑(j+1):ℤ) := by dsimp [j]; omega
  rw [he]
  exact (ordinaryInteriorIso k l s j).toLinearEquiv.trans (periodicEquiv k l s _ hs)

/-- The empty word has trivial mixed differential and occupies only even
degrees in the actual periodic totalization. -/
def emptyPeriodic : CochainComplex (ModuleCat k) ℤ :=
  CochainComplex.of (fun t : ℤ => if (-t)%2=0 then ModuleCat.of k k else 0)
    (fun _ => 0) (by intro; simp)

def emptyNegative : CochainComplex (ModuleCat k) ℤ :=
  (emptyPeriodic k).stupidTrunc (embeddingUpIntGE (-1))

def emptyOrdinary : CochainComplex (ModuleCat k) ℤ :=
  (emptyPeriodic k).stupidTrunc embeddingDownNat

lemma emptyPeriodic_d (i j : ℤ) : (emptyPeriodic k).d i j = 0 := by
  by_cases h : i+1=j
  · subst j
    exact CochainComplex.of_d _ _ _ i
  · exact CochainComplex.of_d_ne _ _ _ h

/-- With both adjacent maps zero, the actual homology is the chain term. -/
def zeroDifferentialHomologyIso {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat k) c) (hd : ∀ i j, K.d i j = 0) (j : ι) :
    K.homology j ≅ K.X j :=
  (K.isoHomologyπ (c.prev j) j rfl (hd _ _)).symm ≪≫
    K.iCyclesIso j (c.next j) rfl (hd _ _)

/-- In the empty-word part, HP has a single k in every even physical
degree, and zero in every odd one. -/
def emptyPeriodicHomologyIso (n : ℤ) :
    (emptyPeriodic k).homology (-n) ≅ (if n%2=0 then ModuleCat.of k k else 0) :=
  zeroDifferentialHomologyIso k (emptyPeriodic k) (emptyPeriodic_d k) (-n) ≪≫
    eqToIso (by
      change (if (-(-n))%2=0 then ModuleCat.of k k else 0) = _
      rw [neg_neg])

/-- Within the support of a brutal truncation, the zero-differential empty
word still has exactly its original chain term as homology. -/
def emptyTruncatedHomologyIso {ι : Type*} {c : ComplexShape ι}
    (e : c.Embedding (up ℤ)) [e.IsRelIff] (i : ι) (n : ℤ) (he : e.f i = -n) :
    ((emptyPeriodic k).stupidTrunc e).homology (-n) ≅
      (if n%2=0 then ModuleCat.of k k else 0) := by
  let C := (emptyPeriodic k).restriction e
  let E : ((emptyPeriodic k).stupidTrunc e).homology (-n) ≅ C.homology i :=
    C.extendHomologyIso e he
  let F := zeroDifferentialHomologyIso k C (fun i j => emptyPeriodic_d k (e.f i) (e.f j)) i
  exact E ≪≫ F ≪≫ (emptyPeriodic k).restrictionXIso e he ≪≫
    eqToIso (by
      change (if (-(-n))%2=0 then ModuleCat.of k k else 0) = _
      rw [neg_neg])

/-- The negative empty-word contribution is k exactly in nonpositive
even degrees; in the support n≤1 this is the even-degree criterion. -/
def emptyNegativeWithin (n : ℤ) (hn : n≤1) :
    (emptyNegative k).homology (-n) ≅ (if n%2=0 then ModuleCat.of k k else 0) := by
  let j := (1-n).toNat
  exact emptyTruncatedHomologyIso k (embeddingUpIntGE (-1)) j n (by
    simp [j]
    omega)

lemma emptyNegativeOutside (n : ℤ) (hn : 1<n) :
    IsZero ((emptyNegative k).homology (-n)) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  apply HomologicalComplex.isZero_stupidTrunc_X
  intro i hi
  simp at hi
  omega

/-- The ordinary empty-word contribution is k exactly in nonnegative
even degrees, and zero otherwise. -/
def emptyOrdinaryWithin (n : ℤ) (hn : 0≤n) :
    (emptyOrdinary k).homology (-n) ≅ (if n%2=0 then ModuleCat.of k k else 0) := by
  let j := n.toNat
  exact emptyTruncatedHomologyIso k embeddingDownNat j n (by
    simp [j]
    omega)

lemma emptyOrdinaryOutside (n : ℤ) (hn : n<0) :
    IsZero ((emptyOrdinary k).homology (-n)) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  apply HomologicalComplex.isZero_stupidTrunc_X
  intro i hi
  simp at hi
  omega

/-- The preceding periodic computation gives an exact vanishing criterion,
not just a sufficient condition. -/
theorem periodic_isZero_iff (s : ℕ) (n : ℤ) :
    IsZero (HP k l s n) ↔ (s:k)≠0 := by
  constructor
  · intro h hs
    haveI := ModuleCat.subsingleton_of_isZero h
    haveI : Subsingleton k := (periodicEquiv k l s n hs).symm.injective.subsingleton
    exact zero_ne_one (Subsingleton.elim (0:k) 1)
  · exact periodic_isZero k l s n

/-! The finite-cycle coordinates above are not an assumption about a word.
For every nonempty actual list of letters, the distinct rotations are
canonically enumerated by the least positive period. -/

section WordOrbit
variable {α : Type u} (w : List α) (hw : 0<w.length)

def wordOrbit := {v : List α // ∃ j : ℕ, w.rotate j = v}

include hw
attribute [local instance] Classical.propDecidable

lemma positive_period_exists : ∃ p : ℕ, 0<p ∧ w.rotate p = w :=
  ⟨w.length,hw,List.rotate_length w⟩

def leastPeriod : ℕ := Nat.find (positive_period_exists w hw)

lemma leastPeriod_pos : 0<leastPeriod w hw := (Nat.find_spec (positive_period_exists w hw)).1
lemma leastPeriod_rotate : w.rotate (leastPeriod w hw) = w :=
  (Nat.find_spec (positive_period_exists w hw)).2
lemma leastPeriod_min (n : ℕ) (hn : 0<n) (hr : w.rotate n = w) : leastPeriod w hw ≤ n :=
  Nat.find_min' (positive_period_exists w hw) ⟨hn,hr⟩
lemma leastPeriod_le_length : leastPeriod w hw ≤ w.length :=
  leastPeriod_min w hw _ hw (List.rotate_length w)

lemma leastPeriod_mul_rotate (q : ℕ) : w.rotate (leastPeriod w hw * q) = w := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,← List.rotate_rotate,ih,leastPeriod_rotate w hw]

lemma rotate_mod_leastPeriod (n : ℕ) : w.rotate (n % leastPeriod w hw) = w.rotate n := by
  have he := Nat.mod_add_div n (leastPeriod w hw)
  calc
    _ = (w.rotate (leastPeriod w hw * (n / leastPeriod w hw))).rotate (n % leastPeriod w hw) := by
      rw [leastPeriod_mul_rotate w hw]
    _ = _ := by rw [List.rotate_rotate,add_comm,he]

lemma leastPeriod_dvd_iff_rotate (n : ℕ) : leastPeriod w hw ∣ n ↔ w.rotate n = w := by
  constructor
  · rintro ⟨q,rfl⟩
    exact leastPeriod_mul_rotate w hw q
  · intro he
    apply Nat.dvd_of_mod_eq_zero
    by_contra hz
    have hr : w.rotate (n%leastPeriod w hw) = w := (rotate_mod_leastPeriod w hw n).trans he
    have hle := leastPeriod_min w hw _ (Nat.pos_of_ne_zero hz) hr
    have hlt := Nat.mod_lt n (leastPeriod_pos w hw)
    omega

/-- The actual word length is precisely a multiple of its number of
distinct cyclic rotations. -/
theorem word_period_divides_length : leastPeriod w hw ∣ w.length :=
  (leastPeriod_dvd_iff_rotate w hw _).2 (List.rotate_length w)

lemma distinct_period_rotations (i j : Fin (leastPeriod w hw))
    (he : w.rotate i.val = w.rotate j.val) : i=j := by
  apply Fin.ext
  wlog hij : i.val ≤ j.val generalizing i j
  · exact (this j i he.symm (by omega)).symm
  have hi : i.val ≤ w.length := i.isLt.le.trans (leastPeriod_le_length w hw)
  have h := congrArg (fun v : List α => v.rotate (w.length-i.val)) he
  change (w.rotate i.val).rotate (w.length-i.val) = (w.rotate j.val).rotate (w.length-i.val) at h
  rw [List.rotate_rotate,List.rotate_rotate,show i.val+(w.length-i.val)=w.length by omega,
    List.rotate_length,show j.val+(w.length-i.val)=w.length+(j.val-i.val) by omega,
    ← List.rotate_rotate,List.rotate_length] at h
  by_contra hne
  have hpos : 0<j.val-i.val := by omega
  have hm := leastPeriod_min w hw _ hpos h.symm
  have hlt := j.isLt
  omega

/-- All distinct genuine rotations of the word are enumerated once. -/
def actualOrbitEquiv : Fin (leastPeriod w hw) ≃ wordOrbit w :=
  Equiv.ofBijective (fun i => ⟨w.rotate i.val,⟨i.val,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact distinct_period_rotations w hw i j (congrArg Subtype.val h)
    · rintro ⟨v,j,rfl⟩
      refine ⟨⟨j % leastPeriod w hw,Nat.mod_lt _ (leastPeriod_pos w hw)⟩,?_⟩
      exact Subtype.ext (rotate_mod_leastPeriod w hw j))

lemma actualOrbitEquiv_word (i : Fin (leastPeriod w hw)) :
    (actualOrbitEquiv w hw i).val = w.rotate i.val := rfl

/-- Translation on the finite coordinates is the genuine repeated rotation
of the original word. This ties the cyclic-coefficient model to actual
words without assuming their minimal period or characteristic. -/
theorem actualOrbitEquiv_rotate (i j : Fin (leastPeriod w hw)) :
    letI : NeZero (leastPeriod w hw) := ⟨Nat.ne_of_gt (leastPeriod_pos w hw)⟩
    (actualOrbitEquiv w hw (i+j)).val = ((actualOrbitEquiv w hw i).val).rotate j.val := by
  letI : NeZero (leastPeriod w hw) := ⟨Nat.ne_of_gt (leastPeriod_pos w hw)⟩
  simp only [actualOrbitEquiv_word,Fin.val_add,List.rotate_rotate]
  exact rotate_mod_leastPeriod w hw _

/-- The repetition count is recovered from the actual word. -/
def wordRepetitions : ℕ := w.length / leastPeriod w hw

lemma word_length_eq_repetitions : w.length = wordRepetitions w hw * leastPeriod w hw := by
  rw [wordRepetitions,Nat.div_mul_cancel (word_period_divides_length w hw)]

lemma wordRepetitions_pos : 0 < wordRepetitions w hw := by
  have h := word_length_eq_repetitions w hw
  by_contra hz
  have he : wordRepetitions w hw = 0 := by omega
  rw [he,zero_mul] at h
  omega

/-- The natural-number index l of the previously constructed E is L-1. -/
def wordOrbitIndex := leastPeriod w hw-1

lemma wordOrbitIndex_succ : wordOrbitIndex w hw+1 = leastPeriod w hw := by
  unfold wordOrbitIndex
  have := leastPeriod_pos w hw
  omega

def wordEnumeration : Fin (wordOrbitIndex w hw+1) ≃ wordOrbit w :=
  (finCongr (wordOrbitIndex_succ w hw)).trans (actualOrbitEquiv w hw)

lemma wordEnumeration_word (i : Fin (wordOrbitIndex w hw+1)) :
    (wordEnumeration w hw i).val = w.rotate i.val := rfl

/-- Actual word orbit vectors and their finite coefficient coordinates. -/
def wordVectorEquiv : (wordOrbit w → k) ≃ₗ[k] E k (wordOrbitIndex w hw) where
  toFun v := fun i => v (wordEnumeration w hw i)
  invFun v := fun o => v ((wordEnumeration w hw).symm o)
  left_inv v := by funext; simp
  right_inv v := by funext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback of the genuine left rotation on the actual orbit. On basis
coefficients this is the reverse rotation, which is rho in b=1-rho. -/
def wordRotate (j : ℕ) (o : wordOrbit w) : wordOrbit w :=
  ⟨o.val.rotate j,by
    obtain ⟨r,hr⟩ := o.2
    exact ⟨r+j,by rw [← List.rotate_rotate,hr]⟩⟩

def wordRotateLinear (j : ℕ) : (wordOrbit w → k) →ₗ[k] (wordOrbit w → k) where
  toFun v := fun o => v (wordRotate w j o)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The previous rotation operator on E is exactly the coefficient
operator of this concrete word orbit, not a stipulated bijection. -/
theorem wordVectorEquiv_rotation (j : ℕ) (v : wordOrbit w → k) :
    wordVectorEquiv k w hw (wordRotateLinear k w j v) =
      rotateBy k (wordOrbitIndex w hw) j (wordVectorEquiv k w hw v) := by
  funext i
  change v (wordRotate w j (wordEnumeration w hw i)) =
    v (wordEnumeration w hw (i+Fin.ofNat (wordOrbitIndex w hw+1) j))
  apply congrArg v
  apply Subtype.ext
  change (wordEnumeration w hw i).val.rotate j =
    (wordEnumeration w hw (i+Fin.ofNat (wordOrbitIndex w hw+1) j)).val
  rw [wordEnumeration_word,wordEnumeration_word,List.rotate_rotate,Fin.val_add]
  change w.rotate (i.val+j) = w.rotate ((i.val+j%(wordOrbitIndex w hw+1))%(wordOrbitIndex w hw+1))
  have hmod : (i.val+j%(wordOrbitIndex w hw+1))%(wordOrbitIndex w hw+1) =
      (i.val+j)%leastPeriod w hw := by
    rw [Nat.add_mod_mod]
    exact congrArg (fun n => (i.val+j)%n) (wordOrbitIndex_succ w hw)
  rw [hmod]
  exact (rotate_mod_leastPeriod w hw _).symm

/-- Norm over every starting position of the actual list, transported to
its genuine orbit coefficient coordinates. -/
def actualWordNorm : (wordOrbit w → k) →ₗ[k] (wordOrbit w → k) :=
  ∑ j : Fin w.length, wordRotateLinear k w j.val

theorem actualWordNorm_coordinates (v : wordOrbit w → k) :
    wordVectorEquiv k w hw (actualWordNorm k w v) =
      norm k (wordOrbitIndex w hw) (wordRepetitions w hw) (wordVectorEquiv k w hw v) := by
  simp only [actualWordNorm,LinearMap.sum_apply,map_sum,wordVectorEquiv_rotation,norm,rotationNorm]
  have h : wordRepetitions w hw * (wordOrbitIndex w hw+1) = w.length := by
    rw [wordOrbitIndex_succ,← word_length_eq_repetitions]
  rw [h]

/-- Exact scalar in the rotation norm for every actual nonempty word. -/
theorem actualWordNorm_multiplicity (v : wordOrbit w → k) (i : Fin (wordOrbitIndex w hw+1)) :
    wordVectorEquiv k w hw (actualWordNorm k w v) i =
      (wordRepetitions w hw:k) * epsilon k (wordOrbitIndex w hw) (wordVectorEquiv k w hw v) := by
  rw [actualWordNorm_coordinates,norm_apply]

/-- The genuine word's periodic-model contribution is nonzero precisely
when the characteristic divides its repetition count. -/
theorem wordPeriodic_isZero_iff_char (p : ℕ) [CharP k p] (n : ℤ) :
    IsZero (HP k (wordOrbitIndex w hw) (wordRepetitions w hw) n) ↔
      ¬ p ∣ wordRepetitions w hw := by
  rw [periodic_isZero_iff]
  exact not_congr (CharP.cast_eq_zero_iff k p _)

/-- Every nonempty word has vanishing periodic-model contribution in
characteristic zero. -/
theorem wordPeriodic_isZero_charZero [CharZero k] (n : ℤ) :
    IsZero (HP k (wordOrbitIndex w hw) (wordRepetitions w hw) n) :=
  periodic_isZero k _ _ n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (wordRepetitions_pos w hw)))

end WordOrbit

end
end MathLibrary.HomologicalAlgebra.CyclicOrbitHomology
