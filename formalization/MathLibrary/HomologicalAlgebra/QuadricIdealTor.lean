import MathLibrary.HomologicalAlgebra.PolynomialNodeTor
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Prime
import Mathlib.Tactic

/-! # The concrete local quadric and the ideal (x,z) with genuine residue Tor -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.QuadricIdealTor
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev Q := Polynomial (Polynomial k)
abbrev P := Polynomial (Q k)
local instance ringQ : CommRing (Q k) := inferInstanceAs (CommRing (Polynomial (Polynomial k)))
local instance ringP : CommRing (P k) := inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial k))))
abbrev xQ : Q k := Polynomial.X
abbrev yQ : Q k := Polynomial.C (Polynomial.X : Polynomial k)
abbrev x0 : P k := Polynomial.C (xQ k)
abbrev y0 : P k := Polynomial.C (yQ k)
abbrev z0 : P k := Polynomial.X

/-- The ordinary three-variable polynomial algebra via genuine standard
Mathlib coordinate equivalences (z, x, y in that order). -/
def threeVariableEquiv : MvPolynomial (Fin 3) k ≃ₐ[k] P k :=
  (MvPolynomial.finSuccEquiv k 2).trans
    (Polynomial.mapAlgEquiv (PolynomialNodeTor.twoVariableEquiv k))

theorem threeVariable_z : threeVariableEquiv k (MvPolynomial.X 0)=z0 k := by
  simp [threeVariableEquiv,MvPolynomial.finSuccEquiv_X_zero]

theorem threeVariable_x : threeVariableEquiv k (MvPolynomial.X 1)=x0 k := by
  change Polynomial.mapAlgEquiv (PolynomialNodeTor.twoVariableEquiv k)
    (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X (Fin.succ (0 : Fin 2))))=_
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [PolynomialNodeTor.twoVariable_y]

theorem threeVariable_y : threeVariableEquiv k (MvPolynomial.X 2)=y0 k := by
  change Polynomial.mapAlgEquiv (PolynomialNodeTor.twoVariableEquiv k)
    (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X (Fin.succ (1 : Fin 2))))=_
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [PolynomialNodeTor.twoVariable_x]

def F0 : P k := (Polynomial.X)^2-Polynomial.C (xQ k*yQ k)
def f0 : P k := x0 k*y0 k-(z0 k)^2

theorem f0_neg : f0 k= -F0 k := by
  rw [f0,F0,map_mul]
  ring

theorem F0_monic : (F0 k).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
theorem F0_degree : (F0 k).degree=2 := Polynomial.degree_X_pow_sub_C (by decide) _
theorem F0_natDegree : (F0 k).natDegree=2 := Polynomial.natDegree_X_pow_sub_C

/-- The constant coefficient has exactly one outer x factor. -/
theorem constant_not_square : -(xQ k*yQ k) ∉
    (Ideal.span ({xQ k} : Set (Q k)))^2 := by
  intro h
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨q,hq⟩ := h
  have hh : -(yQ k)=xQ k*q := mul_left_cancel₀ Polynomial.X_ne_zero (by
    calc
      xQ k*(-yQ k) = -(xQ k*yQ k) := by ring
      _ = xQ k*(xQ k*q) := by rw [hq]; ring)
  have hd : xQ k ∣ -(yQ k) := ⟨q,hh⟩
  rw [Polynomial.X_dvd_iff] at hd
  have hd' : -(Polynomial.X : Polynomial k)=0 := by simpa using hd
  exact Polynomial.X_ne_zero (neg_eq_zero.mp hd')

/-- Actual irreducibility by the standard Eisenstein theorem at the
prime x in k[y][x]. This is an alternative to the monomial embedding
proof in the textbook, with the same true quotient-domain conclusion. -/
theorem F0_irreducible : Irreducible (F0 k) := by
  let J : Ideal (Q k) := Ideal.span ({xQ k} : Set (Q k))
  have hJ : J.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X
  apply Polynomial.irreducible_of_eisenstein_criterion hJ
  · change (F0 k).leadingCoeff ∉ J
    rw [F0_monic k]
    intro h
    exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J h isUnit_one)
  · intro n hn
    rw [F0_degree k] at hn
    have hn' : n<2 := by exact_mod_cast hn
    interval_cases n
    · change (F0 k).coeff 0 ∈ J
      rw [F0,Polynomial.coeff_sub,Polynomial.coeff_X_pow,Polynomial.coeff_C_zero]
      change 0-(xQ k*yQ k) ∈ J
      rw [zero_sub]
      exact J.neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · change (F0 k).coeff 1 ∈ J
      simp [F0,Polynomial.coeff_X_pow]
  · rw [F0_degree]
    norm_num
  · change (F0 k).coeff 0 ∉ J^2
    simpa [F0,Polynomial.coeff_X_pow] using constant_not_square k
  · exact (F0_monic k).isPrimitive

theorem f0_prime : Prime (f0 k) := by
  rw [f0_neg]
  have H : Prime (F0 k) := (F0_irreducible k).prime
  exact Prime.neg H

def relationIdeal : Ideal (P k) := Ideal.span ({f0 k} : Set (P k))
theorem relation_prime : (relationIdeal k).IsPrime :=
  (Ideal.span_singleton_prime (f0_prime k).ne_zero).2 (f0_prime k)

/-- Evaluation at the actual origin of the three-variable affine space. -/
def originEval : P k →+* k :=
  (Polynomial.evalRingHom 0).comp ((Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0))
def origin : Ideal (P k) := RingHom.ker (originEval k)

theorem originEval_surj : Function.Surjective (originEval k) := by
  intro c
  exact ⟨Polynomial.C (Polynomial.C (Polynomial.C c)),by simp [originEval]⟩

local instance originMaximal : (origin k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (originEval k) (originEval_surj k)

local instance originPrime : (origin k).IsPrime := (originMaximal k).isPrime

theorem eval_x0 : originEval k (x0 k)=0 := by simp [originEval]
theorem eval_y0 : originEval k (y0 k)=0 := by simp [originEval]
theorem eval_z0 : originEval k (z0 k)=0 := by simp [originEval]

/-- Strip off a constant coefficient in an actual polynomial ring. -/
theorem split_constant {T : Type*} [CommRing T] (p : Polynomial T) :
    ∃ q, p=Polynomial.C (p.eval 0)+Polynomial.X*q := by
  have h : Polynomial.X ∣ p-Polynomial.C (p.eval 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,Polynomial.coeff_zero_eq_eval_zero,sub_self]
  obtain ⟨q,hq⟩ := h
  exact ⟨q,by linear_combination hq⟩

/-- The localization ideal is exactly (x,y,z), not an arbitrary
specified maximal ideal. -/
theorem origin_span : origin k=Ideal.span ({x0 k,y0 k,z0 k} : Set (P k)) := by
  let J : Ideal (P k) := Ideal.span ({x0 k,y0 k,z0 k} : Set (P k))
  have hx : x0 k∈J := Ideal.subset_span (by simp)
  have hy : y0 k∈J := Ideal.subset_span (by simp)
  have hz : z0 k∈J := Ideal.subset_span (by simp)
  apply le_antisymm
  · intro p hp
    change originEval k p=0 at hp
    obtain ⟨a,ha⟩ := split_constant p
    obtain ⟨b,hb⟩ := split_constant (p.eval 0)
    obtain ⟨c,hc⟩ := split_constant ((p.eval 0).eval 0)
    have he : ((p.eval 0).eval 0).eval 0=0 := hp
    have hP : p=z0 k*a+x0 k*Polynomial.C b+
        y0 k*Polynomial.C (Polynomial.C c) := by
      calc
        p = Polynomial.C (p.eval 0)+z0 k*a := ha
        _ = Polynomial.C (Polynomial.C ((p.eval 0).eval 0)+xQ k*b)+z0 k*a := by rw [← hb]
        _ = Polynomial.C (Polynomial.C (Polynomial.C (((p.eval 0).eval 0).eval 0)+Polynomial.X*c)+xQ k*b)+z0 k*a := by rw [← hc]
        _ = _ := by rw [he]; simp [map_add,map_mul]; ring
    rw [hP]
    exact J.add_mem (J.add_mem (J.mul_mem_right _ hz) (J.mul_mem_right _ hx)) (J.mul_mem_right _ hy)
  · apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact eval_x0 k
    · exact eval_y0 k
    · exact eval_z0 k

theorem eval_f0 : originEval k (f0 k)=0 := by
  rw [f0,map_sub,map_mul,map_pow,eval_x0,eval_y0,eval_z0]
  norm_num

theorem relation_le_origin : relationIdeal k≤origin k := by
  rw [relationIdeal,Ideal.span_le]
  intro p hp
  obtain rfl := Set.mem_singleton_iff.mp hp
  exact eval_f0 k

theorem relation_disjoint : Disjoint ((origin k).primeCompl : Set (P k)) (relationIdeal k : Set (P k)) :=
  Set.disjoint_left.mpr (fun a ha hb => ha (relation_le_origin k hb))

/-- The actual localization at the ideal (x,y,z). -/
abbrev S := Localization.AtPrime (origin k)
local instance ringS : CommRing (S k) := inferInstanceAs (CommRing (Localization.AtPrime (origin k)))
abbrev lred : P k →+* S k := algebraMap (P k) (S k)
abbrev X : S k := lred k (x0 k)
abbrev Y : S k := lred k (y0 k)
abbrev Z : S k := lred k (z0 k)
abbrev f : S k := lred k (f0 k)

theorem f_formula : f k=X k*Y k-Z k^2 := by
  change lred k (x0 k*y0 k-z0 k^2)=_
  rw [map_sub,map_mul,map_pow]

theorem f_ne_zero : f k≠0 := by
  intro h
  have H := IsLocalization.injective (S k) (origin k).primeCompl_le_nonZeroDivisors
  exact (f0_prime k).ne_zero (H (h.trans (map_zero (lred k)).symm))

def localRelation : Ideal (S k) := Ideal.span ({f k} : Set (S k))
theorem localRelation_map : localRelation k=(relationIdeal k).map (lred k) := by
  rw [relationIdeal,Ideal.map_span,Set.image_singleton]
  rfl

local instance localRelationPrime : (localRelation k).IsPrime := by
  rw [localRelation_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint (origin k).primeCompl (S k)
    (relationIdeal k) (relation_prime k) (relation_disjoint k)

abbrev R := S k ⧸ localRelation k
local instance ringR : CommRing (R k) := Ideal.Quotient.commRing (localRelation k)
local instance domainR : IsDomain (R k) := (Ideal.Quotient.isDomain_iff_prime (localRelation k)).2 (localRelationPrime k)

abbrev red : S k →+* R k := Ideal.Quotient.mk (localRelation k)
abbrev x : R k := red k (X k)
abbrev y : R k := red k (Y k)
abbrev z : R k := red k (Z k)

theorem xy_eq_z_sq : x k*y k=(z k)^2 := by
  have h : red k (f k)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [f_formula,map_sub,map_mul,map_pow,sub_eq_zero] at h
  exact h

theorem x0_not_relation : x0 k∉relationIdeal k := by
  intro h
  rw [relationIdeal,Ideal.mem_span_singleton,f0_neg] at h
  have h' : F0 k∣x0 k := by simpa using h
  have hd := Polynomial.natDegree_le_of_dvd h' (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero)
  rw [F0_natDegree,Polynomial.natDegree_C] at hd
  omega

theorem x_ne_zero : x k≠0 := by
  intro h
  have hz : X k∈localRelation k := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [localRelation_map] at hz
  have hm : x0 k∈((relationIdeal k).map (lred k)).comap (lred k) := hz
  rw [IsLocalization.comap_map_of_isPrime_disjoint (origin k).primeCompl (S k)
    (relation_prime k) (relation_disjoint k)] at hm
  exact x0_not_relation k hm

/-- The actual residual homomorphism extending origin evaluation to the
localized ring exists because every denominator misses the origin. -/
def residualS : S k →+* k :=
  IsLocalization.lift (M := (origin k).primeCompl) (g := originEval k)
    (fun q => isUnit_iff_ne_zero.mpr (fun h => q.property h))

theorem residualS_lred (p : P k) : residualS k (lred k p)=originEval k p :=
  IsLocalization.lift_eq _ p

theorem residualS_f : residualS k (f k)=0 := by rw [residualS_lred,eval_f0]

def residualR : R k →+* k :=
  Ideal.Quotient.lift (localRelation k) (residualS k) (by
    intro a ha
    rw [localRelation,Ideal.mem_span_singleton] at ha
    obtain ⟨q,rfl⟩ := ha
    simp [residualS_f])

theorem residualR_surj : Function.Surjective (residualR k) := by
  intro c
  obtain ⟨p,hp⟩ := originEval_surj k c
  exact ⟨red k (lred k p),(residualS_lred k p).trans hp⟩

local instance localR : IsLocalRing (R k) :=
  IsLocalRing.of_surjective' (red k) Ideal.Quotient.mk_surjective

theorem residualR_maximal : RingHom.ker (residualR k)=IsLocalRing.maximalIdeal (R k) :=
  IsLocalRing.ker_eq_maximalIdeal _ (residualR_surj k)

theorem residual_x : residualR k (x k)=0 := (residualS_lred k _).trans (eval_x0 k)
theorem residual_y : residualR k (y k)=0 := (residualS_lred k _).trans (eval_y0 k)
theorem residual_z : residualR k (z k)=0 := (residualS_lred k _).trans (eval_z0 k)

/-- The actual specified two rank-two matrices before reduction. -/
abbrev pairS := S k × S k
abbrev pairR := R k × R k

def Af : pairS k →ₗ[S k] pairS k where
  toFun p := (X k*p.1+Z k*p.2,Z k*p.1+Y k*p.2)
  map_add' p q := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' a p := by apply Prod.ext <;> simp [mul_add] <;> ring

def Bf : pairS k →ₗ[S k] pairS k where
  toFun p := (Y k*p.1-Z k*p.2,-Z k*p.1+X k*p.2)
  map_add' p q := by apply Prod.ext <;> simp [mul_add,mul_sub] <;> ring
  map_smul' a p := by apply Prod.ext <;> simp [mul_add,mul_sub] <;> ring

theorem Af_Bf (p : pairS k) : Af k (Bf k p)=f k • p := by
  apply Prod.ext <;> simp [Af,Bf,f_formula] <;> ring

theorem Bf_Af (p : pairS k) : Bf k (Af k p)=f k • p := by
  apply Prod.ext <;> simp [Af,Bf,f_formula] <;> ring

theorem Af_inj : Function.Injective (Af k) := by
  intro a b h
  have H := congrArg (Bf k) h
  rw [Bf_Af,Bf_Af] at H
  apply Prod.ext
  · exact mul_left_cancel₀ (f_ne_zero k) (congrArg Prod.fst H)
  · exact mul_left_cancel₀ (f_ne_zero k) (congrArg Prod.snd H)

theorem Bf_inj : Function.Injective (Bf k) := by
  intro a b h
  have H := congrArg (Af k) h
  rw [Af_Bf,Af_Bf] at H
  apply Prod.ext
  · exact mul_left_cancel₀ (f_ne_zero k) (congrArg Prod.fst H)
  · exact mul_left_cancel₀ (f_ne_zero k) (congrArg Prod.snd H)

def pairRed (p : pairS k) : pairR k := (red k p.1,red k p.2)

theorem pairRed_surj : Function.Surjective (pairRed k) := by
  rintro ⟨a,b⟩
  obtain ⟨a',rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b',rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨(a',b'),rfl⟩

def A : pairR k →ₗ[R k] pairR k where
  toFun p := (x k*p.1+z k*p.2,z k*p.1+y k*p.2)
  map_add' p q := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' a p := by apply Prod.ext <;> simp [mul_add] <;> ring

def B : pairR k →ₗ[R k] pairR k where
  toFun p := (y k*p.1-z k*p.2,-z k*p.1+x k*p.2)
  map_add' p q := by apply Prod.ext <;> simp [mul_add,mul_sub] <;> ring
  map_smul' a p := by apply Prod.ext <;> simp [mul_add,mul_sub] <;> ring

theorem A_red (p : pairS k) : A k (pairRed k p)=pairRed k (Af k p) := by
  apply Prod.ext <;> simp [A,Af,pairRed]

theorem B_red (p : pairS k) : B k (pairRed k p)=pairRed k (Bf k p) := by
  apply Prod.ext <;> simp [B,Bf,pairRed]

theorem pairRed_f_smul (p : pairS k) : pairRed k (f k • p)=0 := by
  have h : red k (f k)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  apply Prod.ext
  · change red k (f k*p.1)=0
    rw [map_mul,h,zero_mul]
  · change red k (f k*p.2)=0
    rw [map_mul,h,zero_mul]

theorem AB_zero (p : pairR k) : A k (B k p)=0 := by
  obtain ⟨q,rfl⟩ := pairRed_surj k p
  rw [B_red,A_red,Af_Bf,pairRed_f_smul]

theorem BA_zero (p : pairR k) : B k (A k p)=0 := by
  obtain ⟨q,rfl⟩ := pairRed_surj k p
  rw [A_red,B_red,Bf_Af,pairRed_f_smul]

theorem pairRed_kernel (p : pairS k) : pairRed k p=0 ↔ ∃ q : pairS k, p=f k • q := by
  constructor
  · intro h
    have h₁ : red k p.1=0 := congrArg Prod.fst h
    have h₂ : red k p.2=0 := congrArg Prod.snd h
    rw [Ideal.Quotient.eq_zero_iff_mem,localRelation,Ideal.mem_span_singleton] at h₁ h₂
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro ⟨q,rfl⟩
    exact pairRed_f_smul k q

/-- True exactness of both maps, proved directly for the concrete matrices
by cancellation before quotienting. -/
theorem A_exact (p : pairR k) : A k p=0 ↔ ∃ q : pairR k, B k q=p := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := pairRed_surj k p
    rw [A_red] at h
    obtain ⟨q,hq⟩ := (pairRed_kernel k _).1 h
    have hh : Af k p=Af k (Bf k q) := hq.trans (Af_Bf k q).symm
    have hp : p=Bf k q := Af_inj k hh
    exact ⟨pairRed k q,by rw [B_red,hp]⟩
  · rintro ⟨q,rfl⟩
    exact AB_zero k q

theorem B_exact (p : pairR k) : B k p=0 ↔ ∃ q : pairR k, A k q=p := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := pairRed_surj k p
    rw [B_red] at h
    obtain ⟨q,hq⟩ := (pairRed_kernel k _).1 h
    have hh : Bf k p=Bf k (Af k q) := hq.trans (Bf_Af k q).symm
    have hp : p=Af k q := Bf_inj k hh
    exact ⟨pairRed k q,by rw [A_red,hp]⟩
  · rintro ⟨q,rfl⟩
    exact BA_zero k q

/-- Actual image ideal and the map given by the second row of the
reduced companion matrix. -/
def actualIdeal : Ideal (R k) := Ideal.span ({x k,z k} : Set (R k))
def psi : pairR k →ₗ[R k] R k where
  toFun p := -(z k*p.1)+x k*p.2
  map_add' p q := by simp [mul_add]; ring
  map_smul' a p := by simp [mul_add]; ring

theorem psi_range : LinearMap.range (psi k)=(actualIdeal k : Submodule (R k) (R k)) := by
  let J := actualIdeal k
  have hx : x k∈J := Ideal.subset_span (by simp [J,actualIdeal])
  have hz : z k∈J := Ideal.subset_span (by simp [J,actualIdeal])
  apply le_antisymm
  · rintro p ⟨q,rfl⟩
    exact J.add_mem (J.neg_mem (J.mul_mem_right q.1 hz)) (J.mul_mem_right q.2 hx)
  · change (Submodule.span (R k) ({x k,z k} : Set (R k))) ≤ _
    rw [Submodule.span_le]
    intro r hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl
    · exact ⟨(0,1),by simp [psi]⟩
    · exact ⟨(-1,0),by simp [psi]⟩

theorem psi_zero_iff_B_zero (p : pairR k) : psi k p=0 ↔ B k p=0 := by
  constructor
  · intro h
    change -(z k*p.1)+x k*p.2=0 at h
    have h₁ : x k*(y k*p.1-z k*p.2)=0 := by
      linear_combination p.1*(xy_eq_z_sq k)-z k*h
    have h₂ : y k*p.1-z k*p.2=0 := (mul_eq_zero.mp h₁).resolve_left (x_ne_zero k)
    apply Prod.ext
    · exact h₂
    · change -z k*p.1+x k*p.2=0
      simpa only [neg_mul] using h
  · intro h
    have h' := congrArg Prod.snd h
    change -z k*p.1+x k*p.2=0 at h'
    simpa [psi,neg_mul] using h'

def idealMap : pairR k →ₗ[R k] actualIdeal k :=
  (psi k).codRestrict (actualIdeal k) (by
    intro p
    change psi k p∈(actualIdeal k : Submodule (R k) (R k))
    rw [← psi_range]
    exact ⟨p,rfl⟩)

theorem idealMap_surj : Function.Surjective (idealMap k) := by
  intro p
  have h : p.val∈LinearMap.range (psi k) := (psi_range k).symm ▸ p.property
  obtain ⟨q,hq⟩ := h
  exact ⟨q,Subtype.ext hq⟩

theorem idealMap_ker : LinearMap.ker (idealMap k)=LinearMap.range (A k) := by
  ext p
  change idealMap k p=0 ↔ ∃ q, A k q=p
  have h : idealMap k p=0 ↔ psi k p=0 := by
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  rw [h,psi_zero_iff_B_zero,B_exact]

abbrev M := pairR k ⧸ LinearMap.range (A k)

/-- True cokernel isomorphism to the actual ideal (x,z). -/
def cokernelIdealEquiv : M k ≃ₗ[R k] actualIdeal k :=
  (Submodule.quotEquivOfEq _ _ (idealMap_ker k).symm).trans
    ((idealMap k).quotKerEquivOfSurjective (idealMap_surj k))

abbrev freeObj := ModuleCat.of (R k) (pairR k)
abbrev mObj := ModuleCat.of (R k) (M k)
def diffLin (n : ℕ) : pairR k →ₗ[R k] pairR k :=
  if n%2=0 then A k else B k

def differential (n : ℕ) : freeObj k ⟶ freeObj k := ModuleCat.ofHom (diffLin k n)

theorem differential_comp (n : ℕ) : differential k (n+1) ≫ differential k n=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change diffLin k n (diffLin k (n+1) p)=0
  by_cases h : n%2=0
  · have h' : (n+1)%2≠0 := by omega
    simp [diffLin,h,h',AB_zero]
  · have h' : (n+1)%2=0 := by omega
    simp [diffLin,h,h',BA_zero]

theorem differential_exact (n : ℕ) :
    Function.Exact (ConcreteCategory.hom (differential k (n+1)))
      (ConcreteCategory.hom (differential k n)) := by
  intro p
  change diffLin k n p=0 ↔ ∃ q, diffLin k (n+1) q=p
  by_cases h : n%2=0
  · have h' : (n+1)%2≠0 := by omega
    simpa [diffLin,h,h'] using A_exact k p
  · have h' : (n+1)%2=0 := by omega
    simpa [diffLin,h,h'] using B_exact k p

def complex : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (fun _ => freeObj k) (differential k) (differential_comp k)

theorem complex_d (n : ℕ) : (complex k).d (n+1) n=differential k n := ChainComplex.of_d _ _ _ n

def augmentation : freeObj k ⟶ mObj k := ModuleCat.ofHom (LinearMap.range (A k)).mkQ

theorem augmentation_exact :
    Function.Exact (ConcreteCategory.hom (differential k 0)) (ConcreteCategory.hom (augmentation k)) := by
  intro p
  change Submodule.Quotient.mk (p := LinearMap.range (A k)) p=0 ↔ ∃ q, A k q=p
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

theorem augmentation_zero : differential k 0 ≫ augmentation k=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  exact (augmentation_exact k _).2 ⟨p,rfl⟩

/-- A genuine projective resolution of the cokernel of the specified
quadric factorization, in all nonnegative degrees. -/
def resolution : ProjectiveResolution (mObj k) := by
  let K := complex k
  let f' := differential k 0
  let g := augmentation k
  let S' := ShortComplex.mk f' g (augmentation_zero k)
  have hex : S'.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact augmentation_exact k
  have hep : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    exact (LinearMap.range (A k)).mkQ_surjective
  have hw : K.d 1 0 ≫ g=0 := by rw [complex_d]; exact augmentation_zero k
  let π := (ChainComplex.toSingle₀Equiv K (mObj k)).symm ⟨g,hw⟩
  have hπ : π.f 0=g := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  refine {complex:=K,projective:=fun _=>?_,π:=π,quasiIso:=⟨?_⟩}
  · change Projective (ModuleCat.of (R k) (pairR k))
    exact ModuleCat.projective_of_free
      ((Module.Basis.singleton (PUnit.{1}) (R k)).prod (Module.Basis.singleton (PUnit.{1}) (R k)))
  · intro i
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex,hep⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by change (𝟙 S'.X₁) ≫ S'.f=K.d 1 0 ≫ 𝟙 S'.X₂
              rw [complex_d,Category.id_comp]
              exact (Category.comp_id f').symm)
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

theorem resolution_d (n : ℕ) : (resolution k).complex.d (n+1) n=differential k n := complex_d k n

/-- Identify k with the actual residue field of the local quotient. -/
def residueEquiv : (R k ⧸ IsLocalRing.maximalIdeal (R k)) ≃+* k :=
  (Ideal.quotEquivOfEq (residualR_maximal k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residualR_surj k))

local instance residualAction : Module (R k) k := Module.compHom k (residualR k)

abbrev residueObj := ModuleCat.of (R k) k
abbrev F := tensorRight (residueObj k)

/-- Tensor of the actual rank-two free module with the actual residue module. -/
def tensorPairEquiv : ((F k).obj (freeObj k)) ≃ₗ[R k] (k×k) :=
  (TensorProduct.prodLeft (R k) (R k) (R k) (R k) k).trans
    (LinearEquiv.prodCongr (TensorProduct.lid (R k) k) (TensorProduct.lid (R k) k))

theorem tensorPair_apply (p : pairR k) (a : k) :
    tensorPairEquiv k (p ⊗ₜ[R k] a)=(residualR k p.1*a,residualR k p.2*a) := by
  obtain ⟨p,q⟩ := p
  simp [tensorPairEquiv,TensorProduct.lid_tmul]
  rfl

/-- All three actual coordinates annihilate the residual module, so
the true differential obtained by tensoring vanishes in all degrees. -/
theorem tensor_diff_zero (i : ℕ) :
    (F k).map (differential k i)=0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p a
  change TensorProduct.map (diffLin k i) (LinearMap.id : k →ₗ[R k] k) (p ⊗ₜ a)=0
  rw [TensorProduct.map_tmul,LinearMap.id_apply]
  apply (tensorPairEquiv k).injective
  rw [tensorPair_apply]
  have H : tensorPairEquiv k 0=0 := (tensorPairEquiv k).map_zero
  refine Eq.trans ?_ H.symm
  have kill (r : R k) (hr : residualR k r=0) (v : R k) :
      residualR k (r*v)=0 := (map_mul (residualR k) r v).trans (by rw [hr,zero_mul])
  have hx₁ := kill (x k) (residual_x k) p.1
  have hx₂ := kill (x k) (residual_x k) p.2
  have hy₁ := kill (y k) (residual_y k) p.1
  have hy₂ := kill (y k) (residual_y k) p.2
  have hz₁ := kill (z k) (residual_z k) p.1
  have hz₂ := kill (z k) (residual_z k) p.2
  by_cases h : i%2=0
  · simp only [diffLin,h,if_true]
    apply Prod.ext
    · change residualR k (x k*p.1+z k*p.2)*a=0
      rw [map_add (residualR k),hx₁,hz₂,zero_add,zero_mul]
    · change residualR k (z k*p.1+y k*p.2)*a=0
      rw [map_add (residualR k),hz₁,hy₂,zero_add,zero_mul]
  · simp only [diffLin,h,if_false]
    apply Prod.ext
    · change residualR k (y k*p.1-z k*p.2)*a=0
      rw [map_sub (residualR k),hy₁,hz₂,sub_zero,zero_mul]
    · change residualR k (-z k*p.1+x k*p.2)*a=0
      rw [neg_mul,map_add (residualR k),map_neg (residualR k),hz₁,hx₂,neg_zero,zero_add,zero_mul]

abbrev torObj (n : ℕ) := (((Tor' (ModuleCat (R k)) n).obj (mObj k)).obj (residueObj k))
abbrev tensorComplex := ((F k).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution k).complex

theorem tensorComplex_d_zero (n : ℕ) : (tensorComplex k).d (n+1) n=0 := by
  change (F k).map ((resolution k).complex.d (n+1) n)=0
  rw [resolution_d]
  exact tensor_diff_zero k n

/-- Actual derived Tor in every nonnegative degree. Positive degrees
use the two zero differentials, while zero uses its rightmost cokernel. -/
def torEquiv (n : ℕ) : torObj k n ≃ₗ[R k] (k × k) := by
  let C := tensorComplex k
  let e₁ : C.homology n ≅ C.opcycles n := by
    cases n with
    | zero => exact ChainComplex.isoHomologyι₀ C
    | succ n => exact C.isoHomologyι (n+1) n (by simp) (tensorComplex_d_zero k n)
  let e₂ : C.X n ≅ C.opcycles n :=
    C.pOpcyclesIso (n+1) n (by simp) (tensorComplex_d_zero k n)
  exact ((resolution k).isoLeftDerivedObj (F k) n ≪≫ e₁ ≪≫ e₂.symm).toLinearEquiv.trans
    (tensorPairEquiv k)

/-- Ground-field coefficients and their actual restriction-of-scalars
action, to state the dimensions as well as the module isomorphisms. -/
def scalarHom : k →+* R k :=
  (red k).comp ((lred k).comp
    ((Polynomial.C : Q k →+* P k).comp
      ((Polynomial.C : Polynomial k →+* Q k).comp Polynomial.C)))

theorem residual_scalar (c : k) : residualR k (scalarHom k c)=c := by
  change residualS k (lred k (Polynomial.C (Polynomial.C (Polynomial.C c))))=c
  rw [residualS_lred]
  simp [originEval]

abbrev scalarFunctor := ModuleCat.restrictScalars (scalarHom k)
def dimK (X : ModuleCat (R k)) : ℕ := Module.finrank k ((scalarFunctor k).obj X)

def pairScalarEquiv : (scalarFunctor k).obj (ModuleCat.of (R k) (k×k)) ≃ₗ[k] (k×k) :=
  { Equiv.refl _ with
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro c p
      apply Prod.ext
      · change residualR k (scalarHom k c)*p.1=c*p.1
        rw [residual_scalar]
      · change residualR k (scalarHom k c)*p.2=c*p.2
        rw [residual_scalar] }

theorem actual_tor_dimension (n : ℕ) : dimK k (torObj k n)=2 := by
  unfold dimK
  let e := ((scalarFunctor k).mapIso (torEquiv k n).toModuleIso).toLinearEquiv
  rw [e.finrank_eq,(pairScalarEquiv k).finrank_eq,Module.finrank_prod,Module.finrank_self]

end
end MathLibrary.HomologicalAlgebra.QuadricIdealTor
