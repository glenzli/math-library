import MathLibrary.ClassicalNumberTheory.ConicExtensionZeta
import MathLibrary.ClassicalNumberTheory.DiagonalProjectiveQuadric
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.BigOperators

/-! Exercise44.1 support part 1: exact direct counts of the genuine
quadratic surface in every positive-degree extension of F₇. The
rational zeta identity is separate. No general lifting theorem is
assumed; the proof uses actual pair fibers and free scalar orbits. -/

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- Actual affine pairs satisfying x²+d y²=t in the genuine finite field.
Math Workspace anchor: h-6533027c7df5396e -/
def quadricExtensionPair (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (d t : K) : Finset (K×K) :=
  Finset.univ.filter (fun v => v.1^2+d*v.2^2=t)

/-- True fiber of the first square coordinate, bijectively a product of
the actual square root sets, using the nonzero original coefficient.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_pair_fiber (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (d t u : K) (hd : d≠0) :
    (quadricExtensionPair K d t).filter (fun v => v.1^2=u)=
      (extensionConicRoots K u) ×ˢ (extensionConicRoots K ((t-u)/d)) := by
  ext v
  simp only [quadricExtensionPair,extensionConicRoots,Finset.mem_filter,
    Finset.mem_univ,true_and,Finset.mem_product]
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨hx,?_⟩
    apply (eq_div_iff hd).2
    rw [mul_comm,←hx,←h]
    ring
  · rintro ⟨hx,hy⟩
    refine ⟨?_,hx⟩
    rw [hx,hy,mul_comm d,div_mul_cancel₀ _ hd]
    ring

/-- Exact pair cardinality from the genuine first-square fibers.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_pair_fibers (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (d t : K) (hd : d≠0) :
    (quadricExtensionPair K d t).card=
      ∑ u : K,(extensionConicRoots K u).card*(extensionConicRoots K ((t-u)/d)).card := by
  calc
    _ = ∑ u : K,((quadricExtensionPair K d t).filter (fun v => v.1^2=u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp only [quadricExtension_pair_fiber K d t _ hd,Finset.card_product]

/-- A genuine nonzero quadratic character value is its own inverse;
the exact division identity includes zero numerator as well.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_char_div (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (d b : K) (hd : d≠0) :
    quadraticChar K (b/d)=quadraticChar K d*quadraticChar K b := by
  have hs : quadraticChar K d*quadraticChar K d=1 := by
    simpa only [pow_two] using quadraticChar_sq_one hd
  have hm : quadraticChar K (b/d)*quadraticChar K d=quadraticChar K b := by
    rw [←map_mul,div_mul_cancel₀ _ hd]
  calc
    _ = quadraticChar K (b/d)*(quadraticChar K d*quadraticChar K d) := by rw [hs,mul_one]
    _ = _ := by rw [←mul_assoc,hm,mul_comm]

/-- Actual pair count is q plus the true quadratic convolution
multiplied by the original coefficient character. All linear
character sums vanish by native finite-field orthogonality.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_pair_convolution (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hp : ringChar K≠2) (d t : K) (hd : d≠0) :
    ((quadricExtensionPair K d t).card:ℤ)=(Fintype.card K:ℤ)+
      quadraticChar K d*(∑ u : K,quadraticChar K u*quadraticChar K (t-u)) := by
  let χ := quadraticChar K
  have hz : (∑ u : K,χ u)=0 := quadraticChar_sum_zero hp
  have ht : (∑ u : K,χ (t-u))=0 :=
    (Equiv.sum_comp (Equiv.subLeft t) χ).trans hz
  rw [quadricExtension_pair_fibers K d t hd,Nat.cast_sum]
  calc
    _ = ∑ u : K,(1+χ u)*(1+χ d*χ (t-u)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Nat.cast_mul,extensionConic_root_count K hp,extensionConic_root_count K hp,
        quadricExtension_char_div K d (t-u) hd]
      change (χ u+1)*(χ d*χ (t-u)+1)=(1+χ u)*(1+χ d*χ (t-u))
      ring
    _ = (∑ _u : K,(1:ℤ))+(∑ u : K,χ u)+
        (∑ u : K,χ d*χ (t-u))+(∑ u : K,χ d*(χ u*χ (t-u))) := by
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [←Finset.mul_sum,←Finset.mul_sum,hz,ht,mul_zero,add_zero,add_zero,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

/-- Exact sum of the true squared native character, including the
zero value and all q−1 nonzero values.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_char_square_total (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (∑ u : K,quadraticChar K u*quadraticChar K u)=(Fintype.card K:ℤ)-1 := by
  let χ := quadraticChar K
  have h := Finset.add_sum_erase (Finset.univ : Finset K)
    (fun u => χ u*χ u) (Finset.mem_univ 0)
  change χ 0*χ 0+(∑ u ∈ (Finset.univ : Finset K).erase 0,χ u*χ u)=
    ∑ u : K,χ u*χ u at h
  rw [MulChar.map_zero,zero_mul,zero_add] at h
  change (∑ u : K,χ u*χ u)=_
  rw [←h]
  calc
    _ = ∑ _u ∈ (Finset.univ : Finset K).erase 0,(1:ℤ) := by
      apply Finset.sum_congr rfl
      intro u hu
      simpa only [pow_two] using quadraticChar_sq_one (Finset.mem_erase.mp hu).1
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Nat.cast_sub (Fintype.card_pos : 0<Fintype.card K),Nat.cast_one,mul_one]

/-- At t=0 the genuine quadratic convolution is χ(−1)(q−1).
Unlike the nonzero Jacobi slice, every nonzero argument contributes.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_convolution_zero (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (∑ u : K,quadraticChar K u*quadraticChar K (0-u))=
      quadraticChar K (-1)*((Fintype.card K:ℤ)-1) := by
  rw [←quadricExtension_char_square_total K,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [show (0:K)-u=(-1)*u by ring,map_mul]
  ring

/-- The actual zero-level pair count, for any nonzero coefficient of
the source four-coordinate quadratic equation.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_pair_zero (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hp : ringChar K≠2) (d : K) (hd : d≠0) :
    ((quadricExtensionPair K d 0).card:ℤ)=(Fintype.card K:ℤ)+
      ((Fintype.card K:ℤ)-1)*quadraticChar K (-d) := by
  rw [quadricExtension_pair_convolution K hp d 0 hd,quadricExtension_convolution_zero K,
    show -d=(-1)*d by ring,map_mul]
  ring

/-- The actual nonzero-level pair count, from the native inverse
Jacobi identity already certified in the conic exercise.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_pair_nonzero (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hp : ringChar K≠2) (d t : K) (hd : d≠0) (ht : t≠0) :
    ((quadricExtensionPair K d t).card:ℤ)=(Fintype.card K:ℤ)-quadraticChar K (-d) := by
  rw [quadricExtension_pair_convolution K hp d t hd,extensionConic_jacobi_scale K t ht,
    extensionConic_jacobi_exception K hp,show -d=(-1)*d by ring,map_mul]
  ring

/-- The actual four homogeneous coordinates over a finite field.
Math Workspace anchor: h-6533027c7df5396e -/
abbrev QuadricExtensionVector (K : Type*) := (K×K)×(K×K)

/-- The genuine homogeneous form with coefficients (1,1,1,d).
Math Workspace anchor: h-6533027c7df5396e -/
def quadricExtensionForm (K : Type*) [Field K] (d : K) (v : QuadricExtensionVector K) : K :=
  v.1.1^2+v.1.2^2+v.2.1^2+d*v.2.2^2

/-- Native finite affine solutions, with the genuine zero vector included.
Math Workspace anchor: h-6533027c7df5396e -/
def quadricExtensionAffine (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :
    Finset (QuadricExtensionVector K) :=
  Finset.univ.filter (fun v => quadricExtensionForm K d v=0)

/-- The actual fiber from the first pair's square sum t is precisely the
product of the two true pair solution sets at t and −t.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_affine_fiber (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d t : K) :
    (quadricExtensionAffine K d).filter (fun v => v.1.1^2+v.1.2^2=t)=
      (quadricExtensionPair K 1 t) ×ˢ (quadricExtensionPair K d (-t)) := by
  ext v
  simp only [quadricExtensionAffine,quadricExtensionPair,quadricExtensionForm,
    Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,one_mul]
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨hx,?_⟩
    have hh : (v.1.1^2+v.1.2^2)+(v.2.1^2+d*v.2.2^2)=0 := by
      simpa only [add_assoc] using h
    rw [hx] at hh
    exact eq_neg_of_add_eq_zero_right hh
  · rintro ⟨hx,hy⟩
    refine ⟨?_,hx⟩
    calc
      _ = (v.1.1^2+v.1.2^2)+(v.2.1^2+d*v.2.2^2) := by ring
      _ = _ := by rw [hx,hy,add_neg_cancel]

/-- Exact genuine affine cardinality via the two pair counts.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_affine_fibers (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :
    (quadricExtensionAffine K d).card=
      ∑ t : K,(quadricExtensionPair K 1 t).card*(quadricExtensionPair K d (-t)).card := by
  calc
    _ = ∑ t : K,((quadricExtensionAffine K d).filter (fun v => v.1.1^2+v.1.2^2=t)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp only [quadricExtension_affine_fiber,Finset.card_product]

/-- Actual full affine count in the source quadratic case, independently
derived from the genuine finite pair fibers, no Gauss lifting assumed.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_affine_count (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hp : ringChar K≠2) (d : K) (hd : d≠0) :
    ((quadricExtensionAffine K d).card:ℤ)=(Fintype.card K:ℤ)^3+
      (Fintype.card K:ℤ)*((Fintype.card K:ℤ)-1)*quadraticChar K d := by
  let q : ℤ := Fintype.card K
  let c := quadraticChar K (-1)
  let e := quadraticChar K (-d)
  let g : K→ℤ := fun t => ((quadricExtensionPair K 1 t).card:ℤ)*
    ((quadricExtensionPair K d (-t)).card:ℤ)
  have h0 : g 0=(q+(q-1)*c)*(q+(q-1)*e) := by
    dsimp only [g,q,c,e]
    rw [neg_zero,quadricExtension_pair_zero K hp 1 one_ne_zero,quadricExtension_pair_zero K hp d hd]
  have hnz (t : K) (ht : t≠0) : g t=(q-c)*(q-e) := by
    dsimp only [g,q,c,e]
    rw [quadricExtension_pair_nonzero K hp 1 t one_ne_zero ht,
      quadricExtension_pair_nonzero K hp d (-t) hd (neg_ne_zero.mpr ht)]
  have hsum : (∑ t ∈ (Finset.univ : Finset K).erase 0,g t)=(q-1)*(q-c)*(q-e) := by
    calc
      _ = ∑ _t ∈ (Finset.univ : Finset K).erase 0,(q-c)*(q-e) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact hnz t (Finset.mem_erase.mp ht).1
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
          Nat.cast_sub (Fintype.card_pos : 0<Fintype.card K),Nat.cast_one]
        dsimp only [q]
        ring
  have htotal := Finset.add_sum_erase (Finset.univ : Finset K) g (Finset.mem_univ 0)
  rw [h0,hsum] at htotal
  have hce : c*e=quadraticChar K d := by
    dsimp only [c,e]
    rw [show -d=(-1)*d by ring,map_mul,←mul_assoc]
    have hs : quadraticChar K (-1)*quadraticChar K (-1)=1 := by
      simpa only [pow_two] using quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))
    rw [hs,one_mul]
  rw [quadricExtension_affine_fibers K d,Nat.cast_sum]
  simp only [Nat.cast_mul]
  change (∑ t,g t)=q^3+q*(q-1)*quadraticChar K d
  rw [←htotal,←hce]
  ring

/-- The literal zero vector is in the actual affine solution set.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_zero_mem (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :
    0∈quadricExtensionAffine K d := by
  simp [quadricExtensionAffine,quadricExtensionForm]

/-- Actual scalar multiplication on all four coordinates.
Math Workspace anchor: h-6533027c7df5396e -/
def quadricExtensionScale {K : Type*} [Field K] (c : K) (v : QuadricExtensionVector K) :
    QuadricExtensionVector K :=
  ((c*v.1.1,c*v.1.2),(c*v.2.1,c*v.2.2))

/-- Actual form is homogeneous of degree two.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_scale_form (K : Type*) [Field K] (d c : K) (v : QuadricExtensionVector K) :
    quadricExtensionForm K d (quadricExtensionScale c v)=c^2*quadricExtensionForm K d v := by
  unfold quadricExtensionForm quadricExtensionScale
  ring

/-- Composition of the actual coordinate scalar action.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_scale_comp {K : Type*} [Field K] (c e : K) (v : QuadricExtensionVector K) :
    quadricExtensionScale c (quadricExtensionScale e v)=quadricExtensionScale (c*e) v := by
  simp only [quadricExtensionScale,mul_assoc]

/-- Identity scalar fixes the entire actual vector.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_scale_one {K : Type*} [Field K] (v : QuadricExtensionVector K) :
    quadricExtensionScale 1 v=v := by
  rcases v with ⟨⟨x,y⟩,⟨z,w⟩⟩
  simp [quadricExtensionScale]

/-- A nonzero scalar does not annihilate a nonzero vector.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_scale_nonzero {K : Type*} [Field K]
    (c : K) (hc : c≠0) (v : QuadricExtensionVector K) (hv : v≠0) :
    quadricExtensionScale c v≠0 := by
  intro h
  apply hv
  have h1 : c*v.1.1=0 := congrArg (fun u : QuadricExtensionVector K => u.1.1) h
  have h2 : c*v.1.2=0 := congrArg (fun u : QuadricExtensionVector K => u.1.2) h
  have h3 : c*v.2.1=0 := congrArg (fun u : QuadricExtensionVector K => u.2.1) h
  have h4 : c*v.2.2=0 := congrArg (fun u : QuadricExtensionVector K => u.2.2) h
  exact Prod.ext (Prod.ext ((mul_eq_zero.mp h1).resolve_left hc)
    ((mul_eq_zero.mp h2).resolve_left hc)) (Prod.ext
    ((mul_eq_zero.mp h3).resolve_left hc) ((mul_eq_zero.mp h4).resolve_left hc))

/-- On a genuine nonzero vector equality of scalar action forces equality
of the scalars in the actual finite field.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_scale_inj {K : Type*} [Field K]
    (c e : K) (v : QuadricExtensionVector K) (hv : v≠0)
    (h : quadricExtensionScale c v=quadricExtensionScale e v) : c=e := by
  by_contra hc
  apply hv
  have hz (x : K) (hx : c*x=e*x) : x=0 := by
    by_contra hne
    exact hc (mul_right_cancel₀ hne hx)
  exact Prod.ext (Prod.ext
    (hz _ (congrArg (fun u : QuadricExtensionVector K => u.1.1) h))
    (hz _ (congrArg (fun u : QuadricExtensionVector K => u.1.2) h))) (Prod.ext
    (hz _ (congrArg (fun u : QuadricExtensionVector K => u.2.1) h))
    (hz _ (congrArg (fun u : QuadricExtensionVector K => u.2.2) h)))

/-- Actual nonzero solutions of the homogeneous quadratic equation.
Math Workspace anchor: h-6533027c7df5396e -/
abbrev QuadricExtensionRep (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :=
  ↥((quadricExtensionAffine K d).erase 0)

/-- Native unit action on those actual representatives.
Math Workspace anchor: h-6533027c7df5396e -/
instance quadricExtensionAction (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :
    MulAction Kˣ (QuadricExtensionRep K d) where
  smul c v := by
    refine ⟨quadricExtensionScale (c:K) v.val,Finset.mem_erase.mpr ⟨?_,?_⟩⟩
    · exact quadricExtension_scale_nonzero _ c.ne_zero _ (Finset.mem_erase.mp v.property).1
    · have hv : quadricExtensionForm K d v.val=0 :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp v.property).2).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by rw [quadricExtension_scale_form,hv,mul_zero]⟩
  one_smul v := Subtype.ext (quadricExtension_scale_one v.val)
  mul_smul c e v := Subtype.ext (quadricExtension_scale_comp (c:K) (e:K) v.val).symm

/-- The unit group acts freely on the actual nonzero homogeneous solutions.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_stabilizer (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K)
    (v : QuadricExtensionRep K d) : MulAction.stabilizer Kˣ v=⊥ := by
  ext c
  rw [MulAction.mem_stabilizer_iff,Subgroup.mem_bot]
  constructor
  · intro h
    have hh : quadricExtensionScale (c:K) v.val=quadricExtensionScale 1 v.val :=
      (congrArg Subtype.val h).trans (quadricExtension_scale_one v.val).symm
    exact Units.ext (quadricExtension_scale_inj _ _ _ (Finset.mem_erase.mp v.property).1 hh)
  · rintro rfl
    exact one_smul _ _

/-- The genuine projective points are the actual nonzero solution orbits.
Math Workspace anchor: h-6533027c7df5396e -/
abbrev QuadricExtensionProjective (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :=
  MulAction.orbitRel.Quotient Kˣ (QuadricExtensionRep K d)

/-- True finite cardinality of the actual projective quotient.
Math Workspace anchor: h-6533027c7df5396e -/
noncomputable def quadricExtensionPoints (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :
    ℕ := Nat.card (QuadricExtensionProjective K d)

/-- Exact removal of zero and orbit cardinal relation q−1.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_card_relation (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : K) :
    (quadricExtensionAffine K d).card-1=
      quadricExtensionPoints K d*(Fintype.card K-1) := by
  classical
  have hRep : Nat.card (QuadricExtensionRep K d)=(quadricExtensionAffine K d).card-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_erase_of_mem (quadricExtension_zero_mem K d)]
  let e := MulAction.selfEquivOrbitsQuotientProd (quadricExtension_stabilizer K d)
  have h := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_units (α:=K),Nat.card_eq_fintype_card (α:=K)] at h
  exact hRep.symm.trans h

/-- Exact projective point count q²+q+1+qχ(d), established directly
over each actual field of odd characteristic and from its literal quotient.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricExtension_projective_count (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hp : ringChar K≠2) (d : K) (hd : d≠0) :
    (quadricExtensionPoints K d:ℤ)=1+(Fintype.card K:ℤ)+(Fintype.card K:ℤ)^2+
      (Fintype.card K:ℤ)*quadraticChar K d := by
  have hq : 1<Fintype.card K := Fintype.one_lt_card (α:=K)
  have hA : 1≤(quadricExtensionAffine K d).card :=
    Finset.card_pos.mpr ⟨0,quadricExtension_zero_mem K d⟩
  have hrel : (((quadricExtensionAffine K d).card-1:ℕ):ℤ)=
      (quadricExtensionPoints K d:ℤ)*((Fintype.card K-1:ℕ):ℤ) := by
    exact_mod_cast quadricExtension_card_relation K d
  rw [Int.ofNat_sub hA,Int.ofNat_sub hq.le,Int.natCast_one] at hrel
  have hqn : (Fintype.card K:ℤ)-1≠0 := by
    have hq' : (1:ℤ)<(Fintype.card K:ℤ) := by exact_mod_cast hq
    omega
  apply mul_right_cancel₀ (b:=(Fintype.card K:ℤ)-1) hqn
  rw [←hrel,quadricExtension_affine_count K hp d hd]
  ring

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual base nonsquare coefficient is negative one times a
nonzero square, since negative one is a nonsquare in F₇.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_nonsquare_class (d : ZMod 7) (hd : ¬IsSquare d) :
    ∃ c : ZMod 7,c≠0 ∧ d=(-1)*c^2 := by
  have hd0 : d≠0 := by
    intro h
    subst d
    exact hd ⟨0,by simp⟩
  have hn : ¬IsSquare (-1:ZMod 7) := by
    rw [FiniteField.isSquare_neg_one_iff,ZMod.card]
    decide
  have hchar : quadraticChar (ZMod 7) (-d)=1 := by
    rw [show -d=(-1)*d by ring,map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr hn,quadraticChar_neg_one_iff_not_isSquare.mpr hd]
    norm_num
  obtain ⟨c,hc⟩ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hd0)).mp hchar
  refine ⟨c,?_,?_⟩
  · intro h
    rw [h,zero_mul] at hc
    exact hd0 (neg_eq_zero.mp hc)
  · rw [pow_two,←hc]
    ring

/-- The parity of the size q=7ⁿ is obtained by elementary modular arithmetic,
no lifting theorem.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_power_mod_four (n : ℕ) :
    7^n%4=if n%2=0 then 1 else 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases h : n%2=0
    · have hs : (n+1)%2≠0 := by omega
      simp [h,hs]
    · have hs : (n+1)%2=0 := by omega
      simp [h,hs]

/-- The actual parity sign appearing in the original count formula.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_neg_one_power (n : ℕ) :
    (-1:ℤ)^n=if n%2=0 then 1 else -1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,ih]
    by_cases h : n%2=0
    · have hs : (n+1)%2≠0 := by omega
      simp [h,hs]
    · have hs : (n+1)%2=0 := by omega
      simp [h,hs]

/-- The actual base nonsquare maps to a square in GaloisField(7,n)
exactly for even n. This uses the finite-field square criterion for
negative one, not a Gauss/Jacobi lifting assumption.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_extension_square_iff (n : ℕ) (hn : n≠0)
    (d : ZMod 7) (hd : ¬IsSquare d) :
    IsSquare (algebraMap (ZMod 7) (GaloisField 7 n) d) ↔ n%2=0 := by
  letI : Fintype (GaloisField 7 n) := Fintype.ofFinite _
  let i := algebraMap (ZMod 7) (GaloisField 7 n)
  obtain ⟨c,hc,he⟩ := quadricSeven_nonsquare_class d hd
  have hci : i c≠0 := fun h => hc (i.injective (h.trans (map_zero i).symm))
  have hde : i d=(-1)*(i c)^2 := by rw [he,map_mul,map_neg,map_one,map_pow]
  have hsq : IsSquare ((i c)^2) := ⟨i c,pow_two _⟩
  have hi : IsSquare (i d) ↔ IsSquare (-1:GaloisField 7 n) := by
    constructor
    · intro h
      have hh := h.div hsq
      rw [hde,mul_div_cancel_right₀ _ (pow_ne_zero _ hci)] at hh
      exact hh
    · intro h
      rw [hde]
      exact h.mul hsq
  rw [hi,FiniteField.isSquare_neg_one_iff,←Nat.card_eq_fintype_card,GaloisField.card 7 n hn,
    quadricSeven_power_mod_four]
  by_cases h : n%2=0 <;> simp [h]

/-- The genuine quadratic character value of any original nonsquare in
the actual extension equals (−1)ⁿ.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_extension_char (n : ℕ) (hn : n≠0) (d : ZMod 7) (hd : ¬IsSquare d) :
    letI : Fintype (GaloisField 7 n) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField 7 n) := Classical.decEq _
    quadraticChar (GaloisField 7 n) (algebraMap (ZMod 7) (GaloisField 7 n) d)=(-1:ℤ)^n := by
  letI : Fintype (GaloisField 7 n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 n) := Classical.decEq _
  have hd0 : d≠0 := by
    intro h
    subst d
    exact hd ⟨0,by simp⟩
  have hdi : algebraMap (ZMod 7) (GaloisField 7 n) d≠0 :=
    fun h => hd0 ((algebraMap (ZMod 7) (GaloisField 7 n)).injective (h.trans (map_zero _).symm))
  rw [quadricSeven_neg_one_power]
  by_cases h : n%2=0
  · rw [if_pos h]
    exact (quadraticChar_one_iff_isSquare hdi).mpr ((quadricSeven_extension_square_iff n hn d hd).mpr h)
  · rw [if_neg h]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun hs => h ((quadricSeven_extension_square_iff n hn d hd).mp hs))

/-- Actual projective quotient over the canonical extension field,
with the original base coefficient embedded by the native algebra map.
Math Workspace anchor: h-6533027c7df5396e -/
noncomputable def quadricSevenPoints (n : ℕ) (d : ZMod 7) : ℕ :=
  letI : Fintype (GaloisField 7 n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 n) := Classical.decEq _
  quadricExtensionPoints (GaloisField 7 n) (algebraMap (ZMod 7) (GaloisField 7 n) d)

/-- The full all-extension count of the all-one actual quadric: (7ⁿ+1)².
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_split_count (n : ℕ) (hn : n≠0) :
    (quadricSevenPoints n 1:ℤ)=1+(7:ℤ)^n+((7:ℤ)^n)^2+(7:ℤ)^n := by
  letI : Fintype (GaloisField 7 n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 n) := Classical.decEq _
  have hc : ringChar (GaloisField 7 n)≠2 := by rw [ringChar.eq (GaloisField 7 n) 7]; decide
  have h := quadricExtension_projective_count (GaloisField 7 n) hc 1 one_ne_zero
  rw [←Nat.card_eq_fintype_card,GaloisField.card 7 n hn] at h
  simpa only [quadricSevenPoints,map_one,Nat.cast_pow,Nat.cast_ofNat,mul_one] using h

/-- Exact all-extension count of the actual nonsquare-base-coefficient
quadric. Its signed correction is (−7)ⁿ, directly from local square
classes and the actual projective count.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_nonsplit_count (n : ℕ) (hn : n≠0)
    (d : ZMod 7) (hd : ¬IsSquare d) :
    (quadricSevenPoints n d:ℤ)=1+(7:ℤ)^n+((7:ℤ)^n)^2+(-7:ℤ)^n := by
  letI : Fintype (GaloisField 7 n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 n) := Classical.decEq _
  have hc : ringChar (GaloisField 7 n)≠2 := by rw [ringChar.eq (GaloisField 7 n) 7]; decide
  have hd0 : d≠0 := by
    intro h
    subst d
    exact hd ⟨0,by simp⟩
  have hdi : algebraMap (ZMod 7) (GaloisField 7 n) d≠0 :=
    fun h => hd0 ((algebraMap (ZMod 7) (GaloisField 7 n)).injective (h.trans (map_zero _).symm))
  have h := quadricExtension_projective_count (GaloisField 7 n) hc _ hdi
  rw [←Nat.card_eq_fintype_card,GaloisField.card 7 n hn,
    quadricSeven_extension_char n hn d hd] at h
  change (quadricSevenPoints n d:ℤ)=_ at h
  rw [Nat.cast_pow,←mul_pow] at h
  simpa only [Nat.cast_ofNat,mul_neg,mul_one] using h

/-- Actual base reciprocal root from the original m=2,r=4 native Gauss
factor and true quadratic coefficient, with even parity sign.
Math Workspace anchor: h-6533027c7df5396e -/
noncomputable def quadricSevenAlpha (d : ZMod 7) : ℂ :=
  gaussQuadraticChar 7 d*((gaussQuadraticSum 7)^4/7)

/-- The actual reciprocal root is +7 in the split case, −7 for
any nonsquare coefficient, as recorded by the original solution.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenAlpha_values (d : ZMod 7) (hd : ¬IsSquare d) :
    quadricSevenAlpha 1=7 ∧ quadricSevenAlpha d= -7 := by
  have ht := (diagonalQuadric_gauss_factor 7 (by decide)).2
  have hχ : gaussQuadraticChar 7 d= -1 := by
    rw [gaussQuadraticChar,MulChar.ringHomComp_apply,quadraticChar_neg_one_iff_not_isSquare.mpr hd]
    norm_num
  unfold quadricSevenAlpha
  rw [show ((7:ℕ):ℂ)=7 by norm_num] at ht
  rw [ht,map_one,one_mul,hχ,neg_one_mul]
  exact ⟨rfl,rfl⟩

#check quadricExtensionPair
#print axioms quadricExtensionPair
#check quadricExtension_pair_fiber
#print axioms quadricExtension_pair_fiber
#check quadricExtension_pair_fibers
#print axioms quadricExtension_pair_fibers
#check quadricExtension_char_div
#print axioms quadricExtension_char_div
#check quadricExtension_pair_convolution
#print axioms quadricExtension_pair_convolution
#check quadricExtension_char_square_total
#print axioms quadricExtension_char_square_total
#check quadricExtension_convolution_zero
#print axioms quadricExtension_convolution_zero
#check quadricExtension_pair_zero
#print axioms quadricExtension_pair_zero
#check quadricExtension_pair_nonzero
#print axioms quadricExtension_pair_nonzero
#check QuadricExtensionVector
#print axioms QuadricExtensionVector
#check quadricExtensionForm
#print axioms quadricExtensionForm
#check quadricExtensionAffine
#print axioms quadricExtensionAffine
#check quadricExtension_affine_fiber
#print axioms quadricExtension_affine_fiber
#check quadricExtension_affine_fibers
#print axioms quadricExtension_affine_fibers
#check quadricExtension_affine_count
#print axioms quadricExtension_affine_count
#check quadricExtension_zero_mem
#print axioms quadricExtension_zero_mem
#check quadricExtensionScale
#print axioms quadricExtensionScale
#check quadricExtension_scale_form
#print axioms quadricExtension_scale_form
#check quadricExtension_scale_comp
#print axioms quadricExtension_scale_comp
#check quadricExtension_scale_one
#print axioms quadricExtension_scale_one
#check quadricExtension_scale_nonzero
#print axioms quadricExtension_scale_nonzero
#check quadricExtension_scale_inj
#print axioms quadricExtension_scale_inj
#check QuadricExtensionRep
#print axioms QuadricExtensionRep
#check quadricExtensionAction
#print axioms quadricExtensionAction
#check quadricExtension_stabilizer
#print axioms quadricExtension_stabilizer
#check QuadricExtensionProjective
#print axioms QuadricExtensionProjective
#check quadricExtensionPoints
#print axioms quadricExtensionPoints
#check quadricExtension_card_relation
#print axioms quadricExtension_card_relation
#check quadricExtension_projective_count
#print axioms quadricExtension_projective_count
#check quadricSeven_nonsquare_class
#print axioms quadricSeven_nonsquare_class
#check quadricSeven_power_mod_four
#print axioms quadricSeven_power_mod_four
#check quadricSeven_neg_one_power
#print axioms quadricSeven_neg_one_power
#check quadricSeven_extension_square_iff
#print axioms quadricSeven_extension_square_iff
#check quadricSeven_extension_char
#print axioms quadricSeven_extension_char
#check quadricSevenPoints
#print axioms quadricSevenPoints
#check quadricSeven_split_count
#print axioms quadricSeven_split_count
#check quadricSeven_nonsplit_count
#print axioms quadricSeven_nonsplit_count
#check quadricSevenAlpha
#print axioms quadricSevenAlpha
#check quadricSevenAlpha_values
#print axioms quadricSevenAlpha_values

end MathLibrary.ClassicalNumberTheory
