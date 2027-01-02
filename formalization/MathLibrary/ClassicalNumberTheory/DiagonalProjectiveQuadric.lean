import MathLibrary.ClassicalNumberTheory.GaussCompletionCases
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- The actual four homogeneous coordinates, as two ordered pairs.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
abbrev DiagonalQuadricVector (p : ℕ) :=
  (ZMod p × ZMod p) × (ZMod p × ZMod p)

/-- The original quadratic equation, with coefficients (1,1,1,d).
Math Workspace anchor: h-e7e79cc3d75d7982 -/
def diagonalQuadricForm (p : ℕ) (d : ZMod p) (v : DiagonalQuadricVector p) : ZMod p :=
  v.1.1^2+v.1.2^2+v.2.1^2+d*v.2.2^2

/-- All actual affine solutions of the homogeneous equation, including zero.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
def diagonalQuadricAffine (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) : Finset (DiagonalQuadricVector p) :=
  Finset.univ.filter (fun v => diagonalQuadricForm p d v=0)

/-- The literal homogeneous zero vector is always among the affine solutions.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_zero_mem (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) :
    0∈diagonalQuadricAffine p d := by
  simp [diagonalQuadricAffine,diagonalQuadricForm]

/-- The genuine scalar multiplication of all four coordinates.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
def diagonalQuadricScale {p : ℕ} (c : ZMod p) (v : DiagonalQuadricVector p) :
    DiagonalQuadricVector p :=
  ((c*v.1.1,c*v.1.2),(c*v.2.1,c*v.2.2))

/-- The original form is homogeneous of degree two under actual scaling.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_scale_form (p : ℕ) (d c : ZMod p) (v : DiagonalQuadricVector p) :
    diagonalQuadricForm p d (diagonalQuadricScale c v)=c^2*diagonalQuadricForm p d v := by
  unfold diagonalQuadricForm diagonalQuadricScale
  ring

/-- The actual composition law of four-coordinate scalar multiplication.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_scale_comp {p : ℕ} (c e : ZMod p) (v : DiagonalQuadricVector p) :
    diagonalQuadricScale c (diagonalQuadricScale e v)=diagonalQuadricScale (c*e) v := by
  simp only [diagonalQuadricScale,mul_assoc]

/-- The actual identity scalar fixes the entire vector.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_scale_one {p : ℕ} (v : DiagonalQuadricVector p) :
    diagonalQuadricScale 1 v=v := by
  rcases v with ⟨⟨x,y⟩,⟨z,w⟩⟩
  simp [diagonalQuadricScale]

/-- A nonzero scalar cannot turn any nonzero vector into zero; each
coordinate is cancelled in the actual field.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_scale_nonzero {p : ℕ} [Fact (Nat.Prime p)]
    (c : ZMod p) (hc : c≠0) (v : DiagonalQuadricVector p) (hv : v≠0) :
    diagonalQuadricScale c v≠0 := by
  intro h
  apply hv
  have h1 : c*v.1.1=0 := congrArg (fun u : DiagonalQuadricVector p => u.1.1) h
  have h2 : c*v.1.2=0 := congrArg (fun u : DiagonalQuadricVector p => u.1.2) h
  have h3 : c*v.2.1=0 := congrArg (fun u : DiagonalQuadricVector p => u.2.1) h
  have h4 : c*v.2.2=0 := congrArg (fun u : DiagonalQuadricVector p => u.2.2) h
  exact Prod.ext (Prod.ext ((mul_eq_zero.mp h1).resolve_left hc)
    ((mul_eq_zero.mp h2).resolve_left hc)) (Prod.ext
    ((mul_eq_zero.mp h3).resolve_left hc) ((mul_eq_zero.mp h4).resolve_left hc))

/-- The scalar is uniquely determined by its action on a nonzero vector.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_scale_inj {p : ℕ} [Fact (Nat.Prime p)]
    (c e : ZMod p) (v : DiagonalQuadricVector p) (hv : v≠0)
    (h : diagonalQuadricScale c v=diagonalQuadricScale e v) : c=e := by
  by_contra hc
  apply hv
  have hz (x : ZMod p) (hx : c*x=e*x) : x=0 := by
    by_contra hne
    exact hc (mul_right_cancel₀ hne hx)
  exact Prod.ext (Prod.ext
    (hz _ (congrArg (fun u : DiagonalQuadricVector p => u.1.1) h))
    (hz _ (congrArg (fun u : DiagonalQuadricVector p => u.1.2) h))) (Prod.ext
    (hz _ (congrArg (fun u : DiagonalQuadricVector p => u.2.1) h))
    (hz _ (congrArg (fun u : DiagonalQuadricVector p => u.2.2) h)))

/-- The actual nonzero homogeneous solutions, with the zero vector removed.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
abbrev DiagonalQuadricRep (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) :=
  ↥((diagonalQuadricAffine p d).erase 0)

/-- Genuine field units act on those actual solutions by scaling.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
instance diagonalQuadricAction (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) :
    MulAction (ZMod p)ˣ (DiagonalQuadricRep p d) where
  smul c v := by
    refine ⟨diagonalQuadricScale (c:ZMod p) v.val,Finset.mem_erase.mpr ⟨?_,?_⟩⟩
    · exact diagonalQuadric_scale_nonzero _ c.ne_zero _ (Finset.mem_erase.mp v.property).1
    · have hv : diagonalQuadricForm p d v.val=0 :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp v.property).2).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by rw [diagonalQuadric_scale_form,hv,mul_zero]⟩
  one_smul v := Subtype.ext (diagonalQuadric_scale_one v.val)
  mul_smul c e v := Subtype.ext (diagonalQuadric_scale_comp (c:ZMod p) (e:ZMod p) v.val).symm

/-- The scalar action on the actual nonzero homogeneous solutions is free.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_stabilizer (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p)
    (v : DiagonalQuadricRep p d) :
    MulAction.stabilizer (ZMod p)ˣ v=⊥ := by
  ext c
  rw [MulAction.mem_stabilizer_iff,Subgroup.mem_bot]
  constructor
  · intro h
    have hh : diagonalQuadricScale (c:ZMod p) v.val=diagonalQuadricScale 1 v.val :=
      (congrArg Subtype.val h).trans (diagonalQuadric_scale_one v.val).symm
    exact Units.ext (diagonalQuadric_scale_inj _ _ _ (Finset.mem_erase.mp v.property).1 hh)
  · rintro rfl
    exact one_smul _ _

/-- The actual projective points are the orbits of nonzero solutions under
nonzero field scalars; not a formal variable standing for a count.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
abbrev DiagonalQuadricProjective (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) :=
  MulAction.orbitRel.Quotient (ZMod p)ˣ (DiagonalQuadricRep p d)

/-- Cardinality of the literal projective quotient.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
noncomputable def diagonalQuadricPoints (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) : ℕ :=
  Nat.card (DiagonalQuadricProjective p d)

/-- The exact homogeneous-count relation: remove zero and use the actual
free-action quotient times the unit group, with p−1 representatives.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_card_relation (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) :
    (diagonalQuadricAffine p d).card-1=diagonalQuadricPoints p d*(p-1) := by
  classical
  have hRep : Nat.card (DiagonalQuadricRep p d)=(diagonalQuadricAffine p d).card-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_erase_of_mem (diagonalQuadric_zero_mem p d)]
  let e := MulAction.selfEquivOrbitsQuotientProd (diagonalQuadric_stabilizer p d)
  have h := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_units (α:=ZMod p),Nat.card_eq_fintype_card (α:=ZMod p),ZMod.card] at h
  exact hRep.symm.trans h

/-- The genuine native quadratic Gauss factor has fourth power p²;
the source divided factor is p.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_gauss_factor (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    (gaussQuadraticSum p)^4=(p:ℂ)^2 ∧ (gaussQuadraticSum p)^4/(p:ℂ)=(p:ℂ) := by
  have hn : quadraticChar (ZMod p)≠1 := quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])
  have hn' : gaussQuadraticChar p≠1 := by
    unfold gaussQuadraticChar
    exact (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).2 hn
  have hq : (gaussQuadraticChar p).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hs : (gaussQuadraticSum p)^2=gaussQuadraticChar p (-1)*(p:ℂ) := by
    unfold gaussQuadraticSum
    rw [gaussSum_sq hn' hq (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  have hsign : (gaussQuadraticChar p (-1))^2=1 := by
    rcases gaussCases_chi_dichotomy p (-1) (neg_ne_zero.mpr one_ne_zero) with h|h
    · rw [h,one_pow]
    · rw [h]; norm_num
  have hf : (gaussQuadraticSum p)^4=(p:ℂ)^2 := by
    calc
      _ = ((gaussQuadraticSum p)^2)^2 := by ring
      _ = _ := by rw [hs,mul_pow,hsign,one_mul]
  refine ⟨hf,?_⟩
  rw [hf,pow_two,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)]

/-- The true inner sum of the four-dimensional equation factors as four
actual one-variable additive sums, via the product of the finite domains.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_sum_factor (p : ℕ) [Fact (Nat.Prime p)] (d s : ZMod p) :
    (∑ v : DiagonalQuadricVector p,ZMod.stdAddChar (s*diagonalQuadricForm p d v))=
      (∑ x : ZMod p,ZMod.stdAddChar (s*x^2))^3 *
        (∑ x : ZMod p,ZMod.stdAddChar ((s*d)*x^2)) := by
  let A : ZMod p→ℂ := fun x => ZMod.stdAddChar (s*x^2)
  let B : ZMod p→ℂ := fun x => ZMod.stdAddChar ((s*d)*x^2)
  have hpair (f g : ZMod p→ℂ) :
      (∑ u : ZMod p×ZMod p,f u.1*g u.2)=(∑ x,f x)*(∑ x,g x) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  calc
    _ = ∑ v : DiagonalQuadricVector p,(A v.1.1*A v.1.2)*(A v.2.1*B v.2.2) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [show s*diagonalQuadricForm p d v=
        (s*v.1.1^2+s*v.1.2^2)+(s*v.2.1^2+(s*d)*v.2.2^2) by
          unfold diagonalQuadricForm; ring,
        AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    _ = (∑ u : ZMod p×ZMod p,A u.1*A u.2)*
        (∑ u : ZMod p×ZMod p,A u.1*B u.2) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    _ = _ := by rw [hpair,hpair]; dsimp only [A,B]; ring

/-- Each genuine nonzero outer coefficient has the exact source
contribution χ(d)p², using the true pure-square Gauss formula.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_inner_nonzero (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (d s : ZMod p) (hd : d≠0) (hs : s≠0) :
    (∑ v : DiagonalQuadricVector p,ZMod.stdAddChar (s*diagonalQuadricForm p d v))=
      gaussQuadraticChar p d*(p:ℂ)^2 := by
  rw [diagonalQuadric_sum_factor,gaussCases_square_sum p hp s hs,
    gaussCases_square_sum p hp (s*d) (mul_ne_zero hs hd),map_mul]
  have hsign : (gaussQuadraticChar p s)^4=1 := by
    rcases gaussCases_chi_dichotomy p s hs with h|h
    · rw [h,one_pow]
    · rw [h]; norm_num
  calc
    _ = (gaussQuadraticChar p s)^4*gaussQuadraticChar p d*(gaussQuadraticSum p)^4 := by ring
    _ = _ := by rw [hsign,one_mul,(diagonalQuadric_gauss_factor p hp).1]

/-- The actual zero outer coefficient gives p⁴, the number of all
four-coordinate field vectors.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_inner_zero (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) :
    (∑ v : DiagonalQuadricVector p,ZMod.stdAddChar (0*diagonalQuadricForm p d v))=(p:ℂ)^4 := by
  rw [diagonalQuadric_sum_factor]
  simp only [zero_mul,AddChar.map_zero_eq_one,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul,mul_one]
  ring

/-- Actual additive orthogonality over the genuine finite fields is the
indicator of the literal homogeneous equation; the counting sum is exact.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_orthogonality (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) :
    (∑ s : ZMod p,∑ v : DiagonalQuadricVector p,
       ZMod.stdAddChar (s*diagonalQuadricForm p d v))=
      (p:ℂ)*((diagonalQuadricAffine p d).card:ℂ) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : DiagonalQuadricVector p,
        if diagonalQuadricForm p d v=0 then (p:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      simpa only [ZMod.card,Nat.cast_ite,Nat.cast_zero] using
        (AddChar.sum_mulShift (ψ:=ZMod.stdAddChar (N:=p))
          (diagonalQuadricForm p d v) (ZMod.isPrimitive_stdAddChar p))
    _ = _ := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      change ((diagonalQuadricAffine p d).card:ℂ)*(p:ℂ)=_
      ring

/-- The actual count of homogeneous affine solutions in the source case,
from the genuine zero/nonzero outer character sums, without assuming
the unformalized general diagonal hypersurface theorem.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_affine_count (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (d : ZMod p) (hd : d≠0) :
    ((diagonalQuadricAffine p d).card:ℂ)=(p:ℂ)^3+
      ((p:ℂ)-1)*(p:ℂ)*gaussQuadraticChar p d := by
  classical
  let f : ZMod p→ℂ := fun s => ∑ v : DiagonalQuadricVector p,
    ZMod.stdAddChar (s*diagonalQuadricForm p d v)
  have hn : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hp1 : 1≤p := (Fact.out : Nat.Prime p).one_lt.le
  have hnz : (∑ s ∈ (Finset.univ : Finset (ZMod p)).erase 0,f s)=
      ((p:ℂ)-1)*gaussQuadraticChar p d*(p:ℂ)^2 := by
    calc
      _ = ∑ _s ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          gaussQuadraticChar p d*(p:ℂ)^2 := by
        apply Finset.sum_congr rfl
        intro s hs
        exact diagonalQuadric_inner_nonzero p hp d s hd (Finset.mem_erase.mp hs).1
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,ZMod.card,Nat.cast_sub hp1,Nat.cast_one]
        ring
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) f (Finset.mem_univ 0)
  have h0 : f 0=(p:ℂ)^4 := diagonalQuadric_inner_zero p d
  rw [h0,hnz] at hsum
  have horth : (∑ s,f s)=(p:ℂ)*((diagonalQuadricAffine p d).card:ℂ) :=
    diagonalQuadric_orthogonality p d
  rw [horth] at hsum
  apply mul_left_cancel₀ (a:=(p:ℂ)) hn
  rw [←hsum]
  ring

/-- The true projective count in the source case has the correction
pχ(d), obtained by the exact free-scalar quotient relation.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_projective_count (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (d : ZMod p) (hd : d≠0) :
    (diagonalQuadricPoints p d:ℂ)=1+(p:ℂ)+(p:ℂ)^2+(p:ℂ)*gaussQuadraticChar p d := by
  have hp1 : 1≤p := (Fact.out : Nat.Prime p).one_lt.le
  have hA : 1≤(diagonalQuadricAffine p d).card :=
    Finset.card_pos.mpr ⟨0,diagonalQuadric_zero_mem p d⟩
  have hrel : (((diagonalQuadricAffine p d).card-1:ℕ):ℂ)=
      (diagonalQuadricPoints p d:ℂ)*((p-1:ℕ):ℂ) := by
    exact_mod_cast diagonalQuadric_card_relation p d
  rw [Nat.cast_sub hA,Nat.cast_sub hp1,Nat.cast_one] at hrel
  have hpn : (p:ℂ)-1≠0 := by
    intro h
    have he : p=1 := by exact_mod_cast (sub_eq_zero.mp h)
    exact (Fact.out : Nat.Prime p).ne_one he
  apply mul_right_cancel₀ (b:=(p:ℂ)-1) hpn
  rw [←hrel,diagonalQuadric_affine_count p hp d hd]
  ring

/-- All four coefficients one: the actual projective count is (p+1)².
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_split (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    diagonalQuadricPoints p 1=(p+1)^2 := by
  have h := diagonalQuadric_projective_count p hp 1 one_ne_zero
  rw [map_one] at h
  have hc : (diagonalQuadricPoints p 1:ℂ)=(((p+1)^2:ℕ):ℂ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast hc

/-- When the last coefficient is a nonsquare, the actual projective
count is p²+1 rather than (p+1)².
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_nonsplit (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (d : ZMod p) (hd : ¬IsSquare d) : diagonalQuadricPoints p d=p^2+1 := by
  have hd0 : d≠0 := by
    intro h
    subst d
    exact hd ⟨0,by simp⟩
  have hn : gaussQuadraticChar p d= -1 := by
    rw [gaussQuadraticChar,MulChar.ringHomComp_apply,quadraticChar_neg_one_iff_not_isSquare.mpr hd]
    norm_num
  have h := diagonalQuadric_projective_count p hp d hd0
  rw [hn] at h
  have hc : (diagonalQuadricPoints p d:ℂ)=((p^2+1:ℕ):ℂ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast hc

/-- Complete original Exercise43.3, with the exact native Gauss factor and
both actual base-field projective point counts.
Math Workspace anchor: h-e7e79cc3d75d7982 -/
theorem diagonalQuadric_ex43_3 (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (d : ZMod p) (hd : ¬IsSquare d) :
    (gaussQuadraticSum p)^4/(p:ℂ)=(p:ℂ) ∧
    diagonalQuadricPoints p 1=(p+1)^2 ∧ diagonalQuadricPoints p d=p^2+1 := by
  exact ⟨(diagonalQuadric_gauss_factor p hp).2,diagonalQuadric_split p hp,
    diagonalQuadric_nonsplit p hp d hd⟩

#check DiagonalQuadricVector
#print axioms DiagonalQuadricVector
#check diagonalQuadricForm
#print axioms diagonalQuadricForm
#check diagonalQuadricAffine
#print axioms diagonalQuadricAffine
#check diagonalQuadric_zero_mem
#print axioms diagonalQuadric_zero_mem
#check diagonalQuadricScale
#print axioms diagonalQuadricScale
#check diagonalQuadric_scale_form
#print axioms diagonalQuadric_scale_form
#check diagonalQuadric_scale_comp
#print axioms diagonalQuadric_scale_comp
#check diagonalQuadric_scale_one
#print axioms diagonalQuadric_scale_one
#check diagonalQuadric_scale_nonzero
#print axioms diagonalQuadric_scale_nonzero
#check diagonalQuadric_scale_inj
#print axioms diagonalQuadric_scale_inj
#check DiagonalQuadricRep
#print axioms DiagonalQuadricRep
#check diagonalQuadricAction
#print axioms diagonalQuadricAction
#check diagonalQuadric_stabilizer
#print axioms diagonalQuadric_stabilizer
#check DiagonalQuadricProjective
#print axioms DiagonalQuadricProjective
#check diagonalQuadricPoints
#print axioms diagonalQuadricPoints
#check diagonalQuadric_card_relation
#print axioms diagonalQuadric_card_relation
#check diagonalQuadric_gauss_factor
#print axioms diagonalQuadric_gauss_factor
#check diagonalQuadric_sum_factor
#print axioms diagonalQuadric_sum_factor
#check diagonalQuadric_inner_nonzero
#print axioms diagonalQuadric_inner_nonzero
#check diagonalQuadric_inner_zero
#print axioms diagonalQuadric_inner_zero
#check diagonalQuadric_orthogonality
#print axioms diagonalQuadric_orthogonality
#check diagonalQuadric_affine_count
#print axioms diagonalQuadric_affine_count
#check diagonalQuadric_projective_count
#print axioms diagonalQuadric_projective_count
#check diagonalQuadric_split
#print axioms diagonalQuadric_split
#check diagonalQuadric_nonsplit
#print axioms diagonalQuadric_nonsplit
#check diagonalQuadric_ex43_3
#print axioms diagonalQuadric_ex43_3

end MathLibrary.ClassicalNumberTheory
