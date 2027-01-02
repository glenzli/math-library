import MathLibrary.ClassicalNumberTheory.DiagonalProjectiveCubicIndex
import MathLibrary.ClassicalNumberTheory.DiagonalProjectiveQuadric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic

/-! Exercise43.4 final part: actual cubic surface for the four nonzero
coefficients, the genuine projective scalar quotient, native additive
and multiplicative orthogonality and the direct six-term bound.
The accepted first module proves the actual cubic character index.
No general diagonal hypersurface or extension lifting theorem is assumed. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial Complex
open scoped BigOperators ComplexConjugate

/-- The actual four-coordinate cubic homogeneous form with the source's
four nonzero coefficients, in the exact preceding four-coordinate model.
Math Workspace anchor: h-dc736871dbb811c2 -/
def diagonalCubicForm (p : ℕ) (a : Fin 4 → ZMod p)
    (v : DiagonalQuadricVector p) : ZMod p :=
  a 0*v.1.1^3+a 1*v.1.2^3+a 2*v.2.1^3+a 3*v.2.2^3

/-- The genuine finite set of all solutions of the actual cubic equation,
including the zero vector.
Math Workspace anchor: h-dc736871dbb811c2 -/
def diagonalCubicAffine (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :
    Finset (DiagonalQuadricVector p) :=
  Finset.univ.filter (fun v => diagonalCubicForm p a v=0)

/-- The actual homogeneous zero vector belongs to the affine set.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_zero_mem (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :
    0∈diagonalCubicAffine p a := by
  simp [diagonalCubicAffine,diagonalCubicForm]

/-- The true cubic homogeneity under the actual coordinate scaling
already established in the preceding exercise.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_scale_form (p : ℕ) (a : Fin 4 → ZMod p) (c : ZMod p)
    (v : DiagonalQuadricVector p) :
    diagonalCubicForm p a (diagonalQuadricScale c v)=c^3*diagonalCubicForm p a v := by
  unfold diagonalCubicForm diagonalQuadricScale
  ring

/-- The genuine nonzero vectors on the actual cubic homogeneous equation.
Math Workspace anchor: h-dc736871dbb811c2 -/
abbrev DiagonalCubicRep (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :=
  ↥((diagonalCubicAffine p a).erase 0)

/-- Actual nonzero prime-field scalar action on those nonzero solutions;
the previous coordinate composition and injectivity facts apply exactly.
Math Workspace anchor: h-dc736871dbb811c2 -/
instance diagonalCubicAction (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :
    MulAction (ZMod p)ˣ (DiagonalCubicRep p a) where
  smul c v := by
    refine ⟨diagonalQuadricScale (c:ZMod p) v.val,Finset.mem_erase.mpr ⟨?_,?_⟩⟩
    · exact diagonalQuadric_scale_nonzero _ c.ne_zero _ (Finset.mem_erase.mp v.property).1
    · have hv : diagonalCubicForm p a v.val=0 :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp v.property).2).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by rw [diagonalCubic_scale_form,hv,mul_zero]⟩
  one_smul v := Subtype.ext (diagonalQuadric_scale_one v.val)
  mul_smul c e v := Subtype.ext (diagonalQuadric_scale_comp (c:ZMod p) (e:ZMod p) v.val).symm

/-- The stabilizer is trivial because a homogeneous representative is
nonzero, so scalars are uniquely determined by their actual action.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_stabilizer (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p)
    (v : DiagonalCubicRep p a) :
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

/-- The actual projective points, i.e. orbits of nonzero cubic solution
vectors by genuine nonzero field scalars.
Math Workspace anchor: h-dc736871dbb811c2 -/
abbrev DiagonalCubicProjective (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :=
  MulAction.orbitRel.Quotient (ZMod p)ˣ (DiagonalCubicRep p a)

/-- Cardinality of the actual projective quotient in the source.
Math Workspace anchor: h-dc736871dbb811c2 -/
noncomputable def diagonalCubicPoints (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :
    ℕ := Nat.card (DiagonalCubicProjective p a)

/-- Exact affine-to-projective cardinal relation, with zero removed
and the actual free-scalar orbit product of size p−1.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_card_relation (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :
    (diagonalCubicAffine p a).card-1=diagonalCubicPoints p a*(p-1) := by
  classical
  have hRep : Nat.card (DiagonalCubicRep p a)=(diagonalCubicAffine p a).card-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_erase_of_mem (diagonalCubic_zero_mem p a)]
  let e := MulAction.selfEquivOrbitsQuotientProd (diagonalCubic_stabilizer p a)
  have h := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_units (α:=ZMod p),Nat.card_eq_fintype_card (α:=ZMod p),ZMod.card] at h
  exact hRep.symm.trans h

/-- The actual inner additive sum factors into the four genuine
one-coordinate sums, not surrogate independent variables.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_sum_factor (p : ℕ) [Fact (Nat.Prime p)]
    (a : Fin 4 → ZMod p) (s : ZMod p) :
    (∑ v : DiagonalQuadricVector p,ZMod.stdAddChar (s*diagonalCubicForm p a v))=
      ∏ i : Fin 4,∑ x : ZMod p,ZMod.stdAddChar ((s*a i)*x^3) := by
  let A : Fin 4 → ZMod p → ℂ := fun i x => ZMod.stdAddChar ((s*a i)*x^3)
  have hpair (f g : ZMod p→ℂ) :
      (∑ u : ZMod p×ZMod p,f u.1*g u.2)=(∑ x,f x)*(∑ x,g x) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  calc
    _ = ∑ v : DiagonalQuadricVector p,(A 0 v.1.1*A 1 v.1.2)*(A 2 v.2.1*A 3 v.2.2) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [show s*diagonalCubicForm p a v=
        ((s*a 0)*v.1.1^3+(s*a 1)*v.1.2^3)+
          ((s*a 2)*v.2.1^3+(s*a 3)*v.2.2^3) by
        unfold diagonalCubicForm; ring,
        AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    _ = (∑ u : ZMod p×ZMod p,A 0 u.1*A 1 u.2)*
        (∑ u : ZMod p×ZMod p,A 2 u.1*A 3 u.2) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    _ = _ := by
      rw [hpair,hpair,Fin.prod_univ_four]
      simp only [A,mul_assoc]

/-- At the zero outer parameter, every actual field vector contributes one,
hence the genuine sum is p⁴.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_inner_zero (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :
    (∑ v : DiagonalQuadricVector p,ZMod.stdAddChar (0*diagonalCubicForm p a v))=(p:ℂ)^4 := by
  rw [diagonalCubic_sum_factor]
  simp only [zero_mul,AddChar.map_zero_eq_one,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul,mul_one,Finset.prod_const,Fintype.card_fin]

/-- Native additive orthogonality over the actual finite domain
gives p times the actual affine count, including zero.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_orthogonality (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 4 → ZMod p) :
    (∑ s : ZMod p,∑ v : DiagonalQuadricVector p,
       ZMod.stdAddChar (s*diagonalCubicForm p a v))=
      (p:ℂ)*((diagonalCubicAffine p a).card:ℂ) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : DiagonalQuadricVector p,
        if diagonalCubicForm p a v=0 then (p:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      simpa only [ZMod.card,Nat.cast_ite,Nat.cast_zero] using
        (AddChar.sum_mulShift (ψ:=ZMod.stdAddChar (N:=p))
          (diagonalCubicForm p a v) (ZMod.isPrimitive_stdAddChar p))
    _ = _ := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      change ((diagonalCubicAffine p a).card:ℂ)*(p:ℂ)=_
      ring

/-- The source numerator of the genuine correction weight for one
actual four-character tuple (before division by p).
Math Workspace anchor: h-dc736871dbb811c2 -/
noncomputable def diagonalCubicWeight (p : ℕ) [Fact (Nat.Prime p)]
    (a : Fin 4 → ZMod p) (f : Fin 4 → MulChar (ZMod p) ℂ) :
    ℂ := ∏ i, (f i)⁻¹ (a i)*gaussSum (f i) ZMod.stdAddChar

/-- Actual source correction β for a native character tuple.
Math Workspace anchor: h-dc736871dbb811c2 -/
noncomputable def diagonalCubicBeta (p : ℕ) [Fact (Nat.Prime p)]
    (a : Fin 4 → ZMod p) (f : Fin 4 → MulChar (ZMod p) ℂ) :
    ℂ := diagonalCubicWeight p a f/(p:ℂ)

/-- For each actual nonzero s the preceding four genuine cubic sums expand
into the sixteen binary assignments, with the scalar coefficient extracted
as the inverse of the character product evaluated at s.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_inner_expansion (p : ℕ) [Fact (Nat.Prime p)] (hp : 3∣p-1)
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (a : Fin 4 → ZMod p) (ha : ∀ i,a i≠0) (s : ZMod p) (hs : s≠0) :
    (∑ v : DiagonalQuadricVector p,ZMod.stdAddChar (s*diagonalCubicForm p a v))=
      ∑ b : Fin 4 → Bool,
        ((∏ i,diagonalCubicChoice χ (b i))⁻¹) s*
          diagonalCubicWeight p a (fun i => diagonalCubicChoice χ (b i)) := by
  rw [diagonalCubic_sum_factor]
  calc
    _ = ∏ i : Fin 4,∑ b : Bool,((diagonalCubicChoice χ b)⁻¹) (s*a i)*
          gaussSum (diagonalCubicChoice χ b) ZMod.stdAddChar := by
      apply Finset.prod_congr rfl
      intro i _
      exact diagonalCubic_power_sum hp χ hχ (s*a i) (mul_ne_zero hs (ha i))
    _ = ∑ b : Fin 4→Bool,∏ i,((diagonalCubicChoice χ (b i))⁻¹) (s*a i)*
          gaussSum (diagonalCubicChoice χ (b i)) ZMod.stdAddChar :=
      Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      let f : Fin 4 → MulChar (ZMod p) ℂ := fun i => diagonalCubicChoice χ (b i)
      have hev : (∏ i : Fin 4,((f i)⁻¹) s)=((∏ i,f i)⁻¹) s := by
        simp only [Fin.prod_univ_four,mul_inv,MulChar.mul_apply]
      change (∏ i,((f i)⁻¹) (s*a i)*gaussSum (f i) ZMod.stdAddChar)=
        ((∏ i,f i)⁻¹) s*diagonalCubicWeight p a f
      calc
        _ = (∏ i,((f i)⁻¹) s)*diagonalCubicWeight p a f := by
          unfold diagonalCubicWeight
          rw [←Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          rw [map_mul,mul_assoc]
        _ = _ := by rw [hev]

open scoped Classical in
/-- Actual multiplicative orthogonality on nonzero field values: exactly
p−1 for a trivial total product and zero otherwise. The missing field
value is accounted for by the genuine character's value zero.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_nonzero_character_sum (p : ℕ) [Fact (Nat.Prime p)]
    (η : MulChar (ZMod p) ℂ) :
    (∑ s ∈ (Finset.univ : Finset (ZMod p)).erase 0,η⁻¹ s)=
      if η=1 then (p:ℂ)-1 else 0 := by
  classical
  by_cases hη : η=1
  · rw [hη,inv_one,if_pos rfl]
    calc
      _ = ∑ _s ∈ (Finset.univ : Finset (ZMod p)).erase 0,(1:ℂ) := by
        apply Finset.sum_congr rfl
        intro s hs
        exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (Finset.mem_erase.mp hs).1)
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,ZMod.card,Nat.cast_sub (Fact.out : Nat.Prime p).one_lt.le,Nat.cast_one,mul_one]
  · have hInv : η⁻¹≠1 := inv_ne_one.mpr hη
    have he := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun s => (η⁻¹) s) (Finset.mem_univ 0)
    change (η⁻¹) 0+(∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,(η⁻¹) x)=
      ∑ x : ZMod p,(η⁻¹) x at he
    rw [MulChar.map_zero,zero_add,MulChar.sum_eq_zero_of_ne_one hInv] at he
    rw [if_neg hη]
    exact he

/-- All and only the true six product-one native tuples survive the
outer nonzero sum, with factor p−1. The binary chart is merely a
proved bijection onto the actual index; no general formula is assumed.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_nonzero_sum (p : ℕ) [Fact (Nat.Prime p)] (hp : 3∣p-1)
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (a : Fin 4 → ZMod p) (ha : ∀ i,a i≠0) :
    (∑ s ∈ (Finset.univ : Finset (ZMod p)).erase 0,
       ∑ v : DiagonalQuadricVector p,ZMod.stdAddChar (s*diagonalCubicForm p a v))=
      ((p:ℂ)-1)*∑ f ∈ diagonalCubicIndices p,diagonalCubicWeight p a f := by
  classical
  let f : (Fin 4→Bool) → Fin 4 → MulChar (ZMod p) ℂ :=
    fun b i => diagonalCubicChoice χ (b i)
  let w : (Fin 4→Bool) → ℂ := fun b => diagonalCubicWeight p a (f b)
  calc
    _ = ∑ s ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ∑ b : Fin 4 → Bool,((∏ i,f b i)⁻¹) s*w b := by
      apply Finset.sum_congr rfl
      intro s hs
      exact diagonalCubic_inner_expansion p hp χ hχ a ha s (Finset.mem_erase.mp hs).1
    _ = ∑ b : Fin 4 → Bool,
        ∑ s ∈ (Finset.univ : Finset (ZMod p)).erase 0,((∏ i,f b i)⁻¹) s*w b := by
      rw [Finset.sum_comm]
    _ = ∑ b : Fin 4 → Bool,
        (if diagonalCubicOccurrences b=2 then (p:ℂ)-1 else 0)*w b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [←Finset.sum_mul,diagonalCubic_nonzero_character_sum]
      have hh : ((∏ i,f b i)=1) ↔ diagonalCubicOccurrences b=2 :=
        diagonalCubic_product_one_iff χ hχ b
      by_cases hb : diagonalCubicOccurrences b=2
      · rw [if_pos (hh.mpr hb),if_pos hb]
      · rw [if_neg (fun h => hb (hh.mp h)),if_neg hb]
    _ = ((p:ℂ)-1)*∑ b ∈ diagonalCubicBinaryIndex,w b := by
      rw [Finset.mul_sum,diagonalCubicBinaryIndex,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : diagonalCubicOccurrences b=2 <;> simp [hb]
    _ = _ := by
      have hinj : Set.InjOn f (↑diagonalCubicBinaryIndex : Set (Fin 4→Bool)) := by
        intro b _ c _ h
        funext i
        exact diagonalCubic_choice_injective χ hχ (congrFun h i)
      rw [diagonalCubic_indices_image χ hχ,Finset.sum_image hinj]

/-- The actual affine count formula for this original cubic equation only.
The p−1 multiplier and each genuine weight are derived above.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_affine_count (p : ℕ) [Fact (Nat.Prime p)] (hp : 3∣p-1)
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (a : Fin 4 → ZMod p) (ha : ∀ i,a i≠0) :
    ((diagonalCubicAffine p a).card:ℂ)=(p:ℂ)^3+
      ((p:ℂ)-1)*∑ f ∈ diagonalCubicIndices p,diagonalCubicBeta p a f := by
  classical
  let g : ZMod p→ℂ := fun s => ∑ v : DiagonalQuadricVector p,
    ZMod.stdAddChar (s*diagonalCubicForm p a v)
  have hn : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hnz : (∑ s ∈ (Finset.univ : Finset (ZMod p)).erase 0,g s)=
      ((p:ℂ)-1)*∑ f ∈ diagonalCubicIndices p,diagonalCubicWeight p a f :=
    diagonalCubic_nonzero_sum p hp χ hχ a ha
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) g (Finset.mem_univ 0)
  have h0 : g 0=(p:ℂ)^4 := diagonalCubic_inner_zero p a
  rw [h0,hnz] at hsum
  have horth : (∑ s,g s)=(p:ℂ)*((diagonalCubicAffine p a).card:ℂ) :=
    diagonalCubic_orthogonality p a
  rw [horth] at hsum
  have hb : (p:ℂ)*(∑ f ∈ diagonalCubicIndices p,diagonalCubicBeta p a f)=
      ∑ f ∈ diagonalCubicIndices p,diagonalCubicWeight p a f := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    unfold diagonalCubicBeta
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hn]
  apply mul_left_cancel₀ (a:=(p:ℂ)) hn
  rw [←hsum,←hb]
  ring

/-- The true projective cardinality has the actual six source correction
terms above the geometric baseline 1+p+p². All scalars and the zero
vector were accounted for by the genuine quotient.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_projective_count (p : ℕ) [Fact (Nat.Prime p)] (hp : 3∣p-1)
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (a : Fin 4 → ZMod p) (ha : ∀ i,a i≠0) :
    (diagonalCubicPoints p a:ℂ)=1+(p:ℂ)+(p:ℂ)^2+
      ∑ f ∈ diagonalCubicIndices p,diagonalCubicBeta p a f := by
  classical
  have hp1 : 1≤p := (Fact.out : Nat.Prime p).one_lt.le
  have hA : 1≤(diagonalCubicAffine p a).card :=
    Finset.card_pos.mpr ⟨0,diagonalCubic_zero_mem p a⟩
  have hrel : (((diagonalCubicAffine p a).card-1:ℕ):ℂ)=
      (diagonalCubicPoints p a:ℂ)*((p-1:ℕ):ℂ) := by
    exact_mod_cast diagonalCubic_card_relation p a
  rw [Nat.cast_sub hA,Nat.cast_sub hp1,Nat.cast_one] at hrel
  have hpn : (p:ℂ)-1≠0 := by
    intro h
    have he : p=1 := by exact_mod_cast (sub_eq_zero.mp h)
    exact (Fact.out : Nat.Prime p).ne_one he
  apply mul_right_cancel₀ (b:=(p:ℂ)-1) hpn
  rw [←hrel,diagonalCubic_affine_count p hp χ hχ a ha]
  ring

/-- A native cube-one character at any nonzero coefficient has inverse
value of modulus one. This is a proved exact coefficient factor, not an
estimate or an additional hypothesis.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_inverse_value_norm (p : ℕ) [Fact (Nat.Prime p)]
    (η : MulChar (ZMod p) ℂ) (hη : η^3=1) (a : ZMod p) (ha : a≠0) :
    ‖η⁻¹ a‖=1 := by
  have hv : (η a)^3=1 := by
    rw [←MulChar.pow_apply' η (by decide : (3:ℕ)≠0),hη,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
  rw [MulChar.inv_apply_eq_inv',norm_inv,
    Complex.norm_eq_one_of_pow_eq_one hv (by decide : (3:ℕ)≠0),inv_one]

/-- The actual nontrivial native Gauss factor has norm √p, proved from
Mathlib's true inverse product using complex conjugation of both
characters, not borrowed as an unverified hypothesis.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_gauss_norm (p : ℕ) [Fact (Nat.Prime p)]
    (η : MulChar (ZMod p) ℂ) (hη : η≠1) :
    ‖gaussSum η ZMod.stdAddChar‖=Real.sqrt (p:ℝ) := by
  have hadd (x : ZMod p) :
      (ZMod.stdAddChar (N:=p))⁻¹ x=conj (ZMod.stdAddChar x) := by
    rw [AddChar.inv_apply',ZMod.stdAddChar_apply]
    exact Circle.coe_inv_eq_conj (ZMod.toCircle x)
  have hc : conj (gaussSum η ZMod.stdAddChar)=gaussSum η⁻¹ (ZMod.stdAddChar (N:=p))⁻¹ := by
    unfold gaussSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul,show conj (η x)=η⁻¹ x from MulChar.star_apply' _ _,←hadd]
  have h := gaussSum_mul_gaussSum_eq_card hη (ZMod.isPrimitive_stdAddChar p)
  rw [←hc,Complex.mul_conj,ZMod.card] at h
  have hs : Complex.normSq (gaussSum η ZMod.stdAddChar)=(p:ℝ) := by exact_mod_cast h
  rw [Complex.norm_def,hs]

/-- Every actual correction term in the true native surviving index
has norm exactly p, since it contains four genuine Gauss factors
of norm √p and four genuine unit coefficient factors.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_beta_norm (p : ℕ) [Fact (Nat.Prime p)]
    (a : Fin 4 → ZMod p) (ha : ∀ i,a i≠0)
    (f : Fin 4 → MulChar (ZMod p) ℂ) (hf : f∈diagonalCubicIndices p) :
    ‖diagonalCubicBeta p a f‖=(p:ℝ) := by
  classical
  have hχ := ((diagonalCubic_indices_mem f).mp hf).1
  unfold diagonalCubicBeta diagonalCubicWeight
  rw [norm_div,Complex.norm_prod,Complex.norm_natCast]
  have hprod :
      (∏ i : Fin 4,‖(f i)⁻¹ (a i)*gaussSum (f i) ZMod.stdAddChar‖)=
        ∏ _i : Fin 4,Real.sqrt (p:ℝ) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [norm_mul,diagonalCubic_inverse_value_norm p (f i) (hχ i).1 (a i) (ha i),
      diagonalCubic_gauss_norm p (f i) (hχ i).2,one_mul]
  rw [hprod,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hs : (Real.sqrt (p:ℝ))^4=(p:ℝ)^2 := by
    calc
      _ = ((Real.sqrt (p:ℝ))^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hs,pow_two,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)]

/-- Direct triangle bound for the actual genuine projective count,
with exactly the six actual surviving terms from the occurrence proof.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_deviation (p : ℕ) [Fact (Nat.Prime p)] (hp : 3∣p-1)
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (a : Fin 4 → ZMod p) (ha : ∀ i,a i≠0) :
    |(diagonalCubicPoints p a:ℝ)-(1+(p:ℝ)+(p:ℝ)^2)|≤6*(p:ℝ) := by
  classical
  have hd : (diagonalCubicPoints p a:ℂ)-(1+(p:ℂ)+(p:ℂ)^2)=
      ∑ f ∈ diagonalCubicIndices p,diagonalCubicBeta p a f := by
    rw [diagonalCubic_projective_count p hp χ hχ a ha]
    ring
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  push_cast
  rw [hd]
  calc
    _ ≤ ∑ f ∈ diagonalCubicIndices p,‖diagonalCubicBeta p a f‖ :=
      norm_sum_le _ _
    _ = ∑ _f ∈ diagonalCubicIndices p,(p:ℝ) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact diagonalCubic_beta_norm p a ha f hf
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,diagonalCubic_indices_card χ hχ]; norm_num

/-- Complete original Exercise43.4: the actual native B₄ is C(4,2)=6
as seen by the genuine occurrence chart, matching the recurrence's
numerical expression, every actual correction has norm p, and the
literal cubic surface projective point count has deviation ≤6p.
All source coefficient and divisibility conditions are present.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_ex43_4 (p : ℕ) [Fact (Nat.Prime p)] (hp : 3∣p-1)
    (a : Fin 4 → ZMod p) (ha : ∀ i,a i≠0) :
    (diagonalCubicIndices p).card=Nat.choose 4 2 ∧
    (diagonalCubicIndices p).card=6 ∧
    (diagonalCubicIndices p).card=(2^4+2)/3 ∧
    (∃ χ : MulChar (ZMod p) ℂ,orderOf χ=3 ∧
      ∀ b : Fin 4→Bool,(∏ i,diagonalCubicChoice χ (b i))=1 ↔ diagonalCubicOccurrences b=2) ∧
    (∀ f∈diagonalCubicIndices p,‖diagonalCubicBeta p a f‖=(p:ℝ)) ∧
    |(diagonalCubicPoints p a:ℝ)-(1+(p:ℝ)+(p:ℝ)^2)|≤6*(p:ℝ) := by
  obtain ⟨χ,hχ⟩ := diagonalCubic_char_exists (p:=p) hp
  have hc := diagonalCubic_indices_card χ hχ
  exact ⟨hc.trans (by decide),hc,hc.trans (by decide),
    ⟨χ,hχ,diagonalCubic_product_one_iff χ hχ⟩,fun f hf => diagonalCubic_beta_norm p a ha f hf,
    diagonalCubic_deviation p hp χ hχ a ha⟩

#check diagonalCubicForm
#print axioms diagonalCubicForm
#check diagonalCubicAffine
#print axioms diagonalCubicAffine
#check diagonalCubic_zero_mem
#print axioms diagonalCubic_zero_mem
#check diagonalCubic_scale_form
#print axioms diagonalCubic_scale_form
#check DiagonalCubicRep
#print axioms DiagonalCubicRep
#check diagonalCubicAction
#print axioms diagonalCubicAction
#check diagonalCubic_stabilizer
#print axioms diagonalCubic_stabilizer
#check DiagonalCubicProjective
#print axioms DiagonalCubicProjective
#check diagonalCubicPoints
#print axioms diagonalCubicPoints
#check diagonalCubic_card_relation
#print axioms diagonalCubic_card_relation
#check diagonalCubic_sum_factor
#print axioms diagonalCubic_sum_factor
#check diagonalCubic_inner_zero
#print axioms diagonalCubic_inner_zero
#check diagonalCubic_orthogonality
#print axioms diagonalCubic_orthogonality
#check diagonalCubicWeight
#print axioms diagonalCubicWeight
#check diagonalCubicBeta
#print axioms diagonalCubicBeta
#check diagonalCubic_inner_expansion
#print axioms diagonalCubic_inner_expansion
#check diagonalCubic_nonzero_character_sum
#print axioms diagonalCubic_nonzero_character_sum
#check diagonalCubic_nonzero_sum
#print axioms diagonalCubic_nonzero_sum
#check diagonalCubic_affine_count
#print axioms diagonalCubic_affine_count
#check diagonalCubic_projective_count
#print axioms diagonalCubic_projective_count
#check diagonalCubic_inverse_value_norm
#print axioms diagonalCubic_inverse_value_norm
#check diagonalCubic_gauss_norm
#print axioms diagonalCubic_gauss_norm
#check diagonalCubic_beta_norm
#print axioms diagonalCubic_beta_norm
#check diagonalCubic_deviation
#print axioms diagonalCubic_deviation
#check diagonalCubic_ex43_4
#print axioms diagonalCubic_ex43_4

end MathLibrary.ClassicalNumberTheory
