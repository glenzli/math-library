import MathLibrary.ClassicalNumberTheory.QuarticFermatProjectiveCounts
import MathLibrary.ClassicalNumberTheory.GaussCompletionCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! Exercise43.4 support part 1: actual native cubic character alphabet,
ordered four-coordinate index, and the nonzero one-coordinate cubic
Gauss expansion over the prime field. The actual projective quotient
and its six-term point-count deviation are established separately. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial Complex
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- A native order-three complex multiplicative character exists under
the precise divisibility condition of the source chapter.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_char_exists (hp : 3∣p-1) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ=3 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  have hg' : orderOf g=p-1 := by
    rw [hg,Nat.card_units (α:=ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  have hd : 3∣orderOf g := by rw [hg']; exact hp
  let u := g^(orderOf g/3)
  have hu : orderOf u=3 := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  refine ⟨(quarticFermatCharDual (ZMod p)).symm u,?_⟩
  rw [MulEquiv.orderOf_eq]
  exact hu

omit [Fact (Nat.Prime p)] in
/-- The native character power test is precisely divisibility by three.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_power_one_iff (χ : MulChar (ZMod p) ℂ)
    (hχ : orderOf χ=3) (j : ℕ) : χ^j=1 ↔ 3∣j := by
  rw [←orderOf_dvd_iff_pow_eq_one,hχ]

omit [Fact (Nat.Prime p)] in
/-- Distinct exponent residues below three give distinct native characters.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_power_inj (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    {i j : ℕ} (hi : i<3) (hj : j<3) (h : χ^i=χ^j) : i=j := by
  apply pow_injOn_Iio_orderOf (x:=χ)
  · simpa only [Set.mem_Iio,hχ] using hi
  · simpa only [Set.mem_Iio,hχ] using hj
  · exact h

/-- The actual characters satisfying η³=1 are exactly the three powers
of the actual order-three character, not an assumed alphabet.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_char_complete (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (η : MulChar (ZMod p) ℂ) : η^3=1 ↔ ∃ j<3, η=χ^j := by
  classical
  letI : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _
  letI : IsCyclic (MulChar (ZMod p) ℂ) := (quarticFermatCharDual (ZMod p)).isCyclic.mpr inferInstance
  let S : Finset (MulChar (ZMod p) ℂ) := Finset.univ.filter (fun a => a^3=1)
  let T : Finset (MulChar (ZMod p) ℂ) := (Finset.range 3).image (fun j => χ^j)
  have hsub : T⊆S := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←pow_mul]
    exact (diagonalCubic_power_one_iff χ hχ (j*3)).mpr (dvd_mul_left 3 j)
  have hS : S.card≤3 := IsCyclic.card_pow_eq_one_le (by decide)
  have hT : T.card=3 := by
    dsimp only [T]
    rw [Finset.card_image_of_injOn (f:=fun j => χ^j)
      (fun i hi j hj h => diagonalCubic_power_inj χ hχ
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h),Finset.card_range]
  have hEq : T=S := Finset.eq_of_subset_of_card_le hsub (hS.trans_eq hT.symm)
  constructor
  · intro h
    have hm : η∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [←hEq] at hm
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    exact ⟨j,Finset.mem_range.mp hj,he.symm⟩
  · rintro ⟨j,_,rfl⟩
    rw [←pow_mul]
    exact (diagonalCubic_power_one_iff χ hχ (j*3)).mpr (dvd_mul_left 3 j)

/-- The two actual nonidentity cubic character values in the character alphabet.
Math Workspace anchor: h-dc736871dbb811c2 -/
def diagonalCubicExponent (b : Bool) : ℕ := if b then 1 else 2

/-- Number of occurrences of χ in an ordered four-position choice.
Math Workspace anchor: h-dc736871dbb811c2 -/
def diagonalCubicOccurrences (b : Fin 4 → Bool) : ℕ :=
  ∑ i, if b i then 1 else 0

/-- The source's exact exponent arithmetic k+2(4−k)=8−k, including
the range restriction 0≤k≤4.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_exponent_sum (b : Fin 4 → Bool) :
    diagonalCubicOccurrences b≤4 ∧
      (∑ i,diagonalCubicExponent (b i))=8-diagonalCubicOccurrences b := by
  have h (x : Bool) : diagonalCubicExponent x+(if x then 1 else 0)=2 := by
    cases x <;> decide
  have hb (x : Bool) : (if x then 1 else 0 : ℕ)≤1 := by cases x <;> decide
  unfold diagonalCubicOccurrences
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  have h0 := h (b 0)
  have h1 := h (b 1)
  have h2 := h (b 2)
  have h3 := h (b 3)
  have hb0 := hb (b 0)
  have hb1 := hb (b 1)
  have hb2 := hb (b 2)
  have hb3 := hb (b 3)
  omega

/-- The actual cubic character indexed by one binary choice.
Math Workspace anchor: h-dc736871dbb811c2 -/
noncomputable def diagonalCubicChoice (χ : MulChar (ZMod p) ℂ) (b : Bool) :
    MulChar (ZMod p) ℂ := χ^diagonalCubicExponent b

omit [Fact (Nat.Prime p)] in
/-- Each of the two native choices has cube one and is nontrivial.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_choice_properties (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (b : Bool) : (diagonalCubicChoice χ b)^3=1 ∧ diagonalCubicChoice χ b≠1 := by
  unfold diagonalCubicChoice
  refine ⟨?_,?_⟩
  · rw [←pow_mul,diagonalCubic_power_one_iff χ hχ]
    exact dvd_mul_left 3 _
  · rw [ne_eq,diagonalCubic_power_one_iff χ hχ]
    cases b <;> decide

/-- Distinct choices give distinct characters, and every nontrivial
cubic character occurs among the two choices.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_choice_complete (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (η : MulChar (ZMod p) ℂ) :
    η^3=1 ∧ η≠1 ↔ ∃ b : Bool, η=diagonalCubicChoice χ b := by
  constructor
  · rintro ⟨hc,hn⟩
    obtain ⟨j,hj,rfl⟩ := (diagonalCubic_char_complete χ hχ η).mp hc
    have hp : j≠0 := by
      intro hz
      exact hn (by simp [hz])
    have hh : j=1 ∨ j=2 := by omega
    rcases hh with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  · rintro ⟨b,rfl⟩
    exact diagonalCubic_choice_properties χ hχ b

omit [Fact (Nat.Prime p)] in
/-- The binary chart is injective on actual native characters.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_choice_injective (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3) :
    Function.Injective (diagonalCubicChoice χ) := by
  intro a b h
  have ha : diagonalCubicExponent a<3 := by cases a <;> decide
  have hb : diagonalCubicExponent b<3 := by cases b <;> decide
  have he := diagonalCubic_power_inj χ hχ ha hb h
  cases a <;> cases b <;> simp [diagonalCubicExponent] at he ⊢

omit [Fact (Nat.Prime p)] in
/-- The product of the four actual characters has the source exponent.
It is trivial exactly when χ occurs twice, not merely by evaluating a
previous recurrence for B₄.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_product_one_iff (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3)
    (b : Fin 4 → Bool) :
    (∏ i,diagonalCubicChoice χ (b i))=1 ↔ diagonalCubicOccurrences b=2 := by
  unfold diagonalCubicChoice
  rw [Finset.prod_pow_eq_pow_sum,diagonalCubic_power_one_iff χ hχ]
  obtain ⟨hk,he⟩ := diagonalCubic_exponent_sum b
  rw [he]
  omega

/-- The literal valid binary choices, i.e. two occurrences among four
ordered positions. This finite chart has only sixteen possible entries,
independent of the size of the original prime field.
Math Workspace anchor: h-dc736871dbb811c2 -/
def diagonalCubicBinaryIndex : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun b => diagonalCubicOccurrences b=2)

/-- Exact binomial count C(4,2)=6 of the binary source index.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_binary_card : diagonalCubicBinaryIndex.card=Nat.choose 4 2 ∧
    diagonalCubicBinaryIndex.card=6 := by decide

/-- The original index is the genuine finite set of all four-tuples of
native complex multiplicative characters with the source constraints.
Math Workspace anchor: h-dc736871dbb811c2 -/
noncomputable def diagonalCubicIndices (p : ℕ) [Fact (Nat.Prime p)] :
    Finset (Fin 4 → MulChar (ZMod p) ℂ) := by
  classical
  letI : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _
  exact Finset.univ.filter
    (fun f => (∀ i,(f i)^3=1 ∧ f i≠1) ∧ (∏ i,f i)=1)

/-- Exact literal membership for all actual characters and four coordinates.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_indices_mem (f : Fin 4 → MulChar (ZMod p) ℂ) :
    f∈diagonalCubicIndices p ↔ (∀ i,(f i)^3=1 ∧ f i≠1) ∧ (∏ i,f i)=1 := by
  classical
  simp [diagonalCubicIndices]

/-- The exact native index is the image of the actual two-occurrence binary
chart; in particular no extra characters or tuples are silently omitted.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_indices_image (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3) :
    diagonalCubicIndices p=(by
      classical
      exact diagonalCubicBinaryIndex.image (fun b i => diagonalCubicChoice χ (b i))) := by
  classical
  ext f
  rw [diagonalCubic_indices_mem,Finset.mem_image]
  constructor
  · rintro ⟨hf,hprod⟩
    have hb : ∀ i,∃ b : Bool,f i=diagonalCubicChoice χ b := fun i =>
      (diagonalCubic_choice_complete χ hχ _).mp (hf i)
    choose b hb' using hb
    have he : f=fun i => diagonalCubicChoice χ (b i) := funext hb'
    refine ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he.symm⟩
    apply (diagonalCubic_product_one_iff χ hχ b).mp
    rwa [←he]
  · rintro ⟨b,hb,rfl⟩
    exact ⟨fun i => diagonalCubic_choice_properties χ hχ (b i),
      (diagonalCubic_product_one_iff χ hχ b).mpr (Finset.mem_filter.mp hb).2⟩

/-- Exact cardinal B₄=6 by the actual occurrence chart, with native
character tuple injectivity proved explicitly.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_indices_card (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ=3) :
    (diagonalCubicIndices p).card=6 := by
  classical
  rw [diagonalCubic_indices_image χ hχ,Finset.card_image_of_injOn]
  · exact diagonalCubic_binary_card.2
  · intro a _ b _ h
    funext i
    exact diagonalCubic_choice_injective χ hχ (congrFun h i)

/-- An actual primitive cubic root of unity in the original prime field.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_primitive_root (hp : 3∣p-1) :
    ∃ ζ : ZMod p, IsPrimitiveRoot ζ 3 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  have he : orderOf g=p-1 := by
    rw [hg,Nat.card_units (α:=ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  have hd : 3∣orderOf g := by rw [he]; exact hp
  let u := g^(orderOf g/3)
  have hu : orderOf u=3 := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  exact ⟨(u:ZMod p),IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩

/-- A genuine order-three character has cubic root-of-unity values on
every nonzero element of the actual prime field.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_char_value_cube (χ : MulChar (ZMod p) ℂ)
    (hχ : orderOf χ=3) (a : ZMod p) (ha : a≠0) : (χ a)^3=1 := by
  rw [←MulChar.pow_apply' χ (by decide : (3:ℕ)≠0),
    (diagonalCubic_power_one_iff χ hχ 3).mpr dvd_rfl,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]

/-- Nonzero actual cubes are precisely the kernel of the native
order-three character; the reverse direction uses the genuine unit
generator, not a numerical assumption about cubic roots.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_cube_value_iff (χ : MulChar (ZMod p) ℂ)
    (hχ : orderOf χ=3) (a : ZMod p) (ha : a≠0) :
    (∃ x : ZMod p,x^3=a) ↔ χ a=1 := by
  classical
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x≠0 := by intro h; simp [h] at ha
    rw [map_pow,diagonalCubic_char_value_cube χ hχ x hx]
  · intro h
    obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod p)ˣ)
    let u : (ZMod p)ˣ := Units.mk0 a ha
    obtain ⟨j,hj⟩ := hg u
    change g^j=u at hj
    have he : (g:ZMod p)^j=a := by
      simpa only [Units.val_pow_eq_pow_val] using
        congrArg (fun w : (ZMod p)ˣ => (w:ZMod p)) hj
    have hv : (χ (g:ZMod p))^j=1 := by rw [←map_pow,he,h]
    have hd := orderOf_dvd_of_pow_eq_one hv
    rw [quarticFermat_generator_char_order χ g hg,hχ] at hd
    obtain ⟨l,hl⟩ := hd
    refine ⟨(↑(g^l):ZMod p),?_⟩
    have hp : (g^l)^3=u := by rw [←pow_mul,Nat.mul_comm l 3,←hl,hj]
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun w : (ZMod p)ˣ => (w:ZMod p)) hp

/-- Actual roots of x³=a in the original finite field.
Math Workspace anchor: h-dc736871dbb811c2 -/
def diagonalCubicRoots (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => x^3=a)

/-- The true cardinal of a cubic fiber, including zero, derived from
native roots with the divisibility and exact kernel condition verified.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_root_count (hp : 3∣p-1) (χ : MulChar (ZMod p) ℂ)
    (hχ : orderOf χ=3) (a : ZMod p) :
    (diagonalCubicRoots p a).card=if a=0 then 1 else if χ a=1 then 3 else 0 := by
  classical
  obtain ⟨ζ,hζ⟩ := diagonalCubic_primitive_root (p:=p) hp
  by_cases ha : a=0
  · subst a
    have he : diagonalCubicRoots p 0={0} := by
      ext x
      simp only [diagonalCubicRoots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨eq_zero_of_pow_eq_zero,fun h => by simp [h]⟩
    simp [he]
  · have he : diagonalCubicRoots p a=(Polynomial.nthRoots 3 a).toFinset := by
      ext x
      simp only [diagonalCubicRoots,Finset.mem_filter,Finset.mem_univ,true_and,
        Multiset.mem_toFinset,Polynomial.mem_nthRoots (by decide : 0<(3:ℕ))]
    rw [he,Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup ha),hζ.card_nthRoots a,if_neg ha]
    have hm := diagonalCubic_cube_value_iff χ hχ a ha
    by_cases hx : χ a=1
    · simp only [if_pos hx,if_pos (hm.mpr hx)]
    · simp only [if_neg hx,if_neg (fun h => hx (hm.mp h))]

/-- True character expansion of the actual cubic power fibers, including
the zero-input contribution one.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_root_expansion (hp : 3∣p-1) (χ : MulChar (ZMod p) ℂ)
    (hχ : orderOf χ=3) (a : ZMod p) :
    ((diagonalCubicRoots p a).card:ℂ)=1+χ a+(χ^2) a := by
  rw [diagonalCubic_root_count hp χ hχ]
  by_cases ha : a=0
  · subst a
    simp [MulChar.map_zero]
  · rw [if_neg ha,MulChar.pow_apply' χ (by decide : (2:ℕ)≠0)]
    by_cases h : χ a=1
    · rw [if_pos h,h]
      norm_num
    · rw [if_neg h]
      have h3 := diagonalCubic_char_value_cube χ hχ a ha
      have hpz : (1+χ a+(χ a)^2)*(χ a-1)=0 := by
        calc
          _ = (χ a)^3-1 := by ring
          _ = _ := by rw [h3,sub_self]
      have hz := (mul_eq_zero.mp hpz).resolve_right (sub_ne_zero.mpr h)
      simpa only [Nat.cast_zero] using hz.symm

/-- Actual coefficient shift of a native Gauss sum, at a nonzero
coefficient of the source cubic form.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_gauss_shift (η : MulChar (ZMod p) ℂ)
    (a : ZMod p) (ha : a≠0) :
    (∑ y : ZMod p,η y*ZMod.stdAddChar (a*y))=
      (η⁻¹) a*gaussSum η ZMod.stdAddChar := by
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have h := gaussSum_mulShift η ZMod.stdAddChar u
  change η a*gaussSum η (AddChar.mulShift ZMod.stdAddChar a)=gaussSum η ZMod.stdAddChar at h
  have hv : η a≠0 := ((isUnit_iff_ne_zero.mpr ha).map η).ne_zero
  have hh : gaussSum η (AddChar.mulShift ZMod.stdAddChar a)=
      (η⁻¹) a*gaussSum η ZMod.stdAddChar := by
    rw [MulChar.inv_apply_eq_inv',←h,←mul_assoc,inv_mul_cancel₀ hv,one_mul]
  simpa only [gaussSum,AddChar.mulShift_apply] using hh

/-- Exact nonzero cubic additive sum over the genuine prime field,
from the power-map fibers, verified additive orthogonality, and the
native Gauss shift. This is the two-character expansion of the source.
Math Workspace anchor: h-dc736871dbb811c2 -/
theorem diagonalCubic_power_sum (hp : 3∣p-1) (χ : MulChar (ZMod p) ℂ)
    (hχ : orderOf χ=3) (a : ZMod p) (ha : a≠0) :
    (∑ x : ZMod p,ZMod.stdAddChar (a*x^3))=
      ∑ b : Bool,((diagonalCubicChoice χ b)⁻¹) a*
        gaussSum (diagonalCubicChoice χ b) ZMod.stdAddChar := by
  have hf :
      (∑ x : ZMod p,ZMod.stdAddChar (a*x^3))=
        ∑ y : ZMod p, ∑ x ∈ diagonalCubicRoots p y,ZMod.stdAddChar (a*y) :=
    (Finset.sum_fiberwise' Finset.univ (fun x : ZMod p => x^3)
      (fun y => (ZMod.stdAddChar (a*y):ℂ))).symm
  rw [hf]
  calc
    _ = ∑ y : ZMod p,(1+χ y+(χ^2) y)*ZMod.stdAddChar (a*y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_const,nsmul_eq_mul,diagonalCubic_root_expansion hp χ hχ]
    _ = (∑ y : ZMod p,ZMod.stdAddChar (a*y))+
        (∑ y : ZMod p,χ y*ZMod.stdAddChar (a*y))+
        (∑ y : ZMod p,(χ^2) y*ZMod.stdAddChar (a*y)) := by
      simp only [add_mul,one_mul,Finset.sum_add_distrib]
    _ = _ := by
      rw [gaussCases_additive_zero p a ha,zero_add,
        diagonalCubic_gauss_shift χ a ha,diagonalCubic_gauss_shift (χ^2) a ha]
      change _ = ∑ b : Bool,((χ^diagonalCubicExponent b)⁻¹) a*
        gaussSum (χ^diagonalCubicExponent b) ZMod.stdAddChar
      rw [Fintype.sum_bool]
      simp [diagonalCubicExponent]

#check diagonalCubic_char_exists
#print axioms diagonalCubic_char_exists
#check diagonalCubic_power_one_iff
#print axioms diagonalCubic_power_one_iff
#check diagonalCubic_power_inj
#print axioms diagonalCubic_power_inj
#check diagonalCubic_char_complete
#print axioms diagonalCubic_char_complete
#check diagonalCubicExponent
#print axioms diagonalCubicExponent
#check diagonalCubicOccurrences
#print axioms diagonalCubicOccurrences
#check diagonalCubic_exponent_sum
#print axioms diagonalCubic_exponent_sum
#check diagonalCubicChoice
#print axioms diagonalCubicChoice
#check diagonalCubic_choice_properties
#print axioms diagonalCubic_choice_properties
#check diagonalCubic_choice_complete
#print axioms diagonalCubic_choice_complete
#check diagonalCubic_choice_injective
#print axioms diagonalCubic_choice_injective
#check diagonalCubic_product_one_iff
#print axioms diagonalCubic_product_one_iff
#check diagonalCubicBinaryIndex
#print axioms diagonalCubicBinaryIndex
#check diagonalCubic_binary_card
#print axioms diagonalCubic_binary_card
#check diagonalCubicIndices
#print axioms diagonalCubicIndices
#check diagonalCubic_indices_mem
#print axioms diagonalCubic_indices_mem
#check diagonalCubic_indices_image
#print axioms diagonalCubic_indices_image
#check diagonalCubic_indices_card
#print axioms diagonalCubic_indices_card
#check diagonalCubic_primitive_root
#print axioms diagonalCubic_primitive_root
#check diagonalCubic_char_value_cube
#print axioms diagonalCubic_char_value_cube
#check diagonalCubic_cube_value_iff
#print axioms diagonalCubic_cube_value_iff
#check diagonalCubicRoots
#print axioms diagonalCubicRoots
#check diagonalCubic_root_count
#print axioms diagonalCubic_root_count
#check diagonalCubic_root_expansion
#print axioms diagonalCubic_root_expansion
#check diagonalCubic_gauss_shift
#print axioms diagonalCubic_gauss_shift
#check diagonalCubic_power_sum
#print axioms diagonalCubic_power_sum

end MathLibrary.ClassicalNumberTheory
