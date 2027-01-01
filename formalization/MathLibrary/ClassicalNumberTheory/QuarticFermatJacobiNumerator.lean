import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exercise42.5, part 1: actual quartic multiplicative-character index,
Jacobi factors and numerator. This module does not establish the
all-extension point-count assertion. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial Complex
open scoped BigOperators ComplexConjugate

/-- The native complex character group is equivalent to the actual
unit group. Use explicit complex primitive roots, rather than requiring
an additional algebraic closure construction.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatCharDual (K : Type*) [Field K] [Fintype K] :
    MulChar K ℂ ≃* Kˣ := by
  classical
  let e := Monoid.exponent Kˣ
  have he : e≠0 := Monoid.exponent_ne_zero_of_finite
  letI : NeZero e := ⟨he⟩
  letI : HasEnoughRootsOfUnity ℂ e := ⟨⟨Complex.exp (2*(Real.pi:ℂ)*Complex.I/e),
    Complex.isPrimitiveRoot_exp e he⟩,rootsOfUnity.isCyclic ℂ e⟩
  exact (MulChar.mulEquiv_units K ℂ).some

/-- A genuine complex multiplicative character of order exactly four
exists whenever four divides the size of the actual field's unit group.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_char_exists (K : Type*) [Field K] [Fintype K]
    (hq : 4∣Nat.card K-1) : ∃ χ : MulChar K ℂ, orderOf χ=4 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  have hg' : orderOf g=Nat.card K-1 := hg.trans (Nat.card_units (α:=K))
  have hn : orderOf g≠0 := (orderOf_pos g).ne'
  have hd : 4∣orderOf g := by rw [hg']; exact hq
  let u := g^(orderOf g/4)
  have hu : orderOf u=4 := orderOf_pow_orderOf_div hn hd
  refine ⟨(quarticFermatCharDual K).symm u,?_⟩
  rw [MulEquiv.orderOf_eq]
  exact hu

/-- Exact fourth-order power test in the actual character group.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_power_one_iff {K : Type*} [Field K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) (j : ℕ) : χ^j=1 ↔ 4∣j := by
  rw [←orderOf_dvd_iff_pow_eq_one,hχ]

/-- Distinct exponents below four give distinct actual characters.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_power_inj {K : Type*} [Field K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) {i j : ℕ}
    (hi : i<4) (hj : j<4) (h : χ^i=χ^j) : i=j := by
  apply pow_injOn_Iio_orderOf (x:=χ)
  · simpa only [Set.mem_Iio,hχ] using hi
  · simpa only [Set.mem_Iio,hχ] using hj
  · exact h

/-- All native fourth-root characters are exactly the four powers of
an actual character of order four. Cardinal upper bound comes from
the genuine cyclic character group and injectivity gives exhaustion.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_char_complete {K : Type*} [Field K] [Fintype K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) (η : MulChar K ℂ) :
    η^4=1 ↔ ∃ j<4, η=χ^j := by
  classical
  letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  letI : IsCyclic (MulChar K ℂ) := (quarticFermatCharDual K).isCyclic.mpr inferInstance
  let S : Finset (MulChar K ℂ) := Finset.univ.filter (fun a => a^4=1)
  let T : Finset (MulChar K ℂ) := (Finset.range 4).image (fun j => χ^j)
  have hsub : T⊆S := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←pow_mul]
    exact (quarticFermat_power_one_iff χ hχ (j*4)).mpr (dvd_mul_left 4 j)
  have hS : S.card≤4 := IsCyclic.card_pow_eq_one_le (by decide)
  have hT : T.card=4 := by
    dsimp only [T]
    rw [Finset.card_image_of_injOn (f:=fun j => χ^j)
      (fun i hi j hj h => quarticFermat_power_inj χ hχ
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h),Finset.card_range]
  have hEq : T=S := Finset.eq_of_subset_of_card_le hsub (hS.trans_eq hT.symm)
  constructor
  · intro h
    have hm : η∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [←hEq] at hm
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    exact ⟨j,Finset.mem_range.mp hj,he.symm⟩
  · rintro ⟨j,hj,rfl⟩
    rw [←pow_mul]
    exact (quarticFermat_power_one_iff χ hχ (j*4)).mpr (dvd_mul_left 4 j)

/-- Exactly the bounded exponent index of the permitted nontrivial
pairs: each exponent lies below four, none of i,j,i+j is divisible by 4.
Math Workspace anchor: h-8e049a3100d792d1 -/
def quarticFermatExponentPairs : Finset (ℕ×ℕ) :=
  ((Finset.range 4) ×ˢ (Finset.range 4)).filter
    (fun v => ¬4∣v.1 ∧ ¬4∣v.2 ∧ ¬4∣v.1+v.2)

/-- The six exact exponent pairs, arranged in their three inverse pairs.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_explicit_pairs :
    quarticFermatExponentPairs =
      ({(1,1),(3,3),(1,2),(3,2),(2,1),(2,3)} : Finset (ℕ×ℕ)) := by decide

/-- The literal six-element index, with no selected or missing character.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_exponent_card : quarticFermatExponentPairs.card=6 := by decide

/-- The true original character index over all complex-valued characters.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatIndices (K : Type*) [Field K] [Fintype K] :
    Finset (MulChar K ℂ × MulChar K ℂ) := by
  classical
  letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  exact Finset.univ.filter (fun c => c.1^4=1 ∧ c.2^4=1 ∧
    c.1≠1 ∧ c.2≠1 ∧ c.1*c.2≠1)

/-- Membership in the native original character index.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_indices_mem {K : Type*} [Field K] [Fintype K]
    (a b : MulChar K ℂ) : (a,b)∈quarticFermatIndices K ↔
      a^4=1 ∧ b^4=1 ∧ a≠1 ∧ b≠1 ∧ a*b≠1 := by
  classical
  simp [quarticFermatIndices]

/-- Actual index is precisely the image of the six exponent pairs.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_indices_image {K : Type*} [Field K] [Fintype K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) :
    quarticFermatIndices K = (by
      classical
      exact quarticFermatExponentPairs.image (fun v => (χ^v.1,χ^v.2))) := by
  classical
  ext c
  rcases c with ⟨a,b⟩
  rw [quarticFermat_indices_mem]
  constructor
  · rintro ⟨ha,hb,ha1,hb1,hab⟩
    obtain ⟨i,hi,rfl⟩ := (quarticFermat_char_complete χ hχ a).mp ha
    obtain ⟨j,hj,rfl⟩ := (quarticFermat_char_complete χ hχ b).mp hb
    refine Finset.mem_image.mpr ⟨(i,j),?_,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩,?_,?_,?_⟩
    · exact fun h => ha1 ((quarticFermat_power_one_iff χ hχ i).mpr h)
    · exact fun h => hb1 ((quarticFermat_power_one_iff χ hχ j).mpr h)
    · intro h
      apply hab
      rw [←pow_add]
      exact (quarticFermat_power_one_iff χ hχ (i+j)).mpr h
  · intro h
    obtain ⟨⟨i,j⟩,hij,he⟩ := Finset.mem_image.mp h
    have ha : a=χ^i := (congrArg Prod.fst he).symm
    have hb : b=χ^j := (congrArg Prod.snd he).symm
    subst a
    subst b
    rcases Finset.mem_filter.mp hij with ⟨hij0,hi,hj,hij1⟩
    change ¬4∣i at hi
    change ¬4∣j at hj
    change ¬4∣i+j at hij1
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [←pow_mul]
      exact (quarticFermat_power_one_iff χ hχ _).mpr (dvd_mul_left 4 i)
    · rw [←pow_mul]
      exact (quarticFermat_power_one_iff χ hχ _).mpr (dvd_mul_left 4 j)
    · exact fun h => hi ((quarticFermat_power_one_iff χ hχ i).mp h)
    · exact fun h => hj ((quarticFermat_power_one_iff χ hχ j).mp h)
    · rw [←pow_add]
      exact fun h => hij1 ((quarticFermat_power_one_iff χ hχ (i+j)).mp h)

/-- The native character-pair chart is injective on the precise domain.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_indices_injective {K : Type*} [Field K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) :
    Set.InjOn (fun v : ℕ×ℕ => (χ^v.1,χ^v.2)) quarticFermatExponentPairs := by
  intro a ha b hb h
  have ha' := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
  have hb' := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
  exact Prod.ext
    (quarticFermat_power_inj χ hχ (Finset.mem_range.mp ha'.1) (Finset.mem_range.mp hb'.1)
      (congrArg Prod.fst h))
    (quarticFermat_power_inj χ hχ (Finset.mem_range.mp ha'.2) (Finset.mem_range.mp hb'.2)
      (congrArg Prod.snd h))

/-- Exactly six actual native quartic pairs.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_indices_card {K : Type*} [Field K] [Fintype K]
    (h : 4∣Nat.card K-1) : (quarticFermatIndices K).card=6 := by
  classical
  obtain ⟨χ,hχ⟩ := quarticFermat_char_exists K h
  rw [quarticFermat_indices_image χ hχ,Finset.card_image_of_injOn
    (quarticFermat_indices_injective χ hχ),quarticFermat_exponent_card]

/-- Inversion preserves the actual native index, giving the conjugate
pairing operation on the literal finite character set.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_indices_inv_mem {K : Type*} [Field K] [Fintype K]
    (a b : MulChar K ℂ) (hm : (a,b)∈quarticFermatIndices K) :
    (a⁻¹,b⁻¹)∈quarticFermatIndices K := by
  obtain ⟨ha,hb,ha1,hb1,hab⟩ := (quarticFermat_indices_mem a b).mp hm
  apply (quarticFermat_indices_mem a⁻¹ b⁻¹).mpr
  refine ⟨?_,?_,inv_ne_one.mpr ha1,inv_ne_one.mpr hb1,?_⟩
  · rw [inv_pow,ha,inv_one]
  · rw [inv_pow,hb,inv_one]
  · rw [←mul_inv]
    exact inv_ne_one.mpr hab

/-- The genuine conjugation on the native index has no fixed point:
each fixed exponent would be two, but their sum is forbidden.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_indices_no_fixed {K : Type*} [Field K] [Fintype K]
    (hq : 4∣Nat.card K-1) (c : MulChar K ℂ × MulChar K ℂ)
    (hc : c∈quarticFermatIndices K) : (c.1⁻¹,c.2⁻¹)≠c := by
  classical
  obtain ⟨χ,hχ⟩ := quarticFermat_char_exists K hq
  rw [quarticFermat_indices_image χ hχ] at hc
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hc
  have hval := (Finset.mem_filter.mp hij).2
  change ¬4∣i ∧ ¬4∣j ∧ ¬4∣i+j at hval
  rcases hval with ⟨hni,hnj,hnij⟩
  have hlt := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
  have hi := Finset.mem_range.mp hlt.1
  have hj := Finset.mem_range.mp hlt.2
  change i<4 at hi
  change j<4 at hj
  intro h
  have h1 : (χ^i)⁻¹=χ^i := congrArg Prod.fst h
  have h2 : (χ^j)⁻¹=χ^j := congrArg Prod.snd h
  have hs1 : χ^(i+i)=1 := by
    rw [pow_add]
    calc
      _ = (χ^i)⁻¹*χ^i := congrArg (fun x => x*χ^i) h1.symm
      _ = 1 := inv_mul_cancel _
  have hs2 : χ^(j+j)=1 := by
    rw [pow_add]
    calc
      _ = (χ^j)⁻¹*χ^j := congrArg (fun x => x*χ^j) h2.symm
      _ = 1 := inv_mul_cancel _
  have hd1 := (quarticFermat_power_one_iff χ hχ (i+i)).mp hs1
  have hd2 := (quarticFermat_power_one_iff χ hχ (j+j)).mp hs2
  omega

/-- The actual inverse of the generator and its square.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_inverse_powers {K : Type*} [Field K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) :
    χ⁻¹=χ^3 ∧ (χ^2)⁻¹=χ^2 := by
  have h4 : χ^4=1 := (quarticFermat_power_one_iff χ hχ 4).mpr dvd_rfl
  constructor
  · apply inv_eq_of_mul_eq_one_right
    rw [←pow_succ',h4]
  · apply inv_eq_of_mul_eq_one_right
    rw [←pow_add,h4]

/-- The true reciprocal-root quantity, using the actual native Jacobi sum.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatAlpha {K : Type*} [Field K] [Fintype K]
    (t : K) (χ η : MulChar K ℂ) : ℂ :=
  -((χ*η) t)*jacobiSum χ η

/-- True conjugation is the simultaneous native inverse-character pair.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_alpha_conj {K : Type*} [Field K] [Fintype K]
    (t : K) (χ η : MulChar K ℂ) :
    conj (quarticFermatAlpha t χ η) = quarticFermatAlpha t χ⁻¹ η⁻¹ := by
  have hJ : conj (jacobiSum χ η)=jacobiSum χ⁻¹ η⁻¹ := by
    calc
      _ = jacobiSum (star χ) (star η) := (jacobiSum_ringHomComp χ η (starRingEnd ℂ)).symm
      _ = _ := by rw [MulChar.star_eq_inv,MulChar.star_eq_inv]
  unfold quarticFermatAlpha
  rw [map_mul,map_neg,hJ,show conj ((χ*η) t)=(χ*η)⁻¹ t from MulChar.star_apply' _ _,mul_inv]

/-- Actual inverse-pair reciprocal-root product is the actual field
cardinality, from the native Jacobi identity, not an assumed bound.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_alpha_pair {K : Type*} [Field K] [Fintype K]
    (t : K) (ht : t≠0) (χ η : MulChar K ℂ)
    (hχ : χ≠1) (hη : η≠1) (hp : χ*η≠1) :
    quarticFermatAlpha t χ η * quarticFermatAlpha t χ⁻¹ η⁻¹ = (Fintype.card K:ℂ) := by
  have hc : ringChar ℂ≠ringChar K := by
    rw [ringChar.eq_zero]
    exact Ne.symm (CharP.ringChar_ne_zero_of_finite K)
  have hJ := jacobiSum_mul_jacobiSum_inv hc hχ hη hp
  have hv : (χ*η) t*(χ⁻¹*η⁻¹) t=1 := by
    rw [←MulChar.mul_apply,←mul_inv,mul_inv_cancel,MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]
  unfold quarticFermatAlpha
  calc
    _ = ((χ*η) t*(χ⁻¹*η⁻¹) t)*(jacobiSum χ η * jacobiSum χ⁻¹ η⁻¹) := by ring
    _ = _ := by rw [hv,hJ,one_mul]

/-- Each true reciprocal root has norm the square root of the actual
field size, and hence is nonzero.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_alpha_norm {K : Type*} [Field K] [Fintype K]
    (t : K) (ht : t≠0) (χ η : MulChar K ℂ)
    (hχ : χ≠1) (hη : η≠1) (hp : χ*η≠1) :
    ‖quarticFermatAlpha t χ η‖=Real.sqrt (Fintype.card K) := by
  have he : (Complex.normSq (quarticFermatAlpha t χ η):ℂ)=(Fintype.card K:ℂ) := by
    rw [←Complex.mul_conj,quarticFermat_alpha_conj,quarticFermat_alpha_pair t ht χ η hχ hη hp]
  have hr : Complex.normSq (quarticFermatAlpha t χ η)=(Fintype.card K:ℝ) := by
    exact_mod_cast he
  have hs : ‖quarticFermatAlpha t χ η‖^2=(Fintype.card K:ℝ) := by
    rw [Complex.sq_norm,hr]
  have hh := Real.sqrt_sq_eq_abs ‖quarticFermatAlpha t χ η‖
  rw [hs,abs_of_nonneg (norm_nonneg _)] at hh
  exact hh.symm

/-- The literal Jacobi product defining the original quartic numerator.
No assertion of general zeta lifting is made.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatNumerator {K : Type*} [Field K] [Fintype K]
    (t : K) : Polynomial ℂ :=
  ∏ c ∈ quarticFermatIndices K,(1-C (quarticFermatAlpha t c.1 c.2)*X)

/-- A genuine simultaneous inverse pair of the original numerator factors.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatPair {K : Type*} [Field K] [Fintype K]
    (t : K) (χ η : MulChar K ℂ) : Polynomial ℂ :=
  (1-C (quarticFermatAlpha t χ η)*X)*(1-C (quarticFermatAlpha t χ⁻¹ η⁻¹)*X)

/-- Three explicit paired factors of the full native index, exhausting
all six genuine terms. No fixed pairs occur in the displayed pairing.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_pair_factorization {K : Type*} [Field K] [Fintype K]
    (t : K) (χ : MulChar K ℂ) (hχ : orderOf χ=4) :
    quarticFermatNumerator t =
      quarticFermatPair t χ χ * quarticFermatPair t χ (χ^2) * quarticFermatPair t (χ^2) χ := by
  classical
  rw [quarticFermatNumerator,quarticFermat_indices_image χ hχ,Finset.prod_image
    (quarticFermat_indices_injective χ hχ),quarticFermat_explicit_pairs]
  rw [Finset.prod_insert (by decide : ((1,1):ℕ×ℕ)∉({(3,3),(1,2),(3,2),(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.prod_insert (by decide : ((3,3):ℕ×ℕ)∉({(1,2),(3,2),(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.prod_insert (by decide : ((1,2):ℕ×ℕ)∉({(3,2),(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.prod_insert (by decide : ((3,2):ℕ×ℕ)∉({(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.prod_insert (by decide : ((2,1):ℕ×ℕ)∉({(2,3)}:Finset (ℕ×ℕ))),
    Finset.prod_singleton]
  simp only [pow_one]
  unfold quarticFermatPair
  rw [(quarticFermat_inverse_powers χ hχ).1,(quarticFermat_inverse_powers χ hχ).2]
  ring

/-- Each genuine paired polynomial has degree two and leading
coefficient exactly the field cardinality.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_pair_degree {K : Type*} [Field K] [Fintype K]
    (t : K) (ht : t≠0) (χ η : MulChar K ℂ)
    (hχ : χ≠1) (hη : η≠1) (hp : χ*η≠1) :
    (quarticFermatPair t χ η).natDegree=2 ∧
      (quarticFermatPair t χ η).leadingCoeff=(Fintype.card K:ℂ) := by
  have hprod := quarticFermat_alpha_pair t ht χ η hχ hη hp
  have he : quarticFermatPair t χ η =
      C (Fintype.card K:ℂ)*X^2+
      C (-(quarticFermatAlpha t χ η+quarticFermatAlpha t χ⁻¹ η⁻¹))*X+C 1 := by
    unfold quarticFermatPair
    rw [←hprod,map_mul,map_neg,map_add,map_one]
    ring
  rw [he]
  have hq : (Fintype.card K:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α:=K)))
  exact ⟨natDegree_quadratic hq,leadingCoeff_quadratic hq⟩

/-- The actual quartic numerator degree six and leading coefficient
cube of the actual field cardinality.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_numerator_degree {K : Type*} [Field K] [Fintype K]
    (hq : 4∣Nat.card K-1) (t : K) (ht : t≠0) :
    (quarticFermatNumerator t).natDegree=6 ∧
      (quarticFermatNumerator t).leadingCoeff=(Fintype.card K:ℂ)^3 := by
  obtain ⟨χ,hχ⟩ := quarticFermat_char_exists K hq
  have h1 : χ≠1 := by
    intro h
    rw [h,orderOf_one] at hχ
    omega
  have h2 : χ^2≠1 := by
    intro h
    have := (quarticFermat_power_one_iff χ hχ 2).mp h
    omega
  have h3 : χ^3≠1 := by
    intro h
    have := (quarticFermat_power_one_iff χ hχ 3).mp h
    omega
  have h11 : χ*χ≠1 := by simpa only [←pow_two] using h2
  have h12 : χ*χ^2≠1 := by simpa only [←pow_succ'] using h3
  have h21 : χ^2*χ≠1 := by simpa only [←pow_succ] using h3
  obtain ⟨hd1,hc1⟩ := quarticFermat_pair_degree t ht χ χ h1 h1 h11
  obtain ⟨hd2,hc2⟩ := quarticFermat_pair_degree t ht χ (χ^2) h1 h2 h12
  obtain ⟨hd3,hc3⟩ := quarticFermat_pair_degree t ht (χ^2) χ h2 h1 h21
  have hn1 : quarticFermatPair t χ χ≠0 := ne_zero_of_natDegree_gt (by rw [hd1]; decide : 0<(quarticFermatPair t χ χ).natDegree)
  have hn2 : quarticFermatPair t χ (χ^2)≠0 := ne_zero_of_natDegree_gt (by rw [hd2]; decide : 0<(quarticFermatPair t χ (χ^2)).natDegree)
  have hn3 : quarticFermatPair t (χ^2) χ≠0 := ne_zero_of_natDegree_gt (by rw [hd3]; decide : 0<(quarticFermatPair t (χ^2) χ).natDegree)
  rw [quarticFermat_pair_factorization t χ hχ]
  constructor
  · rw [natDegree_mul (mul_ne_zero hn1 hn2) hn3,natDegree_mul hn1 hn2,hd1,hd2,hd3]
  · rw [leadingCoeff_mul,leadingCoeff_mul,hc1,hc2,hc3]
    ring


/-- The requested base-field quartic numerator has precisely degree six,
and leading coefficient p³. This result concerns the actual Jacobi-product
numerator, not a general zeta lifting identity.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_base_numerator_degree (p : ℕ) [Fact (Nat.Prime p)]
    (hp : 4∣p-1) (t : ZMod p) (ht : t≠0) :
    (quarticFermatNumerator t).natDegree=6 ∧
      (quarticFermatNumerator t).leadingCoeff=(p:ℂ)^3 := by
  have h : 4∣Nat.card (ZMod p)-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card]
    exact hp
  simpa only [ZMod.card] using quarticFermat_numerator_degree h t ht

#check quarticFermatCharDual
#print axioms quarticFermatCharDual
#check quarticFermat_char_exists
#print axioms quarticFermat_char_exists
#check quarticFermat_power_one_iff
#print axioms quarticFermat_power_one_iff
#check quarticFermat_power_inj
#print axioms quarticFermat_power_inj
#check quarticFermat_char_complete
#print axioms quarticFermat_char_complete
#check quarticFermatExponentPairs
#print axioms quarticFermatExponentPairs
#check quarticFermat_explicit_pairs
#print axioms quarticFermat_explicit_pairs
#check quarticFermat_exponent_card
#print axioms quarticFermat_exponent_card
#check quarticFermatIndices
#print axioms quarticFermatIndices
#check quarticFermat_indices_mem
#print axioms quarticFermat_indices_mem
#check quarticFermat_indices_image
#print axioms quarticFermat_indices_image
#check quarticFermat_indices_injective
#print axioms quarticFermat_indices_injective
#check quarticFermat_indices_card
#print axioms quarticFermat_indices_card
#check quarticFermat_indices_inv_mem
#print axioms quarticFermat_indices_inv_mem
#check quarticFermat_indices_no_fixed
#print axioms quarticFermat_indices_no_fixed
#check quarticFermat_inverse_powers
#print axioms quarticFermat_inverse_powers
#check quarticFermatAlpha
#print axioms quarticFermatAlpha
#check quarticFermat_alpha_conj
#print axioms quarticFermat_alpha_conj
#check quarticFermat_alpha_pair
#print axioms quarticFermat_alpha_pair
#check quarticFermat_alpha_norm
#print axioms quarticFermat_alpha_norm
#check quarticFermatNumerator
#print axioms quarticFermatNumerator
#check quarticFermatPair
#print axioms quarticFermatPair
#check quarticFermat_pair_factorization
#print axioms quarticFermat_pair_factorization
#check quarticFermat_pair_degree
#print axioms quarticFermat_pair_degree
#check quarticFermat_numerator_degree
#print axioms quarticFermat_numerator_degree
#check quarticFermat_base_numerator_degree
#print axioms quarticFermat_base_numerator_degree

end MathLibrary.ClassicalNumberTheory
