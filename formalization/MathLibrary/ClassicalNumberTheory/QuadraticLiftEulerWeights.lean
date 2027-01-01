import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators
open Polynomial

/-- Two ordered pairs of field elements with the same sum and product
are equal up to transposition, without a characteristic restriction.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_pair_match {K : Type*} [Field K] (x y a b : K)
    (hs : x+y=a+b) (hp : x*y=a*b) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have h : (x-a)*(x-b)=0 := calc
    _ = x*x-x*(a+b)+a*b := by ring
    _ = x*x-x*(x+y)+x*y := by rw [←hs,←hp]
    _ = 0 := by ring
  rcases mul_eq_zero.mp h with h | h
  · have hx := sub_eq_zero.mp h
    left
    refine ⟨hx,?_⟩
    rw [hx] at hs
    exact add_left_cancel hs
  · have hx := sub_eq_zero.mp h
    right
    refine ⟨hx,?_⟩
    rw [hx,add_comm a b] at hs
    exact add_left_cancel hs

/-- The actual degree-two native Frobenius trace and norm formulas.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_trace_norm (p : ℕ) [Fact (Nat.Prime p)] (x : GaloisField p 2) :
    algebraMap (ZMod p) (GaloisField p 2) (Algebra.trace (ZMod p) (GaloisField p 2) x) =
      x+x^p ∧
    algebraMap (ZMod p) (GaloisField p 2) (Algebra.norm (ZMod p) x) =
      x*x^p := by
  constructor
  · rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank p (by decide : (2:ℕ)≠0),Nat.card_zmod]
    simp [Finset.sum_range_succ]
  · rw [FiniteField.algebraMap_norm_eq_prod_pow,GaloisField.finrank p (by decide : (2:ℕ)≠0),Nat.card_zmod]
    simp [Finset.prod_range_succ]

/-- Embedded base elements are Frobenius-fixed in the degree-two extension.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_base_fixed (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) :
    (algebraMap (ZMod p) (GaloisField p 2) a)^p =
      algebraMap (ZMod p) (GaloisField p 2) a := by
  rw [←map_pow,ZMod.pow_card a]

/-- The two natural sets of ordered roots: base pairs and extension elements.
Their genuine coefficient map records the sum and product (trace and norm).
Math Workspace anchor: h-b6863fdccf0dfb37 -/
noncomputable def quadLift_coeff (p : ℕ) [Fact (Nat.Prime p)] :
    ((ZMod p × ZMod p) ⊕ GaloisField p 2) → ZMod p × ZMod p
  | .inl ab => (ab.1+ab.2,ab.1*ab.2)
  | .inr x => (Algebra.trace (ZMod p) (GaloisField p 2) x,Algebra.norm (ZMod p) x)

/-- The actual finite coefficient fiber, including zero-product pairs.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
noncomputable def quadLift_fiber (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (c : ZMod p × ZMod p) : Finset ((ZMod p × ZMod p) ⊕ GaloisField p 2) := by
  classical
  exact Finset.univ.filter (fun z => quadLift_coeff p z=c)

private theorem quadLift_mem_fiber (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (c : ZMod p × ZMod p) (z : (ZMod p × ZMod p) ⊕ GaloisField p 2) :
    z∈quadLift_fiber p c ↔ quadLift_coeff p z=c := by
  classical
  simp [quadLift_fiber]

private theorem quadLift_embedded_pair (p : ℕ) [Fact (Nat.Prime p)]
    (a b : ZMod p) (x : GaloisField p 2)
    (h : quadLift_coeff p (.inr x)=quadLift_coeff p (.inl (a,b))) :
    (x=algebraMap (ZMod p) (GaloisField p 2) a ∧
      x^p=algebraMap (ZMod p) (GaloisField p 2) b) ∨
    (x=algebraMap (ZMod p) (GaloisField p 2) b ∧
      x^p=algebraMap (ZMod p) (GaloisField p 2) a) := by
  have hs := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  change Algebra.trace (ZMod p) (GaloisField p 2) x=a+b at hs
  change Algebra.norm (ZMod p) x=a*b at hp
  have ht := quadLift_trace_norm p x
  apply quadLift_pair_match
  · rw [←ht.1,hs,map_add]
  · rw [←ht.2,hp,map_mul]

private theorem quadLift_same_extension (p : ℕ) [Fact (Nat.Prime p)]
    (x y : GaloisField p 2)
    (h : quadLift_coeff p (.inr y)=quadLift_coeff p (.inr x)) : y=x ∨ y=x^p := by
  have hs := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  change Algebra.trace (ZMod p) (GaloisField p 2) y =
    Algebra.trace (ZMod p) (GaloisField p 2) x at hs
  change Algebra.norm (ZMod p) y=Algebra.norm (ZMod p) x at hp
  have hy := quadLift_trace_norm p y
  have hx := quadLift_trace_norm p x
  have hsum : y+y^p=x+x^p := by rw [←hy.1,←hx.1,hs]
  have hprod : y*y^p=x*x^p := by rw [←hy.2,←hx.2,hp]
  rcases quadLift_pair_match y (y^p) x (x^p) hsum hprod with hh | hh
  · exact Or.inl hh.1
  · exact Or.inr hh.1

/-- Each coefficient fiber has at most two elements. If a base pair
occurs, its only other base pair is its transposition. A mixed base/extension
fiber is possible only for a repeated base root. If no base pair occurs,
the only possible extension elements are one root and its Frobenius conjugate.
This argument also handles characteristic two and repeated roots.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_fiber_le_two (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (c : ZMod p × ZMod p) : (quadLift_fiber p c).card ≤ 2 := by
  classical
  let D := (ZMod p × ZMod p) ⊕ GaloisField p 2
  let ι := algebraMap (ZMod p) (GaloisField p 2)
  by_cases hb : ∃ a b : ZMod p, quadLift_coeff p (.inl (a,b))=c
  · obtain ⟨a,b,hab⟩ := hb
    by_cases hd : a=b
    · subst b
      have hsub : quadLift_fiber p c ⊆ ({Sum.inl (a,a),Sum.inr (ι a)} : Finset D) := by
        intro z hz
        have hz' := (quadLift_mem_fiber p c z).mp hz
        have he := hz'.trans hab.symm
        rcases z with ⟨u,v⟩ | x
        · change (u+v,u*v)=(a+a,a*a) at he
          have hsum := congrArg Prod.fst he
          have hprod := congrArg Prod.snd he
          rcases quadLift_pair_match u v a a hsum hprod with h | h <;> simp [h.1,h.2]
        · rcases quadLift_embedded_pair p a a x he with h | h <;> simp [ι,h.1]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : quadLift_fiber p c ⊆ ({Sum.inl (a,b),Sum.inl (b,a)} : Finset D) := by
        intro z hz
        have he := ((quadLift_mem_fiber p c z).mp hz).trans hab.symm
        rcases z with ⟨u,v⟩ | x
        · change (u+v,u*v)=(a+b,a*b) at he
          rcases quadLift_pair_match u v a b (congrArg Prod.fst he) (congrArg Prod.snd he) with h | h <;> simp [h.1,h.2]
        · exfalso
          rcases quadLift_embedded_pair p a b x he with h | h
          · apply hd
            apply ι.injective
            calc
              ι a = (ι a)^p := (quadLift_base_fixed p a).symm
              _ = x^p := by rw [h.1]
              _ = ι b := h.2
          · apply hd
            apply ι.injective
            calc
              ι a = x^p := h.2.symm
              _ = (ι b)^p := by rw [h.1]
              _ = ι b := quadLift_base_fixed p b
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · by_cases hx : ∃ x : GaloisField p 2, quadLift_coeff p (.inr x)=c
    · obtain ⟨x,hx⟩ := hx
      have hsub : quadLift_fiber p c ⊆ ({Sum.inr x,Sum.inr (x^p)} : Finset D) := by
        intro z hz
        have he := (quadLift_mem_fiber p c z).mp hz
        rcases z with ⟨a,b⟩ | y
        · exact (hb ⟨a,b,he⟩).elim
        · rcases quadLift_same_extension p x y (he.trans hx.symm) with h | h <;> simp [h]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hempty : quadLift_fiber p c=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have he := (quadLift_mem_fiber p c z).mp hz
        rcases z with ⟨a,b⟩ | x
        · exact hb ⟨a,b,he⟩
        · exact hx ⟨x,he⟩
      simp [hempty]

/-- The domain is the disjoint union of two sets of cardinality p².
Together with the pointwise bound, finite double counting proves
every coefficient fiber has exactly two elements, without a splitting
or Hasse–Davenport assumption.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_fiber_card (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (c : ZMod p × ZMod p) : (quadLift_fiber p c).card=2 := by
  classical
  have hs := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset ((ZMod p × ZMod p) ⊕ GaloisField p 2))
    (Finset.univ : Finset (ZMod p × ZMod p)) (quadLift_coeff p)
  have hsum : (∑ z : ZMod p × ZMod p, (quadLift_fiber p z).card) =
      Fintype.card ((ZMod p × ZMod p) ⊕ GaloisField p 2) := by
    simpa [quadLift_fiber] using hs
  have hE : Fintype.card (GaloisField p 2)=p^2 := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card p 2 (by decide : (2:ℕ)≠0)]
  have hK : Fintype.card (ZMod p × ZMod p)=p^2 := by
    rw [Fintype.card_prod,ZMod.card,pow_two]
  have htotal : Fintype.card ((ZMod p × ZMod p) ⊕ GaloisField p 2) =
      ∑ _ : ZMod p × ZMod p, (2:ℕ) := by
    rw [Fintype.card_sum,hK,hE]
    symm
    calc
      _ = (Finset.univ : Finset (ZMod p × ZMod p)).card * 2 :=
        Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := by rw [Finset.card_univ,hK]; ring
  by_contra hn
  have hi : (quadLift_fiber p c).card<2 :=
    lt_of_le_of_ne (quadLift_fiber_le_two p c) hn
  have hlt := Finset.sum_lt_sum (s:=Finset.univ)
    (f:=fun z : ZMod p × ZMod p => (quadLift_fiber p z).card) (g:=fun _ => 2)
    (fun z _ => quadLift_fiber_le_two p z) ⟨c,Finset.mem_univ c,hi⟩
  exact (ne_of_lt hlt) (hsum.trans htotal)

/-- The literal textbook polynomial weight for positive degree.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
noncomputable def quadLift_poly_weight {K : Type*} [Field K]
    (χ : MulChar K ℂ) (ψ : AddChar K ℂ) (f : Polynomial K) : ℂ :=
  χ ((-1)^f.natDegree * f.coeff 0) * ψ (-f.coeff (f.natDegree-1))

/-- The actual monic quadratic with trace s and product t.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
noncomputable def quadLift_polynomial {K : Type*} [Field K] (c : K×K) : Polynomial K :=
  X^2+C (-c.1)*X+C c.2

/-- The exact source polynomial coordinates and degree.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_polynomial_coords {K : Type*} [Field K] (c : K×K) :
    IsMonicOfDegree (quadLift_polynomial c) 2 ∧
    (quadLift_polynomial c).coeff 0=c.2 ∧
    (quadLift_polynomial c).coeff 1= -c.1 := by
  refine ⟨isMonicOfDegree_add_add_two _ _,?_,?_⟩
  · simp [quadLift_polynomial,coeff_X_pow,coeff_C]
  · simp [quadLift_polynomial,coeff_X_pow,coeff_C]

/-- Every actual monic quadratic is represented uniquely by its independent
trace and constant coefficients.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_polynomial_chart {K : Type*} [Field K] :
    Function.Injective (quadLift_polynomial : K×K → Polynomial K) ∧
    ∀ f : Polynomial K, IsMonicOfDegree f 2 → ∃ c : K×K, quadLift_polynomial c=f := by
  constructor
  · intro c d h
    have h0 := (quadLift_polynomial_coords c).2.1
    have h1 := (quadLift_polynomial_coords c).2.2
    rw [h,(quadLift_polynomial_coords d).2.1] at h0
    rw [h,(quadLift_polynomial_coords d).2.2] at h1
    exact Prod.ext (neg_injective h1.symm) h0.symm
  · intro f hf
    obtain ⟨a,b,hab⟩ := isMonicOfDegree_two_iff.mp hf
    refine ⟨(-a,b),?_⟩
    simp [quadLift_polynomial,hab]

/-- The actual quadratic coefficient weight.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
noncomputable def quadLift_weight {K : Type*} [Field K] (χ : MulChar K ℂ)
    (ψ : AddChar K ℂ) (c : K×K) : ℂ := χ c.2 * ψ c.1

/-- The textbook polynomial weight agrees with the trace/product weight
on the actual monic quadratic.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_poly_weight_two {K : Type*} [Field K] (χ : MulChar K ℂ)
    (ψ : AddChar K ℂ) (c : K×K) :
    quadLift_poly_weight χ ψ (quadLift_polynomial c)=quadLift_weight χ ψ c := by
  obtain ⟨hd,h0,h1⟩ := quadLift_polynomial_coords c
  unfold quadLift_poly_weight quadLift_weight
  rw [hd.natDegree_eq,h0]
  norm_num [h1]

/-- The exact original linear polynomial weight w(X-a).
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_poly_weight_one {K : Type*} [Field K] (χ : MulChar K ℂ)
    (ψ : AddChar K ℂ) (a : K) :
    quadLift_poly_weight χ ψ (X-C a)=χ a*ψ a := by
  unfold quadLift_poly_weight
  simp

/-- The requested actual expansion and multiplicativity of the two
linear weights, with no ambiguity about the constant coefficient.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_weight_split {K : Type*} [Field K] (χ : MulChar K ℂ)
    (ψ : AddChar K ℂ) (a b : K) :
    (X-C a)*(X-C b)=quadLift_polynomial (a+b,a*b) ∧
    quadLift_poly_weight χ ψ ((X-C a)*(X-C b)) =
      quadLift_poly_weight χ ψ (X-C a)*quadLift_poly_weight χ ψ (X-C b) := by
  have hp : (X-C a)*(X-C b)=quadLift_polynomial (a+b,a*b) := by
    simp only [quadLift_polynomial,map_neg,map_add,map_mul]
    ring
  refine ⟨hp,?_⟩
  rw [hp,quadLift_poly_weight_two,quadLift_poly_weight_one,quadLift_poly_weight_one]
  change χ (a*b)*ψ (a+b)=(χ a*ψ a)*(χ b*ψ b)
  rw [map_mul,ψ.map_add_eq_mul]
  ring

/-- The actual complete coefficient sum vanishes by independent sum
over the additive coefficient; zero constant terms already weigh zero.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_coeff_sum_zero {K : Type*} [Field K] [Fintype K] (χ : MulChar K ℂ)
    (ψ : AddChar K ℂ) (hψ : ψ≠1) : (∑ c : K×K, quadLift_weight χ ψ c)=0 := by
  rw [Fintype.sum_prod_type]
  simp only [quadLift_weight,←Finset.sum_mul]
  rw [←Finset.mul_sum,AddChar.sum_eq_zero_of_ne_one hψ,mul_zero]

/-- The actual finite set of all monic quadratics with nonzero constant,
enumerated by the independent coefficient chart (not just a numeric surrogate).
Math Workspace anchor: h-b6863fdccf0dfb37 -/
noncomputable def quadLift_polynomials {K : Type*} [Field K] [Fintype K] :
    Finset (Polynomial K) := by
  classical
  exact ((Finset.univ : Finset (K×K)).filter (fun c => c.2≠0)).image quadLift_polynomial

/-- Exact membership in the actual finite family of source quadratics.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_polynomials_mem {K : Type*} [Field K] [Fintype K] (f : Polynomial K) :
    f∈quadLift_polynomials ↔ IsMonicOfDegree f 2 ∧ f.coeff 0≠0 := by
  classical
  unfold quadLift_polynomials
  constructor
  · rintro hf
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨(quadLift_polynomial_coords c).1,by rw [(quadLift_polynomial_coords c).2.1]; exact (Finset.mem_filter.mp hc).2⟩
  · rintro ⟨hf,h0⟩
    obtain ⟨c,rfl⟩ := quadLift_polynomial_chart.2 f hf
    exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ c,by rwa [(quadLift_polynomial_coords c).2.1] at h0⟩,rfl⟩

/-- The complete actual weighted sum over all admissible monic quadratics
factors into the nonzero constant-character sum and the full
additive-character sum, just as in the source answer.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_polynomial_sum_factor {K : Type*} [Field K] [Fintype K]
    (χ : MulChar K ℂ) (ψ : AddChar K ℂ) :
    (∑ f ∈ (quadLift_polynomials : Finset (Polynomial K)), quadLift_poly_weight χ ψ f)=
      (letI : DecidableEq K := Classical.decEq K
       (∑ t ∈ (Finset.univ : Finset K).erase 0, χ t)*(∑ s : K, ψ s)) := by
  classical
  unfold quadLift_polynomials
  rw [Finset.sum_image quadLift_polynomial_chart.1.injOn]
  simp_rw [quadLift_poly_weight_two]
  rw [Finset.sum_filter]
  have h : (∑ t ∈ (Finset.univ : Finset K).erase 0, χ t) = ∑ t : K, χ t := by
    have he := Finset.sum_erase_add (Finset.univ : Finset K) χ (Finset.mem_univ (0:K))
    rw [χ.map_zero,add_zero] at he
    exact he
  rw [h]
  calc
    _ = ∑ c : K×K, quadLift_weight χ ψ c := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : c.2=0
      · simp [h,quadLift_weight,χ.map_zero]
      · simp [h]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [quadLift_weight,←Finset.sum_mul]
      rw [←Finset.mul_sum]

/-- The actual weighted sum over all the source monic quadratics is zero.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_polynomial_sum_zero {K : Type*} [Field K] [Fintype K] (χ : MulChar K ℂ)
    (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    (∑ f ∈ (quadLift_polynomials : Finset (Polynomial K)), quadLift_poly_weight χ ψ f)=0 := by
  classical
  rw [quadLift_polynomial_sum_factor,AddChar.sum_eq_zero_of_ne_one hψ,mul_zero]

/-- The literal extension Gauss sum using the actual native norm and trace.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
noncomputable def quadLift_gauss (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) : ℂ :=
  ∑ x : GaloisField p 2, χ (Algebra.norm (ZMod p) x) * ψ (Algebra.trace (ZMod p) (GaloisField p 2) x)

/-- The actual sum over the domain of the coefficient map is twice the
coefficient sum, by the exact two-element fibers.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_double_sum (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    (∑ z : (ZMod p × ZMod p) ⊕ GaloisField p 2, quadLift_weight χ ψ (quadLift_coeff p z)) =
      2 * ∑ c : ZMod p × ZMod p, quadLift_weight χ ψ c := by
  classical
  calc
    _ = ∑ c : ZMod p × ZMod p, ∑ _z ∈ quadLift_fiber p c, quadLift_weight χ ψ c := by
      symm
      exact Finset.sum_fiberwise' Finset.univ (quadLift_coeff p) (quadLift_weight χ ψ)
    _ = ∑ c : ZMod p × ZMod p, (2:ℂ)*quadLift_weight χ ψ c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_const,quadLift_fiber_card,nsmul_eq_mul]; norm_num
    _ = _ := by rw [Finset.mul_sum]

/-- The base-pair weighted sum is the actual square of the base Gauss sum.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_pair_sum (p : ℕ) [Fact (Nat.Prime p)]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    (∑ ab : ZMod p × ZMod p, quadLift_weight χ ψ (ab.1+ab.2,ab.1*ab.2)) =
      gaussSum χ ψ ^2 := by
  rw [Fintype.sum_prod_type,gaussSum,pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change χ (a*b)*ψ (a+b)=(χ a*ψ a)*(χ b*ψ b)
  rw [map_mul,ψ.map_add_eq_mul]
  ring

/-- The requested degree-two lifting identity on the actual fields.
The proof uses the exact quadratic coefficient fibers and their weight
cancellation, not an assumed general Hasse–Davenport theorem.
Math Workspace anchor: h-b6863fdccf0dfb37 -/
theorem quadLift_gauss_identity (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1) :
    quadLift_gauss p χ ψ= -(gaussSum χ ψ)^2 := by
  have h := quadLift_double_sum p χ ψ
  rw [Fintype.sum_sum_type,quadLift_coeff_sum_zero χ ψ hψ,mul_zero] at h
  change (∑ ab : ZMod p × ZMod p, quadLift_weight χ ψ (ab.1+ab.2,ab.1*ab.2)) +
    quadLift_gauss p χ ψ=0 at h
  rw [quadLift_pair_sum] at h
  exact eq_neg_of_add_eq_zero_right h

#check quadLift_pair_match
#print axioms quadLift_pair_match
#check quadLift_trace_norm
#print axioms quadLift_trace_norm
#check quadLift_base_fixed
#print axioms quadLift_base_fixed
#check quadLift_coeff
#print axioms quadLift_coeff
#check quadLift_fiber
#print axioms quadLift_fiber
#check quadLift_fiber_le_two
#print axioms quadLift_fiber_le_two
#check quadLift_fiber_card
#print axioms quadLift_fiber_card
#check quadLift_poly_weight
#print axioms quadLift_poly_weight
#check quadLift_polynomial
#print axioms quadLift_polynomial
#check quadLift_polynomial_coords
#print axioms quadLift_polynomial_coords
#check quadLift_polynomial_chart
#print axioms quadLift_polynomial_chart
#check quadLift_weight
#print axioms quadLift_weight
#check quadLift_poly_weight_two
#print axioms quadLift_poly_weight_two
#check quadLift_poly_weight_one
#print axioms quadLift_poly_weight_one
#check quadLift_weight_split
#print axioms quadLift_weight_split
#check quadLift_coeff_sum_zero
#print axioms quadLift_coeff_sum_zero
#check quadLift_polynomials
#print axioms quadLift_polynomials
#check quadLift_polynomials_mem
#print axioms quadLift_polynomials_mem
#check quadLift_polynomial_sum_factor
#print axioms quadLift_polynomial_sum_factor
#check quadLift_polynomial_sum_zero
#print axioms quadLift_polynomial_sum_zero
#check quadLift_gauss
#print axioms quadLift_gauss
#check quadLift_double_sum
#print axioms quadLift_double_sum
#check quadLift_pair_sum
#print axioms quadLift_pair_sum
#check quadLift_gauss_identity
#print axioms quadLift_gauss_identity

end MathLibrary.ClassicalNumberTheory
