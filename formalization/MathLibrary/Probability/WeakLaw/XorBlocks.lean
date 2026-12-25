import MathLibrary.Probability.WeakLaw.BernoulliExamples
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology ProbabilityTheory

namespace MathLibrary.Probability.WeakLaw

/-- The entries of a block are the first bit, the second bit, and their inequality indicator. -/
def xorColumn (j : Fin 3) (w : Bool × Bool) : Bool :=
  ![w.1, w.2, w.1 != w.2] j

/-- The four possible triples, with the observation order preserved. -/
theorem xorColumn_outcomes :
    Finset.univ.image (fun w : Bool × Bool ↦ (xorColumn 0 w,xorColumn 1 w,xorColumn 2 w)) =
      {(false,false,false),(false,true,true),(true,false,true),(true,true,false)} := by
  decide

/-- Any two different positions are a bijective readout of the two original bits. -/
theorem xorColumn_pair_bijective {i j : Fin 3} (hij : i ≠ j) :
    Function.Bijective (fun w : Bool × Bool ↦ (xorColumn i w,xorColumn j w)) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem copiedCoinLaw_atom (b : Bool) : copiedCoinLaw {b} = 1/2 := by
  rw [copiedCoinLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases b <;> norm_num [PMF.bernoulli_apply]

private theorem fairPairLaw_atom (w : Bool × Bool) :
    (copiedCoinLaw.prod copiedCoinLaw) {w} = 1/4 := by
  rcases w with ⟨a,b⟩
  rw [← singleton_prod_singleton,Measure.prod_prod,copiedCoinLaw_atom,copiedCoinLaw_atom]
  simp only [one_div]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
  norm_num

theorem xorColumn_pair_law {i j : Fin 3} (hij : i ≠ j) :
    (copiedCoinLaw.prod copiedCoinLaw).map (fun w ↦ (xorColumn i w,xorColumn j w)) =
      copiedCoinLaw.prod copiedCoinLaw := by
  let f := fun w : Bool × Bool ↦ (xorColumn i w,xorColumn j w)
  change (copiedCoinLaw.prod copiedCoinLaw).map f = _
  apply Measure.ext_of_singleton
  intro b
  obtain ⟨w,hw⟩ := (xorColumn_pair_bijective hij).2 b
  have hEq : f ⁻¹' {b} = {w} := by
    ext x
    change f x = b ↔ x = w
    rw [← hw]
    exact (xorColumn_pair_bijective hij).1.eq_iff
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),hEq,
    fairPairLaw_atom,fairPairLaw_atom]

theorem xorColumn_marginal_law (i : Fin 3) :
    (copiedCoinLaw.prod copiedCoinLaw).map (xorColumn i) = copiedCoinLaw := by
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    dsimp only [j]
    split
    · rename_i h
      simp [h]
    · assumption
  change (copiedCoinLaw.prod copiedCoinLaw).map
      (Prod.fst ∘ (fun w ↦ (xorColumn i w,xorColumn j w))) = _
  rw [← Measure.map_map measurable_fst Measurable.of_discrete,
    xorColumn_pair_law hij,Measure.map_fst_prod,measure_univ,one_smul]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pair the two input reads with the same block index. -/
def xorBlock (X : ℕ × Bool → Ω → Bool) (k : ℕ) (w : Ω) : Bool × Bool :=
  (X (k,false) w,X (k,true) w)

theorem measurable_xorBlock {X : ℕ × Bool → Ω → Bool} (hX : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (xorBlock X k) :=
  (hX (k,false)).prodMk (hX (k,true))

/-- The original independent fair inputs give one actual four-point law in every block. -/
theorem xorBlock_law {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw)
    (k : ℕ) : μ.map (xorBlock X k) = copiedCoinLaw.prod copiedCoinLaw := by
  have hTwo := hIndep.indepFun (show (k,false) ≠ (k,true) by simp)
  have hLaw := (indepFun_iff_map_prod_eq_prod_map_map
    (hX (k,false)).aemeasurable (hX (k,true)).aemeasurable).mp hTwo
  rwa [hSame,hSame] at hLaw

/-- The three-position record starts at zero; index 3*k + j reads position j of block k. -/
def xorBit (X : ℕ × Bool → Ω → Bool) (n : ℕ) (w : Ω) : Bool :=
  xorColumn ⟨n % 3,Nat.mod_lt n (by decide)⟩ (xorBlock X (n / 3) w)

theorem measurable_xorBit {X : ℕ × Bool → Ω → Bool} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (xorBit X n) :=
  (Measurable.of_discrete : Measurable (xorColumn ⟨n % 3,Nat.mod_lt n (by decide)⟩)).comp
    (measurable_xorBlock hX (n / 3))

theorem xorBit_law {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw)
    (n : ℕ) : μ.map (xorBit X n) = copiedCoinLaw := by
  change μ.map (xorColumn _ ∘ xorBlock X (n / 3)) = _
  rw [← Measure.map_map Measurable.of_discrete (measurable_xorBlock hX _),
    xorBlock_law hX hIndep hSame,xorColumn_marginal_law]

theorem xorBit_pairwise {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw) :
    Pairwise (fun i j ↦ IndepFun (xorBit X i) (xorBit X j) μ) := by
  intro n m hnm
  let i : Fin 3 := ⟨n % 3,Nat.mod_lt n (by decide)⟩
  let j : Fin 3 := ⟨m % 3,Nat.mod_lt m (by decide)⟩
  by_cases hk : n / 3 = m / 3
  · have hij : i ≠ j := by
      intro he
      have hm : n % 3 = m % 3 := congrArg Fin.val he
      omega
    apply (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_xorBit hX n).aemeasurable (measurable_xorBit hX m).aemeasurable).mpr
    rw [xorBit_law hX hIndep hSame,xorBit_law hX hIndep hSame]
    change μ.map (fun w ↦ (xorColumn i (xorBlock X (n / 3) w),xorColumn j (xorBlock X (m / 3) w))) = _
    rw [← hk]
    change μ.map ((fun w ↦ (xorColumn i w,xorColumn j w)) ∘ xorBlock X (n / 3)) = _
    rw [← Measure.map_map Measurable.of_discrete (measurable_xorBlock hX _),
      xorBlock_law hX hIndep hSame,xorColumn_pair_law hij]
  · have hNe (a b : Bool) : (n/3,a) ≠ (m/3,b) := fun he ↦ hk (congrArg Prod.fst he)
    have hPair := hIndep.indepFun_prodMk_prodMk hX (n/3,false) (n/3,true) (m/3,false) (m/3,true)
      (hNe _ _) (hNe _ _) (hNe _ _) (hNe _ _)
    change IndepFun (xorColumn i ∘ xorBlock X (n/3)) (xorColumn j ∘ xorBlock X (m/3)) μ
    exact hPair.comp Measurable.of_discrete Measurable.of_discrete

omit [MeasurableSpace Ω] in
theorem xorBit_at {X : ℕ × Bool → Ω → Bool} (k : ℕ) (j : Fin 3) :
    xorBit X (3*k + j.val) = xorColumn j ∘ xorBlock X k := by
  have hQuot : (3*k + j.val) / 3 = k := by have := j.isLt; omega
  have hRem : (3*k + j.val) % 3 = j.val := by have := j.isLt; omega
  funext w
  unfold xorBit
  rw [hQuot]
  have hJ : (⟨(3*k + j.val) % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = j := Fin.ext hRem
  rw [hJ]
  rfl

/-- Each of the four valid triples has the mass of its unique underlying input record. -/
theorem xorBlock_three_record_mass {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw)
    (k : ℕ) (r : Bool × Bool) :
    μ {w | xorColumn 0 (xorBlock X k w) = xorColumn 0 r ∧
      xorColumn 1 (xorBlock X k w) = xorColumn 1 r ∧
      xorColumn 2 (xorBlock X k w) = xorColumn 2 r} = 1/4 := by
  have hSet : {w | xorColumn 0 (xorBlock X k w) = xorColumn 0 r ∧
      xorColumn 1 (xorBlock X k w) = xorColumn 1 r ∧
      xorColumn 2 (xorBlock X k w) = xorColumn 2 r} = xorBlock X k ⁻¹' {r} := by
    ext w
    constructor
    · rintro ⟨h0,h1,_⟩
      change xorBlock X k w = r
      exact Prod.ext h0 h1
    · intro h
      change xorBlock X k w = r at h
      simp only [mem_setOf_eq,h, and_self]
  rw [hSet,← Measure.map_apply (measurable_xorBlock hX _) (measurableSet_singleton _),
    xorBlock_law hX hIndep hSame,fairPairLaw_atom]

theorem xorBit_first_triple_zero {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw) :
    μ {w | xorBit X 0 w = false ∧ xorBit X 1 w = false ∧ xorBit X 2 w = false} = 1/4 :=
  xorBlock_three_record_mass hX hIndep hSame 0 (false,false)

/-- The probability of three zeros is one quarter, whereas the product of the marginals is one eighth. -/
theorem xorBit_not_iIndep {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw) :
    ¬ iIndepFun (xorBit X) μ := by
  intro h
  let s : Finset ℕ := {0,1,2}
  have hProduct := h.measure_inter_preimage_eq_mul s (sets := fun _ ↦ {false})
    (fun _ _ ↦ measurableSet_singleton _)
  have hFirst : (⋂ i ∈ s, xorBit X i ⁻¹' {false}) =
      {w | xorBit X 0 w = false ∧ xorBit X 1 w = false ∧ xorBit X 2 w = false} := by
    ext w
    simp only [mem_iInter,mem_preimage,mem_singleton_iff,mem_setOf_eq]
    constructor
    · intro h
      exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
    · rintro ⟨h0,h1,h2⟩ i hi
      simp only [s,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
  have hMarginal (i : ℕ) : μ (xorBit X i ⁻¹' {false}) = 1/2 := by
    rw [← Measure.map_apply (measurable_xorBit hX _) (measurableSet_singleton _),
      xorBit_law hX hIndep hSame,copiedCoinLaw_atom]
  simp_rw [hMarginal] at hProduct
  rw [hFirst,xorBit_first_triple_zero hX hIndep hSame,Finset.prod_const,
    show s.card = 3 by decide] at hProduct
  have hReal := congrArg ENNReal.toReal hProduct
  norm_num [ENNReal.toReal_pow,ENNReal.toReal_div] at hReal

/-- Use zero and one as real readouts of the three boolean positions. -/
def xorReading (X : ℕ × Bool → Ω → Bool) (n : ℕ) : Ω → ℝ :=
  copiedCoin 0 ∘ xorBit X n

theorem xorReading_ident_fair {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw)
    (n : ℕ) : IdentDistrib (xorReading X n) (copiedCoin 0) μ copiedCoinLaw := by
  have hRead : Measurable (copiedCoin 0) := Measurable.of_discrete
  refine ⟨(hRead.comp (measurable_xorBit hX n)).aemeasurable,hRead.aemeasurable,?_⟩
  rw [xorReading,← Measure.map_map hRead (measurable_xorBit hX _),xorBit_law hX hIndep hSame]

theorem xorReading_not_iIndep {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw) :
    ¬ iIndepFun (xorReading X) μ := by
  intro h
  let recover : ℝ → Bool := ({1} : Set ℝ).piecewise (fun _ ↦ true) (fun _ ↦ false)
  have hMeas : Measurable recover :=
    Measurable.piecewise (measurableSet_singleton _) measurable_const measurable_const
  have hBool := h.comp (fun _ ↦ recover) (fun _ ↦ hMeas)
  have hComp (n : ℕ) : recover ∘ xorReading X n = xorBit X n := by
    funext w
    cases h : xorBit X n w <;> norm_num [recover,xorReading,copiedCoin,Function.comp_apply,h]
  simp_rw [hComp] at hBool
  exact xorBit_not_iIndep hX hIndep hSame hBool

/-- The weak law applies to this sequence through its pairwise independence. -/
theorem xorReading_weak_law {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ × Bool → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (hSame : ∀ i, μ.map (X i) = copiedCoinLaw) :
    Pairwise (fun i j ↦ IndepFun (xorReading X i) (xorReading X j) μ) ∧
    (∀ n, (∫ w, xorReading X n w ∂μ) = 1/2 ∧ Var[xorReading X n; μ] = 1/4) ∧
    (∀ n : ℕ, 0 < n →
      (∫ w, prefixSampleMean (xorReading X) n w ∂μ) = 1/2 ∧
      Var[prefixSampleMean (xorReading X) n; μ] = 1 / (4 * (n:ℝ)) ∧
      ∀ ε : ℝ, 0 < ε →
        μ.real {w | ε ≤ |prefixSampleMean (xorReading X) n w - 1/2|} ≤ 1 / (4 * (n:ℝ) * ε^2)) ∧
    TendstoInMeasure μ (prefixSampleMean (xorReading X)) atTop (fun _ ↦ 1/2) := by
  have hFair := xorReading_ident_fair hX hIndep hSame
  have hIdent (n : ℕ) : IdentDistrib (xorReading X n) (xorReading X 0) μ μ :=
    (hFair n).trans (hFair 0).symm
  have hLp : MemLp (xorReading X 0) 2 μ := (hFair 0).memLp_iff.mpr MemLp.of_discrete
  have hPair : Pairwise (fun i j ↦ IndepFun (xorReading X i) (xorReading X j) μ) := by
    intro i j hij
    exact (xorBit_pairwise hX hIndep hSame hij).comp Measurable.of_discrete Measurable.of_discrete
  have hMoments (n : ℕ) : (∫ w, xorReading X n w ∂μ) = 1/2 ∧ Var[xorReading X n; μ] = 1/4 := by
    obtain ⟨hm,hv⟩ := copiedCoin_marginals_and_dependence.2.1 0
    exact ⟨(hFair n).integral_eq.trans hm,(hFair n).variance_eq.trans hv⟩
  refine ⟨hPair,hMoments,?_,?_⟩
  · intro n hn
    obtain ⟨_,hMean,hVar⟩ := prefixSampleMean_moments_identDistrib μ (xorReading X) hPair hIdent hLp hn
    rw [(hMoments 0).1] at hMean
    rw [(hMoments 0).2] at hVar
    refine ⟨hMean,hVar.trans (by field_simp),?_⟩
    intro ε hε
    have hBound := prefixSampleMean_chebyshev_identDistrib μ (xorReading X) hPair hIdent hLp hn hε
    dsimp only at hBound
    rw [(hMoments 0).1,(hMoments 0).2] at hBound
    exact hBound.trans_eq (by field_simp)
  · have hLimit := weak_law_pairwise_identDistrib μ (xorReading X) hPair hIdent hLp
    rwa [(hMoments 0).1] at hLimit

/-- An actual probability space on all the original independent input bits. -/
noncomputable def xorInputLaw : Measure ((ℕ × Bool) → Bool) :=
  Measure.infinitePi (fun _ ↦ copiedCoinLaw)

instance xorInputLaw_isProbabilityMeasure : IsProbabilityMeasure xorInputLaw :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ × Bool ↦ copiedCoinLaw)))

theorem xorInputLaw_inputs :
    (∀ i : ℕ × Bool, Measurable (fun w : (ℕ × Bool) → Bool ↦ w i)) ∧
    iIndepFun (fun i : ℕ × Bool ↦ fun w ↦ w i) xorInputLaw ∧
    (∀ i : ℕ × Bool, xorInputLaw.map (fun w ↦ w i) = copiedCoinLaw) := by
  refine ⟨measurable_pi_apply,?_,?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ × Bool ↦ copiedCoinLaw)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  · exact Measure.infinitePi_map_eval (fun _ : ℕ × Bool ↦ copiedCoinLaw)

end MathLibrary.Probability.WeakLaw
