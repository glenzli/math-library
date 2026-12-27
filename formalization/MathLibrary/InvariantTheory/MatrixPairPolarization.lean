import MathLibrary.InvariantTheory.MatrixPairPolynomialWeights
import MathLibrary.InvariantTheory.MultilinearPairingInvariants
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Equiv

namespace MathLibrary.InvariantTheory

open MvPolynomial

variable {K σ τ : Type*} [Field K]

/-- Math Workspace anchor: h-cc4b553aedbaae44

The monomial exponent with one copy of every slot parameter. -/
noncomputable def squarefreeExponent [Finite τ] : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

@[simp] private theorem squarefreeExponent_apply [Finite τ] (j : τ) :
    (squarefreeExponent : τ →₀ ℕ) j = 1 := rfl

private theorem coeff_one_linear_substitution {R M : Type*} [CommRing R]
    [Algebra K R] [AddCommMonoid M] [Module K M] (c : σ → R)
    (L : σ → M →ₗ[K] R) (F : MvPolynomial σ K) :
    ∃ f : M →ₗ[K] R, ∀ v,
      (aeval (fun a => Polynomial.C (c a) + Polynomial.C (L a v) * Polynomial.X) F).coeff 1 = f v := by
  let P (v : M) : MvPolynomial σ K →ₐ[K] Polynomial R :=
    aeval (fun a => Polynomial.C (c a) + Polynomial.C (L a v) * Polynomial.X)
  have h0 (v : M) (A : MvPolynomial σ K) : (P v A).coeff 0 = aeval c A := by
    have h : ((Polynomial.aeval (0 : R) : Polynomial R →ₐ[R] R).restrictScalars K).comp (P v) =
        aeval c := by
      apply algHom_ext
      intro a
      simp [P]
    simpa [Polynomial.coeff_zero_eq_eval_zero] using DFunLike.congr_fun h A
  change ∃ f : M →ₗ[K] R, ∀ v, (P v F).coeff 1 = f v
  induction F using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, ?_⟩
    intro v
    simp [P, IsScalarTower.algebraMap_apply K R (Polynomial R)]
  | add A B hA hB =>
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨a + b, fun v => by simp only [map_add, Polynomial.coeff_add, ha, hb, LinearMap.add_apply]⟩
  | mul_X A i hA =>
    obtain ⟨a, ha⟩ := hA
    refine ⟨(LinearMap.mulLeft K (c i)).comp a +
      (LinearMap.mulLeft K (aeval c A)).comp (L i), ?_⟩
    intro v
    have hXi : P v (X i) = Polynomial.C (c i) + Polynomial.C (L i v) * Polynomial.X :=
      aeval_X _ _
    rw [map_mul, hXi, mul_add, Polynomial.coeff_add, ← mul_assoc]
    rw [show (1 : ℕ) = 0 + 1 by rfl, Polynomial.coeff_mul_X]
    rw [mul_comm (P v A) (Polynomial.C (c i)), Polynomial.coeff_C_mul, ha]
    rw [mul_comm (P v A) (Polynomial.C (L i v)), Polynomial.coeff_C_mul, h0]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [mul_comm (L i v)]

variable [Fintype τ] {W : τ → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module K (W i)]

/-- Math Workspace anchor: h-cc4b553aedbaae44

Substitute the sum of the parameter-weighted slot coordinates for each input coordinate. -/
noncomputable def evaluateSlotSums (L : σ → ∀ j : τ, W j →ₗ[K] K)
    (v : ∀ j, W j) : MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  aeval fun a => ∑ j, C (L a j (v j)) * X j

private theorem squarefreeCoefficient_linear_in_slot (L : σ → ∀ j : τ, W j →ₗ[K] K)
    (F : MvPolynomial σ K) (v : ∀ j, W j) (j : τ) [DecidableEq τ] :
    ∃ f : W j →ₗ[K] K, ∀ y,
      coeff squarefreeExponent (evaluateSlotSums L (Function.update v j y) F) = f y := by
  classical
  let S := {i : τ // i ≠ j}
  let e : τ ≃ Option S := (Equiv.optionSubtypeNe j).symm
  let ψ : MvPolynomial τ K →ₐ[K] Polynomial (MvPolynomial S K) :=
    (optionEquivLeft K S).toAlgHom.comp (rename e)
  let r : Option S →₀ ℕ := Finsupp.mapDomain e squarefreeExponent
  have hr : r none = 1 := by
    have hej : e j = none := Equiv.optionSubtypeNe_symm_self j
    change Finsupp.mapDomain e squarefreeExponent none = 1
    rw [← hej, Finsupp.mapDomain_apply e.injective, squarefreeExponent_apply]
  have coefficient (Q : MvPolynomial τ K) :
      coeff squarefreeExponent Q = coeff r.some ((ψ Q).coeff 1) := by
    rw [← coeff_rename_mapDomain e e.injective Q, ← hr]
    exact (optionEquivLeft_coeff_some_coeff_none K S r (rename e Q)).symm
  let c (a : σ) : MvPolynomial S K := ∑ k : S, C (L a k (v k)) * X k
  let l (a : σ) : W j →ₗ[K] MvPolynomial S K :=
    (Algebra.linearMap K (MvPolynomial S K)).comp (L a j)
  have hC (x : K) : ψ (C x) = Polynomial.C (C x) := by
    simp [ψ]
  have hj : ψ (X j) = Polynomial.X := by
    have hej : e j = none := Equiv.optionSubtypeNe_symm_self j
    change optionEquivLeft K S (rename e (X j)) = Polynomial.X
    rw [rename_X, hej, optionEquivLeft_X_none]
  have hk (k : S) : ψ (X (k : τ)) = Polynomial.C (X k) := by
    simp [ψ, e, Equiv.optionSubtypeNe_symm_of_ne k.property, optionEquivLeft_X_some]
  have expand (y : W j) :
      ψ (evaluateSlotSums L (Function.update v j y) F) =
        aeval (fun a => Polynomial.C (c a) + Polynomial.C (l a y) * Polynomial.X) F := by
    rw [evaluateSlotSums, comp_aeval_apply]
    apply congrArg (fun f : σ → Polynomial (MvPolynomial S K) => aeval f F)
    funext a
    rw [← (Equiv.optionSubtypeNe j).sum_comp, Fintype.sum_option, map_add, map_sum]
    simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, map_mul, hC, hj, hk,
      Function.update_self]
    have hsum : (∑ k : S, Polynomial.C (C (L a k ((Function.update v j y) k))) *
        Polynomial.C (X k)) = Polynomial.C (c a) := by
      change (∑ k : S, Polynomial.C (C (L a k ((Function.update v j y) k))) *
        Polynomial.C (X k)) = Polynomial.C (∑ k : S, C (L a k (v k)) * X k)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Function.update_of_ne k.property, map_mul]
    calc
      _ = Polynomial.C (C (L a j y)) * Polynomial.X + Polynomial.C (c a) :=
        congrArg (fun h => Polynomial.C (C (L a j y)) * Polynomial.X + h) hsum
      _ = _ := add_comm _ _
  obtain ⟨f, hf⟩ := coeff_one_linear_substitution c l F
  let takeCoeff : MvPolynomial S K →ₗ[K] K := {
    toFun := coeff r.some
    map_add' := fun _ _ => coeff_add _ _ _
    map_smul' := fun _ _ => coeff_smul _ _ _ }
  refine ⟨takeCoeff.comp f, ?_⟩
  intro y
  rw [coefficient, expand, hf]
  rfl

/-- Math Workspace anchor: h-cc4b553aedbaae44

The coefficient of the product of all slot parameters in the polynomial
obtained by substituting the linear forms is multilinear in the slots. -/
noncomputable def polynomialSlotPolarization (L : σ → ∀ j : τ, W j →ₗ[K] K)
    (F : MvPolynomial σ K) : MultilinearMap K W K := by
  classical
  refine {
    toFun := fun v => coeff squarefreeExponent (evaluateSlotSums L v F)
    map_update_add' := ?_
    map_update_smul' := ?_ }
  · intro _ v j x y
    obtain ⟨f, hf⟩ := squarefreeCoefficient_linear_in_slot L F v j
    rw [hf, hf, hf, map_add]
  · intro _ v j c x
    obtain ⟨f, hf⟩ := squarefreeCoefficient_linear_in_slot L F v j
    rw [hf, hf, map_smul]

/-- Math Workspace anchor: h-cc4b553aedbaae44

Evaluation of the actual squarefree coefficient used by the polarized form. -/
theorem polynomialSlotPolarization_apply (L : σ → ∀ j : τ, W j →ₗ[K] K)
    (F : MvPolynomial σ K) (v : ∀ j, W j) :
    polynomialSlotPolarization L F v = coeff squarefreeExponent (evaluateSlotSums L v F) := rfl

private noncomputable def squarefreeOn (s : Finset τ) : τ →₀ ℕ :=
  Finsupp.indicator s (fun _ _ => 1)

omit [Fintype τ] in
private theorem squarefreeOn_support (s : Finset τ) : (squarefreeOn s).support = s := by
  classical
  ext j
  simp [squarefreeOn, Finsupp.mem_support_iff]

omit [Fintype τ] in
private theorem coeff_mul_disjoint_variables [DecidableEq τ] {s t : Finset τ} (hst : Disjoint s t)
    {P Q : MvPolynomial τ K} (hP : P.vars ⊆ s) (hQ : Q.vars ⊆ t) :
    coeff (squarefreeOn (s ∪ t)) (P * Q) =
      coeff (squarefreeOn s) P * coeff (squarefreeOn t) Q := by
  have hexp : squarefreeOn (s ∪ t) = squarefreeOn s + squarefreeOn t := by
    ext j
    by_cases hs : j ∈ s
    · have ht : j ∉ t := fun ht => Finset.disjoint_left.mp hst hs ht
      simp [squarefreeOn, hs, ht]
    · simp [squarefreeOn, hs]
  rw [hexp, coeff_mul]
  refine Finset.sum_eq_single (squarefreeOn s, squarefreeOn t) ?_ ?_
  · intro x hx hne
    by_contra hn
    obtain ⟨hp, hq⟩ := mul_ne_zero_iff.mp hn
    have hxs : x.1 + x.2 = squarefreeOn s + squarefreeOn t := Finset.mem_antidiagonal.mp hx
    have hpzero (j) (hj : j ∉ s) : x.1 j = 0 :=
      mem_support_notMem_vars_zero (mem_support_iff.mpr hp) (fun h => hj (hP h))
    have hqzero (j) (hj : j ∉ t) : x.2 j = 0 :=
      mem_support_notMem_vars_zero (mem_support_iff.mpr hq) (fun h => hj (hQ h))
    have hp' : x.1 = squarefreeOn s := by
      ext j
      by_cases hj : j ∈ s
      · have hj' : j ∉ t := fun h => Finset.disjoint_left.mp hst hj h
        have hxj := DFunLike.congr_fun hxs j
        simpa [Finsupp.add_apply, hqzero j hj', squarefreeOn, hj, hj'] using hxj
      · simp [hpzero j hj, squarefreeOn, hj]
    have hq' : x.2 = squarefreeOn t := by
      rw [hp'] at hxs
      exact add_left_cancel hxs
    exact hne (Prod.ext hp' hq')
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem squarefreeOn_sum_X_pow (s : Finset τ) :
    coeff (squarefreeOn s) ((∑ i ∈ s, X i : MvPolynomial τ K) ^ s.card) =
      (s.card.factorial : K) := by
  classical
  let e : s ↪ τ := ⟨Subtype.val, Subtype.val_injective⟩
  have hexp : Finsupp.mapDomain e squarefreeExponent = squarefreeOn s := by
    ext j
    by_cases hj : j ∈ s
    · have h := Finsupp.mapDomain_apply e.injective (squarefreeExponent : s →₀ ℕ) ⟨j, hj⟩
      simpa [squarefreeOn, e, hj] using h
    · rw [Finsupp.mapDomain_notin_range _ _ (by simpa [e] using hj)]
      simp [squarefreeOn, hj]
  have hsum : rename e (∑ i : s, X i : MvPolynomial s K) =
      ∑ i ∈ s, X i := by
    simp [e, Finset.sum_attach]
  rw [← hsum, ← map_pow, ← hexp, coeff_rename_mapDomain _ e.injective,
    ← Fintype.card_coe s, coeff_sum_X_pow_of_fintype]
  have ht : (squarefreeExponent : s →₀ ℕ).support = Finset.univ := by
    ext j
    simp [Finsupp.mem_support_iff]
  simp only [Finsupp.sum, ht, squarefreeExponent_apply, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ, if_pos, Finsupp.multinomial_eq]
  have h := Nat.multinomial_spec (Finset.univ : Finset s) (fun _ => 1)
  simpa using congrArg (fun m : ℕ => (m : K)) h

omit [Fintype τ] in
private theorem vars_sum_X_pow [DecidableEq τ] (s : Finset τ) (d : ℕ) :
    ((∑ i ∈ s, X i : MvPolynomial τ K) ^ d).vars ⊆ s := by
  apply (vars_pow _ _).trans
  apply (vars_sum_subset s fun i => (X i : MvPolynomial τ K)).trans
  intro j hj
  obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp hj
  rw [vars_X, Finset.mem_singleton] at hj
  exact hj.symm ▸ hi

private theorem coeff_disjoint_powers_of_sums {β : Type*} [DecidableEq τ]
    (sets : β → Finset τ) (hs : Pairwise fun a b => Disjoint (sets a) (sets b)) (u : Finset β) :
    coeff (squarefreeOn (u.biUnion sets))
      (∏ b ∈ u, (∑ j ∈ sets b, X j : MvPolynomial τ K) ^ (sets b).card) =
      ∏ b ∈ u, ((sets b).card.factorial : K) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have hz : (squarefreeOn (∅ : Finset τ)) = 0 := by ext i; simp [squarefreeOn]
    simp [hz]
  | insert b u hbu ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hbu, Finset.prod_insert hbu]
    have hD : Disjoint (sets b) (u.biUnion sets) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hj'
      obtain ⟨b', hb', hj'⟩ := Finset.mem_biUnion.mp hj'
      have hne : b ≠ b' := by
        intro h
        apply hbu
        rw [h]
        exact hb'
      exact Finset.disjoint_left.mp (hs hne) hj hj'
    have hV :
        (∏ b' ∈ u, (∑ j ∈ sets b', X j : MvPolynomial τ K) ^ (sets b').card).vars ⊆
          u.biUnion sets := by
      apply (vars_prod _).trans
      intro j hj
      obtain ⟨b', hb', hj⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_biUnion.mpr ⟨b', hb', vars_sum_X_pow (sets b') _ hj⟩
    rw [coeff_mul_disjoint_variables hD (vars_sum_X_pow (sets b) _) hV,
      squarefreeOn_sum_X_pow, ih]

/-- Math Workspace anchor: h-cc4b553aedbaae44

The finite set of slots assigned to one original input. -/
noncomputable def polarizationSlotsOf {β : Type*} (color : τ → β) [DecidableEq β] (b : β) : Finset τ :=
  Finset.univ.filter (fun i => color i = b)

private theorem squarefreeOn_univ :
    squarefreeOn (Finset.univ : Finset τ) = squarefreeExponent := by
  classical
  ext
  simp [squarefreeOn]

private theorem coeff_product_of_slot_powers {β : Type*} [Fintype β] [DecidableEq β]
    (color : τ → β) (d : β → ℕ) (hcount : ∀ b, (polarizationSlotsOf color b).card = d b) :
    coeff squarefreeExponent
      (∏ b, (∑ j ∈ polarizationSlotsOf color b, X j : MvPolynomial τ K) ^ d b) =
      ∏ b, ((d b).factorial : K) := by
  classical
  have hD : Pairwise fun a b => Disjoint (polarizationSlotsOf color a) (polarizationSlotsOf color b) := by
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hc : Finset.univ.biUnion (polarizationSlotsOf color) = (Finset.univ : Finset τ) := by
    ext j
    simp [polarizationSlotsOf]
  rw [← squarefreeOn_univ, ← hc]
  simp_rw [← hcount]
  exact coeff_disjoint_powers_of_sums (polarizationSlotsOf color) hD Finset.univ

omit [Fintype τ] in
private theorem prod_block_powers {β : Type*} [Fintype β] [DecidableEq β]
    (block : σ → β) (Y : β → MvPolynomial τ K) (m : σ →₀ ℕ) :
    (m.prod fun i e => Y (block i) ^ e) =
      ∏ b, Y b ^ ((Finsupp.weight (fun i => Pi.single (block i) 1) m : β → ℕ) b) := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  simp [Pi.single_apply, mul_ite, pow_ite, Finset.prod_ite_eq']

omit [Fintype τ] in
private theorem aeval_scaled_homogeneous {β : Type*} [Fintype β] [DecidableEq β]
    (block : σ → β) (x : σ → K) (Y : β → MvPolynomial τ K)
    {F : MvPolynomial σ K} {d : β → ℕ}
    (hd : F.IsWeightedHomogeneous (fun i => Pi.single (block i) 1) d) :
    aeval (fun i => C (x i) * Y (block i)) F =
      C (eval x F) * ∏ b, Y b ^ d b := by
  induction hd using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial e r he =>
    rw [aeval_monomial, algebraMap_eq, eval_monomial]
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, map_mul]
    have hp := prod_block_powers block Y e
    dsimp only [Finsupp.prod] at hp
    rw [hp, he, mul_assoc]

/-- Math Workspace anchor: h-cc4b553aedbaae44

If each input block has as many slots as its degree, evaluating the polarization
with each block repeated on its slots multiplies the original value by the product of
the factorials of all block degrees. -/
theorem polynomialSlotPolarization_diagonal {β : Type*} [Fintype β] [DecidableEq β]
    (L : σ → ∀ j : τ, W j →ₗ[K] K) (F : MvPolynomial σ K)
    (block : σ → β) (color : τ → β) (d : β → ℕ) (x : σ → K) (v : ∀ j, W j)
    (hd : F.IsWeightedHomogeneous (fun i => Pi.single (block i) 1) d)
    (hcount : ∀ b, (polarizationSlotsOf color b).card = d b)
    (hdiag : ∀ a j, L a j (v j) = if color j = block a then x a else 0) :
    polynomialSlotPolarization L F v = eval x F * ∏ b, ((d b).factorial : K) := by
  classical
  rw [polynomialSlotPolarization_apply, evaluateSlotSums]
  have hsub : (fun a => ∑ j, C (L a j (v j)) * X j) =
      fun a => C (x a) * ∑ j ∈ polarizationSlotsOf color (block a), X j := by
    funext a
    rw [Finset.mul_sum, polarizationSlotsOf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rw [hdiag]
    split_ifs <;> simp
  rw [hsub, aeval_scaled_homogeneous block x (fun b => ∑ j ∈ polarizationSlotsOf color b, X j) hd, coeff_C_mul,
    coeff_product_of_slot_powers color d hcount]

section MatrixSlots

variable {p n q d : ℕ}

private def MatrixPairSlot (K : Type*) [Field K] (n d : ℕ) (i : Fin d ⊕ Fin d) : Type _ :=
  match i with
  | .inl _ => Fin n → K
  | .inr _ => Module.Dual K (Fin n → K)

private instance (i : Fin d ⊕ Fin d) : AddCommMonoid (MatrixPairSlot K n d i) :=
  match i with
  | .inl _ => inferInstanceAs (AddCommMonoid (Fin n → K))
  | .inr _ => inferInstanceAs (AddCommMonoid (Module.Dual K (Fin n → K)))

private instance (i : Fin d ⊕ Fin d) : Module K (MatrixPairSlot K n d i) :=
  match i with
  | .inl _ => inferInstanceAs (Module K (Fin n → K))
  | .inr _ => inferInstanceAs (Module K (Module.Dual K (Fin n → K)))

private def matrixPairSlotCoordinate (a : Fin d → Fin p) (b : Fin d → Fin q) :
    PairingCoordinate p n q → ∀ i : Fin d ⊕ Fin d, MatrixPairSlot K n d i →ₗ[K] K
  | .inl (i, j), .inl k => if a k = j then LinearMap.proj i else 0
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr (i, j), .inr k => if b k = i then Module.Dual.eval K _ (Pi.single j 1) else 0

/-- Math Workspace anchor: h-cc4b553aedbaae44

Polarization of a matrix-pair polynomial into true vector and covector slots;
each slot has the color of a chosen column or row. -/
noncomputable def matrixPairPolarization (a : Fin d → Fin p) (b : Fin d → Fin q)
    (F : PairingPolynomial K p n q) : MixedMultilinearForm K (Fin d) (Fin n → K) :=
  MultilinearMap.currySum (polynomialSlotPolarization (matrixPairSlotCoordinate a b) F)

/-- Math Workspace anchor: h-cc4b553aedbaae44

The multiplicities of the vector and covector slot labels are the assigned multidegree. -/
def SlotCounts (a : Fin d → Fin p) (b : Fin d → Fin q) (m : (Fin p ⊕ Fin q) → ℕ) : Prop :=
  ∀ i, (polarizationSlotsOf (Sum.map a b) i).card = m i

/-- Math Workspace anchor: h-cc4b553aedbaae44

The covector given by a row of the matrix. -/
noncomputable def matrixRowCovector (B : Matrix (Fin q) (Fin n) K) (i : Fin q) :
    Module.Dual K (Fin n → K) :=
  (LinearMap.proj i).comp (Matrix.toLin' B)

private theorem matrixRowCovector_single (B : Matrix (Fin q) (Fin n) K)
    (i : Fin q) (k : Fin n) :
    matrixRowCovector B i (Pi.single k 1) = B i k := by
  simp [matrixRowCovector, Matrix.toLin'_apply, Matrix.col_apply]

set_option maxHeartbeats 700000 in
/-- Math Workspace anchor: h-cc4b553aedbaae44

Repeating each original vector and covector in its labeled slots gives the
original matrix-pair polynomial value times the factorials of the slot counts. -/
theorem matrixPairPolarization_diagonal (a : Fin d → Fin p) (b : Fin d → Fin q)
    (F : PairingPolynomial K p n q) (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    {m : (Fin p ⊕ Fin q) → ℕ} (hm : F.IsWeightedHomogeneous pairing_input_weight m)
    (hcount : SlotCounts a b m) :
    matrixPairPolarization a b F (fun s i => A i (a s)) (fun s => matrixRowCovector B (b s)) =
      eval (pairing_matrix_coordinates (A, B)) F * ∏ i, ((m i).factorial : K) := by
  let v : ∀ i : Fin d ⊕ Fin d, MatrixPairSlot K n d i :=
    Sum.rec (fun s i => A i (a s)) (fun s => matrixRowCovector B (b s))
  change polynomialSlotPolarization (matrixPairSlotCoordinate a b) F v = _
  refine polynomialSlotPolarization_diagonal (matrixPairSlotCoordinate a b) F
    pairing_input_block (Sum.map a b) m (pairing_matrix_coordinates (A, B)) v hm hcount ?_
  rintro (⟨i, j⟩ | ⟨i, j⟩) (s | s) <;>
    simp only [Sum.map_inl, Sum.map_inr, pairing_input_block, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq]
  · change ((if a s = j then (LinearMap.proj i : (Fin n → K) →ₗ[K] K) else 0) (fun k => A k (a s))) =
      if a s = j then A i j else 0
    split_ifs with h
    · simp [h]
    · rfl
  · rfl
  · rfl
  · change ((if b s = i then Module.Dual.eval K _ (Pi.single j 1) else 0)
      (matrixRowCovector B (b s))) = if b s = i then B i j else 0
    split_ifs with h
    · change matrixRowCovector B (b s) (Pi.single j 1) = B i j
      rw [matrixRowCovector_single, h]
    · rfl

private def sumVectorSlots (a : Fin d → Fin p) (t : Fin d ⊕ Fin d → K)
    (v : Fin d → Fin n → K) (j : Fin p) : Fin n → K :=
  ∑ s, if a s = j then t (.inl s) • v s else 0

private def sumCovectorSlots (b : Fin d → Fin q) (t : Fin d ⊕ Fin d → K)
    (φ : Fin d → Module.Dual K (Fin n → K)) (i : Fin q) : Module.Dual K (Fin n → K) :=
  ∑ s, if b s = i then t (.inr s) • φ s else 0

private def assembleVectors (a : Fin d → Fin p) (t : Fin d ⊕ Fin d → K)
    (v : Fin d → Fin n → K) : Matrix (Fin n) (Fin p) K :=
  Matrix.of fun i j => sumVectorSlots a t v j i

private def assembleCovectors (b : Fin d → Fin q) (t : Fin d ⊕ Fin d → K)
    (φ : Fin d → Module.Dual K (Fin n → K)) : Matrix (Fin q) (Fin n) K :=
  Matrix.of fun i j => sumCovectorSlots b t φ i (Pi.single j 1)

private theorem eval_matrixPairSlotSums (a : Fin d → Fin p) (b : Fin d → Fin q)
    (F : PairingPolynomial K p n q) (t : Fin d ⊕ Fin d → K)
    (v : Fin d → Fin n → K) (φ : Fin d → Module.Dual K (Fin n → K)) :
    eval t (evaluateSlotSums (matrixPairSlotCoordinate a b) (Sum.rec v φ) F) =
      eval (pairing_matrix_coordinates (assembleVectors a t v, assembleCovectors b t φ)) F := by
  change aeval t (evaluateSlotSums (matrixPairSlotCoordinate a b) (Sum.rec v φ) F) = aeval _ F
  rw [evaluateSlotSums, comp_aeval_apply]
  apply congrArg (fun z : PairingCoordinate p n q → K => aeval z F)
  funext z
  rcases z with (⟨i, j⟩ | ⟨i, j⟩)
  · simp [Fintype.sum_sum_type, matrixPairSlotCoordinate]
    change _ = sumVectorSlots a t v j i
    rw [sumVectorSlots, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : a s = j
    · simp only [if_pos h]
      exact mul_comm _ _
    · simp [h]
  · simp [Fintype.sum_sum_type, matrixPairSlotCoordinate]
    change _ = sumCovectorSlots b t φ i (Pi.single j 1)
    rw [sumCovectorSlots, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : b s = i
    · simp only [if_pos h]
      exact mul_comm _ _
    · simp [h]

private theorem covector_apply_as_sum (φ : Module.Dual K (Fin n → K)) (x : Fin n → K) :
    φ x = ∑ k, φ (Pi.single k 1) * x k := by
  have h := (Pi.basisFun K (Fin n)).sum_repr x
  calc
    φ x = φ (∑ k : Fin n, x k • (Pi.single k (1 : K) : Fin n → K)) := by
      apply congrArg φ
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using h.symm
    _ = _ := by simp [mul_comm]

private noncomputable def matrixOfUnit (g : (Module.End K (Fin n → K))ˣ) :
    (Matrix (Fin n) (Fin n) K)ˣ :=
  Units.map (LinearMap.toMatrixAlgEquiv' : Module.End K (Fin n → K) ≃ₐ[K]
    Matrix (Fin n) (Fin n) K).toAlgHom.toMonoidHom g

private theorem assembleVectors_transform (a : Fin d → Fin p) (t : Fin d ⊕ Fin d → K)
    (g : (Module.End K (Fin n → K))ˣ) (v : Fin d → Fin n → K) :
    assembleVectors a t (fun s => (g : Module.End K _) (v s)) =
      (matrixOfUnit g : Matrix (Fin n) (Fin n) K) * assembleVectors a t v := by
  ext i j
  have h : sumVectorSlots a t (fun s => (g : Module.End K _) (v s)) j =
      (g : Module.End K _) (sumVectorSlots a t v j) := by
    simp only [sumVectorSlots, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  change sumVectorSlots a t (fun s => (g : Module.End K _) (v s)) j i = _
  rw [h]
  have hg : (g : Module.End K _) = Matrix.toLinAlgEquiv' (matrixOfUnit g : Matrix (Fin n) (Fin n) K) :=
    (Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _).symm
  rw [hg, Matrix.toLinAlgEquiv'_apply]
  rfl

private theorem assembleCovectors_transform (b : Fin d → Fin q) (t : Fin d ⊕ Fin d → K)
    (g : (Module.End K (Fin n → K))ˣ) (φ : Fin d → Module.Dual K (Fin n → K)) :
    assembleCovectors b t (fun s => (φ s).comp (↑(g⁻¹) : Module.End K _)) =
      assembleCovectors b t φ * (↑((matrixOfUnit g)⁻¹) : Matrix (Fin n) (Fin n) K) := by
  ext i j
  have hφ (x : Fin n → K) :
      sumCovectorSlots b t (fun s => (φ s).comp (↑(g⁻¹) : Module.End K _)) i x =
        sumCovectorSlots b t φ i ((↑(g⁻¹) : Module.End K _) x) := by
    simp only [sumCovectorSlots, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  change sumCovectorSlots b t (fun s => (φ s).comp (↑(g⁻¹) : Module.End K _)) i (Pi.single j 1) =
    (assembleCovectors b t φ * (↑((matrixOfUnit g)⁻¹) : Matrix (Fin n) (Fin n) K)) i j
  rw [hφ, covector_apply_as_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1

private theorem matrixPairPolarization_apply (a : Fin d → Fin p) (b : Fin d → Fin q)
    (F : PairingPolynomial K p n q) (v : Fin d → Fin n → K)
    (φ : Fin d → Module.Dual K (Fin n → K)) :
    matrixPairPolarization a b F v φ =
      coeff squarefreeExponent (evaluateSlotSums (matrixPairSlotCoordinate a b) (Sum.rec v φ) F) :=
  rfl

set_option maxHeartbeats 900000 in
/-- Math Workspace anchor: h-cc4b553aedbaae44

Polarization commutes with the vector and contragredient covector actions.
In particular the polarization of an invariant matrix-pair polynomial is invariant. -/
theorem matrixPairPolarization_isGLInvariant [Infinite K]
    (a : Fin d → Fin p) (b : Fin d → Fin q)
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q) :
    (matrixPairPolarization a b F).IsGLInvariant := by
  unfold MixedMultilinearForm.IsGLInvariant
  intro g v φ
  rw [matrixPairPolarization_apply, matrixPairPolarization_apply]
  apply congrArg (coeff squarefreeExponent)
  apply MvPolynomial.funext
  intro t
  rw [eval_matrixPairSlotSums, eval_matrixPairSlotSums, assembleVectors_transform,
    assembleCovectors_transform]
  have hg := (pairing_polynomial_invariant_iff_substitution_fixed F).mp hF (matrixOfUnit g)
  rw [← eval_pairing_polynomial_substitution, hg]

end MatrixSlots


section Generation

variable {p n q d : ℕ}

private theorem exists_slot_labels {β : Type*} [Fintype β] [DecidableEq β] (m : β → ℕ) :
    ∃ a : Fin (∑ b, m b) → β, ∀ b, (polarizationSlotsOf a b).card = m b := by
  classical
  let e : (Σ b, Fin (m b)) ≃ Fin (∑ b, m b) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let a (s : Fin (∑ b, m b)) := (e.symm s).1
  refine ⟨a, fun b => ?_⟩
  let j : Fin (m b) ↪ Fin (∑ b, m b) :=
    ⟨fun k => e ⟨b, k⟩, fun x y h => by simpa using e.injective h⟩
  have h : polarizationSlotsOf a b = Finset.univ.map j := by
    ext s
    simp only [polarizationSlotsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hs
      rcases hsk : e.symm s with ⟨b', k⟩
      have hb : b' = b := by simpa [a, hsk] using hs
      subst b'
      refine ⟨k, ?_⟩
      calc
        j k = e (e.symm s) := congrArg e hsk.symm
        _ = s := e.apply_symm_apply s
    · rintro ⟨k, rfl⟩
      simp [a, j]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem slotCounts_of_fiber_counts {m : (Fin p ⊕ Fin q) → ℕ}
    {a : Fin d → Fin p} {b : Fin d → Fin q} (ha : ∀ j, (polarizationSlotsOf a j).card = m (.inl j))
    (hb : ∀ i, (polarizationSlotsOf b i).card = m (.inr i)) : SlotCounts a b m := by
  intro i
  cases i with
  | inl j =>
    have h : polarizationSlotsOf (Sum.map a b) (.inl j) = (polarizationSlotsOf a j).map Function.Embedding.inl := by
      ext (s | s) <;> simp [polarizationSlotsOf]
    rw [h, Finset.card_map, ha]
  | inr i =>
    have h : polarizationSlotsOf (Sum.map a b) (.inr i) = (polarizationSlotsOf b i).map Function.Embedding.inr := by
      ext (s | s) <;> simp [polarizationSlotsOf]
    rw [h, Finset.card_map, hb]

private noncomputable def pairingPullbackAlg (p n q : ℕ) :
    MvPolynomial (Fin q × Fin p) ℂ →ₐ[ℂ] PairingPolynomial ℂ p n q where
  toRingHom := pairing_polynomial_pullback ℂ p n q
  commutes' r := by simp [pairing_polynomial_pullback, algebraMap_eq]

private abbrev ComplexMatrixPair (p n q : ℕ) :=
  Matrix (Fin n) (Fin p) ℂ × Matrix (Fin q) (Fin n) ℂ

private noncomputable def evaluateMatrixPair (p n q : ℕ) :
    PairingPolynomial ℂ p n q →ₗ[ℂ] (ComplexMatrixPair p n q → ℂ) :=
  LinearMap.pi fun z => (aeval (pairing_matrix_coordinates z)).toLinearMap

private theorem evaluateMatrixPair_injective :
    Function.Injective (evaluateMatrixPair p n q) := by
  intro F G h
  apply MvPolynomial.funext
  intro z
  obtain ⟨U, rfl⟩ := pairing_matrix_coordinates.surjective z
  exact congrFun h U

private noncomputable def specializePairingForm (a : Fin d → Fin p) (b : Fin d → Fin q) :
    MixedMultilinearForm ℂ (Fin d) (Fin n → ℂ) →ₗ[ℂ] (ComplexMatrixPair p n q → ℂ) where
  toFun H z := H (fun s i => z.1 i (a s)) (fun s => matrixRowCovector z.2 (b s))
  map_add' H J := by ext U; rfl
  map_smul' c H := by ext U; rfl

private theorem pairing_monomial_specialize (a : Fin d → Fin p) (b : Fin d → Fin q)
    (σ : Equiv.Perm (Fin d)) :
    evaluateMatrixPair p n q (pairingPullbackAlg p n q (∏ i, X (b i, a (σ i)))) =
      specializePairingForm (n := n) a b (multilinearPairingMonomial σ) := by
  funext U
  change eval (pairing_matrix_coordinates U)
      (pairing_polynomial_pullback ℂ p n q (∏ i, X (b i, a (σ i)))) =
    multilinearPairingMonomial σ (fun s i => U.1 i (a s)) (fun s => matrixRowCovector U.2 (b s))
  rw [multilinearPairingMonomial_apply, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [pairing_polynomial_pullback]
  change eval (pairing_matrix_coordinates U) (eval₂ C
    (fun ij : Fin q × Fin p => ∑ k : Fin n, X (Sum.inr (ij.1, k)) * X (Sum.inl (k, ij.2)))
      (X (b i, a (σ i)))) = _
  rw [eval₂_X, map_sum]
  simp only [map_mul, eval_X, matrixRowCovector, LinearMap.comp_apply, Matrix.toLin'_apply,
    LinearMap.proj_apply, Matrix.mulVec, dotProduct]
  rfl

private theorem multihomogeneous_invariant_in_pullback {F : PairingPolynomial ℂ p n q}
    (hF : F ∈ pairing_polynomial_invariants ℂ p n q)
    {m : (Fin p ⊕ Fin q) → ℕ} (hm : F.IsWeightedHomogeneous pairing_input_weight m) :
    ∃ Q, pairing_polynomial_pullback ℂ p n q Q = F := by
  classical
  by_cases hzero : F = 0
  · exact ⟨0, by simp [hzero]⟩
  let d := ∑ j : Fin p, m (.inl j)
  have heq : d = ∑ i : Fin q, m (.inr i) :=
    pairing_invariant_multidegree_balanced hF hm hzero
  obtain ⟨a, ha⟩ := exists_slot_labels (fun j : Fin p => m (.inl j))
  have hex : ∃ b : Fin d → Fin q, ∀ i, (polarizationSlotsOf b i).card = m (.inr i) := by
    rw [heq]
    exact exists_slot_labels _
  obtain ⟨b, hb⟩ := hex
  have hc := slotCounts_of_fiber_counts ha hb
  let H := matrixPairPolarization a b F
  let spec := specializePairingForm (n := n) a b
  let evalMap := evaluateMatrixPair p n q
  let pull := pairingPullbackAlg p n q
  let I := LinearMap.range (evalMap.comp pull.toLinearMap)
  have hI : H.IsGLInvariant := matrixPairPolarization_isGLInvariant a b hF
  have hspan := (isGLInvariant_iff_mem_span_multilinear_pairing_monomials d H).mp hI
  have hle : Submodule.span ℂ (Set.range fun σ : Equiv.Perm (Fin d) =>
      (multilinearPairingMonomial σ : MixedMultilinearForm ℂ (Fin d) (Fin n → ℂ))) ≤
        I.comap spec := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    exact ⟨∏ i, X (b i, a (σ i)), pairing_monomial_specialize a b σ⟩
  obtain ⟨Q, hQ⟩ : spec H ∈ I := hle hspan
  let c : ℂ := ∏ i : Fin p ⊕ Fin q, ((m i).factorial : ℂ)
  have hne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i)))
  refine ⟨c⁻¹ • Q, evaluateMatrixPair_injective ?_⟩
  funext U
  have hv := congrFun hQ U
  change evalMap (pull Q) U = spec H U at hv
  change evalMap (pull (c⁻¹ • Q)) U = evalMap F U
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, hv]
  change c⁻¹ * matrixPairPolarization a b F (fun s i => U.1 i (a s))
    (fun s => matrixRowCovector U.2 (b s)) = evalMap F U
  rw [matrixPairPolarization_diagonal a b F U.1 U.2 hm hc]
  change c⁻¹ * (evalMap F U * c) = evalMap F U
  rw [mul_comm (evalMap F U) c, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Math Workspace anchor: h-cc4b553aedbaae44

Theorem 11.3. For every pair of complex matrix spaces, the invariant
coordinate polynomials are precisely the polynomial pullbacks along matrix composition. -/
theorem pairing_polynomial_invariant_iff_exists_pullback
    (F : PairingPolynomial ℂ p n q) :
    F ∈ pairing_polynomial_invariants ℂ p n q ↔
      ∃ Q, pairing_polynomial_pullback ℂ p n q Q = F := by
  classical
  constructor
  · intro hF
    obtain ⟨hs, hcomponents⟩ := pairing_invariant_multihomogeneous_decomposition hF
    let H (m : (Fin p ⊕ Fin q) → ℕ) := weightedHomogeneousComponent pairing_input_weight m F
    have hterm (m) : ∃ Q, pairing_polynomial_pullback ℂ p n q Q = H m :=
      multihomogeneous_invariant_in_pullback (hcomponents m).1 (hcomponents m).2.1
    choose Q hQ using hterm
    have hf := weightedHomogeneousComponent_finsupp (w := pairing_input_weight) F
    change finsum H = F at hs
    rw [finsum_eq_sum _ hf] at hs
    refine ⟨∑ m ∈ hf.toFinset, Q m, ?_⟩
    simpa only [map_sum, hQ] using hs
  · rintro ⟨Q, rfl⟩
    exact pairing_pullback_mem_polynomial_invariants Q

end Generation

end MathLibrary.InvariantTheory
