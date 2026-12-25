import MathLibrary.LinearAlgebra.CyclicCompanion
import MathLibrary.LinearAlgebra.RationalCanonicalForm
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

namespace MathLibrary.LinearAlgebra

open Module Polynomial UniqueFactorizationMonoid

private theorem two_factor_prefix_exhaustion (as : List (ℕ × ℕ))
    (hchain : as.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2))
    (hpositive : ∀ a ∈ as, 0 < a.1 + a.2)
    (hf : (as.map Prod.fst).sum = 2) (hg : (as.map Prod.snd).sum = 1) :
    as = [(2, 1)] ∨ as = [(1, 0), (1, 1)] := by
  cases as with
  | nil => simp at hf
  | cons a tail =>
    cases tail with
    | nil =>
      left
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf hg
      rw [show a = (2, 1) from Prod.ext hf hg]
    | cons b rest =>
      have ha := hpositive a (by simp)
      have hb := hpositive b (by simp)
      have hab := (List.pairwise_cons.mp hchain).1 b (by simp)
      cases rest with
      | nil =>
        right
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf hg
        have ha' : a = (1, 0) := Prod.ext (by omega) (by omega)
        have hb' : b = (1, 1) := Prod.ext (by omega) (by omega)
        rw [ha', hb']
      | cons c rest =>
        have hc := hpositive c (by simp)
        have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hchain).2).1 c (by simp)
        simp only [List.map_cons, List.sum_cons] at hf hg
        omega

private theorem two_factor_exponent_exhaustion (as : List (ℕ × ℕ))
    (hchain : as.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2))
    (hpositive : ∀ a ∈ as, 0 < a.1 + a.2)
    (hf : (as.map Prod.fst).sum = 5) (hg : (as.map Prod.snd).sum = 3)
    (hlast : as.getLast? = some (3, 2)) :
    as = [(2, 1), (3, 2)] ∨ as = [(1, 0), (1, 1), (3, 2)] := by
  have htail : as.dropLast ++ [(3, 2)] = as :=
    List.dropLast_append_getLast? (3, 2) (by simp [hlast])
  rw [← htail] at hchain hpositive hf hg ⊢
  have hp : as.dropLast.Pairwise (fun a b : ℕ × ℕ ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2) :=
    List.pairwise_append.mp hchain |>.1
  have hpos (a : ℕ × ℕ) (ha : a ∈ as.dropLast) : 0 < a.1 + a.2 :=
    hpositive a (List.mem_append_left _ ha)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hf hg
  rcases two_factor_prefix_exhaustion as.dropLast hp hpos (by omega) (by omega) with h | h
  · left
    rw [h]
    rfl
  · right
    rw [h]
    rfl

noncomputable section

variable {K : Type*} [Field K]

private theorem list_prod_monic (fs : List K[X]) (h : ∀ f ∈ fs, f.Monic) : fs.prod.Monic := by
  induction fs with
  | nil => exact monic_one
  | cons f fs ih =>
    rw [List.prod_cons]
    exact (h f (by simp)).mul (ih fun g hg ↦ h g (by simp [hg]))

private theorem monic_mem_dvd_prod (fs : List K[X]) {f : K[X]} (hf : f ∈ fs) :
    f ∣ fs.prod := by
  induction fs with
  | nil => simp at hf
  | cons g fs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hf with rfl | hk
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hk) _

private theorem count_normalized_factors_prod [DecidableEq K] (p : K[X]) (fs : List K[X])
    (hmonic : ∀ f ∈ fs, f.Monic) :
    (normalizedFactors fs.prod).count p =
      (fs.map fun f ↦ (normalizedFactors f).count p).sum := by
  classical
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have htail : ∀ g ∈ fs, g.Monic := fun g hg ↦ hmonic g (by simp [hg])
    rw [List.prod_cons, normalizedFactors_mul (hmonic f (by simp)).ne_zero
      (list_prod_monic fs htail).ne_zero, Multiset.count_add, ih htail]
    rfl

private theorem normalized_factors_two_powers [DecidableEq K] (p q : K[X]) (hp : p.Monic)
    (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q) (a b : ℕ) :
    normalizedFactors (p ^ a * q ^ b) = Multiset.replicate a p + Multiset.replicate b q := by
  rw [normalizedFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    ip.normalizedFactors_pow, iq.normalizedFactors_pow, hp.normalize_eq_self,
    hq.normalize_eq_self]

private theorem monic_divisor_two_power_form [DecidableEq K] (p q f : K[X])
    (hp : p.Monic) (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q)
    (hpq : p ≠ q) (hf : f.Monic) (hd : f ∣ p ^ 5 * q ^ 3) :
    f = p ^ (normalizedFactors f).count p * q ^ (normalizedFactors f).count q := by
  classical
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hf.ne_zero
    (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))).mp hd
  rw [normalized_factors_two_powers p q hp hq ip iq] at hle
  have hsupport (x : K[X]) (hx : x ∈ normalizedFactors f) : x = p ∨ x = q := by
    rcases Multiset.mem_add.mp (Multiset.mem_of_le hle hx) with h | h
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  have hfactors : normalizedFactors f = Multiset.replicate ((normalizedFactors f).count p) p +
      Multiset.replicate ((normalizedFactors f).count q) q := by
    apply Multiset.ext.mpr
    intro x
    by_cases hxp : x = p
    · subst x
      rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate,
        if_neg hpq.symm, add_zero]
    by_cases hxq : x = q
    · subst x
      rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate,
        if_neg hpq, zero_add]
    have hz : (normalizedFactors f).count x = 0 :=
      Multiset.count_eq_zero.mpr (fun hx ↦ (hsupport x hx).elim hxp hxq)
    simpa only [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hxp),
      if_neg (Ne.symm hxq), zero_add] using hz
  calc
    f = (normalizedFactors f).prod := by rw [prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]
    _ = _ := by
      simpa only [Multiset.prod_add, Multiset.prod_replicate] using congrArg Multiset.prod hfactors

/-- The only nonunit invariant factor lists compatible with the stated
characteristic and minimal polynomials, over an arbitrary field. -/
theorem prime_power_invariant_factor_lists
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q)
    (hpq : p ≠ q) (fs : List K[X]) (hmonic : ∀ f ∈ fs, f.Monic)
    (hnonunit : ∀ f ∈ fs, f ≠ 1) (hchain : fs.Pairwise (· ∣ ·))
    (hchar : fs.prod = p ^ 5 * q ^ 3) (hmin : fs.getLast? = some (p ^ 3 * q ^ 2)) :
    fs = [p ^ 2 * q, p ^ 3 * q ^ 2] ∨ fs = [p, p * q, p ^ 3 * q ^ 2] := by
  classical
  let profile (f : K[X]) := ((normalizedFactors f).count p, (normalizedFactors f).count q)
  let polynomial (a : ℕ × ℕ) := p ^ a.1 * q ^ a.2
  let as := fs.map profile
  have hform (f : K[X]) (hf : f ∈ fs) : f = polynomial (profile f) :=
    monic_divisor_two_power_form p q f hp hq ip iq hpq (hmonic f hf)
      (hchar ▸ monic_mem_dvd_prod fs hf)
  have hordered : as.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {f g} hf hg hd ↦ ?_) hchain
    have leFactors := (dvd_iff_normalizedFactors_le_normalizedFactors
      (hmonic f hf).ne_zero (hmonic g hg).ne_zero).mp hd
    exact ⟨Multiset.count_le_of_le p leFactors, Multiset.count_le_of_le q leFactors⟩
  have hpos (a : ℕ × ℕ) (ha : a ∈ as) : 0 < a.1 + a.2 := by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    by_contra hn
    have h1 : (profile f).1 = 0 := by omega
    have h2 : (profile f).2 = 0 := by omega
    exact hnonunit f hf ((hform f hf).trans (by simp [polynomial, h1, h2]))
  have hpSum : (as.map Prod.fst).sum = 5 := by
    dsimp [as, profile]
    rw [List.map_map]
    change (List.map (fun f ↦ (normalizedFactors f).count p) fs).sum = 5
    rw [← count_normalized_factors_prod p fs hmonic, hchar,
      normalized_factors_two_powers p q hp hq ip iq]
    simp [hpq]
  have hqSum : (as.map Prod.snd).sum = 3 := by
    dsimp [as, profile]
    rw [List.map_map]
    change (List.map (fun f ↦ (normalizedFactors f).count q) fs).sum = 3
    rw [← count_normalized_factors_prod q fs hmonic, hchar,
      normalized_factors_two_powers p q hp hq ip iq]
    simp [hpq, hpq.symm]
  have hlast : as.getLast? = some (3, 2) := by
    change (fs.map profile).getLast? = some (3, 2)
    rw [List.getLast?_map, hmin]
    simp [profile, normalized_factors_two_powers p q hp hq ip iq, hpq, hpq.symm]
  have reconstruct : as.map polynomial = fs := by
    rw [List.map_map]
    exact (List.map_congr_left (fun f hf ↦ (hform f hf).symm)).trans (List.map_id _)
  rcases two_factor_exponent_exhaustion as hordered hpos hpSum hqSum hlast with h | h
  · left
    rw [← reconstruct, h]
    simp [polynomial]
  · right
    rw [← reconstruct, h]
    simp [polynomial]

/-- Retain the entries other than one in a monic Smith list, in order. -/
private noncomputable def nonunit_invariant_factors (fs : List K[X]) : List K[X] := by
  classical
  exact fs.filter (fun f ↦ !(decide (f = 1)))

private theorem nonunit_invariant_factors_prod (fs : List K[X]) :
    (nonunit_invariant_factors fs).prod = fs.prod := by
  classical
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : f = 1
    · simp [nonunit_invariant_factors, h] at ih ⊢
      exact ih
    · simp [nonunit_invariant_factors, h] at ih ⊢
      rw [ih]
      exact Or.inl rfl

/-- Converting a divisibility-ordered family to its nonunit list preserves
exactly the two possible lists, including padded unit entries. -/
private theorem prime_power_indexed_invariant_factors
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q)
    (hpq : p ≠ q) {n : ℕ} (f : Fin (n + 1) → K[X]) (hmonic : ∀ i, (f i).Monic)
    (hdiv : ∀ ⦃i j⦄, i ≤ j → f i ∣ f j) (hprod : (∏ i, f i) = p ^ 5 * q ^ 3)
    (hlast : f (Fin.last n) = p ^ 3 * q ^ 2) :
    nonunit_invariant_factors (List.ofFn f) = [p ^ 2 * q, p ^ 3 * q ^ 2] ∨
      nonunit_invariant_factors (List.ofFn f) = [p, p * q, p ^ 3 * q ^ 2] := by
  classical
  have hlast_ne : p ^ 3 * q ^ 2 ≠ 1 := by
    intro h
    have hd : p ∣ p ^ 3 * q ^ 2 := ⟨p ^ 2 * q ^ 2, by ring⟩
    rw [h] at hd
    exact ip.not_isUnit (isUnit_iff_dvd_one.mpr hd)
  have hs (g : K[X]) (hg : g ∈ nonunit_invariant_factors (List.ofFn f)) :
      g ∈ List.ofFn f ∧ g ≠ 1 := by
    simpa [nonunit_invariant_factors] using hg
  have hm (g : K[X]) (hg : g ∈ nonunit_invariant_factors (List.ofFn f)) : g.Monic := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hs g hg).1
    exact hmonic i
  have hd : (nonunit_invariant_factors (List.ofFn f)).Pairwise (· ∣ ·) := by
    have hpair : (List.ofFn f).Pairwise (· ∣ ·) :=
      List.pairwise_ofFn.mpr (fun {_ _} hij ↦ hdiv hij.le)
    exact hpair.filter _
  have hproducts : (nonunit_invariant_factors (List.ofFn f)).prod = p ^ 5 * q ^ 3 := by
    rw [nonunit_invariant_factors_prod, List.prod_ofFn, hprod]
  have hends : (nonunit_invariant_factors (List.ofFn f)).getLast? = some (p ^ 3 * q ^ 2) := by
    rw [List.ofFn_succ_last, hlast]
    simp [nonunit_invariant_factors, hlast_ne, List.filter_append]
  exact prime_power_invariant_factor_lists p q hp hq ip iq hpq _ hm
    (fun g hg ↦ (hs g hg).2) hd hproducts hends

private theorem aeval_prodMap_eq_zero_iff
    {E G : Type*} [AddCommGroup E] [AddCommGroup G] [Module K E] [Module K G]
    (T : Module.End K E) (U : Module.End K G) (f : K[X]) :
    aeval (T.prodMap U) f = 0 ↔ aeval T f = 0 ∧ aeval U f = 0 := by
  have h : aeval (T.prodMap U) f = (aeval T f).prodMap (aeval U f) := by
    let φ := LinearMap.prodMapAlgHom K E G
    change aeval (φ (T, U)) f = φ (aeval T f, aeval U f)
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_prod_apply]
  rw [h]
  constructor
  · intro hzero
    constructor
    · ext x
      exact congrArg Prod.fst (LinearMap.congr_fun hzero (x, (0 : G)))
    · ext y
      exact congrArg Prod.snd (LinearMap.congr_fun hzero ((0 : E), y))
  · rintro ⟨hT, hU⟩
    rw [hT, hU, LinearMap.prodMap_zero]

private theorem minpoly_prodMap_of_dvd
    {E G : Type*} [AddCommGroup E] [AddCommGroup G] [Module K E] [Module K G]
    [FiniteDimensional K E] [FiniteDimensional K G]
    (T : Module.End K E) (U : Module.End K G) (hd : minpoly K T ∣ minpoly K U) :
    minpoly K (T.prodMap U) = minpoly K U := by
  classical
  have hi : IsIntegral K U := LinearMap.isIntegral U
  have hz : aeval (T.prodMap U) (minpoly K U) = 0 := by
    apply (aeval_prodMap_eq_zero_iff T U _).mpr
    refine ⟨?_, minpoly.aeval K U⟩
    obtain ⟨r, hr⟩ := hd
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  have h1 := minpoly.dvd K (T.prodMap U) hz
  have h2 := minpoly.dvd K U
    ((aeval_prodMap_eq_zero_iff T U _).mp (minpoly.aeval K (T.prodMap U))).2
  exact dvd_antisymm_of_normalize_eq
    (minpoly.monic ⟨minpoly K U, minpoly.monic hi, hz⟩).normalize_eq_self
    (minpoly.monic hi).normalize_eq_self h1 h2

private theorem fromBlocks_minpoly_of_dvd
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) (hd : minpoly K A ∣ minpoly K B) :
    minpoly K (Matrix.fromBlocks A 0 0 B) = minpoly K B := by
  let a := Matrix.toLinAlgEquiv' A
  let b := Matrix.toLinAlgEquiv' B
  let ba := Pi.basisFun K m
  let bb := Pi.basisFun K n
  let c := ba.prod bb
  have hA : minpoly K a = minpoly K A :=
    minpoly.algHom_eq Matrix.toLinAlgEquiv'.toAlgHom Matrix.toLinAlgEquiv'.injective A
  have hB : minpoly K b = minpoly K B :=
    minpoly.algHom_eq Matrix.toLinAlgEquiv'.toAlgHom Matrix.toLinAlgEquiv'.injective B
  have hm : LinearMap.toMatrix c c (a.prodMap b) = Matrix.fromBlocks A 0 0 B := by
    change LinearMap.toMatrix (ba.prod bb) (ba.prod bb) (a.prodMap b) = _
    rw [LinearMap.toMatrix_prodMap, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_eq_toMatrix']
    change Matrix.fromBlocks (LinearMap.toMatrix' A.toLin') 0 0 (LinearMap.toMatrix' B.toLin') = _
    simp
  rw [← hm]
  change minpoly K ((LinearMap.toMatrixAlgEquiv c) (a.prodMap b)) = _
  calc
    _ = minpoly K (a.prodMap b) :=
      minpoly.algHom_eq (LinearMap.toMatrixAlgEquiv c).toAlgHom (LinearMap.toMatrixAlgEquiv c).injective _
    _ = minpoly K b := minpoly_prodMap_of_dvd a b (by simpa [hA, hB] using hd)
    _ = _ := hB

/-- Both lists from the exhaustion occur as actual diagonal sums of their
companion matrices. These matrices have the prescribed characteristic and least
annihilating monic polynomials. -/
theorem prime_power_invariant_factor_realizations
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) :
    let A := Matrix.fromBlocks (CyclicCompanion.companionMatrix (p ^ 2 * q)) 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))
    let D := Matrix.fromBlocks (CyclicCompanion.companionMatrix p) 0 0
      (CyclicCompanion.companionMatrix (p * q))
    let B := Matrix.fromBlocks D 0 0 (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))
    A.charpoly = p ^ 5 * q ^ 3 ∧ minpoly K A = p ^ 3 * q ^ 2 ∧
      B.charpoly = p ^ 5 * q ^ 3 ∧ minpoly K B = p ^ 3 * q ^ 2 ∧
      (p ^ 2 * q ∣ p ^ 3 * q ^ 2) ∧ (p ∣ p * q) ∧ (p * q ∣ p ^ 3 * q ^ 2) := by
  intro A D B
  have hm₁ : (p ^ 2 * q).Monic := (hp.pow 2).mul hq
  have hm₂ : (p * q).Monic := hp.mul hq
  have hm₃ : (p ^ 3 * q ^ 2).Monic := (hp.pow 3).mul (hq.pow 2)
  have hd₁ : p ^ 2 * q ∣ p ^ 3 * q ^ 2 := ⟨p * q, by ring⟩
  have hd₂ : p * q ∣ p ^ 3 * q ^ 2 := ⟨p ^ 2 * q, by ring⟩
  have hD : minpoly K D = p * q := by
    change minpoly K (Matrix.fromBlocks (CyclicCompanion.companionMatrix p) 0 0
      (CyclicCompanion.companionMatrix (p * q))) = p * q
    rw [fromBlocks_minpoly_of_dvd, CyclicCompanion.companionMatrix_minpoly _ hm₂]
    rw [CyclicCompanion.companionMatrix_minpoly _ hp, CyclicCompanion.companionMatrix_minpoly _ hm₂]
    exact dvd_mul_right _ _
  refine ⟨?_, ?_, ?_, ?_, hd₁, dvd_mul_right _ _, hd₂⟩
  · change (Matrix.fromBlocks (CyclicCompanion.companionMatrix (p ^ 2 * q)) 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))).charpoly = _
    rw [Matrix.charpoly_fromBlocks_zero₁₂, CyclicCompanion.companionMatrix_charpoly _ hm₁,
      CyclicCompanion.companionMatrix_charpoly _ hm₃]
    ring
  · change minpoly K (Matrix.fromBlocks (CyclicCompanion.companionMatrix (p ^ 2 * q)) 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))) = _
    rw [fromBlocks_minpoly_of_dvd, CyclicCompanion.companionMatrix_minpoly _ hm₃]
    simpa [CyclicCompanion.companionMatrix_minpoly _ hm₁,
      CyclicCompanion.companionMatrix_minpoly _ hm₃] using hd₁
  · change (Matrix.fromBlocks (Matrix.fromBlocks (CyclicCompanion.companionMatrix p) 0 0
      (CyclicCompanion.companionMatrix (p * q))) 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))).charpoly = _
    rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
      CyclicCompanion.companionMatrix_charpoly _ hp, CyclicCompanion.companionMatrix_charpoly _ hm₂,
      CyclicCompanion.companionMatrix_charpoly _ hm₃]
    ring
  · change minpoly K (Matrix.fromBlocks D 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))) = _
    rw [fromBlocks_minpoly_of_dvd, CyclicCompanion.companionMatrix_minpoly _ hm₃]
    simpa [hD, CyclicCompanion.companionMatrix_minpoly _ hm₃] using hd₂

/-- Exercise 14.5 for an actual Smith form of the characteristic matrix.
The two possible ordered nonunit lists are independent of the reductions. -/
theorem smith_nonunit_factors_of_charpoly_and_minpoly
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q)
    (hpq : p ≠ q) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (S : RationalCanonicalForm.SmithForm A.charmatrix)
    (hchar : A.charpoly = p ^ 5 * q ^ 3) (hmin : minpoly K A = p ^ 3 * q ^ 2) :
    S.nonunitFactors = [p ^ 2 * q, p ^ 3 * q ^ 2] ∨
      S.nonunitFactors = [p, p * q, p ^ 3 * q ^ 2] := by
  classical
  cases n with
  | zero =>
    have hdiv : p ∣ p ^ 5 * q ^ 3 := ⟨p ^ 4 * q ^ 3, by ring⟩
    rw [← hchar, Matrix.charpoly_isEmpty] at hdiv
    exact (ip.not_isUnit (isUnit_iff_dvd_one.mpr hdiv)).elim
  | succ n =>
    have hbridge : minpoly K A.mulVecLin = minpoly K A :=
      minpoly.algHom_eq Matrix.toLinAlgEquiv'.toAlgHom Matrix.toLinAlgEquiv'.injective A
    exact prime_power_indexed_invariant_factors p q hp hq ip iq hpq S.factors S.monic
      (fun {_ _} h ↦ S.divides _ _ h) (S.charpoly_eq_product.symm.trans hchar)
      (S.minpoly_eq_last.symm.trans (hbridge.trans hmin))

private theorem kernel_finrank_conj
    {E G : Type*} [AddCommGroup E] [AddCommGroup G] [Module K E] [Module K G]
    (e : E ≃ₗ[K] G) (T : Module.End K E) :
    finrank K (e.conj T).ker = finrank K T.ker := by
  have hmap : T.ker.map e.toLinearMap = (e.conj T).ker := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Submodule.mem_map]
    change (∃ z ∈ T.ker, e z = e y) ↔ e (T (e.symm (e y))) = 0
    rw [e.symm_apply_apply, e.map_eq_zero_iff]
    constructor
    · rintro ⟨z, hz, he⟩
      exact LinearMap.mem_ker.mp (e.injective he ▸ hz)
    · intro h
      exact ⟨y, LinearMap.mem_ker.mpr h, rfl⟩
  exact (e.ofSubmodules T.ker (e.conj T).ker hmap).finrank_eq.symm

private theorem kernel_finrank_prodMap
    {E G : Type*} [AddCommGroup E] [AddCommGroup G] [Module K E] [Module K G]
    [FiniteDimensional K E] [FiniteDimensional K G]
    (T : Module.End K E) (U : Module.End K G) :
    finrank K (T.prodMap U).ker = finrank K T.ker + finrank K U.ker := by
  rw [LinearMap.ker_prodMap]
  let e : ↥(T.ker.prod U.ker) ≃ₗ[K] (T.ker × U.ker) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x ↦ ⟨(x.1, x.2), ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private theorem fromBlocks_aeval_kernel_finrank
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) (f : K[X]) :
    finrank K (aeval (Matrix.fromBlocks A 0 0 B).toLin' f).ker =
      finrank K (aeval A.toLin' f).ker + finrank K (aeval B.toLin' f).ker := by
  let ba := Pi.basisFun K m
  let bb := Pi.basisFun K n
  let e := (ba.prod bb).equivFun
  have hconj : (Matrix.fromBlocks A 0 0 B).toLin' = e.conj (A.toLin'.prodMap B.toLin') := by
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_toLin']
    have hm := LinearMap.toMatrix_prodMap ba bb A.toLin' B.toLin'
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin'] at hm
    exact hm.symm
  have heval : aeval (e.conj (A.toLin'.prodMap B.toLin')) f =
      e.conj (aeval (A.toLin'.prodMap B.toLin') f) :=
    Polynomial.aeval_algHom_apply (e.conjAlgEquiv K) _ _
  have hp : aeval (A.toLin'.prodMap B.toLin') f =
      (aeval A.toLin' f).prodMap (aeval B.toLin' f) := by
    let φ := LinearMap.prodMapAlgHom K (m → K) (n → K)
    change aeval (φ (A.toLin', B.toLin')) f = φ (aeval A.toLin' f, aeval B.toLin' f)
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_prod_apply]
  rw [hconj, heval, kernel_finrank_conj, hp, kernel_finrank_prodMap]

private theorem companion_finrank_ker_aeval_of_dvd (f p : K[X]) (hf : f.Monic) (hp : p.Monic)
    (hpf : p ∣ f) :
    finrank K (aeval (CyclicCompanion.companionMatrix f).toLin' p).ker = p.natDegree := by
  classical
  let b : Basis (Fin f.natDegree) K (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  let e := b.equivFun
  let L := Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)
  let H := Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f p)
  let P := aeval (CyclicCompanion.companionMatrix f).toLin' p
  have hP : P = (e.conjAlgEquiv K) H := by
    unfold P
    rw [CyclicCompanion.companionMatrix_eq_toMatrix f hf]
    change aeval (Matrix.toLin' (LinearMap.toMatrix' (e.conj L))) p = _
    rw [Matrix.toLin'_toMatrix']
    change aeval ((e.conjAlgEquiv K) L) p = _
    rw [aeval_algHom_apply]
    congr 1
    change aeval (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)) p = H
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
  have hd : EuclideanDomain.gcd f p ≠ 0 := fun hz =>
    hf.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left f p))
  change finrank K P.ker = p.natDegree
  calc
    _ = finrank K H.ker := by rw [hP]; exact kernel_finrank_conj e H
    _ = (EuclideanDomain.gcd f p).natDegree :=
      RationalCanonicalForm.finrank_ker_adjoinRoot_mul f p hf.ne_zero
    _ = p.natDegree :=
      le_antisymm (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f p) hp.ne_zero)
        (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hpf dvd_rfl) hd)


/-- The two block realizations have different dimensions of the kernel of p.
This distinguishes the matrices even though their characteristic and minimal
polynomials agree. -/
theorem prime_power_realizations_kernel_dimensions
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) :
    let A := Matrix.fromBlocks (CyclicCompanion.companionMatrix (p ^ 2 * q)) 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))
    let D := Matrix.fromBlocks (CyclicCompanion.companionMatrix p) 0 0
      (CyclicCompanion.companionMatrix (p * q))
    let B := Matrix.fromBlocks D 0 0 (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))
    finrank K (aeval A.toLin' p).ker = 2 * p.natDegree ∧
      finrank K (aeval B.toLin' p).ker = 3 * p.natDegree := by
  intro A D B
  have h1 := companion_finrank_ker_aeval_of_dvd (p ^ 2 * q) p ((hp.pow 2).mul hq) hp
    (show p ∣ p ^ 2 * q from ⟨p * q, by ring⟩)
  have h2 := companion_finrank_ker_aeval_of_dvd (p * q) p (hp.mul hq) hp (dvd_mul_right _ _)
  have h3 := companion_finrank_ker_aeval_of_dvd (p ^ 3 * q ^ 2) p
    ((hp.pow 3).mul (hq.pow 2)) hp (show p ∣ p ^ 3 * q ^ 2 from ⟨p ^ 2 * q ^ 2, by ring⟩)
  have h0 := companion_finrank_ker_aeval_of_dvd p p hp hp dvd_rfl
  constructor
  · change finrank K (aeval (Matrix.fromBlocks
      (CyclicCompanion.companionMatrix (p ^ 2 * q)) 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))).toLin' p).ker = _
    rw [fromBlocks_aeval_kernel_finrank, h1, h3]
    omega
  · change finrank K (aeval (Matrix.fromBlocks (Matrix.fromBlocks
      (CyclicCompanion.companionMatrix p) 0 0 (CyclicCompanion.companionMatrix (p * q)))
      0 0 (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))).toLin' p).ker = _
    rw [fromBlocks_aeval_kernel_finrank, fromBlocks_aeval_kernel_finrank, h0, h2, h3]
    omega

private theorem nonunit_list_length_eq_sum (fs : List K[X]) [DecidableEq K] :
    (nonunit_invariant_factors fs).length = (fs.map fun f ↦ if f = 1 then 0 else 1).sum := by
  classical
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : f = 1
    · simpa [nonunit_invariant_factors, h] using ih
    · simp [nonunit_invariant_factors, h] at ih ⊢
      omega

/-- For the two candidate lists, the size of the nonunit list is measured
by the actual kernel dimension divided by the degree of the first prime. -/
theorem prime_power_kernel_finrank_eq_length_nonunit_factors
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q)
    (hpq : p ≠ q) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (S : RationalCanonicalForm.SmithForm A.charmatrix)
    (hchar : A.charpoly = p ^ 5 * q ^ 3) (hmin : minpoly K A = p ^ 3 * q ^ 2) :
    finrank K (aeval A.toLin' p).ker =
      p.natDegree * S.nonunitFactors.length := by
  classical
  let a (i : Fin n) := (normalizedFactors (S.factors i)).count p
  let b (i : Fin n) := (normalizedFactors (S.factors i)).count q
  have hproducts : (∏ i, S.factors i) = p ^ 5 * q ^ 3 :=
    S.charpoly_eq_product.symm.trans hchar
  have hf (i : Fin n) : S.factors i = p ^ a i * q ^ b i :=
    monic_divisor_two_power_form p q (S.factors i) hp hq ip iq hpq (S.monic i)
      (hproducts ▸ Finset.dvd_prod_of_mem S.factors (Finset.mem_univ i))
  have hc : IsCoprime p q := ip.coprime_iff_not_dvd.mpr fun h ↦
    hpq (eq_of_monic_of_associated hp hq (ip.associated_of_dvd iq h))
  have hk := S.primary_finrank_ker p hp.ne_zero a (fun i ↦ q ^ b i) hf
    (fun i ↦ pow_ne_zero _ hq.ne_zero) (fun i ↦ hc.pow_right) 1
  have hLists := smith_nonunit_factors_of_charpoly_and_minpoly p q hp hq ip iq hpq A S hchar hmin
  have all_dvd (g : K[X]) (hg : g ∈ S.nonunitFactors) : p ∣ g := by
    rcases hLists with h | h
    · rw [h] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨p * q, by ring⟩
      · exact ⟨p ^ 2 * q ^ 2, by ring⟩
    · rw [h] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact dvd_rfl
      · exact dvd_mul_right _ _
      · exact ⟨p ^ 2 * q ^ 2, by ring⟩
  have indicator (i : Fin n) : min 1 (a i) = if S.factors i = 1 then 0 else 1 := by
    by_cases hi : S.factors i = 1
    · simp [a, hi]
    · have hiMem : S.factors i ∈ S.nonunitFactors := by
        simp [RationalCanonicalForm.SmithForm.nonunitFactors, hi, List.mem_ofFn]
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hp.ne_zero (S.monic i).ne_zero).mp
        (all_dvd _ hiMem)
      have hcount := Multiset.count_le_of_le p hle
      rw [normalizedFactors_irreducible ip, hp.normalize_eq_self] at hcount
      have hone : Multiset.count p ({p} : Multiset K[X]) = 1 := by simp
      rw [hone] at hcount
      change 1 ≤ a i at hcount
      simp [hi, min_eq_left hcount]
  have hsum : (∑ i, min 1 (a i)) = (nonunit_invariant_factors (List.ofFn S.factors)).length := by
    simp_rw [indicator]
    rw [nonunit_list_length_eq_sum, List.map_ofFn, List.sum_ofFn]
    rfl
  simpa [hsum] using hk

private theorem reindex_aeval_kernel_finrank
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι K) (p : K[X]) :
    finrank K (aeval (Matrix.reindex e e A).toLin' p).ker =
      finrank K (aeval A.toLin' p).ker := by
  let E := LinearEquiv.funCongrLeft K K e.symm
  have hconj : (Matrix.reindex e e A).toLin' = E.conj A.toLin' :=
    Matrix.toLin'_reindex e e A
  rw [hconj]
  change finrank K (aeval ((E.conjAlgEquiv K) A.toLin') p).ker = _
  rw [Polynomial.aeval_algHom_apply]
  exact kernel_finrank_conj E (aeval A.toLin' p)

private theorem reindexed_nonunit_factor_length
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q)
    (hpq : p ≠ q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hchar : A.charpoly = p ^ 5 * q ^ 3)
    (hmin : minpoly K A = p ^ 3 * q ^ 2) (k : ℕ)
    (hk : finrank K (aeval A.toLin' p).ker = k * p.natDegree)
    (S : RationalCanonicalForm.SmithForm
      (Matrix.reindex (Fintype.equivFin ι) (Fintype.equivFin ι) A).charmatrix) :
    S.nonunitFactors.length = k := by
  let e := Fintype.equivFin ι
  let C := Matrix.reindex e e A
  have hCchar : C.charpoly = p ^ 5 * q ^ 3 := (Matrix.charpoly_reindex e A).trans hchar
  have hCmin : minpoly K C = p ^ 3 * q ^ 2 :=
    (minpoly.algEquiv_eq (Matrix.reindexAlgEquiv K K e) A).trans hmin
  have hlen := prime_power_kernel_finrank_eq_length_nonunit_factors
    p q hp hq ip iq hpq C S hCchar hCmin
  have hrank := (reindex_aeval_kernel_finrank e A p).trans hk
  exact Nat.eq_of_mul_eq_mul_left ip.natDegree_pos
    (hlen.symm.trans (hrank.trans (Nat.mul_comm k p.natDegree)))

/-- The actual Smith lists of the two companion-block realizations are the
two distinct lists in the answer. Reindexing puts each block matrix over a
finite ordinal without changing either polynomial or the kernel dimension. -/
theorem prime_power_realizations_exact_smith_lists
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) (ip : Irreducible p) (iq : Irreducible q)
    (hpq : p ≠ q) :
    let A := Matrix.fromBlocks (CyclicCompanion.companionMatrix (p ^ 2 * q)) 0 0
      (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))
    let D := Matrix.fromBlocks (CyclicCompanion.companionMatrix p) 0 0
      (CyclicCompanion.companionMatrix (p * q))
    let B := Matrix.fromBlocks D 0 0 (CyclicCompanion.companionMatrix (p ^ 3 * q ^ 2))
    let A' := Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) A
    let B' := Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) B
    (∃ S : RationalCanonicalForm.SmithForm A'.charmatrix,
      S.nonunitFactors = [p ^ 2 * q, p ^ 3 * q ^ 2]) ∧
      ∃ S : RationalCanonicalForm.SmithForm B'.charmatrix,
        S.nonunitFactors = [p, p * q, p ^ 3 * q ^ 2] := by
  intro A D B A' B'
  obtain ⟨hAchar, hAmin, hBchar, hBmin, _⟩ := prime_power_invariant_factor_realizations p q hp hq
  obtain ⟨hAk, hBk⟩ := prime_power_realizations_kernel_dimensions p q hp hq
  constructor
  · obtain ⟨S⟩ := RationalCanonicalForm.exists_characteristic_smith_form A'
    refine ⟨S, ?_⟩
    have hlen := reindexed_nonunit_factor_length p q hp hq ip iq hpq A hAchar hAmin 2 hAk S
    have ha : A'.charpoly = p ^ 5 * q ^ 3 :=
      (Matrix.charpoly_reindex (Fintype.equivFin _) A).trans hAchar
    have hm : minpoly K A' = p ^ 3 * q ^ 2 :=
      (minpoly.algEquiv_eq (Matrix.reindexAlgEquiv K K (Fintype.equivFin _)) A).trans hAmin
    rcases smith_nonunit_factors_of_charpoly_and_minpoly p q hp hq ip iq hpq A' S ha hm with h | h
    · exact h
    · rw [h] at hlen
      simp at hlen
  · obtain ⟨S⟩ := RationalCanonicalForm.exists_characteristic_smith_form B'
    refine ⟨S, ?_⟩
    have hlen := reindexed_nonunit_factor_length p q hp hq ip iq hpq B hBchar hBmin 3 hBk S
    have hb : B'.charpoly = p ^ 5 * q ^ 3 :=
      (Matrix.charpoly_reindex (Fintype.equivFin _) B).trans hBchar
    have hm : minpoly K B' = p ^ 3 * q ^ 2 :=
      (minpoly.algEquiv_eq (Matrix.reindexAlgEquiv K K (Fintype.equivFin _)) B).trans hBmin
    rcases smith_nonunit_factors_of_charpoly_and_minpoly p q hp hq ip iq hpq B' S hb hm with h | h
    · rw [h] at hlen
      simp at hlen
    · exact h

end
end MathLibrary.LinearAlgebra
