import MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
import Mathlib.Tactic

/-!
# Equal dimensions, different genuine Yoneda multiplication
Exercise 21.1. The multiplication here is Mathlib's actual Abelian.Ext.comp;
there is no newly postulated multiplication table.
-/
namespace MathLibrary.HomologicalAlgebra.YonedaEqualDimensionNonisomorphic

open CategoryTheory CategoryTheory.Limits
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
open MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
open MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

universe u
variable (k : Type u) [Field k]

abbrev V (m n : ℕ) := scalarObj k m (extObject k m 1 n)

/-- Actual Yoneda product on restricted-scalar Ext groups, retaining degrees. -/
def product (m i j : ℕ) (z : V k m i) (w : V k m j) : V k m (i+j) :=
  (show E k m 1 1 i from z).comp (show E k m 1 1 j from w) rfl

def etaOne (b : ℕ) : V k (1+b) 1 := eta k (1+b) 1 b rfl

def zetaTwo (b : ℕ) : V k (1+b) 2 := zeta k (1+b) 1 b rfl

theorem degree_cases (n : ℕ) :
    n=0 ∨ (∃ j, n=degree 1 j) ∨ (∃ j, n=degree 2 j) := by
  by_cases hz : n=0
  · exact Or.inl hz
  · by_cases ho : n%2=1
    · right; left
      refine ⟨n/2, ?_⟩
      rw [degree_formula]
      omega
    · right; right
      refine ⟨n/2-1, ?_⟩
      rw [degree_formula]
      omega

/-- All actual Ext groups for the length-one block have a one-element basis. -/
theorem basisEveryDegree (b : ℕ) (hb : 1≤b) (n : ℕ) :
    Nonempty (Module.Basis (Fin 1) k (V k (1+b) n)) := by
  rcases degree_cases n with h | ⟨j,h⟩ | ⟨j,h⟩
  · subst n
    exact ⟨zeroBasis k (1+b) 1 (by omega)⟩
  · subst n
    exact ⟨(oddBasis k (1+b) 1 b rfl j).reindex (finCongr (Nat.min_eq_left hb))⟩
  · subst n
    exact ⟨(evenBasis k (1+b) 1 b rfl j).reindex (finCongr (Nat.min_eq_left hb))⟩

theorem dimEveryDegree (b : ℕ) (hb : 1≤b) (n : ℕ) :
    Module.finrank k (V k (1+b) n) = 1 := by
  obtain ⟨B⟩ := basisEveryDegree k b hb n
  simpa using Module.finrank_eq_card_basis B

theorem dimension_pair (n : ℕ) :
    Module.finrank k (V k 2 n) = 1 ∧ Module.finrank k (V k 3 n) = 1 :=
  ⟨dimEveryDegree k 1 (by decide) n, dimEveryDegree k 2 (by decide) n⟩

/-- In the first ring the genuine degree-one class squares to the genuine
degree-two class, unlike a square-zero exterior generator. -/
theorem mTwo_square : product k 2 1 1 (etaOne k 1) (etaOne k 1) = zetaTwo k 1 := by
  change (eta k 2 1 1 rfl).comp (eta k 2 1 1 rfl) rfl = zeta k 2 1 1 rfl
  simpa only [Nat.sub_self,Nat.add_zero,pow_zero,one_smul] using eta_square_smul k 2 1 1 rfl

theorem mTwo_square_ne_zero : product k 2 1 1 (etaOne k 1) (etaOne k 1) ≠ 0 := by
  rw [mTwo_square]
  exact zeta_ne_zero k 2 1 1 rfl (by decide) (by decide)

theorem mThree_square : product k 3 1 1 (etaOne k 2) (etaOne k 2) = 0 := by
  change (eta k 3 1 2 rfl).comp (eta k 3 1 2 rfl) rfl = 0
  rw [eta_square_smul]
  exact zeta_annihilator k 3 1 2 rfl

/-- The square-zero property in the second ring applies to every degree-one
class, not merely to a chosen representative. -/
theorem mThree_all_square_zero (z : V k 3 1) : product k 3 1 1 z z = 0 := by
  obtain ⟨qv,hqv⟩ := oddCoefficient_surjective k 3 1 2 rfl (show E k 3 1 1 1 from z)
  obtain ⟨r,hr⟩ := (blockIdeal k 3 (min 1 2) : Submodule (Trunc k 3) (Trunc k 3)).mkQ_surjective qv
  have hz : (show E k 3 1 1 1 from z) = r • eta k 3 1 2 rfl := by
    rw [← hqv, ← hr]
    exact oddCoefficient_q k 3 1 2 rfl r
  change (show E k 3 1 1 1 from z).comp (show E k 3 1 1 1 from z) rfl = 0
  rw [hz, Abelian.Ext.smul_comp, Abelian.Ext.comp_smul]
  have h := mThree_square k
  change (eta k 3 1 2 rfl).comp (eta k 3 1 2 rfl) rfl = 0 at h
  rw [h, smul_zero, smul_zero]

/-- There is no degree-preserving multiplicative linear-equivalence family:
already degree (1,1) multiplication makes an isomorphism impossible. -/
theorem noGradeProductEquivalence
    (f : ∀ n : ℕ, V k 2 n ≃ₗ[k] V k 3 n)
    (hmul : ∀ (i j : ℕ) (z : V k 2 i) (w : V k 2 j),
      f (i+j) (product k 2 i j z w) =
        product k 3 i j (f i z) (f j w)) : False := by
  apply mTwo_square_ne_zero k
  apply (f 2).injective
  rw [map_zero]
  exact (hmul 1 1 (etaOne k 1) (etaOne k 1)).trans
    (mThree_all_square_zero k (f 1 (etaOne k 1)))

/-- Directly from the actual degree-one basis, each element of the first
degree-one Ext group is a ground-field scalar multiple of η. -/
theorem mTwo_degreeOne_scalar (z : V k 2 1) :
    ∃ c : k, z = c • etaOne k 1 := by
  let B : Module.Basis (Fin 1) k (V k 2 1) := oddBasis k 2 1 1 rfl 0
  refine ⟨B.repr z 0, ?_⟩
  have h := B.sum_repr z
  rw [Fin.sum_univ_one] at h
  have hB : B 0 = etaOne k 1 := by
    change (oddBasis k 2 1 1 rfl 0 (⟨0,by decide⟩ : Fin (min 1 1)) : E k 2 1 1 1) = eta k 2 1 1 rfl
    rw [oddBasis_repr]
    simp only [pow_zero,one_smul,zetaIterate]
  rw [hB] at h
  exact h.symm

/-- Nonzero scalars cannot turn the square of a nonzero degree-one class in
the first Ext ring into zero. -/
theorem mTwo_nonzero_square (z : V k 2 1) (hz : z ≠ 0) :
    product k 2 1 1 z z ≠ 0 := by
  obtain ⟨c,hc⟩ := mTwo_degreeOne_scalar k z
  have hc0 : c≠0 := by
    intro h
    apply hz
    rw [hc,h,zero_smul]
  rw [hc]
  have hs : product k 2 1 1 (c • etaOne k 1) (c • etaOne k 1) =
      (c*c) • product k 2 1 1 (etaOne k 1) (etaOne k 1) := by
    change ((algebraMap k (Trunc k 2) c) • eta k 2 1 1 rfl).comp
      ((algebraMap k (Trunc k 2) c) • eta k 2 1 1 rfl) rfl =
        (algebraMap k (Trunc k 2) (c*c)) • ((eta k 2 1 1 rfl).comp (eta k 2 1 1 rfl) rfl)
    rw [Abelian.Ext.smul_comp, Abelian.Ext.comp_smul, smul_smul, map_mul]
  rw [hs]
  exact smul_ne_zero (mul_ne_zero hc0 hc0) (mTwo_square_ne_zero k)


/-- The actual successive powers of the degree-one class in the first
Yoneda algebra, beginning with the true degree-zero unit. -/
def etaPower : (n : ℕ) → V k 2 n
  | 0 => Abelian.Ext.mk₀ (𝟙 (M k 2 1))
  | n+1 => product k 2 n 1 (etaPower n) (etaOne k 1)

theorem etaPower_one : etaPower k 1 = etaOne k 1 := by
  change (Abelian.Ext.mk₀ (𝟙 (M k 2 1))).comp (eta k 2 1 1 rfl) rfl = _
  exact Abelian.Ext.mk₀_id_comp _

theorem etaPower_two : etaPower k 2 = zetaTwo k 1 := by
  change product k 2 1 1 (etaPower k 1) (etaOne k 1) = _
  rw [etaPower_one,mTwo_square]

/-- This is the multiplication of the genuine powers, not a definition
of multiplication by adding formal exponents. -/
theorem etaPower_comp (i j n : ℕ) (h : i+j=n) :
    (show E k 2 1 1 i from etaPower k i).comp
      (show E k 2 1 1 j from etaPower k j) h = (show E k 2 1 1 n from etaPower k n) := by
  subst n
  induction j with
  | zero => exact Abelian.Ext.comp_mk₀_id _
  | succ j ih =>
    change (show E k 2 1 1 i from etaPower k i).comp
      ((show E k 2 1 1 j from etaPower k j).comp (eta k 2 1 1 rfl) rfl) rfl =
      (show E k 2 1 1 (i+j) from etaPower k (i+j)).comp (eta k 2 1 1 rfl) rfl
    rw [← Abelian.Ext.comp_assoc _ _ _ rfl rfl rfl, ih]

theorem etaPower_odd (j : ℕ) :
    (show E k 2 1 1 (degree 1 j) from etaPower k (degree 1 j)) =
      zetaIterate k 2 1 1 1 rfl (eta k 2 1 1 rfl) j := by
  induction j with
  | zero => exact etaPower_one k
  | succ j ih =>
    change (show E k 2 1 1 (degree 1 j+2) from etaPower k (degree 1 j+2)) =
      (zeta k 2 1 1 rfl).comp (zetaIterate k 2 1 1 1 rfl (eta k 2 1 1 rfl) j) (by omega)
    have h2 : (show E k 2 1 1 2 from etaPower k 2) = zeta k 2 1 1 rfl := etaPower_two k
    rw [← ih, ← h2]
    exact (etaPower_comp k 2 (degree 1 j) (degree 1 j+2) (by omega)).symm

theorem etaPower_even (j : ℕ) :
    (show E k 2 1 1 (degree 2 j) from etaPower k (degree 2 j)) =
      zetaIterate k 2 1 1 2 rfl (zeta k 2 1 1 rfl) j := by
  induction j with
  | zero => exact etaPower_two k
  | succ j ih =>
    change (show E k 2 1 1 (degree 2 j+2) from etaPower k (degree 2 j+2)) =
      (zeta k 2 1 1 rfl).comp (zetaIterate k 2 1 1 2 rfl (zeta k 2 1 1 rfl) j) (by omega)
    have h2 : (show E k 2 1 1 2 from etaPower k 2) = zeta k 2 1 1 rfl := etaPower_two k
    rw [← ih, ← h2]
    exact (etaPower_comp k 2 (degree 2 j) (degree 2 j+2) (by omega)).symm

/-- Each degree of the first Ext algebra is freely spanned over k by the
corresponding actual η power. -/
theorem etaPowerBasis (n : ℕ) :
    ∃ B : Module.Basis (Fin 1) k (V k 2 n), B 0 = etaPower k n := by
  rcases degree_cases n with h | ⟨j,h⟩ | ⟨j,h⟩
  · subst n
    refine ⟨zeroBasis k 2 1 (by decide), ?_⟩
    change (zeroBasis k 2 1 (by decide) (⟨0,by decide⟩ : Fin 1) : E k 2 1 1 0) =
      Abelian.Ext.mk₀ (𝟙 (M k 2 1))
    rw [zeroBasis_repr]
    simp only [pow_zero,one_smul]
  · subst n
    refine ⟨oddBasis k 2 1 1 rfl j, ?_⟩
    change (oddBasis k 2 1 1 rfl j (⟨0,by decide⟩ : Fin (min 1 1)) : E k 2 1 1 (degree 1 j)) =
      (show E k 2 1 1 (degree 1 j) from etaPower k (degree 1 j))
    rw [oddBasis_repr, etaPower_odd]
    simp only [pow_zero,one_smul]
  · subst n
    refine ⟨evenBasis k 2 1 1 rfl j, ?_⟩
    change (evenBasis k 2 1 1 rfl j (⟨0,by decide⟩ : Fin (min 1 1)) : E k 2 1 1 (degree 2 j)) =
      (show E k 2 1 1 (degree 2 j) from etaPower k (degree 2 j))
    rw [evenBasis_repr, etaPower_even]
    simp only [pow_zero,one_smul]

theorem etaPower_ne_zero (n : ℕ) : etaPower k n ≠ 0 := by
  obtain ⟨B,hB⟩ := etaPowerBasis k n
  rw [← hB]
  exact B.ne_zero 0


/-- In the second ring the explicit even and odd degree bases are the
genuine ζ powers and ζ powers applied to η. -/
def mThreeOdd (j : ℕ) : V k 3 (degree 1 j) :=
  zetaIterate k 3 1 2 1 rfl (eta k 3 1 2 rfl) j

def mThreeEven (j : ℕ) : V k 3 (degree 2 j) :=
  zetaIterate k 3 1 2 2 rfl (zeta k 3 1 2 rfl) j

theorem mThreeZeroBasis :
    ∃ B : Module.Basis (Fin 1) k (V k 3 0), B 0 = Abelian.Ext.mk₀ (𝟙 (M k 3 1)) := by
  refine ⟨zeroBasis k 3 1 (by decide), ?_⟩
  change (zeroBasis k 3 1 (by decide) (⟨0,by decide⟩ : Fin 1) : E k 3 1 1 0) =
      Abelian.Ext.mk₀ (𝟙 (M k 3 1))
  rw [zeroBasis_repr]
  simp only [pow_zero,one_smul]

theorem mThreeOddBasis (j : ℕ) :
    ∃ B : Module.Basis (Fin 1) k (V k 3 (degree 1 j)), B 0 = mThreeOdd k j := by
  refine ⟨oddBasis k 3 1 2 rfl j, ?_⟩
  change (oddBasis k 3 1 2 rfl j (⟨0,by decide⟩ : Fin (min 1 2)) : E k 3 1 1 (degree 1 j)) =
    zetaIterate k 3 1 2 1 rfl (eta k 3 1 2 rfl) j
  rw [oddBasis_repr]
  simp only [pow_zero,one_smul]

theorem mThreeEvenBasis (j : ℕ) :
    ∃ B : Module.Basis (Fin 1) k (V k 3 (degree 2 j)), B 0 = mThreeEven k j := by
  refine ⟨evenBasis k 3 1 2 rfl j, ?_⟩
  change (evenBasis k 3 1 2 rfl j (⟨0,by decide⟩ : Fin (min 1 2)) : E k 3 1 1 (degree 2 j)) =
    zetaIterate k 3 1 2 2 rfl (zeta k 3 1 2 rfl) j
  rw [evenBasis_repr]
  simp only [pow_zero,one_smul]

theorem mThreeOdd_ne_zero (j : ℕ) : mThreeOdd k j ≠ 0 := by
  obtain ⟨B,hB⟩ := mThreeOddBasis k j
  rw [← hB]
  exact B.ne_zero 0

theorem mThreeEven_ne_zero (j : ℕ) : mThreeEven k j ≠ 0 := by
  obtain ⟨B,hB⟩ := mThreeEvenBasis k j
  rw [← hB]
  exact B.ne_zero 0

theorem mThree_eta_zeta_comm :
    (eta k 3 1 2 rfl).comp (zeta k 3 1 2 rfl) rfl =
      (zeta k 3 1 2 rfl).comp (eta k 3 1 2 rfl) rfl :=
  eta_zeta_comm k 3 1 2 rfl

/-- The degree-zero x generator vanishes in both length-one examples. -/
theorem x_zero (b : ℕ) : Abelian.Ext.mk₀ (samePower k (1+b) 1 1) = 0 := by
  rw [samePower_zero k (1+b) 1 1 (by decide)]
  exact Abelian.Ext.mk₀_zero (X := M k (1+b) 1) (Y := M k (1+b) 1)


/-- Canonical homogeneous generator of the second actual Ext algebra,
defined from the actual unit, actual η and repeated actual ζ products. -/
def mThreeGenerator : (n : ℕ) → E k 3 1 1 n
  | 0 => Abelian.Ext.mk₀ (𝟙 (M k 3 1))
  | 1 => eta k 3 1 2 rfl
  | n+2 => (zeta k 3 1 2 rfl).comp (mThreeGenerator n) (by omega)

/-- Left product by η annihilates precisely the odd-degree canonical
basis elements; the even degrees produce the next basis element. -/
theorem mThree_eta_mul (j : ℕ) :
    (eta k 3 1 2 rfl).comp (mThreeGenerator k j) (by omega : 1+j=j+1) =
      if j%2=1 then 0 else mThreeGenerator k (j+1) := by
  cases j with
  | zero =>
    exact Abelian.Ext.comp_mk₀_id _
  | succ j =>
    cases j with
    | zero =>
      exact mThree_square k
    | succ j =>
      change (eta k 3 1 2 rfl).comp
        ((zeta k 3 1 2 rfl).comp (mThreeGenerator k j) (by omega)) (by omega) =
        if (j+2)%2=1 then 0 else mThreeGenerator k (j+3)
      have h := mThree_eta_mul j
      calc
        _ = ((eta k 3 1 2 rfl).comp (zeta k 3 1 2 rfl) rfl).comp
              (mThreeGenerator k j) (by omega) :=
          (Abelian.Ext.comp_assoc _ _ _ rfl (by omega) (by omega)).symm
        _ = ((zeta k 3 1 2 rfl).comp (eta k 3 1 2 rfl) rfl).comp
              (mThreeGenerator k j) (by omega) := by rw [mThree_eta_zeta_comm]
        _ = (zeta k 3 1 2 rfl).comp
              ((eta k 3 1 2 rfl).comp (mThreeGenerator k j) (by omega : 1+j=j+1)) (by omega) :=
          Abelian.Ext.comp_assoc _ _ _ rfl (by omega) (by omega)
        _ = _ := by
          rw [h]
          by_cases hp : j%2=1
          · have hp' : (j+2)%2=1 := by omega
            rw [if_pos hp,if_pos hp',Abelian.Ext.comp_zero]
          · have hp' : ¬ (j+2)%2=1 := by omega
            rw [if_neg hp,if_neg hp']
            rfl
termination_by j

/-- Full homogeneous multiplication table in the second genuine Ext
algebra. Two odd generators multiply to zero; every other pair is the
canonical generator in the sum degree. -/
theorem mThreeGenerator_mul (i j n : ℕ) (hij : i+j=n) :
    (mThreeGenerator k i).comp (mThreeGenerator k j) hij =
      if i%2=1 ∧ j%2=1 then 0 else mThreeGenerator k n := by
  cases i with
  | zero =>
    have hn : n=j := by omega
    cases hn
    rw [if_neg (by omega : ¬ (0%2=1 ∧ j%2=1))]
    change (Abelian.Ext.mk₀ (𝟙 (M k 3 1))).comp (mThreeGenerator k j) (zero_add j) = mThreeGenerator k j
    exact Abelian.Ext.mk₀_id_comp _
  | succ i =>
    cases i with
    | zero =>
      have hn : n=j+1 := by omega
      cases hn
      have hp : (1%2=1 ∧ j%2=1) ↔ j%2=1 := by omega
      rw [if_congr hp rfl rfl]
      exact mThree_eta_mul k j
    | succ i =>
      have hn : n=i+j+2 := by omega
      cases hn
      change ((zeta k 3 1 2 rfl).comp (mThreeGenerator k i) (by omega : 2+i=i+2)).comp
          (mThreeGenerator k j) (by omega) =
        if (i+2)%2=1 ∧ j%2=1 then 0 else mThreeGenerator k (i+j+2)
      have hassoc : ((zeta k 3 1 2 rfl).comp (mThreeGenerator k i) (by omega : 2+i=i+2)).comp
          (mThreeGenerator k j) (by omega : i+2+j=i+j+2) =
        (zeta k 3 1 2 rfl).comp
          ((mThreeGenerator k i).comp (mThreeGenerator k j) rfl) (by omega) :=
        Abelian.Ext.comp_assoc _ _ _ (by omega) rfl (by omega)
      rw [hassoc, mThreeGenerator_mul i j (i+j) rfl]
      by_cases hp : i%2=1 ∧ j%2=1
      · have hp' : (i+2)%2=1 ∧ j%2=1 := by omega
        rw [if_pos hp,if_pos hp',Abelian.Ext.comp_zero]
      · have hp' : ¬ ((i+2)%2=1 ∧ j%2=1) := by omega
        rw [if_neg hp, if_neg hp']
        rfl
termination_by i

theorem mThreeGenerator_odd (j : ℕ) :
    mThreeGenerator k (degree 1 j) = (show E k 3 1 1 (degree 1 j) from mThreeOdd k j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (zeta k 3 1 2 rfl).comp (mThreeGenerator k (degree 1 j)) (by omega) =
      (zeta k 3 1 2 rfl).comp (show E k 3 1 1 (degree 1 j) from mThreeOdd k j) (by omega)
    rw [ih]

theorem mThreeGenerator_two : mThreeGenerator k 2 = zeta k 3 1 2 rfl := by
  change (zeta k 3 1 2 rfl).comp (Abelian.Ext.mk₀ (𝟙 (M k 3 1))) rfl = _
  exact Abelian.Ext.comp_mk₀_id _

theorem mThreeGenerator_even (j : ℕ) :
    mThreeGenerator k (degree 2 j) = (show E k 3 1 1 (degree 2 j) from mThreeEven k j) := by
  induction j with
  | zero => exact mThreeGenerator_two k
  | succ j ih =>
    change (zeta k 3 1 2 rfl).comp (mThreeGenerator k (degree 2 j)) (by omega) =
      (zeta k 3 1 2 rfl).comp (show E k 3 1 1 (degree 2 j) from mThreeEven k j) (by omega)
    rw [ih]

/-- Every canonical basis element of the second algebra actually spans a
one-dimensional Ext group, and is nonzero. -/
theorem mThreeGenerator_basis (n : ℕ) :
    ∃ B : Module.Basis (Fin 1) k (V k 3 n),
      B 0 = (show V k 3 n from mThreeGenerator k n) := by
  rcases degree_cases n with h | ⟨j,h⟩ | ⟨j,h⟩
  · subst n
    exact mThreeZeroBasis k
  · subst n
    rw [mThreeGenerator_odd]
    exact mThreeOddBasis k j
  · subst n
    rw [mThreeGenerator_even]
    exact mThreeEvenBasis k j


/-- The true Yoneda composition is bilinear over the actual base field
after restriction of scalars; no scalar action is redefined. -/
theorem product_coefficients (m i j : ℕ) (c d : k) (z : V k m i) (w : V k m j) :
    product k m i j (c • z) (d • w) = (c*d) • product k m i j z w := by
  change ((algebraMap k (Trunc k m) c) • (show E k m 1 1 i from z)).comp
      ((algebraMap k (Trunc k m) d) • (show E k m 1 1 j from w)) rfl =
    (algebraMap k (Trunc k m) (c*d)) •
      ((show E k m 1 1 i from z).comp (show E k m 1 1 j from w) rfl)
  rw [Abelian.Ext.smul_comp, Abelian.Ext.comp_smul, smul_smul, map_mul]

/-- The coordinate in a one-element genuine Ext basis is unique. -/
theorem uniqueCoordinate (m n : ℕ) (B : Module.Basis (Fin 1) k (V k m n))
    (g : V k m n) (hB : B 0 = g) (z : V k m n) : ∃! c : k, z = c • g := by
  have hg : g ≠ 0 := by rw [← hB]; exact B.ne_zero 0
  have h := B.sum_repr z
  rw [Fin.sum_univ_one,hB] at h
  refine ⟨B.repr z 0,h.symm,?_⟩
  intro c hc
  exact (smul_left_injective k hg) (hc.symm.trans h.symm)

theorem first_coordinates (n : ℕ) (z : V k 2 n) : ∃! c : k, z = c • etaPower k n := by
  obtain ⟨B,hB⟩ := etaPowerBasis k n
  exact uniqueCoordinate k 2 n B _ hB z

theorem second_coordinates (n : ℕ) (z : V k 3 n) :
    ∃! c : k, z = c • (show V k 3 n from mThreeGenerator k n) := by
  obtain ⟨B,hB⟩ := mThreeGenerator_basis k n
  exact uniqueCoordinate k 3 n B _ hB z

/-- Exact homogeneous normal-form table of the first algebra: multiplying
arbitrary coefficient representatives multiplies their scalars and adds
the exponents. This is the normal form of k[η], |η|=1. -/
theorem first_productCoordinates (i j : ℕ) (c d : k) :
    product k 2 i j (c • etaPower k i) (d • etaPower k j) =
      (c*d) • etaPower k (i+j) := by
  rw [product_coefficients]
  congr 1
  exact etaPower_comp k i j (i+j) rfl

/-- Exact homogeneous normal-form table of the second algebra: multiplying
arbitrary coefficient representatives vanishes if both degrees are odd;
otherwise it multiplies their scalars. This is precisely the graded
normal form of k[η,ζ]/(η²), |η|=1, |ζ|=2. -/
theorem second_productCoordinates (i j : ℕ) (c d : k) :
    product k 3 i j (c • (show V k 3 i from mThreeGenerator k i))
      (d • (show V k 3 j from mThreeGenerator k j)) =
      if i%2=1 ∧ j%2=1 then 0 else (c*d) • (show V k 3 (i+j) from mThreeGenerator k (i+j)) := by
  rw [product_coefficients]
  have h : product k 3 i j (show V k 3 i from mThreeGenerator k i)
      (show V k 3 j from mThreeGenerator k j) =
      if i%2=1 ∧ j%2=1 then 0 else (show V k 3 (i+j) from mThreeGenerator k (i+j)) :=
    mThreeGenerator_mul k i j (i+j) rfl
  rw [h]
  split_ifs with hp
  · rw [smul_zero]
  · rfl


/-- An explicit one-dimensional linear equivalence, not only an
existence/finrank assertion, obtained from verified unique coordinates. -/
def coefficientIso (m n : ℕ) (g : V k m n)
    (h : ∀ z : V k m n, ∃! c : k, z = c • g) : k ≃ₗ[k] V k m n :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ g) (by
    constructor
    · intro a b hab
      obtain ⟨c,_,hc⟩ := h (a • g)
      exact (hc a rfl).trans (hc b hab).symm
    · intro z
      obtain ⟨c,hc,_⟩ := h z
      exact ⟨c,hc.symm⟩)

theorem coefficientIso_apply (m n : ℕ) (g : V k m n)
    (h : ∀ z : V k m n, ∃! c : k, z = c • g) (c : k) :
    coefficientIso k m n g h c = c • g := rfl

/-- Actual degreewise linear isomorphism from the k[η] homogeneous
normal form, with one scalar coordinate per degree. -/
def firstGradedIso (n : ℕ) : k ≃ₗ[k] V k 2 n :=
  coefficientIso k 2 n (etaPower k n) (first_coordinates k n)

/-- Actual degreewise linear isomorphism from the k[η,ζ]/(η²) homogeneous
normal form, with one scalar coordinate per degree. -/
def secondGradedIso (n : ℕ) : k ≃ₗ[k] V k 3 n :=
  coefficientIso k 3 n (show V k 3 n from mThreeGenerator k n) (second_coordinates k n)

theorem firstGradedIso_product (i j : ℕ) (c d : k) :
    product k 2 i j (firstGradedIso k i c) (firstGradedIso k j d) =
      firstGradedIso k (i+j) (c*d) :=
  first_productCoordinates k i j c d

theorem secondGradedIso_product (i j : ℕ) (c d : k) :
    product k 3 i j (secondGradedIso k i c) (secondGradedIso k j d) =
      secondGradedIso k (i+j) (if i%2=1 ∧ j%2=1 then 0 else c*d) := by
  change product k 3 i j (c • (show V k 3 i from mThreeGenerator k i))
      (d • (show V k 3 j from mThreeGenerator k j)) =
    (if i%2=1 ∧ j%2=1 then 0 else c*d) • (show V k 3 (i+j) from mThreeGenerator k (i+j))
  rw [second_productCoordinates]
  split_ifs with hp
  · rw [zero_smul]
  · rfl

end
end MathLibrary.HomologicalAlgebra.YonedaEqualDimensionNonisomorphic
