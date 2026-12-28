import MathLibrary.HomologicalAlgebra.YonedaCoefficientPowerCriterion
import Mathlib.Tactic

/-! # Complementary truncated blocks: actual lifts and positive Yoneda algebra
Exercise 21.2. Genuine periodic resolution maps and actual positive
Ext multiplication, not a coordinate-defined multiplication. -/
namespace MathLibrary.HomologicalAlgebra.YonedaComplementaryPositiveAlgebras

open CategoryTheory CategoryTheory.Limits
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
open MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
open MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor
open MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives
open MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
open MathLibrary.HomologicalAlgebra.YonedaCoefficientPowerCriterion

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "R" => Trunc k m
local notation "Xbar" => x k m

/-- Actual alternating exponents of the degree-one unsigned periodic lift. -/
def liftExponent (a b i : ℕ) : ℕ := if i%2=0 then a-b else b-a

def liftMap (a b i : ℕ) : regularObj k m ⟶ regularObj k m :=
  ModuleCat.ofHom (regularMul k m (liftExponent a b i))

theorem liftMap_apply (a b i : ℕ) (r : R) :
    (liftMap k m a b i).hom r = Xbar^(liftExponent a b i)*r := rfl

theorem liftExponent_even (a b i : ℕ) (hi : i%2=0) :
    liftExponent a b i = a-b := by simp [liftExponent,hi]

theorem liftExponent_odd (a b i : ℕ) (hi : i%2=1) :
    liftExponent a b i = b-a := by
  have h : i%2≠0 := by omega
  simp [liftExponent,h]

theorem liftExponent_comm (a b i : ℕ) (hab : a+b=m) :
    liftExponent a b (i+1) + power m a i = liftExponent a b i + power m a (i+1) := by
  unfold liftExponent power
  split <;> split <;> omega

/-- The actual lifting maps commute with the actual periodic differential. -/
theorem liftMap_comm (a b i : ℕ) (hab : a+b=m) :
    liftMap k m a b (i+1) ≫ periodicDifferential k m a i =
      periodicDifferential k m a (i+1) ≫ liftMap k m a b i := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change Xbar^(power m a i)*(Xbar^(liftExponent a b (i+1))*r) =
    Xbar^(liftExponent a b i)*(Xbar^(power m a (i+1))*r)
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  congr 2
  have h := liftExponent_comm m a b i hab
  omega

/-- The genuine unsigned tail of the actual periodic free resolution. -/
def periodicTail (a : ℕ) (ha : a≤m) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun _ => regularObj k m) (fun i => periodicDifferential k m a (i+1))
    (fun i => periodicDifferential_comp k m a (i+1) ha)

/-- Genuine chain map between the unsigned tail and the actual periodic
resolution, with the claimed alternating multiplication maps. -/
def etaLift (a b : ℕ) (hab : a+b=m) :
    periodicTail k m a (by omega) ⟶ (periodicResolution k m a (by omega)).complex :=
  ChainComplex.ofHom (fun _ => regularObj k m) (fun i => periodicDifferential k m a (i+1))
    (fun i => periodicDifferential_comp k m a (i+1) (by omega))
    (fun _ => regularObj k m) (fun i => periodicDifferential k m a i)
    (fun i => periodicDifferential_comp k m a i (by omega))
    (liftMap k m a b) (fun i => liftMap_comm k m a b i hab)

theorem etaLift_f (a b i : ℕ) (hab : a+b=m) :
    (etaLift k m a b hab).f i = liftMap k m a b i := rfl

/-- Augmenting the degree-zero lift reads the same genuine degree-one
cycle value provided by the long-exact-sequence identification of η. -/
theorem etaLift_augmentation (a b : ℕ) (hab : a+b=m) :
    ((etaLift k m a b hab).f 0 ≫ augmentation k m a).hom (1 : R) =
      (firstSelfAnn k m a b hab (eta k m a b hab)).val := by
  rw [etaLift_f,firstSelfAnn_eta]
  change blockRed k m a (Xbar^(liftExponent a b 0)*1) = _
  rw [liftExponent_even a b 0 (by decide)]
  rfl

/-- The augmented lift factors through the actual relation-module
quotient M_b by precisely the true Hom representative of η. -/
theorem etaLift_augmentation_factor (a b : ℕ) (hab : a+b=m) :
    (etaLift k m a b hab).f 0 ≫ augmentation k m a =
      augmentation k m b ≫ powHom k m b a (a-b) (by omega) := by
  rw [etaLift_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change blockRed k m a (Xbar^(liftExponent a b 0)*(show R from r)) =
    powerMap k m b a (a-b) (by omega) (q k m b (show R from r))
  rw [liftExponent_even a b 0 (by decide),powerMap_q]
  rfl

/-- Canonical genuine homogeneous generator, built by the actual
degree-zero unit, η and repeated ζ multiplication. -/
def generator (a b : ℕ) (hab : a+b=m) : (n : ℕ) → E k m a a n
  | 0 => Abelian.Ext.mk₀ (𝟙 (M k m a))
  | 1 => eta k m a b hab
  | n+2 => (zeta k m a b hab).comp (generator a b hab n) (by omega)

theorem generator_two (a b : ℕ) (hab : a+b=m) :
    generator k m a b hab 2 = zeta k m a b hab := by
  change (zeta k m a b hab).comp (Abelian.Ext.mk₀ (𝟙 (M k m a))) rfl = _
  exact Abelian.Ext.comp_mk₀_id _

/-- Left multiplication by η on the actual canonical generator. -/
theorem eta_mul_generator (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    (eta k m a b hab).comp (generator k m a b hab j) (by omega : 1+j=j+1) =
      if j%2=1 then Xbar^(gap a b) • generator k m a b hab (j+1)
      else generator k m a b hab (j+1) := by
  cases j with
  | zero => exact Abelian.Ext.comp_mk₀_id _
  | succ j =>
    cases j with
    | zero =>
      change (eta k m a b hab).comp (eta k m a b hab) rfl =
        Xbar^(gap a b) • generator k m a b hab 2
      rw [generator_two]
      exact eta_square_smul k m a b hab
    | succ j =>
      change (eta k m a b hab).comp
        ((zeta k m a b hab).comp (generator k m a b hab j) (by omega)) (by omega) =
        if (j+2)%2=1 then Xbar^(gap a b) • generator k m a b hab (j+3)
        else generator k m a b hab (j+3)
      have h := eta_mul_generator a b hab j
      calc
        _ = ((eta k m a b hab).comp (zeta k m a b hab) rfl).comp
              (generator k m a b hab j) (by omega) :=
          (Abelian.Ext.comp_assoc _ _ _ rfl (by omega) (by omega)).symm
        _ = ((zeta k m a b hab).comp (eta k m a b hab) rfl).comp
              (generator k m a b hab j) (by omega) := by rw [eta_zeta_comm]
        _ = (zeta k m a b hab).comp
              ((eta k m a b hab).comp (generator k m a b hab j) (by omega : 1+j=j+1)) (by omega) :=
          Abelian.Ext.comp_assoc _ _ _ rfl (by omega) (by omega)
        _ = _ := by
          rw [h]
          by_cases hp : j%2=1
          · have hp' : (j+2)%2=1 := by omega
            rw [if_pos hp,if_pos hp',Abelian.Ext.comp_smul]
            rfl
          · have hp' : ¬ (j+2)%2=1 := by omega
            rw [if_neg hp,if_neg hp']
            rfl
termination_by j

/-- The full actual multiplication table for canonical homogeneous
generators; the only extra factor is x^(s+t) for two odd indices. -/
theorem generator_mul (a b : ℕ) (hab : a+b=m) (i j n : ℕ) (hij : i+j=n) :
    (generator k m a b hab i).comp (generator k m a b hab j) hij =
      if i%2=1 ∧ j%2=1 then Xbar^(gap a b) • generator k m a b hab n
      else generator k m a b hab n := by
  cases i with
  | zero =>
    have hn : n=j := by omega
    cases hn
    rw [if_neg (by omega : ¬ (0%2=1 ∧ j%2=1))]
    change (Abelian.Ext.mk₀ (𝟙 (M k m a))).comp (generator k m a b hab j) (zero_add j) =
      generator k m a b hab j
    exact Abelian.Ext.mk₀_id_comp _
  | succ i =>
    cases i with
    | zero =>
      have hn : n=j+1 := by omega
      cases hn
      have hp : (1%2=1 ∧ j%2=1) ↔ j%2=1 := by omega
      rw [if_congr hp rfl rfl]
      exact eta_mul_generator k m a b hab j
    | succ i =>
      have hn : n=i+j+2 := by omega
      cases hn
      change ((zeta k m a b hab).comp (generator k m a b hab i) (by omega : 2+i=i+2)).comp
          (generator k m a b hab j) (by omega) =
        if (i+2)%2=1 ∧ j%2=1 then Xbar^(gap a b) • generator k m a b hab (i+j+2)
        else generator k m a b hab (i+j+2)
      have hassoc : ((zeta k m a b hab).comp (generator k m a b hab i) (by omega : 2+i=i+2)).comp
          (generator k m a b hab j) (by omega : i+2+j=i+j+2) =
        (zeta k m a b hab).comp ((generator k m a b hab i).comp (generator k m a b hab j) rfl) (by omega) :=
        Abelian.Ext.comp_assoc _ _ _ (by omega) rfl (by omega)
      rw [hassoc, generator_mul a b hab i j (i+j) rfl]
      by_cases hp : i%2=1 ∧ j%2=1
      · have hp' : (i+2)%2=1 ∧ j%2=1 := by omega
        rw [if_pos hp,if_pos hp',Abelian.Ext.comp_smul]
        rfl
      · have hp' : ¬ ((i+2)%2=1 ∧ j%2=1) := by omega
        rw [if_neg hp, if_neg hp']
        rfl
termination_by i

theorem generator_odd (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    generator k m a b hab (degree 1 j) =
      zetaIterate k m a b 1 hab (eta k m a b hab) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (zeta k m a b hab).comp (generator k m a b hab (degree 1 j)) (by omega) =
      (zeta k m a b hab).comp (zetaIterate k m a b 1 hab (eta k m a b hab) j) (by omega)
    rw [ih]

theorem generator_even (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    generator k m a b hab (degree 2 j) =
      zetaIterate k m a b 2 hab (zeta k m a b hab) j := by
  induction j with
  | zero => exact generator_two k m a b hab
  | succ j ih =>
    change (zeta k m a b hab).comp (generator k m a b hab (degree 2 j)) (by omega) =
      (zeta k m a b hab).comp (zetaIterate k m a b 2 hab (zeta k m a b hab) j) (by omega)
    rw [ih]

/-- All positive Ext groups admit the true coefficient block equivalence
that carries 1 to the actual generator. -/
theorem positiveCoordinate_exists (a b : ℕ) (hab : a+b=m) (n : ℕ) (hn : 0<n) :
    ∃ e : Block k m (min a b) ≃ₗ[R] E k m a a n,
      e (gen k m (min a b)) = generator k m a b hab n := by
  by_cases ho : n%2=1
  · obtain ⟨j,hj⟩ : ∃ j, n=degree 1 j := ⟨n/2,by rw [degree_formula]; omega⟩
    subst n
    refine ⟨oddIterEquiv k m a b hab j, ?_⟩
    rw [oddIter_gen,generator_odd]
  · obtain ⟨j,hj⟩ : ∃ j, n=degree 2 j := ⟨n/2-1,by rw [degree_formula]; omega⟩
    subst n
    refine ⟨evenIterEquiv k m a b hab j, ?_⟩
    rw [evenIter_gen,generator_even]

def positiveCoordinate (a b : ℕ) (hab : a+b=m) (n : ℕ) (hn : 0<n) :
    Block k m (min a b) ≃ₗ[R] E k m a a n :=
  Classical.choose (positiveCoordinate_exists k m a b hab n hn)

theorem positiveCoordinate_gen (a b : ℕ) (hab : a+b=m) (n : ℕ) (hn : 0<n) :
    positiveCoordinate k m a b hab n hn (gen k m (min a b)) = generator k m a b hab n :=
  Classical.choose_spec (positiveCoordinate_exists k m a b hab n hn)

theorem positiveCoordinate_q (a b : ℕ) (hab : a+b=m) (n : ℕ) (hn : 0<n) (r : R) :
    positiveCoordinate k m a b hab n hn (q k m (min a b) r) =
      r • generator k m a b hab n := by
  rw [block_q_eq_smul_gen,map_smul,positiveCoordinate_gen]

theorem positive_scalar_surj (a b : ℕ) (hab : a+b=m) (n : ℕ) (hn : 0<n) (z : E k m a a n) :
    ∃ r : R, r • generator k m a b hab n = z := by
  obtain ⟨qv,hqv⟩ := (positiveCoordinate k m a b hab n hn).surjective z
  obtain ⟨r,hr⟩ := (blockIdeal k m (min a b) : Submodule R R).mkQ_surjective qv
  refine ⟨r,?_⟩
  rw [← hqv,← hr]
  exact (positiveCoordinate_q k m a b hab n hn r).symm


/-! The two complementary blocks in the paired exercise. -/

theorem lift_3_even (i : ℕ) (hi : i%2=0) (r : Trunc k 7) :
    (liftMap k 7 3 4 i).hom r = r := by
  rw [liftMap_apply, liftExponent_even 3 4 i hi]
  simp only [Nat.reduceSub,pow_zero,one_mul]

theorem lift_3_odd (i : ℕ) (hi : i%2=1) (r : Trunc k 7) :
    (liftMap k 7 3 4 i).hom r = x k 7*r := by
  rw [liftMap_apply, liftExponent_odd 3 4 i hi]
  simp only [Nat.reduceSub,pow_one]

theorem lift_4_even (i : ℕ) (hi : i%2=0) (r : Trunc k 7) :
    (liftMap k 7 4 3 i).hom r = x k 7*r := by
  rw [liftMap_apply, liftExponent_even 4 3 i hi]
  simp only [Nat.reduceSub,pow_one]

theorem lift_4_odd (i : ℕ) (hi : i%2=1) (r : Trunc k 7) :
    (liftMap k 7 4 3 i).hom r = r := by
  rw [liftMap_apply, liftExponent_odd 4 3 i hi]
  simp only [Nat.reduceSub,pow_zero,one_mul]

/-- The real powers with p=1 are precisely powers of the actual η
generator. No replacement by a formal polynomial variable is made. -/
theorem eta_xi_one (a b : ℕ) (hab : a+b=7) :
    xi k 7 a b hab 1 = eta k 7 a b hab := by
  simp only [xi,map_one,one_smul]

theorem eta_square_both (a b : ℕ) (hab : a+b=7) (hg : gap a b=1) :
    (eta k 7 a b hab).comp (eta k 7 a b hab) rfl = x k 7 • zeta k 7 a b hab := by
  rw [eta_square_smul]
  change (x k 7)^(gap a b) • zeta k 7 a b hab = _
  rw [hg,pow_one]

theorem eta_power_four (a b : ℕ) (hab : a+b=7) (hg : gap a b=1) :
    xiPower k 7 a b hab 1 4 = (x k 7)^2 •
      (zeta k 7 a b hab).comp (zeta k 7 a b hab) rfl := by
  have h := xiPower_even k 7 a b hab (1 : Polynomial k) 1
  simpa only [degree,Nat.reduceAdd,map_one,one_pow,one_mul,hg,Nat.mul_one,zetaIterate] using h

theorem eta_power_five (a b : ℕ) (hab : a+b=7) (hg : gap a b=1) :
    xiPower k 7 a b hab 1 5 = (x k 7)^2 •
      (zeta k 7 a b hab).comp ((zeta k 7 a b hab).comp (eta k 7 a b hab) rfl) rfl := by
  have h := xiPower_odd k 7 a b hab (1 : Polynomial k) 2
  simpa only [degree,Nat.reduceAdd,map_one,one_pow,one_mul,hg,Nat.mul_one,zetaIterate] using h

theorem eta_power_six (a b : ℕ) (hab : a+b=7) (hg : gap a b=1) :
    xiPower k 7 a b hab 1 6 = (x k 7)^3 •
      (zeta k 7 a b hab).comp ((zeta k 7 a b hab).comp (zeta k 7 a b hab) rfl) rfl := by
  have h := xiPower_even k 7 a b hab (1 : Polynomial k) 2
  simpa only [degree,Nat.reduceAdd,map_one,one_pow,one_mul,hg,Nat.mul_one,zetaIterate] using h

theorem eta_power_nonzero_both (a b : ℕ) (hab : a+b=7) (hg : gap a b=1)
    (hl : min a b=3) (n : ℕ) (hn : 0<n) :
    xiPower k 7 a b hab 1 n ≠ 0 ↔ n<6 := by
  rw [power_nonzero_criterion k 7 a b hab (1 : Polynomial k) one_ne_zero n hn,hg,hl]
  simp only [Polynomial.natTrailingDegree_one,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
  omega

theorem eta_first_zero_3 :
    xiPower k 7 3 4 (by decide) 1 6 = 0 ∧
      ∀ n, 0<n → n<6 → xiPower k 7 3 4 (by decide) 1 n ≠ 0 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have h' := (eta_power_nonzero_both k 3 4 (by decide) (by decide) (by decide) 6 (by decide)).1 h
    omega
  · intro n hn hlt
    exact (eta_power_nonzero_both k 3 4 (by decide) (by decide) (by decide) n hn).2 hlt

theorem eta_first_zero_4 :
    xiPower k 7 4 3 (by decide) 1 6 = 0 ∧
      ∀ n, 0<n → n<6 → xiPower k 7 4 3 (by decide) 1 n ≠ 0 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have h' := (eta_power_nonzero_both k 4 3 (by decide) (by decide) (by decide) 6 (by decide)).1 h
    omega
  · intro n hn hlt
    exact (eta_power_nonzero_both k 4 3 (by decide) (by decide) (by decide) n hn).2 hlt

/-- Explicit equivalence of the actual positive homogeneous modules.
The common coefficient block here really is M₃ on the same truncated
ring R=k[x]/x⁷. -/
def positiveIso (n : ℕ) (hn : 0<n) :
    E k 7 3 3 n ≃ₗ[Trunc k 7] E k 7 4 4 n :=
  (positiveCoordinate k 7 3 4 (by decide) n hn).symm.trans
    (positiveCoordinate k 7 4 3 (by decide) n hn)

theorem positiveIso_scalar (n : ℕ) (hn : 0<n) (r : Trunc k 7) :
    positiveIso k n hn (r • generator k 7 3 4 (by decide) n) =
      r • generator k 7 4 3 (by decide) n := by
  rw [← positiveCoordinate_q k 7 3 4 (by decide) n hn r]
  unfold positiveIso
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact positiveCoordinate_q k 7 4 3 (by decide) n hn r

/-- The degree-preserving equivalence really preserves the multiplication
for every pair of arbitrary positive Ext elements. -/
theorem positiveIso_product (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (z : E k 7 3 3 i) (w : E k 7 3 3 j) :
    positiveIso k (i+j) (by omega) (z.comp w rfl) =
      (positiveIso k i hi z).comp (positiveIso k j hj w) rfl := by
  obtain ⟨r,hr⟩ := positive_scalar_surj k 7 3 4 (by decide) i hi z
  obtain ⟨s,hs⟩ := positive_scalar_surj k 7 3 4 (by decide) j hj w
  rw [← hr,← hs]
  simp only [positiveIso_scalar,Abelian.Ext.smul_comp,Abelian.Ext.comp_smul,smul_smul,generator_mul]
  by_cases hp : i%2=1 ∧ j%2=1
  · rw [if_pos hp,if_pos hp]
    have hg3 : gap 3 4=1 := by decide
    have hg4 : gap 4 3=1 := by decide
    simp only [hg3,hg4,pow_one,smul_smul,positiveIso_scalar]
  · rw [if_neg hp,if_neg hp,positiveIso_scalar]

/-- The same actual positive graded equivalence after restricting to k,
with no change to any underlying class. -/
def positiveIsoK (n : ℕ) (hn : 0<n) :
    scalarObj k 7 (extObject k 7 3 n) ≃ₗ[k] scalarObj k 7 (extObject k 7 4 n) :=
  scalarLinearEquiv k 7 (positiveIso k n hn)

theorem positiveIsoK_apply (n : ℕ) (hn : 0<n) (z : scalarObj k 7 (extObject k 7 3 n)) :
    (positiveIsoK k n hn z : E k 7 4 4 n) = positiveIso k n hn (show E k 7 3 3 n from z) := rfl

theorem positiveIsoK_product (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (z : scalarObj k 7 (extObject k 7 3 i)) (w : scalarObj k 7 (extObject k 7 3 j)) :
    (positiveIsoK k (i+j) (by omega) ((show E k 7 3 3 i from z).comp
        (show E k 7 3 3 j from w) rfl) : E k 7 4 4 (i+j)) =
      (show E k 7 4 4 i from positiveIsoK k i hi z).comp
        (show E k 7 4 4 j from positiveIsoK k j hj w) rfl :=
  positiveIso_product k i j hi hj z w

/-- In particular corresponding true ground-field odd/even basis vectors
are actually identified with the same labels, as in the source. -/
theorem positiveIso_oddBasis (j : ℕ) (i : Fin 3) :
    positiveIso k (degree 1 j) (degree_pos 1 j (by decide))
        (oddBasis k 7 3 4 (by decide) j i) =
      (oddBasis k 7 4 3 (by decide) j i : E k 7 4 4 (degree 1 j)) := by
  rw [oddBasis_repr,oddBasis_repr,← generator_odd,← generator_odd,positiveIso_scalar]

theorem positiveIso_evenBasis (j : ℕ) (i : Fin 3) :
    positiveIso k (degree 2 j) (degree_pos 2 j (by decide))
        (evenBasis k 7 3 4 (by decide) j i) =
      (evenBasis k 7 4 3 (by decide) j i : E k 7 4 4 (degree 2 j)) := by
  rw [evenBasis_repr,evenBasis_repr,← generator_even,← generator_even,positiveIso_scalar]

/-- Zero-degree coefficient classes are true scalar endomorphisms. -/
theorem zeroCoefficient_q (a : ℕ) (r : R) :
    zeroEquiv k m a (q k m a r) = Abelian.Ext.mk₀ (r • 𝟙 (M k m a)) := by
  rw [block_q_eq_smul_gen,map_smul,zeroEquiv_gen,← Abelian.Ext.mk₀_smul]
  rfl

/-- The zero-degree equivalence preserves the actual multiplication of
the original quotient algebra, not only its linear structure. -/
theorem zeroCoefficient_mul (a : ℕ) (z w : Block k m a) :
    (zeroEquiv k m a z).comp (zeroEquiv k m a w) rfl = zeroEquiv k m a (z*w) := by
  obtain ⟨r,hr⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective z
  obtain ⟨s,hs⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective w
  rw [← hr,← hs]
  change (zeroEquiv k m a (q k m a r)).comp (zeroEquiv k m a (q k m a s)) rfl =
    zeroEquiv k m a (q k m a r*q k m a s)
  have hmul : q k m a r*q k m a s = q k m a (r*s) :=
    (map_mul (blockRed k m a) r s).symm
  rw [hmul,zeroCoefficient_q,zeroCoefficient_q,zeroCoefficient_q,scalar_precomp]
  rw [← Abelian.Ext.mk₀_smul]
  apply congrArg (fun f : M k m a ⟶ M k m a => Abelian.Ext.mk₀ f)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change r • (s • (show Block k m a from v)) = (r*s) • (show Block k m a from v)
  exact (mul_smul r s (show Block k m a from v)).symm

/-- Explicit actual k-linear comparison from the customary polynomial
quotient k[X]/(X^a) to the genuine degree-zero Ext group. -/
def zeroPolynomialEquiv (a : ℕ) (ha : a≤m) :
    (Polynomial k ⧸ polynomialPowerIdeal k a) ≃ₗ[k]
      scalarObj k m (extObject k m a 0) :=
  ((blockPolynomialEquiv k m a ha).toLinearEquiv.trans
    (blockRestrictionIso k m a).symm.toLinearEquiv).trans
    (scalarLinearEquiv k m (A := M k m a) (B := extObject k m a 0) (zeroEquiv k m a))

theorem zeroPolynomialEquiv_apply (a : ℕ) (ha : a≤m)
    (z : Polynomial k ⧸ polynomialPowerIdeal k a) :
    (zeroPolynomialEquiv k m a ha z : E k m a a 0) =
      zeroEquiv k m a (blockPolynomialEquiv k m a ha z) := rfl

theorem zeroPolynomialEquiv_mul (a : ℕ) (ha : a≤m)
    (z w : Polynomial k ⧸ polynomialPowerIdeal k a) :
    (show E k m a a 0 from zeroPolynomialEquiv k m a ha z).comp
      (show E k m a a 0 from zeroPolynomialEquiv k m a ha w) rfl =
      (show E k m a a 0 from zeroPolynomialEquiv k m a ha (z*w)) := by
  rw [zeroPolynomialEquiv_apply,zeroPolynomialEquiv_apply,zeroPolynomialEquiv_apply,map_mul]
  exact zeroCoefficient_mul k m a _ _

theorem zeroPolynomialEquiv_one (a : ℕ) (ha : a≤m) :
    (zeroPolynomialEquiv k m a ha 1 : E k m a a 0) = Abelian.Ext.mk₀ (𝟙 (M k m a)) := by
  rw [zeroPolynomialEquiv_apply,map_one]
  exact zeroEquiv_gen k m a

/-- Zero degrees genuinely identify with the distinct original cyclic
blocks, and their ground-field dimensions differ. -/
def zeroIso3 : Block k 7 3 ≃ₗ[Trunc k 7] E k 7 3 3 0 := zeroEquiv k 7 3

def zeroIso4 : Block k 7 4 ≃ₗ[Trunc k 7] E k 7 4 4 0 := zeroEquiv k 7 4

theorem zeroDims :
    Module.finrank k (scalarObj k 7 (extObject k 7 3 0))=3 ∧
      Module.finrank k (scalarObj k 7 (extObject k 7 4 0))=4 := by
  constructor
  · simpa using Module.finrank_eq_card_basis (zeroBasis k 7 3 (by decide))
  · simpa using Module.finrank_eq_card_basis (zeroBasis k 7 4 (by decide))

theorem noZeroLinearEquiv (f : scalarObj k 7 (extObject k 7 3 0) ≃ₗ[k]
    scalarObj k 7 (extObject k 7 4 0)) : False := by
  have h := f.finrank_eq
  rw [(zeroDims k).1,(zeroDims k).2] at h
  contradiction

end
end MathLibrary.HomologicalAlgebra.YonedaComplementaryPositiveAlgebras
