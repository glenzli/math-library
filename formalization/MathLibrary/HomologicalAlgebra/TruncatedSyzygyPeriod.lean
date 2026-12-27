import MathLibrary.HomologicalAlgebra.TruncatedStableHom
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Minimal period of actual cyclic syzygies and stable inequivalence

The two lengths alternate under the actual relation-module kernel.
Different nonfree block lengths remain distinct even after quotienting
all maps through finite free modules.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open CategoryTheory
open MathLibrary.HomologicalAlgebra
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom

namespace MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod

noncomputable section
universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "R" => Trunc k m
local notation "X" => (Polynomial.X : Polynomial k)

/-- Actual polynomial-to-block algebra map, as the composite of the two actual quotient maps. -/
def blockProjAlg (a : ℕ) : Polynomial k →ₐ[k] Block k m a :=
  (Ideal.Quotient.mkₐ k (blockIdeal k m a)).comp
    (Ideal.Quotient.mkₐ k (polynomialPowerIdeal k m))

@[simp] theorem blockProjAlg_apply (a : ℕ) (p : Polynomial k) :
    blockProjAlg k m a p = blockProj k m a p := rfl

/-- Its kernel is the actual ideal (X^a) when a≤m. -/
theorem blockProjAlg_kernel (a : ℕ) (ha : a ≤ m) :
    RingHom.ker (blockProjAlg k m a) = polynomialPowerIdeal k a := by
  ext p
  rw [RingHom.mem_ker]
  change blockProj k m a p = 0 ↔ p ∈ polynomialPowerIdeal k a
  rw [block_proj_zero k m a ha,polynomialPowerIdeal,Ideal.mem_span_singleton]

/-- The actual cyclic block is algebra-isomorphic to k[X]/(X^a),
so the standard polynomial quotient dimension theorem applies. -/
def blockPolynomialEquiv (a : ℕ) (ha : a ≤ m) :
    (Polynomial k ⧸ polynomialPowerIdeal k a) ≃ₐ[k] Block k m a :=
  (Ideal.quotientEquivAlgOfEq k (blockProjAlg_kernel k m a ha).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := blockProjAlg k m a) (block_proj_surj k m a))

theorem block_finrank (a : ℕ) (ha : a ≤ m) : Module.finrank k (Block k m a) = a := by
  rw [← (blockPolynomialEquiv k m a ha).toLinearEquiv.finrank_eq]
  change Module.finrank k (Polynomial k ⧸ Ideal.span {X^a}) = a
  rw [finrank_quotient_span_eq_natDegree,Polynomial.natDegree_X_pow]

/-- Actual block isomorphism forces equality of the lengths. -/
theorem block_length_eq_of_iso (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (f : Block k m a ≃ₗ[R] Block k m b) : a = b := by
  have h := (f.restrictScalars k).finrank_eq
  rwa [block_finrank k m a ha,block_finrank k m b hb] at h

/-- The actual relation module, as the kernel of the actual R→M_a,
is isomorphic to the complementary block M_{m-a}. -/
def syzygyKernelEquiv (a : ℕ) (ha : a ≤ m) :
    Block k m (m-a) ≃ₗ[R] LinearMap.ker (q k m a) := by
  let i := (syzygyInclusion k m a ha).codRestrict (LinearMap.ker (q k m a)) (by
    intro y
    exact (syzygy_exact k m a ha _).2 ⟨y,rfl⟩)
  refine LinearEquiv.ofBijective i ⟨?_,?_⟩
  · intro x y h
    exact syzygyInclusion_injective k m a ha (congrArg Subtype.val h)
  · intro x
    obtain ⟨y,hy⟩ := (syzygy_exact k m a ha x.val).1 x.property
    exact ⟨y,Subtype.ext hy⟩

/-- The block length after n iterations of taking the actual cyclic
quotient's relation module. -/
def iterLength (a n : ℕ) : ℕ := if n % 2 = 0 then a else m-a

theorem iterLength_le (a n : ℕ) (ha : a ≤ m) : iterLength m a n ≤ m := by
  unfold iterLength
  split <;> omega

theorem iterLength_next (a n : ℕ) (ha : a ≤ m) :
    iterLength m a (n+1) = m - iterLength m a n := by
  unfold iterLength
  split <;> split <;> omega

/-- Each step is given by an actual linear isomorphism from the next
block onto the genuine kernel, not just a recurrence of sizes. -/
def iterSyzygyStep (a n : ℕ) (ha : a ≤ m) :
    Block k m (iterLength m a (n+1)) ≃ₗ[R]
      LinearMap.ker (q k m (iterLength m a n)) := by
  rw [iterLength_next m a n ha]
  exact syzygyKernelEquiv k m (iterLength m a n) (iterLength_le m a n ha)

/-- A positive period is defined by an actual isomorphism with the
initial block after the given number of relation-module replacements. -/
def PositivePeriods (a : ℕ) : Set ℕ :=
  {n | 0 < n ∧ Nonempty (Block k m a ≃ₗ[R] Block k m (iterLength m a n))}

def minimalPeriod (a : ℕ) : ℕ := if 2*a = m then 1 else 2

/-- One is a period exactly when the complementary block has the same length. -/
theorem one_period_iff (a : ℕ) (ha : a ≤ m) :
    1 ∈ PositivePeriods k m a ↔ 2*a = m := by
  constructor
  · rintro ⟨_,⟨f⟩⟩
    have h := block_length_eq_of_iso k m a (iterLength m a 1) ha (iterLength_le m a 1 ha) f
    simp [iterLength] at h
    omega
  · intro h
    refine ⟨by decide, ⟨?_⟩⟩
    have he : iterLength m a 1 = a := by simp [iterLength]; omega
    rw [he]

/-- The true minimum positive period is one iff 2a=m, otherwise two. -/
theorem minimalPeriod_isLeast (a : ℕ) (ha : a ≤ m) :
    IsLeast (PositivePeriods k m a) (minimalPeriod m a) := by
  by_cases h : 2*a = m
  · rw [minimalPeriod,if_pos h]
    exact ⟨(one_period_iff k m a ha).2 h,fun n hn => hn.1⟩
  · rw [minimalPeriod,if_neg h]
    constructor
    · refine ⟨by decide, ⟨?_⟩⟩
      change Block k m a ≃ₗ[R] Block k m a
      exact LinearEquiv.refl _ _
    · intro n hn
      by_contra! hn'
      have hn0 := hn.1
      have hn1 : n = 1 := by omega
      exact h ((one_period_iff k m a ha).1 (hn1 ▸ hn))

/-- Any positive power image is a submodule of the image of
multiplication by x. -/
theorem power_range_le_x_range (d b : ℕ) (hd : 1 ≤ d) :
    LinearMap.range (blockMul k m d b) ≤ LinearMap.range (blockMul k m 1 b) := by
  rintro _ ⟨y,rfl⟩
  obtain ⟨p,rfl⟩ := block_proj_surj k m b y
  refine ⟨blockMul k m (d-1) b (blockProj k m b p),?_⟩
  rw [blockMul_proj,blockMul_proj,blockMul_proj,← mul_assoc,← pow_add,show 1+(d-1)=d by omega]

/-- The distinguished generator of a nonzero block has nonzero
constant coefficient: it is not in xM_b. -/
theorem gen_not_x_range (b : ℕ) (hb : b ≤ m) (hb0 : 1 ≤ b) :
    gen k m b ∉ LinearMap.range (blockMul k m 1 b) := by
  intro h
  change blockProj k m b 1 ∈ LinearMap.range (blockMul k m 1 b) at h
  rw [blockMul_range_proj k m 1 b hb,Nat.min_eq_right hb0,pow_one,Polynomial.X_dvd_iff] at h
  simp at h

/-- Maps from the shorter block to the longer block take its generator
into the actual x^(v-u) image, as dictated by its annihilator. -/
theorem map_short_to_long_gen (u v : ℕ) (hv : v ≤ m)
    (f : Block k m u →ₗ[R] Block k m v) :
    f (gen k m u) ∈ LinearMap.range (blockMul k m (v-u) v) := by
  rw [← blockMul_kernel_eq_range k m u v hv]
  exact (blockHomEval k m u v f).2

/-- Any composite through a strictly longer block sends the generator
back into xM_u. -/
theorem composite_long_gen_in_x_range (u v : ℕ) (huv : u < v) (hv : v ≤ m)
    (f : Block k m u →ₗ[R] Block k m v)
    (g : Block k m v →ₗ[R] Block k m u) :
    (g.comp f) (gen k m u) ∈ LinearMap.range (blockMul k m 1 u) := by
  obtain ⟨z,hz⟩ := map_short_to_long_gen k m u v hv f
  apply power_range_le_x_range k m (v-u) u (by omega)
  refine ⟨g z,?_⟩
  change (x k m)^(v-u) • g z = g (f (gen k m u))
  rw [← hz]
  exact (g.map_smul _ _).symm

/-- Actual maps factoring through any finite-rank free module, expressed
for an arbitrary source block rather than its complementary index. -/
def FactorsFreeSource (u v : ℕ) (f : Block k m u →ₗ[R] Block k m v) : Prop :=
  ∃ n : ℕ, ∃ i : Block k m u →ₗ[R] (Fin n → R),
    ∃ j : (Fin n → R) →ₗ[R] Block k m v, j.comp i = f

/-- The factorization relation stated with the source length is exactly
equality in the previously constructed actual stable Hom quotient. -/
theorem actual_stable_class_eq (a b : ℕ) (ha : a ≤ m)
    (f g : Block k m (m-a) →ₗ[R] Block k m b) :
    (Submodule.Quotient.mk f : StableHom k m a b ha) = Submodule.Quotient.mk g ↔
      FactorsFreeSource k m (m-a) b (f-g) :=
  stableHom_eq_iff_difference_factors k m a b ha f g

/-- The value at 1 of a map factoring through any finite free module is
a multiple of x^(m-u). This is the actual factorization characterization
from the preceding independent result (not a new hypothesis). -/
theorem free_factor_gen_in_range (u v : ℕ) (hu : u ≤ m)
    (f : Block k m u →ₗ[R] Block k m v) (hf : FactorsFreeSource k m u v f) :
    f (gen k m u) ∈ LinearMap.range (blockMul k m (m-u) v) := by
  have he : ∃ a : ℕ, a ≤ m ∧ m-a = u := ⟨m-u,by omega,Nat.sub_sub_self hu⟩
  obtain ⟨a,ha,ha'⟩ := he
  subst u
  have hf' : factorsFiniteFree k m a v f := hf
  obtain ⟨L,hL⟩ := (restrictHom_range_iff_factors k m a v ha f).2 hf'
  rw [← hL,Nat.sub_sub_self ha]
  exact ⟨L 1,(restrictHom_eval k m a v ha L).symm⟩

/-- No composite through a longer nonfree block can be the identity
modulo finite free factorization on the shorter nonzero block. -/
theorem no_stable_left_inverse_for_shorter (u v : ℕ) (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ m)
    (f : Block k m u →ₗ[R] Block k m v) (g : Block k m v →ₗ[R] Block k m u) :
    ¬ FactorsFreeSource k m u u (g.comp f - LinearMap.id) := by
  intro h
  have hgf := composite_long_gen_in_x_range k m u v huv hv f g
  have hd := free_factor_gen_in_range k m u u (by omega) _ h
  have hd' := power_range_le_x_range k m (m-u) u (by omega) hd
  have hgen := (LinearMap.range (blockMul k m 1 u)).sub_mem hgf hd'
  change (g.comp f) (gen k m u) - ((g.comp f) (gen k m u) - gen k m u) ∈
    LinearMap.range (blockMul k m 1 u) at hgen
  rw [sub_sub_cancel] at hgen
  exact gen_not_x_range k m u (by omega) hu hgen

/-- Being isomorphic in the stable Hom category means the two
composites of actual representatives differ from the identity by
actual maps through finite free modules. This is the morphism quotient
relation proved in TruncatedStableHom. -/
def StableIso (u v : ℕ) : Prop :=
  ∃ f : Block k m u →ₗ[R] Block k m v, ∃ g : Block k m v →ₗ[R] Block k m u,
    FactorsFreeSource k m u u (g.comp f - LinearMap.id) ∧
    FactorsFreeSource k m v v (f.comp g - LinearMap.id)

/-- Distinct nonzero nonfree blocks remain nonisomorphic in the actual
stable Hom category. The proof uses either composite on the shorter block. -/
theorem distinct_blocks_not_stable_iso (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hum : u < m) (hvm : v < m) (hne : u ≠ v) :
    ¬ StableIso k m u v := by
  rintro ⟨f,g,hgf,hfg⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact no_stable_left_inverse_for_shorter k m u v hu h (by omega) f g hgf
  · exact no_stable_left_inverse_for_shorter k m v u hv h (by omega) g f hfg

/-- In particular, the distinct complementary lengths in the minimal
period-two cyclic syzygy sequence cannot become isomorphic stably. -/
theorem complementary_blocks_not_stable_iso (a : ℕ) (ha0 : 1 ≤ a) (ha : a < m)
    (hne : a ≠ m-a) : ¬ StableIso k m a (m-a) :=
  distinct_blocks_not_stable_iso k m a (m-a) ha0 (by omega) ha (by omega) hne

end

end MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
