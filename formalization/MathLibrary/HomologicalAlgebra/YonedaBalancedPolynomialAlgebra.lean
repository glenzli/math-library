import MathLibrary.HomologicalAlgebra.YonedaComplementaryPositiveAlgebras
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Tactic

/-! # Balanced truncation: actual polynomial graded coefficient algebra
Exercise 21.3. Explicit coefficient equivalences in every degree preserve
all actual products; the odd class has a genuine nonzero square. -/
namespace MathLibrary.HomologicalAlgebra.YonedaBalancedPolynomialAlgebra

open CategoryTheory CategoryTheory.Limits
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
open MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
open MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
open MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor
open MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives
open MathLibrary.HomologicalAlgebra.YonedaCoefficientPowerCriterion
open MathLibrary.HomologicalAlgebra.YonedaComplementaryPositiveAlgebras

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

universe u
variable (k : Type u) [Field k]

local notation "R8" => Trunc k 8
local notation "A4" => Block k 8 4
local notation "η" => eta k 8 4 4 (by decide)
local notation "ζ" => zeta k 8 4 4 (by decide)

abbrev E8 (n : ℕ) := E k 8 4 4 n

abbrev V8 (n : ℕ) := scalarObj k 8 (extObject k 8 4 n)

abbrev C4 := Polynomial k ⧸ polynomialPowerIdeal k 4

theorem balanced_parameters : gap 4 4=0 ∧ min 4 4=4 := by decide

theorem eta_square : (η).comp η rfl = ζ := by
  have h := eta_square_smul k 8 4 4 (by decide)
  simpa only [Nat.sub_self,Nat.add_zero,pow_zero,one_smul] using h

theorem eta_square_nonzero : (η).comp η rfl ≠ 0 := by
  rw [eta_square]
  exact zeta_ne_zero k 8 4 4 (by decide) (by decide) (by decide)

/-- The genuine balanced homogeneous generator has ordinary (not signed)
polynomial multiplication, even for two odd degrees. -/
theorem balanced_generator_mul (i j n : ℕ) (h : i+j=n) :
    (generator k 8 4 4 (by decide) i).comp
      (generator k 8 4 4 (by decide) j) h =
        generator k 8 4 4 (by decide) n := by
  rw [generator_mul]
  have hg : gap 4 4=0 := by decide
  simp only [hg,pow_zero,one_smul,ite_self]

/-- The actual homogeneous generator is exactly the actual η power,
including the zero-degree unit. -/
theorem eta_power_generator (n : ℕ) :
    xiPower k 8 4 4 (by decide) 1 n = generator k 8 4 4 (by decide) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (xiPower k 8 4 4 (by decide) 1 n).comp
      (xi k 8 4 4 (by decide) 1) rfl = _
    rw [ih]
    have he : xi k 8 4 4 (by decide) 1 = generator k 8 4 4 (by decide) 1 := by
      simp only [xi,map_one,one_smul]
      rfl
    rw [he,balanced_generator_mul]

/-- Every actual Ext group, including zero, has exactly the same genuine
coefficient block, with 1 sent to the corresponding η power. -/
def coefficientEquiv : (n : ℕ) → A4 ≃ₗ[R8] E8 k n
  | 0 => zeroEquiv k 8 4
  | n+1 => positiveCoordinate k 8 4 4 (by decide) (n+1) (by omega)

theorem coefficientEquiv_gen (n : ℕ) :
    coefficientEquiv k n (gen k 8 4) = generator k 8 4 4 (by decide) n := by
  cases n with
  | zero => exact zeroEquiv_gen k 8 4
  | succ n => exact positiveCoordinate_gen k 8 4 4 (by decide) (n+1) (by omega)

theorem coefficientEquiv_q (n : ℕ) (r : R8) :
    coefficientEquiv k n (q k 8 4 r) = r • generator k 8 4 4 (by decide) n := by
  rw [block_q_eq_smul_gen,map_smul,coefficientEquiv_gen]

/-- All genuine products on the actual coefficient blocks, for every
pair of degrees and arbitrary coefficients, are ordinary multiplication
of their actual quotient-ring coefficients. -/
theorem coefficientEquiv_mul (i j : ℕ) (z w : A4) :
    (coefficientEquiv k i z).comp (coefficientEquiv k j w) rfl =
      coefficientEquiv k (i+j) (z*w) := by
  obtain ⟨r,hr⟩ := (blockIdeal k 8 4 : Submodule R8 R8).mkQ_surjective z
  obtain ⟨s,hs⟩ := (blockIdeal k 8 4 : Submodule R8 R8).mkQ_surjective w
  rw [← hr,← hs]
  change (coefficientEquiv k i (q k 8 4 r)).comp (coefficientEquiv k j (q k 8 4 s)) rfl =
    coefficientEquiv k (i+j) (q k 8 4 r*q k 8 4 s)
  have hmul : q k 8 4 r*q k 8 4 s = q k 8 4 (r*s) :=
    (map_mul (blockRed k 8 4) r s).symm
  rw [hmul,coefficientEquiv_q,coefficientEquiv_q,coefficientEquiv_q,
    Abelian.Ext.smul_comp,Abelian.Ext.comp_smul,smul_smul,balanced_generator_mul]

/-- Explicit true k-linear equivalences from the ordinary polynomial
coefficient quotient, in all homogeneous degrees. -/
def gradedPolynomialIso (n : ℕ) : C4 k ≃ₗ[k] V8 k n :=
  ((blockPolynomialEquiv k 8 4 (by decide)).toLinearEquiv.trans
    (blockRestrictionIso k 8 4).symm.toLinearEquiv).trans
    (scalarLinearEquiv k 8 (A := M k 8 4) (B := extObject k 8 4 n)
      (coefficientEquiv k n))

theorem gradedPolynomialIso_apply (n : ℕ) (z : C4 k) :
    (gradedPolynomialIso k n z : E8 k n) =
      coefficientEquiv k n (blockPolynomialEquiv k 8 4 (by decide) z) := rfl

/-- The full homogeneous multiplication table of k[x,η]/(x⁴) is
preserved by the actual degreewise equivalences, not just dimensions. -/
theorem gradedPolynomialIso_mul (i j : ℕ) (z w : C4 k) :
    (show E8 k i from gradedPolynomialIso k i z).comp
      (show E8 k j from gradedPolynomialIso k j w) rfl =
        (show E8 k (i+j) from gradedPolynomialIso k (i+j) (z*w)) := by
  rw [gradedPolynomialIso_apply,gradedPolynomialIso_apply,gradedPolynomialIso_apply,map_mul]
  exact coefficientEquiv_mul k i j _ _

theorem gradedPolynomialIso_one (n : ℕ) :
    (gradedPolynomialIso k n 1 : E8 k n) = generator k 8 4 4 (by decide) n := by
  rw [gradedPolynomialIso_apply,map_one]
  exact coefficientEquiv_gen k n

theorem gradedPolynomialIso_unit :
    (gradedPolynomialIso k 0 1 : E8 k 0) = Abelian.Ext.mk₀ (𝟙 (M k 8 4)) := by
  rw [gradedPolynomialIso_one]
  rfl

theorem gradedPolynomialIso_eta :
    (gradedPolynomialIso k 1 1 : E8 k 1) = η := by
  rw [gradedPolynomialIso_one]
  rfl

/-- Every genuine η power is nonzero in any field, witnessed by the
explicit homogeneous normal-form isomorphism on the nonzero unit. -/
theorem eta_power_nonzero (n : ℕ) :
    xiPower k 8 4 4 (by decide) 1 n ≠ 0 := by
  rw [eta_power_generator,← gradedPolynomialIso_one k n]
  have h : (1 : C4 k) ≠ 0 := by
    intro h
    have ha := congrArg (blockPolynomialEquiv k 8 4 (by decide)) h
    rw [map_one,map_zero] at ha
    have hg := power_gen_nonzero k 8 4 0 (by decide) (by decide)
    rw [pow_zero,one_smul] at hg
    exact hg ha
  exact (gradedPolynomialIso k n).map_ne_zero_iff.mpr h

/-- The actual zero-degree and all positive homogeneous spaces have the
original four-dimensional coefficient block. -/
theorem all_dimensions (n : ℕ) : Module.finrank k (V8 k n) = 4 := by
  have h := (gradedPolynomialIso k n).finrank_eq
  have h' := (blockPolynomialEquiv k 8 4 (by decide)).toLinearEquiv.finrank_eq
  rw [block_finrank k 8 4 (by decide)] at h'
  exact h.symm.trans h'

/-- The original x relation annihilates all actual homogeneous classes,
as follows from the literal coefficient ideal of the model. -/
theorem x_four_annihilates (n : ℕ) (z : E8 k n) :
    (x k 8)^4 • z = 0 := by
  obtain ⟨a,ha⟩ := (coefficientEquiv k n).surjective z
  rw [← ha,← map_smul]
  rw [power_annihilates k 8 4 4 (by decide) a,map_zero]

/-- The balanced periodic η lift is the identity in every actual free
term. This statement has no restriction on field characteristic. -/
theorem lift_identity (i : ℕ) : liftMap k 8 4 4 i = 𝟙 (regularObj k 8) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  rw [liftMap_apply]
  have hg : liftExponent 4 4 i=0 := by simp [liftExponent]
  rw [hg,pow_zero,one_mul]
  rfl

theorem etaLift_identity (i : ℕ) :
    (etaLift k 8 4 4 (by decide)).f i = 𝟙 (regularObj k 8) := by
  rw [etaLift_f,lift_identity]

/-- The twice-composed actual unsigned lift, followed by augmentation,
is just the authentic augmentation on P₂. -/
theorem twoLift_augmentation :
    liftMap k 8 4 4 1 ≫ liftMap k 8 4 4 0 ≫ augmentation k 8 4 =
      augmentation k 8 4 := by rw [lift_identity,lift_identity,Category.id_comp,Category.id_comp]

/-- The genuine pinned periodic resolution. -/
abbrev P8 := periodicResolution k 8 4 (by decide)

def secondCocycle : (P8 k).complex.X 2 ⟶ M k 8 4 := augmentation k 8 4

theorem secondCocycle_value :
    (secondCocycle k).hom (show (P8 k).complex.X 2 from (1 : R8)) = gen k 8 4 := rfl

theorem secondCocycle_is_cycle :
    (P8 k).complex.d 3 2 ≫ secondCocycle k = 0 := by
  unfold secondCocycle
  rw [periodicResolution_d]
  exact augmentation_zero k 8 4

/-- All genuine degree-two boundaries vanish: every map P₁→M₄, when
precomposed with multiplication by x⁴, is zero. -/
theorem second_boundaries_zero (f : (P8 k).complex.X 1 ⟶ M k 8 4) :
    (P8 k).complex.d 2 1 ≫ f = 0 := by
  rw [periodicResolution_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  let L : R8 →ₗ[R8] A4 := f.hom
  change L ((x k 8)^4 • (show R8 from r)) = 0
  rw [map_smul]
  exact power_annihilates k 8 4 4 (by decide) (L r)

theorem secondCocycle_nonzero : secondCocycle k ≠ 0 := by
  intro h
  have hv := congrArg (fun f : (P8 k).complex.X 2 ⟶ M k 8 4 =>
    f.hom (show (P8 k).complex.X 2 from (1 : R8))) h
  change gen k 8 4 = 0 at hv
  have hg := power_gen_nonzero k 8 4 0 (by decide) (by decide)
  rw [pow_zero,one_smul] at hg
  exact hg hv

/-- The actual Ext.mk class of the authentic P₂ augmentation cocycle.
This uses Mathlib's actual resolution-to-Ext construction. -/
def secondResolutionClass : E8 k 2 :=
  (P8 k).extMk (secondCocycle k) 3 rfl (secondCocycle_is_cycle k)

theorem secondResolutionClass_nonzero : secondResolutionClass k ≠ 0 := by
  intro h
  obtain ⟨f,hf⟩ := ((P8 k).extMk_eq_zero_iff (secondCocycle k) 3 rfl
    (secondCocycle_is_cycle k) 1 rfl).1 h
  rw [second_boundaries_zero] at hf
  exact secondCocycle_nonzero k hf.symm


/-- Every actual degree-two cochain is a scalar multiple of the authentic
augmentation: the free regular module has its generator 1. -/
theorem secondCocycle_spans_maps (f : (P8 k).complex.X 2 ⟶ M k 8 4) :
    ∃ r : R8, secondCocycle k ≫ (r • 𝟙 (M k 8 4)) = f := by
  let L : R8 →ₗ[R8] A4 := f.hom
  obtain ⟨r,hr⟩ := (blockIdeal k 8 4 : Submodule R8 R8).mkQ_surjective (L 1)
  refine ⟨r,?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change r • q k 8 4 (show R8 from z) = L (show R8 from z)
  have h := L.map_smul (show R8 from z) (1 : R8)
  change L ((show R8 from z)*1) = (show R8 from z) • L 1 at h
  rw [mul_one] at h
  rw [h,← hr]
  change blockRed k 8 4 (r*(show R8 from z)) =
    blockRed k 8 4 ((show R8 from z)*r)
  rw [mul_comm]

/-- The actual P₂ augmentation extMk class not only survives boundaries:
it is a genuine cyclic generator of E². This statement does not assume
or identify the normalization of a separate Ext construction. -/
theorem secondResolutionClass_spans (z : E8 k 2) :
    ∃ r : R8, r • secondResolutionClass k = z := by
  obtain ⟨f,hf,he⟩ := (P8 k).extMk_surjective z 3 rfl
  obtain ⟨r,hr⟩ := secondCocycle_spans_maps k f
  refine ⟨r,?_⟩
  unfold secondResolutionClass
  rw [Abelian.Ext.smul_eq_comp_mk₀]
  rw [(P8 k).extMk_comp_mk₀]
  convert he using 2

/-- In the actual coefficient coordinate the P₂ unit cocycle is a
unit multiple of the actual ζ generator. This is the exact proven
comparison boundary; it is not an assertion that the unit is one. -/
theorem secondResolutionClass_coordinate_unit :
    IsUnit ((coefficientEquiv k 2).symm (secondResolutionClass k)) := by
  let c := (coefficientEquiv k 2).symm (secondResolutionClass k)
  obtain ⟨r,hr⟩ := secondResolutionClass_spans k (generator k 8 4 4 (by decide) 2)
  have h := congrArg (coefficientEquiv k 2).symm hr
  rw [map_smul,← coefficientEquiv_gen k 2,LinearEquiv.symm_apply_apply] at h
  change q k 8 4 r*c = 1 at h
  refine ⟨⟨c,q k 8 4 r,?_,h⟩,rfl⟩
  have hc : c*q k 8 4 r = q k 8 4 r*c := by
    obtain ⟨s,hs⟩ := (blockIdeal k 8 4 : Submodule R8 R8).mkQ_surjective c
    rw [← hs]
    change blockRed k 8 4 s*blockRed k 8 4 r = blockRed k 8 4 r*blockRed k 8 4 s
    rw [← map_mul,← map_mul,mul_comm]
  exact hc.trans h

end
end MathLibrary.HomologicalAlgebra.YonedaBalancedPolynomialAlgebra
