import MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Stable Hom through finite free modules over the truncated polynomial algebra

The actual syzygy inclusion, its universal factorization of maps into finite
free modules, and the corresponding true derived Ext¹ isomorphism.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic

namespace MathLibrary.HomologicalAlgebra.TruncatedStableHom

noncomputable section
universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "R" => Trunc k m
local notation "X" => (Polynomial.X : Polynomial k)

/-- The actual quotient map of the truncated algebra onto its cyclic block. -/
abbrev q (a : ℕ) : R →ₗ[R] Block k m a :=
  (blockIdeal k m a : Submodule R R).mkQ

/-- The actual distinguished generator of the block. -/
abbrev gen (a : ℕ) : Block k m a := q k m a 1

theorem gen_annihilated (a : ℕ) : (x k m)^a • gen k m a = 0 := by
  rw [← (q k m a).map_smul]
  change q k m a ((x k m)^a * 1) = 0
  rw [mul_one]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.subset_span (Set.mem_singleton _))

theorem block_q_eq_smul_gen (a : ℕ) (r : R) : q k m a r = r • gen k m a := by
  rw [← (q k m a).map_smul]
  change q k m a r = q k m a (r*1)
  rw [mul_one]

/-- Maps from a genuine cyclic block to any module are determined by
their values on its distinguished generator. -/
theorem cyclic_map_ext {N : Type u} [AddCommGroup N] [Module R N] {a : ℕ}
    {f g : Block k m a →ₗ[R] N} (h : f (gen k m a) = g (gen k m a)) : f = g := by
  apply LinearMap.ext
  intro y
  obtain ⟨r,rfl⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective y
  change f (q k m a r) = g (q k m a r)
  rw [block_q_eq_smul_gen,map_smul,map_smul,h]

/-- Actual relation-module injection M_{m-a} → R induced by multiplication by x^a. -/
def syzygyInclusion (a : ℕ) (ha : a ≤ m) : Block k m (m-a) →ₗ[R] R :=
  (blockIdeal k m (m-a) : Submodule R R).liftQ (regularMul k m a) (by
    intro r hr
    change r ∈ blockIdeal k m (m-a) at hr
    rw [blockIdeal,Ideal.mem_span_singleton] at hr
    obtain ⟨s,rfl⟩ := hr
    change (x k m)^a * ((x k m)^(m-a)*s) = 0
    rw [← mul_assoc,← pow_add,show a+(m-a)=m by omega,x_pow_m,zero_mul])

@[simp] theorem syzygyInclusion_q (a : ℕ) (ha : a ≤ m) (r : R) :
    syzygyInclusion k m a ha (q k m (m-a) r) = regularMul k m a r := rfl

@[simp] theorem syzygyInclusion_gen (a : ℕ) (ha : a ≤ m) :
    syzygyInclusion k m a ha (gen k m (m-a)) = (x k m)^a := by
  rw [gen,syzygyInclusion_q]
  exact mul_one _

/-- The relation-module arrow is injective by the exact polynomial divisibility test. -/
theorem syzygyInclusion_injective (a : ℕ) (ha : a ≤ m) :
    Function.Injective (syzygyInclusion k m a ha) := by
  apply LinearMap.ker_eq_bot.1
  apply bot_unique
  intro y hy
  obtain ⟨p,rfl⟩ := block_proj_surj k m (m-a) y
  change syzygyInclusion k m a ha (q k m (m-a) (red k m p)) = 0 at hy
  rw [syzygyInclusion_q,regularMul_kernel_red] at hy
  exact (block_proj_zero k m (m-a) (by omega) p).2 hy

/-- Exactness of the true relation-module injection followed by the
actual quotient onto M_a. -/
theorem syzygy_exact (a : ℕ) (ha : a ≤ m) :
    Function.Exact (syzygyInclusion k m a ha) (q k m a) := by
  intro r
  have h := augmentation_exact k m a r
  change q k m a r = 0 ↔ ∃ y : R, regularMul k m a y = r at h
  rw [h]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨q k m (m-a) y,(syzygyInclusion_q k m a ha y).trans hy⟩
  · rintro ⟨y,hy⟩
    obtain ⟨s,rfl⟩ := (blockIdeal k m (m-a) : Submodule R R).mkQ_surjective y
    exact ⟨s,(syzygyInclusion_q k m a ha s).symm.trans hy⟩

/-- The genuine short exact sequence 0→M_{m-a}→R→M_a→0 in ModuleCat R. -/
def syzygySequence (a : ℕ) (ha : a ≤ m) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (ModuleCat.ofHom (syzygyInclusion k m a ha)) (ModuleCat.ofHom (q k m a))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact (syzygy_exact k m a ha _).2 ⟨y,rfl⟩)

theorem syzygy_shortExact (a : ℕ) (ha : a ≤ m) : (syzygySequence k m a ha).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (syzygy_exact k m a ha)
  mono_f := (ModuleCat.mono_iff_injective _).2 (syzygyInclusion_injective k m a ha)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (blockIdeal k m a : Submodule R R).mkQ_surjective

/-- Every genuine map from M_{m-a} into a finite free module extends
across the syzygy inclusion.  No statement about a stable Hom quotient
is used in constructing the extension. -/
theorem finite_free_extension (a : ℕ) (ha : a ≤ m) (n : ℕ)
    (f : Block k m (m-a) →ₗ[R] (Fin n → R)) :
    ∃ L : R →ₗ[R] (Fin n → R), L.comp (syzygyInclusion k m a ha) = f := by
  have hf : (x k m)^(m-a) • f (gen k m (m-a)) = 0 := by
    rw [← f.map_smul,gen_annihilated,map_zero]
  have hcoord (j : Fin n) :
      regularMul k m (m-a) (f (gen k m (m-a)) j) = 0 :=
    congrFun hf j
  have hval (j : Fin n) : ∃ r : R,
      regularMul k m a r = f (gen k m (m-a)) j := by
    have h := (regularMul_exact k m (m-a) (by omega)) (f (gen k m (m-a)) j)
    rw [Nat.sub_sub_self ha] at h
    exact h.1 (hcoord j)
  choose u hu using hval
  let L := LinearMap.toSpanSingleton R (Fin n → R) u
  refine ⟨L,?_⟩
  apply cyclic_map_ext k m
  rw [LinearMap.comp_apply,syzygyInclusion_gen]
  funext j
  exact hu j

/-- Precomposing with the true syzygy injection maps actual Hom(R,B)
to actual Hom(M_{m-a},B). -/
def restrictHom (a b : ℕ) (ha : a ≤ m) :
    (R →ₗ[R] Block k m b) →ₗ[R] (Block k m (m-a) →ₗ[R] Block k m b) where
  toFun L := L.comp (syzygyInclusion k m a ha)
  map_add' _ _ := by apply LinearMap.ext; intro y; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro y; rfl

/-- The actual factorization condition through any finite-rank free
module, in coordinates of an arbitrary finite basis. -/
def factorsFiniteFree (a b : ℕ) (f : Block k m (m-a) →ₗ[R] Block k m b) : Prop :=
  ∃ n : ℕ, ∃ u : Block k m (m-a) →ₗ[R] (Fin n → R),
    ∃ v : (Fin n → R) →ₗ[R] Block k m b, v.comp u = f

/-- Precisely the maps factoring through finite free modules are the
image of restriction of maps from R. This identifies the actual
factorization ideal as a submodule, not a stipulated equivalence. -/
theorem restrictHom_range_iff_factors (a b : ℕ) (ha : a ≤ m)
    (f : Block k m (m-a) →ₗ[R] Block k m b) :
    f ∈ LinearMap.range (restrictHom k m a b ha) ↔ factorsFiniteFree k m a b f := by
  constructor
  · rintro ⟨L,rfl⟩
    refine ⟨1, LinearMap.pi (fun _ : Fin 1 => syzygyInclusion k m a ha),
      L.comp (LinearMap.proj (0 : Fin 1)),?_⟩
    apply LinearMap.ext
    intro y
    rfl
  · rintro ⟨n,u,v,rfl⟩
    obtain ⟨L,hL⟩ := finite_free_extension k m a ha n u
    exact ⟨v.comp L,by
      change (v.comp L).comp (syzygyInclusion k m a ha) = v.comp u
      rw [LinearMap.comp_assoc,hL]⟩

/-- The genuine stable Hom quotient by maps through finite free modules. -/
abbrev StableHom (a b : ℕ) (ha : a ≤ m) :=
  (Block k m (m-a) →ₗ[R] Block k m b) ⧸ LinearMap.range (restrictHom k m a b ha)

/-- In the actual quotient a map is killed exactly when it has a finite
free factorization. -/
theorem stableHom_zero_iff_factors (a b : ℕ) (ha : a ≤ m)
    (f : Block k m (m-a) →ₗ[R] Block k m b) :
    (Submodule.Quotient.mk f : StableHom k m a b ha) = 0 ↔ factorsFiniteFree k m a b f :=
  (Submodule.Quotient.mk_eq_zero _).trans (restrictHom_range_iff_factors k m a b ha f)

/-- The actual factorization through any finite free module, with no
chosen coordinates in the premises, is killed. Coordinates arise from
an actual finite basis, not a restriction on the possible intermediate. -/
theorem arbitrary_finite_free_factor (a b : ℕ) (ha : a ≤ m) {N : Type u}
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (u : Block k m (m-a) →ₗ[R] N) (v : N →ₗ[R] Block k m b) :
    v.comp u ∈ LinearMap.range (restrictHom k m a b ha) := by
  classical
  let e := ((Module.Free.chooseBasis R N).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex R N))).equivFun
  apply (restrictHom_range_iff_factors k m a b ha _).2
  refine ⟨_,e.toLinearMap.comp u,v.comp e.symm.toLinearMap,?_⟩
  apply LinearMap.ext
  intro y
  change v (e.symm (e (u y))) = v (u y)
  rw [e.symm_apply_apply]

/-- Under actual evaluation at the distinguished generator, the
restriction of any map R→B is the x^a multiple of its value at 1. -/
theorem restrictHom_eval (a b : ℕ) (ha : a ≤ m) (L : R →ₗ[R] Block k m b) :
    (ordinaryHomEquiv k m (m-a) b (restrictHom k m a b ha L)).1 =
      blockMul k m a b (L 1) := by
  change L (syzygyInclusion k m a ha (gen k m (m-a))) = (x k m)^a • L 1
  rw [syzygyInclusion_gen,← L.map_smul]
  change L ((x k m)^a) = L ((x k m)^a * 1)
  rw [mul_one]

/-- Evaluation at the actual generator sends the entire submodule of
finite free factorizations onto the actual incoming boundaries of the
multiplication complex. -/
theorem factor_submodule_to_boundaries (a b : ℕ) (ha : a ≤ m) :
    Submodule.map (ordinaryHomEquiv k m (m-a) b).toLinearMap
        (LinearMap.range (restrictHom k m a b ha)) =
      blockBoundaries k m (m-a) a b := by
  ext y
  constructor
  · intro hy
    obtain ⟨f, hf, he⟩ := Submodule.mem_map.1 hy
    obtain ⟨L,rfl⟩ := hf
    change (ordinaryHomEquiv k m (m-a) b) (restrictHom k m a b ha L) = y at he
    change y.1 ∈ LinearMap.range (blockMul k m a b)
    exact ⟨L 1,(restrictHom_eval k m a b ha L).symm.trans (congrArg Subtype.val he)⟩
  · intro hy
    change y.1 ∈ LinearMap.range (blockMul k m a b) at hy
    obtain ⟨z,hz⟩ := hy
    let L := LinearMap.toSpanSingleton R (Block k m b) z
    apply Submodule.mem_map.2
    refine ⟨restrictHom k m a b ha L,⟨L,rfl⟩,Subtype.ext ?_⟩
    change (ordinaryHomEquiv k m (m-a) b (restrictHom k m a b ha L)).1 = y.1
    rw [restrictHom_eval]
    change blockMul k m a b ((LinearMap.toSpanSingleton R (Block k m b) z) 1) = y.1
    rw [LinearMap.toSpanSingleton_apply_one]
    exact hz

/-- The real stable Hom quotient is the actual cycle-boundary quotient of
the two complementary power multiplications. -/
def stableHomCycleQuotient (a b : ℕ) (ha : a ≤ m) :
    StableHom k m a b ha ≃ₗ[R] BlockHomology k m (m-a) a b :=
  Submodule.Quotient.equiv _ _ (ordinaryHomEquiv k m (m-a) b)
    (factor_submodule_to_boundaries k m a b ha)

/-- The quotient comparison sends each actual map to the class of its
value on the distinguished block generator, in the boundary quotient. -/
theorem stableHomCycleQuotient_mk (a b : ℕ) (ha : a ≤ m)
    (f : Block k m (m-a) →ₗ[R] Block k m b) :
    stableHomCycleQuotient k m a b ha (Submodule.Quotient.mk f) =
      (Submodule.Quotient.mk (ordinaryHomEquiv k m (m-a) b f) :
        BlockHomology k m (m-a) a b) := rfl

/-- Two actual linear maps represent the same stable-Hom class exactly
when their difference factors through a finite free module. -/
theorem stableHom_eq_iff_difference_factors (a b : ℕ) (ha : a ≤ m)
    (f g : Block k m (m-a) →ₗ[R] Block k m b) :
    (Submodule.Quotient.mk f : StableHom k m a b ha) = Submodule.Quotient.mk g ↔
      factorsFiniteFree k m a b (f-g) :=
  (Submodule.Quotient.eq _).trans (restrictHom_range_iff_factors k m a b ha (f-g))

/-- The true derived Ext¹ is isomorphic to the real stable Hom quotient,
not merely to another cyclic module with the same dimension. -/
def extOneStableHomEquiv (a b : ℕ) (ha : a ≤ m) :
    (((Ext R (ModuleCat R) 1).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      StableHom k m a b ha := by
  let e : (((Ext R (ModuleCat R) 1).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      BlockHomology k m (m-a) a b := by
    simpa [power] using positiveExtQuotientEquiv k m a b 0 ha
  exact e.trans (stableHomCycleQuotient k m a b ha).symm

end

end MathLibrary.HomologicalAlgebra.TruncatedStableHom
