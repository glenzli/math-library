import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace MathLibrary.InvariantTheory

open Module

section LinearDegeneration

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Math Workspace anchor: h-099e827024549cb3

An affine family follows the internal change-of-basis orbit at every nonzero parameter.
At zero both factor ranks equal the rank of the common composite. -/
theorem exists_pairing_rank_degeneration (A : U →ₗ[K] V) (B : V →ₗ[K] W) :
    ∃ (A₀ A₁ : U →ₗ[K] V) (B₀ B₁ : V →ₗ[K] W),
      (∀ t : K, t ≠ 0 → ∃ g : V ≃ₗ[K] V,
        g.toLinearMap.comp A = A₀ + t • A₁ ∧
          B.comp g.symm.toLinearMap = B₀ + t • B₁) ∧
      (∀ t : K, (B₀ + t • B₁).comp (A₀ + t • A₁) = B.comp A) ∧
      finrank K A₀.range = finrank K (B.comp A).range ∧
      finrank K B₀.range = finrank K (B.comp A).range := by
  let b := B.domRestrict A.range
  obtain ⟨S, hTS⟩ := b.ker.exists_isCompl
  obtain ⟨Z, hRZ⟩ := A.range.exists_isCompl
  let eST := S.prodEquivOfIsCompl b.ker hTS.symm
  let eRZ := A.range.prodEquivOfIsCompl Z hRZ
  let e := (eST.prodCongr (LinearEquiv.refl K Z)).trans eRZ
  -- Use the two successive splittings to read the three coordinates.
  let a := eST.symm.toLinearMap.comp A.rangeRestrict
  let aS := (LinearMap.fst K S b.ker).comp a
  let aT := (LinearMap.snd K S b.ker).comp a
  let iS := A.range.subtype.comp S.subtype
  let iT := A.range.subtype.comp b.ker.subtype
  let pS := (LinearMap.fst K S b.ker).comp
    ((LinearMap.fst K (S × b.ker) Z).comp e.symm.toLinearMap)
  let pZ := (LinearMap.snd K (S × b.ker) Z).comp e.symm.toLinearMap
  let bS := B.comp iS
  let bZ := B.comp Z.subtype
  let A₀ := iS.comp aS
  let A₁ := iT.comp aT
  let B₀ := bS.comp pS
  let B₁ := bZ.comp pZ
  have blocks (s : S) (x : b.ker) (z : Z) :
      e ((s, x), z) = iS s + iT x + (z : V) := by
    simp [e, eST, eRZ, iS, iT]
  have A_blocks (u : U) : e ((aS u, aT u), 0) = A u := by
    change eRZ (eST (eST.symm (A.rangeRestrict u)), (0 : Z)) = A u
    simp [eRZ]
  have B_blocks (s : S) (x : b.ker) (z : Z) :
      B (e ((s, x), z)) = bS s + bZ z := by
    have hx : B (iT x) = 0 := LinearMap.mem_ker.mp x.property
    rw [blocks, map_add, map_add, hx, add_zero]
    rfl
  have familyA (t : K) (u : U) :
      (A₀ + t • A₁) u = e ((aS u, t • aT u), 0) := by
    simp [blocks, A₀, A₁]
  have familyB (t : K) (s : S) (x : b.ker) (z : Z) :
      (B₀ + t • B₁) (e ((s, x), z)) = bS s + t • bZ z := by
    simp [B₀, B₁, pS, pZ]
  have composite : B.comp A = bS.comp aS := by
    ext u
    change B (A u) = bS (aS u)
    rw [← A_blocks u, B_blocks, map_zero, add_zero]
  have haS : Function.Surjective aS := by
    intro s
    obtain ⟨u, hu⟩ := A.surjective_rangeRestrict (eST (s, 0))
    refine ⟨u, ?_⟩
    change (eST.symm (A.rangeRestrict u)).1 = s
    rw [hu, eST.symm_apply_apply]
  have hpS : Function.Surjective pS := fun s => ⟨e ((s, 0), 0), by simp [pS]⟩
  have hiS : Function.Injective iS := Subtype.val_injective.comp Subtype.val_injective
  have hbS : Function.Injective bS := by
    rw [← LinearMap.ker_eq_bot]
    change LinearMap.ker (b.comp S.subtype) = ⊥
    rw [LinearMap.ker_comp]
    exact Submodule.disjoint_iff_comap_eq_bot.mp hTS.symm.disjoint
  have hC_range : (B.comp A).range = bS.range := by
    rw [composite, LinearMap.range_comp_of_range_eq_top bS (LinearMap.range_eq_top.mpr haS)]
  refine ⟨A₀, A₁, B₀, B₁, ?_, ?_, ?_, ?_⟩
  · intro t ht
    let scaleBlocks :=
      ((LinearEquiv.refl K S).prodCongr (LinearEquiv.smulOfNeZero K b.ker t ht)).prodCongr
        (LinearEquiv.smulOfNeZero K Z t⁻¹ (inv_ne_zero ht))
    let g := (e.symm.trans scaleBlocks).trans e
    have g_blocks (s : S) (x : b.ker) (z : Z) :
        g (e ((s, x), z)) = e ((s, t • x), t⁻¹ • z) := by
      simp [g, scaleBlocks, LinearEquiv.prodCongr_apply]
    refine ⟨g, ?_, ?_⟩
    · ext u
      change g (A u) = (A₀ + t • A₁) u
      rw [← A_blocks u, g_blocks, familyA, smul_zero]
    · have commute : (B₀ + t • B₁).comp g.toLinearMap = B := by
        ext v
        obtain ⟨⟨⟨s, x⟩, z⟩, rfl⟩ := e.surjective v
        change (B₀ + t • B₁) (g (e ((s, x), z))) = B (e ((s, x), z))
        rw [g_blocks, familyB, B_blocks, map_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]
      ext v
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
        (LinearMap.congr_fun commute (g.symm v)).symm
  · intro t
    rw [composite]
    ext u
    change (B₀ + t • B₁) ((A₀ + t • A₁) u) = bS (aS u)
    rw [familyA, familyB, map_zero, smul_zero, add_zero]
  · change finrank K (iS.comp aS).range = _
    rw [hC_range, LinearMap.range_comp_of_range_eq_top iS (LinearMap.range_eq_top.mpr haS),
      LinearMap.finrank_range_of_inj hiS, LinearMap.finrank_range_of_inj hbS]
  · change finrank K (bS.comp pS).range = _
    rw [hC_range, LinearMap.range_comp_of_range_eq_top bS (LinearMap.range_eq_top.mpr hpS)]

end LinearDegeneration

private theorem affine_path_origin_in_closure {K σ : Type*} [Field K] [Infinite K]
    (origin direction : σ → K) (S : Set (σ → K))
    (h : ∀ t : K, t ≠ 0 → origin + t • direction ∈ S) :
    origin ∈ @closure (σ → K)
      (TopologicalSpace.induced (MvPolynomial.pointToPoint (k := K)) inferInstance) S := by
  have originZeros : origin ∈ MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K S) := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    -- Substitution along an affine path gives a polynomial in its parameter.
    let q := MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (origin i) + Polynomial.X * Polynomial.C (direction i)) p
    have hEval (t : K) : q.eval t = MvPolynomial.aeval (origin + t • direction) p := by
      change Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C _ p) = _
      rw [MvPolynomial.polynomial_eval_eval₂, MvPolynomial.aeval_def, Algebra.algebraMap_self]
      have hCoeff : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
        ext c
        simp
      rw [hCoeff]
      congr 1
      ext i
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hInfinite : Set.Infinite ({0}ᶜ : Set K) := (Set.finite_singleton (0 : K)).infinite_compl
    have hRoots : Set.Infinite {t | q.IsRoot t} := hInfinite.mono fun t ht => by
      change q.eval t = 0
      rw [hEval]
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hp _ (h t (by simpa using ht))
    have hq := Polynomial.eq_zero_of_infinite_isRoot q hRoots
    simpa [hq] using (hEval 0).symm
  rw [closure_induced, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    MvPolynomial.vanishingIdeal_pointToPoint]
  exact MvPolynomial.pointToPoint_zeroLocus_le _ ⟨origin, originZeros, rfl⟩


/-- Matrix entries as coordinates on the product of the two matrix spaces. -/
def pairing_matrix_coordinates {K : Type*} {p n q : ℕ} :
    (Matrix (Fin n) (Fin p) K × Matrix (Fin q) (Fin n) K) ≃
      (((Fin n × Fin p) ⊕ (Fin q × Fin n)) → K) :=
  ((Equiv.curry (Fin n) (Fin p) K).symm.prodCongr (Equiv.curry (Fin q) (Fin n) K).symm).trans
    (Equiv.sumArrowEquivProdArrow (Fin n × Fin p) (Fin q × Fin n) K).symm

/-- Math Workspace anchor: h-099e827024549cb3

For an infinite field, the Zariski closure of the internal change-of-basis orbit contains
a pair in the same fiber whose two ranks equal the rank of the composite. The coordinate
space has the topology induced from the prime spectrum of its coordinate polynomial ring. -/
theorem pairing_rank_minimal_in_zariski_orbit_closure {K : Type*} [Field K] [Infinite K]
    {p n q : ℕ} (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K) :
    ∃ (A₀ : Matrix (Fin n) (Fin p) K) (B₀ : Matrix (Fin q) (Fin n) K),
      B₀ * A₀ = B * A ∧ A₀.rank = (B * A).rank ∧ B₀.rank = (B * A).rank ∧
        pairing_matrix_coordinates (A₀, B₀) ∈
          @closure (((Fin n × Fin p) ⊕ (Fin q × Fin n)) → K)
            (TopologicalSpace.induced (MvPolynomial.pointToPoint (k := K)) inferInstance)
            (Set.range fun g : (Fin n → K) ≃ₗ[K] (Fin n → K) =>
              pairing_matrix_coordinates
                (LinearMap.toMatrix' g.toLinearMap * A, B * LinearMap.toMatrix' g.symm.toLinearMap)) := by
  obtain ⟨a₀, a₁, b₀, b₁, hOrbit, hComp, hrA, hrB⟩ :=
    exists_pairing_rank_degeneration (Matrix.toLin' A) (Matrix.toLin' B)
  have composite₀ : b₀.comp a₀ = (Matrix.toLin' B).comp (Matrix.toLin' A) := by
    simpa only [zero_smul, add_zero] using hComp (0 : K)
  have rankToMatrix {m n : ℕ} (f : (Fin n → K) →ₗ[K] (Fin m → K)) :
      (LinearMap.toMatrix' f).rank = finrank K f.range :=
    congrArg (fun g : (Fin n → K) →ₗ[K] (Fin m → K) => finrank K g.range)
      (Matrix.toLin'_toMatrix' f)
  have rankComposite : finrank K ((Matrix.toLin' B).comp (Matrix.toLin' A)).range = (B * A).rank := by
    rw [← Matrix.toLin'_mul]
    rfl
  refine ⟨LinearMap.toMatrix' a₀, LinearMap.toMatrix' b₀, ?_,
    (rankToMatrix a₀).trans (hrA.trans rankComposite),
    (rankToMatrix b₀).trans (hrB.trans rankComposite), ?_⟩
  · rw [← LinearMap.toMatrix'_comp, composite₀, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
  · apply affine_path_origin_in_closure _
      (pairing_matrix_coordinates (LinearMap.toMatrix' a₁, LinearMap.toMatrix' b₁))
    intro t ht
    obtain ⟨g, hgA, hgB⟩ := hOrbit t ht
    have matA : LinearMap.toMatrix' g.toLinearMap * A =
        LinearMap.toMatrix' a₀ + t • LinearMap.toMatrix' a₁ := by
      rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hgA, map_add, map_smul]
    have matB : B * LinearMap.toMatrix' g.symm.toLinearMap =
        LinearMap.toMatrix' b₀ + t • LinearMap.toMatrix' b₁ := by
      rw [← LinearMap.toMatrix'_toLin' B, ← LinearMap.toMatrix'_comp, hgB, map_add, map_smul]
    refine ⟨g, ?_⟩
    change pairing_matrix_coordinates
      (LinearMap.toMatrix' g.toLinearMap * A, B * LinearMap.toMatrix' g.symm.toLinearMap) = _
    rw [matA, matB]
    funext i
    cases i <;> rfl

end MathLibrary.InvariantTheory
