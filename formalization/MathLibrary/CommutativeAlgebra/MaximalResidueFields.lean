import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Tactic.Linarith

namespace MathLibrary.CommutativeAlgebra.MaximalResidueFields

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private theorem finite_field_via_normalization (k L : Type*) [Field k] [Field L]
    [Algebra k L] [Algebra.FiniteType k L] : Module.Finite k L := by
  obtain ⟨d, f, hf, hfinite⟩ := exists_finite_inj_algHom_of_fg k L
  haveI : (⊥ : Ideal L).IsMaximal := Ideal.bot_isMaximal
  have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f.toRingHom
    (RingHom.Finite.to_isIntegral hfinite) (⊥ : Ideal L)
  have hb : (⊥ : Ideal (MvPolynomial (Fin d) k)).IsMaximal := by
    rwa [Ideal.comap_bot_of_injective f.toRingHom hf] at hmax
  have hd : d = 0 := by
    by_contra hn
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero hn⟩
    let J : Ideal (MvPolynomial (Fin d) k) := Ideal.span {MvPolynomial.X i}
    let f₀ : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval fun _ => (0 : k)
    have hle : J ≤ RingHom.ker f₀.toRingHom := by
      apply Ideal.span_le.mpr
      rw [Set.singleton_subset_iff]
      exact RingHom.mem_ker.mpr (MvPolynomial.aeval_X _ _)
    have hproper : J ≠ ⊤ := fun hj =>
      RingHom.ker_ne_top f₀.toRingHom (top_unique (hj ▸ hle))
    have hJ := hb.eq_of_le hproper bot_le
    have hx : MvPolynomial.X (R := k) i ∈ J := Ideal.subset_span (Set.mem_singleton _)
    exact MvPolynomial.X_ne_zero i (Ideal.mem_bot.mp (hJ ▸ hx))
  subst d
  let e := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  have hc : (algebraMap k (MvPolynomial (Fin 0) k)).Finite := by
    refine RingHom.Finite.of_surjective _ ?_
    exact (show Function.Surjective e.symm from e.symm.surjective)
  have hcomp : f.toRingHom.comp (algebraMap k (MvPolynomial (Fin 0) k)) = algebraMap k L :=
    RingHom.ext f.commutes
  exact RingHom.finite_algebraMap.mp (hcomp ▸ RingHom.Finite.comp hfinite hc)

/-- Math Workspace anchor: h-49eff69ff05551aa
Noether normalization gives a finite residue extension at each maximal ideal. -/
theorem maximal_quotient_finite [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    Module.Finite k (A ⧸ m) := by
  letI := Ideal.Quotient.field m
  exact finite_field_via_normalization k (A ⧸ m)

/-- Math Workspace anchor: h-49eff69ff05551aa
Over an algebraically closed field the quotient is the base field, and the induced value map
has precisely the original maximal ideal as its kernel. -/
theorem closed_field_value_point [Algebra.FiniteType k A] [IsAlgClosed k] (m : Ideal A) [m.IsMaximal] :
    ∃ (e : (A ⧸ m) ≃ₐ[k] k) (φ : A →ₐ[k] k),
      φ = e.toAlgHom.comp (Ideal.Quotient.mkₐ k m) ∧ RingHom.ker φ.toRingHom = m := by
  letI := Ideal.Quotient.field m
  letI : Module.Finite k (A ⧸ m) := maximal_quotient_finite m
  let e : (A ⧸ m) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let φ := e.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  refine ⟨e, φ, rfl, ?_⟩
  exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk m) e.injective).trans Ideal.mk_ker

/-- Math Workspace anchor: h-49eff69ff05551aa
Any value map is onto the base field and has maximal kernel. -/
theorem value_point_kernel (φ : A →ₐ[k] k) :
    Function.Surjective φ ∧ (RingHom.ker φ.toRingHom).IsMaximal := by
  have h : Function.Surjective φ :=
    fun c => ⟨algebraMap k A c, by simp⟩
  exact ⟨h, RingHom.ker_isMaximal_of_surjective φ.toRingHom h⟩

open Polynomial in
/-- Math Workspace anchor: h-49eff69ff05551aa
The maximal ideal `(t² + 1)` of the real polynomial ring is not the kernel of a real value map. -/
theorem real_maximal_without_value_point :
    let m : Ideal ℝ[X] := Ideal.span {(X : ℝ[X]) ^ 2 + 1}
    m.IsMaximal ∧ ¬ ∃ φ : ℝ[X] →ₐ[ℝ] ℝ, RingHom.ker φ.toRingHom = m := by
  let q : ℝ[X] := X ^ 2 + 1
  have hdegree : q.natDegree = 2 := by
    simpa [q] using (Polynomial.natDegree_X_pow_add_C (R := ℝ) (n := 2) (r := 1))
  have hne : q ≠ 0 := fun h => by simp [h] at hdegree
  have hroots : q.roots = 0 := by
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun a ha => ?_
    have hz : a ^ 2 + 1 = 0 := by simpa [q, Polynomial.IsRoot] using (mem_roots hne).mp ha
    linarith [sq_nonneg a]
  have hirr : Irreducible q :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdegree]) (by rw [hdegree]; decide)).mpr hroots
  refine ⟨PrincipalIdealRing.isMaximal_of_irreducible hirr, ?_⟩
  rintro ⟨φ, hφ⟩
  have hz : q ∈ RingHom.ker φ.toRingHom := hφ.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hn : (φ (X : ℝ[X])) ^ 2 + 1 = 0 := by
    simpa [q] using (RingHom.mem_ker.mp hz)
  linarith [sq_nonneg (φ (X : ℝ[X]))]

end MathLibrary.CommutativeAlgebra.MaximalResidueFields
