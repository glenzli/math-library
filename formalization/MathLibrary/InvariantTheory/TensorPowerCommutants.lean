import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.PiTensorProduct

namespace MathLibrary.InvariantTheory

open Polynomial Module

private theorem lagrange_moment {K : Type*} [Field K] [DecidableEq K] (s : Finset K)
    {k : ℕ} (hk : k < s.card) :
    (∑ t ∈ s, (Lagrange.basis s id t).eval 0 * t ^ k) = (0 : K) ^ k := by
  have hdeg : (Polynomial.X ^ k : Polynomial K).degree < s.card := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hk
  have heq := Lagrange.eq_interpolate (s := s) (v := id) Function.injective_id.injOn hdeg
  have hev := congrArg (Polynomial.eval (0 : K)) heq
  calc
    (∑ t ∈ s, (Lagrange.basis s id t).eval 0 * t ^ k) =
        ∑ t ∈ s, t ^ k * (Lagrange.basis s id t).eval 0 := by
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    _ = 0 ^ k := by
      simpa only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
        Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, id_eq] using hev.symm

private theorem affine_multilinear_origin {K ι M N : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (F : MultilinearMap K (fun _ : ι => M) N) (x y : ι → M) (s : Finset K)
    (hs : Fintype.card ι < s.card) :
    F x = ∑ t ∈ s, (Lagrange.basis s id t).eval 0 • F (fun i => x i + t • y i) := by
  -- Choosing the positions that contribute the second term gives its scalar power.
  have expand (t : K) : F (fun i => x i + t • y i) =
      ∑ u : Finset ι, (t ^ u.card) • F (u.piecewise y x) := by
    have hxy : (fun i => x i + t • y i) = (fun i => t • y i) + x := by
      funext i
      exact add_comm _ _
    rw [hxy, F.map_add_univ]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hVec : u.piecewise (fun i => t • y i) x =
        (fun i => (if i ∈ u then t else 1) • u.piecewise y x i) := by
      funext i
      by_cases hi : i ∈ u <;> simp [Finset.piecewise, hi]
    rw [hVec, F.map_smul_univ, Finset.prod_ite_mem_eq, Finset.prod_const]
  calc
    F x = F (fun i => x i + (0 : K) • y i) := by simp
    _ = ∑ u : Finset ι, ((0 : K) ^ u.card) • F (u.piecewise y x) := expand 0
    _ = ∑ u : Finset ι, (∑ t ∈ s, (Lagrange.basis s id t).eval 0 * t ^ u.card) •
        F (u.piecewise y x) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [lagrange_moment s ((Finset.card_le_univ u).trans_lt hs)]
    _ = ∑ t ∈ s, (Lagrange.basis s id t).eval 0 • F (fun i => x i + t • y i) := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      simp_rw [expand, Finset.smul_sum, smul_smul]

variable {K E N : Type*} [Field K] [Infinite K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup N] [Module K N]

private theorem span_end_diagonal_multilinear_eq_span_units (d : ℕ)
    (F : MultilinearMap K (fun _ : Fin d => Module.End K E) N) :
    Submodule.span K (Set.range fun a : Module.End K E => F (fun _ => a)) =
      Submodule.span K (Set.range fun u : (Module.End K E)ˣ => F (fun _ => (u : Module.End K E))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    -- The roots of this polynomial are exactly the excluded translation parameters.
    let P := (-a).charpoly
    have hInf : Set.Infinite {t : K | ¬ P.IsRoot t} :=
      (Polynomial.finite_setOf_isRoot (LinearMap.charpoly_monic (-a)).ne_zero).infinite_compl
    obtain ⟨s, hs, hcard⟩ := hInf.exists_subset_card_eq (d + 1)
    have hsUnit (t : K) (ht : t ∈ s) : IsUnit (a + t • (1 : Module.End K E)) := by
      apply (LinearMap.isUnit_iff_isUnit_det _).mpr
      apply isUnit_iff_ne_zero.mpr
      intro hdet
      have hNoRoot : ¬ P.IsRoot t := hs ht
      apply hNoRoot
      change (-a).charpoly.eval t = 0
      rw [LinearMap.eval_charpoly, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one, add_comm]
      exact hdet
    have hlt : Fintype.card (Fin d) < s.card := by
      rw [Fintype.card_fin, hcard]
      exact Nat.lt_succ_self d
    change F (fun _ : Fin d => a) ∈ _
    rw [affine_multilinear_origin F (fun _ => a) (fun _ => (1 : Module.End K E)) s hlt]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨u, hu⟩ := hsUnit t ht
    refine ⟨u, ?_⟩
    change F (fun _ => (u : Module.End K E)) = F (fun _ => a + t • 1)
    rw [hu]
  · apply Submodule.span_mono
    rintro _ ⟨u, rfl⟩
    exact ⟨(u : Module.End K E), rfl⟩

/-- Math Workspace anchor: h-ca5776304f012430

Pure tensor powers of invertible linear maps span the same subspace of the tensor
power of `End(E)` as all pure endomorphism powers. -/
theorem span_end_tensor_powers_eq_span_units (d : ℕ) :
    Submodule.span K (Set.range fun a : Module.End K E =>
      PiTensorProduct.tprod K (fun _ : Fin d => a)) =
      Submodule.span K (Set.range fun u : (Module.End K E)ˣ =>
        PiTensorProduct.tprod K (fun _ : Fin d => (u : Module.End K E))) :=
  span_end_diagonal_multilinear_eq_span_units (K := K) (E := E) d
    (PiTensorProduct.tprod K : MultilinearMap K (fun _ : Fin d => Module.End K E) _)

/-- Math Workspace anchor: h-ca5776304f012430

On the tensor power of the original space, tensor powers of invertible operators also
span exactly the same subspace of linear operators as the powers of all endomorphisms. -/
theorem span_tensor_power_operators_eq_span_units (d : ℕ) :
    Submodule.span K (Set.range fun a : Module.End K E => PiTensorProduct.map (fun _ : Fin d => a)) =
      Submodule.span K (Set.range fun u : (Module.End K E)ˣ =>
        PiTensorProduct.map (fun _ : Fin d => (u : Module.End K E))) :=
  span_end_diagonal_multilinear_eq_span_units (K := K) (E := E) d
    (PiTensorProduct.mapMultilinear K (fun _ : Fin d => E) (fun _ : Fin d => E))

end MathLibrary.InvariantTheory
