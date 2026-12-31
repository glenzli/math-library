import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-! # Diffusion covariance of a finite fast chain -/

namespace MathLibrary.AsymptoticModelReduction

open Finset
open scoped BigOperators

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {ι : Type*} [Fintype ι]

/-- The generator in differences form. The diagonal term contributes zero. -/
def generatorApply (q : ι → ι → R) (u : ι → R) (i : ι) : R :=
  ∑ j, q i j * (u j - u i)

/-- The stationary mean. -/
def stationaryMean (π u : ι → R) : R := ∑ i, π i * u i

/-- The scalar diffusion coefficient built from corrector jumps. -/
def scalarDiffusion (q : ι → ι → R) (π h : ι → R) : R :=
  ∑ i, π i * ∑ j, q i j * (h j - h i) ^ 2

/-- Math Workspace anchor: h-4aace12de7bfa399

The entries are the stationary rate-weighted corrector outer products. -/
def diffusionCovariance {κ : Type*} (q : ι → ι → R) (π : ι → R) (h : ι → κ → R)
    (k l : κ) : R :=
  ∑ i, π i * ∑ j, q i j * ((h j k - h i k) * (h j l - h i l))

theorem scalar_diffusion_nonneg {q : ι → ι → R} {π h : ι → R}
    (hq : ∀ ⦃i j⦄, i ≠ j → 0 ≤ q i j) (hπ : ∀ i, 0 ≤ π i) :
    0 ≤ scalarDiffusion q π h := by
  classical
  refine sum_nonneg fun i _ => mul_nonneg (hπ i) (sum_nonneg fun j _ => ?_)
  by_cases hij : i = j
  · simp [hij]
  · exact mul_nonneg (hq hij) (sq_nonneg _)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Evaluating the covariance quadratic form amounts to computing the diffusion
of the scalar projection of the corrector. -/
theorem diffusion_covariance_quadratic {κ : Type*} [Fintype κ] (q : ι → ι → R)
    (π : ι → R) (h : ι → κ → R) (u : κ → R) :
    (∑ k, ∑ l, u k * diffusionCovariance q π h k l * u l) =
      scalarDiffusion q π (fun i => ∑ k, u k * h i k) := by
  let d (i j : ι) (k : κ) := u k * (h j k - h i k)
  let f (k l : κ) (i j : ι) := π i * q i j * (d i j k * d i j l)
  have hproject (i j : ι) : (∑ k, u k * h j k) - (∑ k, u k * h i k) = ∑ k, d i j k := by
    simp [d, mul_sub, sum_sub_distrib]
  calc
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f k l i j := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      simp only [diffusionCovariance, mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold f d
      ac_rfl
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f k l i j := by
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f k l i j := sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f k l i j := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
    _ = _ := by
      unfold scalarDiffusion
      simp_rw [hproject, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      calc
        _ = ∑ k, (π i * q i j) * (d i j k * ∑ l, d i j l) := by
          refine sum_congr rfl fun k _ => ?_
          simp only [f, mul_sum]
        _ = (π i * q i j) * ((∑ k, d i j k) * ∑ l, d i j l) := by
          simp only [sum_mul, mul_sum]
          refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
          rw [mul_comm (d i j k) (d i j l)]
        _ = _ := by rw [pow_two, mul_assoc]

/-- Math Workspace anchor: h-4aace12de7bfa399

The covariance from the corrector jumps is symmetric and positive semidefinite. -/
theorem diffusion_covariance_psd {κ : Type*} [Fintype κ] {q : ι → ι → R} {π : ι → R}
    (hq : ∀ ⦃i j⦄, i ≠ j → 0 ≤ q i j) (hπ : ∀ i, 0 ≤ π i) (h : ι → κ → R) :
    (∀ k l, diffusionCovariance q π h k l = diffusionCovariance q π h l k) ∧
    ∀ u : κ → R, 0 ≤ ∑ k, ∑ l, u k * diffusionCovariance q π h k l * u l := by
  constructor
  · intro k l
    simp only [diffusionCovariance]
    refine sum_congr rfl fun i _ => congrArg (π i * ·) (sum_congr rfl fun j _ => ?_)
    rw [mul_comm (h j k - h i k) (h j l - h i l)]
  · intro u
    rw [diffusion_covariance_quadratic]
    exact scalar_diffusion_nonneg hq hπ

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem generator_apply_eq_matrix {q : ι → ι → R} (hrow : ∀ i, ∑ j, q i j = 0)
    (u : ι → R) (i : ι) :
    generatorApply q u i = ∑ j, q i j * u j := by
  simp [generatorApply, mul_sub, sum_sub_distrib, ← sum_mul, hrow i]

omit [IsStrictOrderedRing R] [Fintype ι] in
private theorem all_states_of_preserved_edges {q : ι → ι → R}
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j)
    {P : ι → Prop} {i₀ : ι} (hseed : P i₀)
    (hstep : ∀ {i j}, P i → 0 < q i j → P j) : ∀ j, P j := by
  intro j
  induction hirr i₀ j with
  | refl => exact hseed
  | tail _ hij ih => exact hstep ih hij

/-- The finite maximum principle identifies the kernel of an irreducible generator. -/
theorem generator_kernel_constant [Nonempty ι] {q : ι → ι → R}
    (hq : ∀ ⦃i j⦄, i ≠ j → 0 ≤ q i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j)
    {u : ι → R} (hu : ∀ i, generatorApply q u i = 0) :
    ∃ c, ∀ i, u i = c := by
  classical
  obtain ⟨i₀, _, hmax⟩ := exists_max_image univ u univ_nonempty
  refine ⟨u i₀, all_states_of_preserved_edges hirr (P := fun i => u i = u i₀) (i₀ := i₀) rfl ?_⟩
  intro i j hi hij
  have hnonpos (k : ι) :
      q i k * (u k - u i) ≤ 0 := by
    by_cases hik : i = k
    · simp [hik]
    · exact mul_nonpos_of_nonneg_of_nonpos (hq hik)
        (sub_nonpos.mpr ((hmax k (mem_univ k)).trans_eq hi.symm))
  have hz : q i j * (u j - u i) = 0 :=
    (sum_eq_zero_iff_of_nonpos (fun k _ => hnonpos k)).mp (hu i) j (mem_univ j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hij.ne')).trans hi

/-- A stationary probability vector of an irreducible finite generator is positive. -/
theorem stationary_weights_pos {q : ι → ι → R} {π : ι → R}
    (hq : ∀ ⦃i j⦄, i ≠ j → 0 ≤ q i j) (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hstationary : ∀ j, ∑ i, π i * q i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j) : ∀ i, 0 < π i := by
  classical
  have hseed : ∃ i, 0 < π i := by
    by_contra hz
    have hall (i : ι) : π i = 0 := le_antisymm (le_of_not_gt ((not_exists.mp hz) i)) (hπ i)
    simp [hall] at hπsum
  obtain ⟨i₀, hi₀⟩ := hseed
  have hstep {i j : ι} (hi : 0 < π i) (edge : 0 < q i j) : 0 < π j := by
    by_contra hj
    have hjzero : π j = 0 := le_antisymm (le_of_not_gt hj) (hπ j)
    have hnonneg (k : ι) : 0 ≤ π k * q k j := by
      by_cases hkj : k = j
      · simp [hkj, hjzero]
      · exact mul_nonneg (hπ k) (hq hkj)
    have hz : π i * q i j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg k)).mp (hstationary j) i (mem_univ i)
    exact (mul_pos hi edge).ne' hz
  exact all_states_of_preserved_edges hirr hi₀ hstep

private theorem scalar_diffusion_zero_iff_of_positive [Nonempty ι]
    {q : ι → ι → R} {π b h : ι → R}
    (hq : ∀ ⦃i j⦄, i ≠ j → 0 ≤ q i j)
    (hπ : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j)
    (hpoisson : ∀ i, generatorApply q h i = b i - stationaryMean π b)
    (hcenter : stationaryMean π h = 0) :
    (scalarDiffusion q π h = 0 ↔ ∃ c, ∀ i, b i = c) ∧
    ((∃ c, ∀ i, b i = c) → ∀ i, h i = 0) := by
  classical
  have hconstant (hc : ∃ c, ∀ i, b i = c) : ∀ i, h i = 0 := by
    obtain ⟨c, hc⟩ := hc
    have hmean : stationaryMean π b = c := by
      simp [stationaryMean, hc, ← sum_mul, hπsum]
    have hkernel (i : ι) : generatorApply q h i = 0 := by
      rw [hpoisson i, hc i, hmean, sub_self]
    obtain ⟨d, hd⟩ := generator_kernel_constant hq hirr hkernel
    have hd0 : d = 0 := by simpa [stationaryMean, hd, ← sum_mul, hπsum] using hcenter
    simpa [hd0] using hd
  refine ⟨⟨?_, ?_⟩, hconstant⟩
  · intro hD
    have hnonneg (i j : ι) : 0 ≤ q i j * (h j - h i) ^ 2 := by
      by_cases hij : i = j
      · simp [hij]
      · exact mul_nonneg (hq hij) (sq_nonneg _)
    have hz (i : ι) : (∑ j : ι, q i j * (h j - h i) ^ 2) = 0 := by
      have hi : π i * (∑ j : ι, q i j * (h j - h i) ^ 2) = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun k _ =>
          mul_nonneg (hπ k).le (sum_nonneg (fun l _ => hnonneg k l)))).mp hD i (mem_univ i)
      exact (mul_eq_zero.mp hi).resolve_left (hπ i).ne'
    let i₀ : ι := Classical.choice inferInstance
    have hh : ∀ i, h i = h i₀ := all_states_of_preserved_edges hirr (P := fun i => h i = h i₀)
        (i₀ := i₀) rfl (by
      intro i j hi hij
      have hj : q i j * (h j - h i) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg i k)).mp (hz i) j (mem_univ j)
      have hsub : h j - h i = 0 := by
        have hsq := (mul_eq_zero.mp hj).resolve_left hij.ne'
        simpa using hsq
      exact (sub_eq_zero.mp hsub).trans hi)
    refine ⟨stationaryMean π b, fun i => sub_eq_zero.mp ?_⟩
    rw [← hpoisson i]
    simp [generatorApply, hh]
  · intro hc
    simp [scalarDiffusion, hconstant hc]

/-- Math Workspace anchor: h-8dbedc96a4f2e196

In the irreducible scalar model, no diffusion remains exactly when every
drive is the same. The centered corrector in that case vanishes at every state. -/
theorem scalar_diffusion_zero_iff [Nonempty ι] {q : ι → ι → R} {π b h : ι → R}
    (hq : ∀ ⦃i j⦄, i ≠ j → 0 ≤ q i j)
    (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hstationary : ∀ j, ∑ i, π i * q i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j)
    (hpoisson : ∀ i, generatorApply q h i = b i - stationaryMean π b)
    (hcenter : stationaryMean π h = 0) :
    (scalarDiffusion q π h = 0 ↔ ∃ c, ∀ i, b i = c) ∧
    ((∃ c, ∀ i, b i = c) → ∀ i, h i = 0) :=
  scalar_diffusion_zero_iff_of_positive hq (stationary_weights_pos hq hπ hπsum hstationary hirr)
    hπsum hirr hpoisson hcenter

end MathLibrary.AsymptoticModelReduction
