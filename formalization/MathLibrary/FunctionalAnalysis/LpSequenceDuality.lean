import MathLibrary.FunctionalAnalysis.C0WeakNormCounterexample
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped ENNReal BigOperators Topology
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The actual absolute bilinear pairing on sequence spaces, by standard
Mathlib Hölder; in the complex case the two variables are linear. -/
theorem lpSequencePairing_abs_summable (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) (u : (lp (fun _ : ℕ => 𝕜) p)) : Summable (fun j : ℕ => ‖a j * u j‖) := by
  simpa only [norm_mul] using lp.summable_mul hpq.symm a u

theorem lpSequencePairing_abs_bound (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) (u : (lp (fun _ : ℕ => 𝕜) p)) : (∑' j : ℕ, ‖a j*u j‖) ≤ ‖a‖*‖u‖ := by
  simpa only [norm_mul] using lp.tsum_mul_le_mul_norm' hpq.symm a u

/-- The actual continuous linear functional F_a, with the bilinear,
nonconjugated pairing of the original source. -/
def lpSequenceDualFunctional (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) : ((lp (fun _ : ℕ => 𝕜) p)) →L[𝕜] 𝕜 :=
  ({ toFun := fun u => ∑' j : ℕ, a j*u j
     map_add' := by
       intro u v
       change (∑' j : ℕ, a j*(u j+v j)) = (∑' j : ℕ, a j*u j)+(∑' j : ℕ, a j*v j)
       simp only [mul_add]
       exact (lpSequencePairing_abs_summable hpq a u).of_norm.tsum_add
         (lpSequencePairing_abs_summable hpq a v).of_norm
     map_smul' := by
       intro c u
       change (∑' j : ℕ, a j*(c*u j)) = c*(∑' j : ℕ, a j*u j)
       have he (j : ℕ) : a j*(c*u j)=c*(a j*u j) := by ring
       simp only [he, tsum_mul_left]
   } : (lp (fun _ : ℕ => 𝕜) p) →ₗ[𝕜] 𝕜).mkContinuous ‖a‖ (fun u => by
      change ‖∑' j : ℕ, a j*u j‖ ≤ ‖a‖*‖u‖
      exact (norm_tsum_le_tsum_norm (lpSequencePairing_abs_summable hpq a u)).trans
        (lpSequencePairing_abs_bound hpq a u))

theorem lpSequenceDualFunctional_apply (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) (u : (lp (fun _ : ℕ => 𝕜) p)) :
    lpSequenceDualFunctional hpq a u = ∑' j : ℕ, a j*u j := rfl

theorem lpSequenceDualFunctional_norm_le (hpq : p.toReal.HolderConjugate q.toReal) (a : (lp (fun _ : ℕ => 𝕜) q)) :
    ‖lpSequenceDualFunctional hpq a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [lpSequenceDualFunctional_apply]
  exact (norm_tsum_le_tsum_norm (lpSequencePairing_abs_summable hpq a u)).trans
    (lpSequencePairing_abs_bound hpq a u)

theorem lpSequenceDualFunctional_single (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) (j : ℕ) :
    lpSequenceDualFunctional hpq a (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜)) = a j := by
  rw [lpSequenceDualFunctional_apply, tsum_eq_single j]
  · rw [lp.single_apply_self, mul_one]
  · intro k hk
    rw [lp.single_apply_ne _ _ _ hk, mul_zero]

/-- Norming scalar is precisely the original conjugated phase times
|a|^(q-1), equivalent to conj(a)|a|^(q-2) for nonzero coefficients. -/
def lpNormingScalar (q : ℝ) (a : 𝕜) : 𝕜 :=
  c0NormingPhase a * ((‖a‖ ^ (q-1) : ℝ) : 𝕜)

theorem lpNormingScalar_norm (q : ℝ) (a : 𝕜) :
    ‖lpNormingScalar q a‖ = ‖a‖ ^ (q-1) := by
  rw [lpNormingScalar, norm_mul, c0NormingPhase_norm, one_mul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem lpNormingScalar_product (hq : 1 < q.toReal) (a : 𝕜) :
    a * lpNormingScalar q.toReal a = ((‖a‖ ^ q.toReal : ℝ) : 𝕜) := by
  unfold lpNormingScalar
  rw [← mul_assoc, mul_comm a (c0NormingPhase a), c0NormingPhase_mul, ← RCLike.ofReal_mul]
  have h : ‖a‖ * ‖a‖ ^ (q.toReal-1) = ‖a‖ ^ q.toReal := by
    calc
      ‖a‖ * ‖a‖ ^ (q.toReal-1) = ‖a‖ ^ (1:ℝ) * ‖a‖ ^ (q.toReal-1) := by rw [Real.rpow_one]
      _ = ‖a‖ ^ (1+(q.toReal-1)) := (Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (sub_nonneg.mpr hq.le)).symm
      _ = ‖a‖ ^ q.toReal := by congr 1; ring
  rw [h]

theorem lpNormingScalar_rpow (hpq : p.toReal.HolderConjugate q.toReal) (a : 𝕜) :
    ‖lpNormingScalar q.toReal a‖ ^ p.toReal = ‖a‖ ^ q.toReal := by
  rw [lpNormingScalar_norm, ← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj]

/-- Finite test vector for the coefficients of an actual functional. -/
def lpDualFiniteTest (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) (s : Finset ℕ) : (lp (fun _ : ℕ => 𝕜) p) :=
  ∑ j ∈ s, lp.single (E := fun _ : ℕ => 𝕜) p j (lpNormingScalar q.toReal (f (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜))))

theorem lpDualFiniteTest_norm_rpow (hpq : p.toReal.HolderConjugate q.toReal)
    (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) (s : Finset ℕ) :
    ‖lpDualFiniteTest (q := q) f s‖ ^ p.toReal =
      ∑ j ∈ s, ‖f (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜))‖ ^ q.toReal := by
  unfold lpDualFiniteTest
  rw [lp.norm_sum_single hpq.pos]
  exact Finset.sum_congr rfl (fun j _ => lpNormingScalar_rpow hpq _)

theorem lpDualFiniteTest_reading (hpq : p.toReal.HolderConjugate q.toReal)
    (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) (s : Finset ℕ) :
    f (lpDualFiniteTest (q := q) f s) =
      ((∑ j ∈ s, ‖f (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜))‖ ^ q.toReal : ℝ) : 𝕜) := by
  unfold lpDualFiniteTest
  rw [map_sum, RCLike.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he (c : 𝕜) : lp.single (E := fun _ : ℕ => 𝕜) p j c = c • lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, mul_comm, lpNormingScalar_product hpq.symm.lt]

/-- Sharp finite coefficient bound proved with the original finite norming
vectors, without assuming a priori that the coefficient sequence is in lq. -/
theorem lpDualFinite_coeff_bound (hpq : p.toReal.HolderConjugate q.toReal)
    (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) (s : Finset ℕ) :
    (∑ j ∈ s, ‖f (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜))‖ ^ q.toReal) ≤ ‖f‖ ^ q.toReal := by
  let w := lpDualFiniteTest (q := q) f s
  let A : ℝ := ∑ j ∈ s, ‖f (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜))‖ ^ q.toReal
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hpow : ‖w‖ ^ p.toReal = A := lpDualFiniteTest_norm_rpow hpq f s
  have he : f w = (A : 𝕜) := lpDualFiniteTest_reading hpq f s
  have hb : A ≤ ‖f‖ * ‖w‖ := by
    have h := f.le_opNorm w
    rw [he, RCLike.norm_ofReal, abs_of_nonneg hA] at h
    exact h
  change A ≤ _
  by_cases hw : ‖w‖ = 0
  · rw [hw, Real.zero_rpow hpq.pos.ne'] at hpow
    rw [← hpow]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hfactor : ‖w‖ ^ p.toReal = ‖w‖ ^ (p.toReal-1)*‖w‖ := by
      rw [← Real.rpow_add_one hw, sub_add_cancel]
    have hm : ‖w‖ ^ (p.toReal-1) ≤ ‖f‖ := by
      apply le_of_mul_le_mul_right _ hwpos
      rw [← hfactor, hpow]
      exact hb
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hm hpq.symm.pos.le
    rw [← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj, hpow] at h
    exact h

/-- Coordinates of an arbitrary actual functional belong to lq. -/
def lpDualCoefficients (hpq : p.toReal.HolderConjugate q.toReal)
    (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) : (lp (fun _ : ℕ => 𝕜) q) :=
  ⟨fun j => f (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜)), memℓp_gen' (lpDualFinite_coeff_bound hpq f)⟩

theorem lpDualCoefficients_apply (hpq : p.toReal.HolderConjugate q.toReal)
    (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) (j : ℕ) :
    lpDualCoefficients hpq f j = f (lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜)) := rfl

theorem lpDualCoefficients_norm_le (hpq : p.toReal.HolderConjugate q.toReal)
    (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) : ‖lpDualCoefficients hpq f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_forall_sum_le hpq.symm.pos (norm_nonneg _)
  intro s
  simpa only [lpDualCoefficients_apply] using lpDualFinite_coeff_bound hpq f s

theorem lpDualCoefficients_leftInverse (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) : lpDualCoefficients hpq (lpSequenceDualFunctional hpq a) = a := by
  apply lp.ext
  funext j
  rw [lpDualCoefficients_apply, lpSequenceDualFunctional_single]

theorem lpDualCoefficients_rightInverse (hpq : p.toReal.HolderConjugate q.toReal)
    (f : (lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) : lpSequenceDualFunctional hpq (lpDualCoefficients hpq f) = f := by
  have hpTop : p ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpq.pos).2.ne
  apply ContinuousLinearMap.ext
  intro u
  rw [lpSequenceDualFunctional_apply]
  have H := f.hasSum (lp.hasSum_single hpTop u)
  have he (j : ℕ) : f (lp.single (E := fun _ : ℕ => 𝕜) p j (u j)) =
      lpDualCoefficients hpq f j * u j := by
    have eq : lp.single (E := fun _ : ℕ => 𝕜) p j (u j) = u j • lp.single (E := fun _ : ℕ => 𝕜) p j (1:𝕜) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [eq, map_smul, smul_eq_mul, lpDualCoefficients_apply, mul_comm]
  simp_rw [he] at H
  exact H.tsum_eq

theorem lpSequenceDualFunctional_norm (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) : ‖lpSequenceDualFunctional hpq a‖ = ‖a‖ := by
  apply le_antisymm (lpSequenceDualFunctional_norm_le hpq a)
  have h := lpDualCoefficients_norm_le hpq (lpSequenceDualFunctional hpq a)
  rwa [lpDualCoefficients_leftInverse] at h

/-- The genuine linear isometry onto the actual full continuous dual. -/
def lpSequenceDualIsometry (hpq : p.toReal.HolderConjugate q.toReal) :
    (lp (fun _ : ℕ => 𝕜) q) →ₗᵢ[𝕜] ((lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) where
  toFun := lpSequenceDualFunctional hpq
  map_add' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro u
    change lpSequenceDualFunctional hpq (a+b) u =
      lpSequenceDualFunctional hpq a u + lpSequenceDualFunctional hpq b u
    simp only [lpSequenceDualFunctional_apply, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (lpSequencePairing_abs_summable hpq a u).of_norm.tsum_add
      (lpSequencePairing_abs_summable hpq b u).of_norm
  map_smul' := by
    intro c a
    apply ContinuousLinearMap.ext
    intro u
    change lpSequenceDualFunctional hpq (c • a) u = c*lpSequenceDualFunctional hpq a u
    simp only [lpSequenceDualFunctional_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, tsum_mul_left]
  norm_map' := lpSequenceDualFunctional_norm hpq

/-- Precise real/complex linear isometric bijection with the actual dual.
Math Workspace anchor: h-ad895b6a59733220 数列对偶 -/
def lpSequenceDualEquiv (hpq : p.toReal.HolderConjugate q.toReal) :
    (lp (fun _ : ℕ => 𝕜) q) ≃ₗᵢ[𝕜] ((lp (fun _ : ℕ => 𝕜) p) →L[𝕜] 𝕜) :=
  LinearIsometryEquiv.ofSurjective (lpSequenceDualIsometry hpq)
    (fun f => ⟨lpDualCoefficients hpq f, lpDualCoefficients_rightInverse hpq f⟩)

theorem lpSequenceDualEquiv_apply (hpq : p.toReal.HolderConjugate q.toReal)
    (a : (lp (fun _ : ℕ => 𝕜) q)) (u : (lp (fun _ : ℕ => 𝕜) p)) : (lpSequenceDualEquiv (𝕜 := 𝕜) hpq) a u = ∑' j : ℕ, a j*u j := rfl

/-- The source's exact exponent conditions are the standard Holder conjugacy;
the finite ENNReal exponents represent arbitrary real positive finite p,q,
not just fixed integers or Hilbert p=2. -/
theorem lpSequenceDual_conjugate_exponents (hpq : p.toReal.HolderConjugate q.toReal) :
    1 < p.toReal ∧ q.toReal = p.toReal/(p.toReal-1) :=
  ⟨hpq.lt,hpq.conjugate_eq⟩

/-- Every real exponent r>1 from the original statement gives precisely the
finite ENNReal conjugate pair and both standard norm instances. -/
theorem lpSequenceDual_real_exponents (r : ℝ) (hr : 1 < r) :
    (ENNReal.ofReal r).toReal.HolderConjugate (ENNReal.ofReal (r/(r-1))).toReal ∧
      1 ≤ ENNReal.ofReal r ∧ 1 ≤ ENNReal.ofReal (r/(r-1)) := by
  have h : r.HolderConjugate (r/(r-1)) := (Real.holderConjugate_iff_eq_conjExponent hr).mpr rfl
  refine ⟨?_, ENNReal.one_le_ofReal.mpr hr.le, ENNReal.one_le_ofReal.mpr h.symm.lt.le⟩
  simpa only [ENNReal.toReal_ofReal h.pos.le, ENNReal.toReal_ofReal h.symm.pos.le] using h

/-- Completeness of the actual l^p domain is the standard lp construction. -/
theorem lpSequenceDual_complete (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace ((lp (fun _ : ℕ => 𝕜) p)) :=
  inferInstance

end MathLibrary.FunctionalAnalysis
