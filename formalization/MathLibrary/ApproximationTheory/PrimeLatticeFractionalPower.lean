import MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
import Mathlib.Analysis.MeanInequalitiesPow

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_finset_real {ι : Type*} (a : ι → ℝ) (hn : ∀ i,0≤a i)
    {lam : ℝ} (hl : 0<lam) (h1 : lam≤1) (t : Finset ι) :
    (∑ i∈t,a i)^lam ≤ ∑ i∈t,(a i)^lam := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Real.zero_rpow hl.ne']
  | insert i t hi IH =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hn i) (Finset.sum_nonneg (fun j _=>hn j))
      hl.le h1).trans (add_le_add le_rfl IH)

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_tsum_real {ι : Type*} (a : ι → ℝ) (hn : ∀ i,0≤a i)
    {lam : ℝ} (hl : 0<lam) (h1 : lam≤1)
    (ha : Summable a) (hb : Summable (fun i=>(a i)^lam)) :
    (∑' i,a i)^lam ≤ ∑' i,(a i)^lam := by
  have HL : Tendsto (fun t : Finset ι=>(∑ i∈t,a i)^lam) atTop
      (𝓝 ((∑' i,a i)^lam)) :=
    ((Real.continuous_rpow_const hl.le).continuousAt.tendsto).comp ha.hasSum
  have HR : Tendsto (fun t : Finset ι=>∑ i∈t,(a i)^lam) atTop
      (𝓝 (∑' i,(a i)^lam)) := hb.hasSum
  exact le_of_tendsto_of_tendsto' HL HR (fun t=>l_frac_finset_real a hn hl h1 t)

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_finset_ennreal {ι : Type*} (a : ι → ℝ≥0∞)
    {lam : ℝ} (hl : 0<lam) (h1 : lam≤1) (t : Finset ι) :
    (∑ i∈t,a i)^lam ≤ ∑ i∈t,(a i)^lam := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hl]
  | insert i t hi IH =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow (a i) (∑ j∈t,a j) hl.le h1).trans
      (add_le_add le_rfl IH)

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_tsum_ennreal {ι : Type*} (a : ι → ℝ≥0∞)
    {lam : ℝ} (hl : 0<lam) (h1 : lam≤1) :
    (∑' i,a i)^lam ≤ ∑' i,(a i)^lam := by
  have H : Tendsto (fun t : Finset ι=>∑ i∈t,a i) atTop (𝓝 (∑' i,a i)) :=
    ENNReal.summable.hasSum
  have HL : Tendsto (fun t : Finset ι=>(∑ i∈t,a i)^lam) atTop
      (𝓝 ((∑' i,a i)^lam)) := H.ennrpow_const lam
  have HR : Tendsto (fun t : Finset ι=>∑ i∈t,(a i)^lam) atTop
      (𝓝 (∑' i,(a i)^lam)) := ENNReal.summable.hasSum
  exact le_of_tendsto_of_tendsto' HL HR (fun t=>l_frac_finset_ennreal a hl h1 t)

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_smooth_pos {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    0<lam ∧ ∀ i,1/2<s i*lam := by
  have h0 := l_prime_min_gt_half hd hs
  have h2 : 0<2*lPrimeMinSmooth hd s := by linarith
  have hl0 : 0<lam := (one_div_pos.mpr h2).trans hl
  have H : 1<lam*(2*lPrimeMinSmooth hd s) := (div_lt_iff₀ h2).mp hl
  refine ⟨hl0,fun i=>?_⟩
  have hm := mul_le_mul_of_nonneg_right ((l_prime_min_spec hd s).2 i) hl0.le
  nlinarith

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_weight_scale {d : ℕ} (s : Fin d → ℝ) (lam : ℝ) (k : lFrequency d) :
    lWeight (fun i=>s i*lam) k=(lWeight s k)^lam := by
  unfold lWeight
  rw [←Real.finset_prod_rpow Finset.univ (fun i=>lFactor (s i) (k i))
    (fun i _=>l_factor_nonneg (s i) (k i)) lam]
  apply Finset.prod_congr rfl
  intro i _
  unfold lFactor
  rw [←Real.rpow_mul (show 0≤max 1 |(k i:ℝ)| from le_trans zero_le_one (le_max_left _ _))]
  congr 1
  ring

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_weight_inv {d : ℕ} (s : Fin d → ℝ) (lam : ℝ) (k : lFrequency d) :
    (lWeight s k)^(-lam)=(lWeight (fun i=>s i*lam) k)⁻¹ := by
  rw [l_frac_weight_scale,Real.rpow_neg (l_weight_pos s k).le]

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_frac_weight_summable {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    Summable (fun k : lFrequency d=>(lWeight s k)^(-lam)) := by
  have h := (l_inv_weight_sum (fun i=>s i*lam) (l_frac_smooth_pos hd hs hl).2).1
  exact h.congr (fun k=>(l_frac_weight_inv s lam k).symm)

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
def lPrimeDetError {p : ℕ} {d : ℕ} (s : Fin d → ℝ)
    (z : lPrimeGenerator p d) : ℝ :=
  lEDet s p (lPrimeLift z.val) 0

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_prime_det_err_shift_eq {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (z : lPrimeGenerator p d) (θ : lTorus d) :
    lPrimeDetError s z=lEDet s p (lPrimeLift z.val) θ :=
  l_det_shift_independent hd hs hp.out.pos (lPrimeLift z.val) 0 θ

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_prime_det_frac_bound_shift {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) (h1 : lam≤1)
    (z : lPrimeGenerator p d) (θ : lTorus d) :
    (lEDet s p (lPrimeLift z.val) θ)^(2*lam) ≤
      ∑' k : ↥(lDualNonzero p (lPrimeLift z.val)),(lWeight s k)^(-lam) := by
  let D := lDualNonzero p (lPrimeLift z.val)
  let A := lDetMass s p (lPrimeLift z.val)
  have hA : 0≤A := (l_det_mass_pos hd hs hp.out.pos (lPrimeLift z.val)).le
  have h0 := (l_frac_smooth_pos hd hs hl).1
  have hsum : Summable (fun k : ↥D=>(lWeight s k)⁻¹) :=
    l_det_mass_summable hs p (lPrimeLift z.val)
  have hpow : Summable (fun k : ↥D=>(lWeight s k)^(-lam)) :=
    (l_frac_weight_summable hd hs hl).subtype _
  have hpow' : Summable (fun k : ↥D=>((lWeight s k)⁻¹)^lam) :=
    hpow.congr (fun k=>Real.rpow_neg_eq_inv_rpow (lWeight s k) lam)
  calc
    _ = A^lam := by
      rw [(l_det_exact_square hd hs hp.out.pos (lPrimeLift z.val) θ).1]
      change (Real.sqrt A)^(2*lam)=A^lam
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hA]
      congr 1
      ring
    _ = (∑' k : ↥D,(lWeight s k)⁻¹)^lam := rfl
    _ ≤ ∑' k : ↥D,((lWeight s k)⁻¹)^lam :=
      l_frac_tsum_real (fun k : ↥D=>(lWeight s k.val)⁻¹)
        (fun k=>inv_nonneg.mpr (l_weight_pos s k.val).le) h0 h1 hsum hpow'
    _ = _ := tsum_congr (fun k=>(Real.rpow_neg_eq_inv_rpow (lWeight s k) lam).symm)

/-- Math Workspace anchor: h-7b5327ceb25f214c -/
theorem l_prime_det_frac_bound {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) (h1 : lam≤1)
    (z : lPrimeGenerator p d) :
    (lPrimeDetError s z)^(2*lam) ≤
      ∑' k : ↥(lDualNonzero p (lPrimeLift z.val)),(lWeight s k)^(-lam) :=
  l_prime_det_frac_bound_shift hd hs hl h1 z 0

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
