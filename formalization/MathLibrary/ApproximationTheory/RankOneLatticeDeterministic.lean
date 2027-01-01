import MathLibrary.ApproximationTheory.RankOneLatticeDual
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-d802cb43816b1468 -/
def lDetMass {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) : ℝ :=
  ∑' k : ↥(lDualNonzero N z),(lWeight s k)⁻¹

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_mass_summable {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) (N : ℕ) (z : lFrequency d) :
    Summable (fun k : ↥(lDualNonzero N z) => (lWeight s k)⁻¹) :=
  (l_inv_weight_sum s hs).1.subtype _

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_axis_mem {d : ℕ} {N : ℕ} (hN : 0 < N) (z : lFrequency d) (i : Fin d) :
    (Pi.single i (N : ℤ) : lFrequency d) ∈ lDualNonzero N z := by
  constructor
  · rw [l_dual_iff,lDot]
    apply Finset.dvd_sum
    intro j _
    by_cases h : j=i
    · subst j
      rw [Pi.single_eq_same]
      exact dvd_mul_right _ _
    · rw [Pi.single_eq_of_ne h,zero_mul]
      exact dvd_zero _
  · intro h
    have H := congrFun h i
    have hn : (N : ℤ)≠0 := by exact_mod_cast hN.ne'
    exact hn (by simpa only [Pi.single_eq_same,Pi.zero_apply] using H)

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_mass_pos {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) : 0 < lDetMass s N z := by
  let i : Fin d := ⟨0,hd⟩
  let k : ↥(lDualNonzero N z) := ⟨Pi.single i (N : ℤ),l_det_axis_mem hN z i⟩
  exact (l_det_mass_summable hs N z).tsum_pos (fun j => inv_nonneg.mpr (l_weight_pos s j).le) k
    (inv_pos.mpr (l_weight_pos s k))

/-- Math Workspace anchor: h-d802cb43816b1468 -/
def lDetErrors {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (θ : lTorus d) : Set ℝ :=
  {r | ∃ f : C(lTorus d,ℂ),
    Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2) ∧
    lNormSq s (mFourierCoeff f) ≤ 1 ∧
    r=‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖}

/-- Math Workspace anchor: h-d802cb43816b1468 -/
def lDetRealErrors {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (θ : lTorus d) : Set ℝ :=
  {r | ∃ f : C(lTorus d,ℂ), (∀ x,(f x).im=0) ∧
    Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2) ∧
    lNormSq s (mFourierCoeff f) ≤ 1 ∧
    r=‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖}

/-- Math Workspace anchor: h-d802cb43816b1468 -/
def lEDet {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (θ : lTorus d) : ℝ :=
  sSup (lDetErrors s N z θ)

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_error_upper {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ} (hN : 0 < N)
    (z : lFrequency d) (θ : lTorus d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2))
    (hunit : lNormSq s (mFourierCoeff f) ≤ 1) :
    ‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖ ≤ Real.sqrt (lDetMass s N z) := by
  let c := mFourierCoeff f
  let D := lDualNonzero N z
  have hw : Summable (fun k : ↥D => lWeight s k*‖c k‖^2) := hc.subtype _
  have hsum : (∑' k : ↥D,lWeight s k*‖c k‖^2) ≤ 1 :=
    (Summable.tsum_subtype_le (fun k : lFrequency d => lWeight s k*‖c k‖^2) D
      (fun k => mul_nonneg (l_weight_pos s k).le (sq_nonneg _)) hc).trans hunit
  have hi := l_det_mass_summable hs N z
  have habs := l_dual_absolute N z θ (l_absolute_coeff hs hc).1
  have hbound (S : Finset ↥D) : ∑ k ∈ S,‖c k*mFourier k θ‖ ≤ Real.sqrt (lDetMass s N z) := by
    calc
      _ = ∑ k ∈ S,Real.sqrt (lWeight s k*‖c k‖^2)*Real.sqrt ((lWeight s k)⁻¹) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_mul,l_mode_point_norm,mul_one,l_weight_cauchy_term]
      _ ≤ Real.sqrt (∑ k ∈ S,lWeight s k*‖c k‖^2)*Real.sqrt (∑ k ∈ S,(lWeight s k)⁻¹) :=
        Real.sum_sqrt_mul_sqrt_le S (fun k => mul_nonneg (l_weight_pos s k).le (sq_nonneg _))
          (fun k => inv_nonneg.mpr (l_weight_pos s k).le)
      _ ≤ Real.sqrt 1 * Real.sqrt (lDetMass s N z) :=
        mul_le_mul (Real.sqrt_le_sqrt ((hw.sum_le_tsum S (fun k _ =>
          mul_nonneg (l_weight_pos s k).le (sq_nonneg _))).trans hsum))
          (Real.sqrt_le_sqrt (hi.sum_le_tsum S (fun k _ => inv_nonneg.mpr (l_weight_pos s k).le)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_one,one_mul]
  rw [l_rule_exact_error hN hs z θ f hc]
  exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_of_sum_le hbound)

/-- Math Workspace anchor: h-d802cb43816b1468 -/
def lDetWitness {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (θ : lTorus d)
    (k : lFrequency d) : ℂ :=
  if k∈lDualNonzero N z then (((Real.sqrt (lDetMass s N z))⁻¹*(lWeight s k)⁻¹ : ℝ) : ℂ)*mFourier (-k) θ else 0

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_witness_squared {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) (k : lFrequency d) :
    lWeight s k * ‖lDetWitness s N z θ k‖^2 =
      (lDualNonzero N z).indicator (fun j => (lDetMass s N z)⁻¹*(lWeight s j)⁻¹) k := by
  let A := lDetMass s N z
  have hA : 0 < A := l_det_mass_pos hd hs hN z
  have hw := l_weight_pos s k
  by_cases hk : k∈lDualNonzero N z
  · rw [lDetWitness,if_pos hk,Set.indicator_of_mem hk,norm_mul,l_mode_point_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr hw.le))]
    change lWeight s k*((Real.sqrt A)⁻¹*(lWeight s k)⁻¹)^2=A⁻¹*(lWeight s k)⁻¹
    calc
      _ = A⁻¹*(lWeight s k*(lWeight s k)⁻¹)*(lWeight s k)⁻¹ := by
        rw [mul_pow,inv_pow (Real.sqrt A),Real.sq_sqrt hA.le]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hw.ne',mul_one]
  · rw [lDetWitness,if_neg hk,Set.indicator_of_notMem hk,norm_zero,zero_pow (by decide : (2 : ℕ)≠0),mul_zero]

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_witness_summable {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) :
    Summable (fun k => lWeight s k * ‖lDetWitness s N z θ k‖^2) := by
  have hA := l_det_mass_pos hd hs hN z
  have H := (l_inv_weight_sum s hs).1.mul_left (lDetMass s N z)⁻¹
  apply H.of_nonneg_of_le (fun k => mul_nonneg (l_weight_pos s k).le (sq_nonneg _)) _
  intro k
  rw [l_witness_squared hd hs hN z θ k]
  by_cases hk : k∈lDualNonzero N z
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk]
    exact mul_nonneg (inv_nonneg.mpr hA.le) (inv_nonneg.mpr (l_weight_pos s k).le)

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_witness_normSq {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) :
    lNormSq s (lDetWitness s N z θ)=1 := by
  have hA := l_det_mass_pos hd hs hN z
  unfold lNormSq
  calc
    _ = ∑' k,(lDualNonzero N z).indicator (fun j => (lDetMass s N z)⁻¹*(lWeight s j)⁻¹) k :=
      tsum_congr (l_witness_squared hd hs hN z θ)
    _ = ∑' k : ↥(lDualNonzero N z),(lDetMass s N z)⁻¹*(lWeight s k)⁻¹ := (tsum_subtype _ _).symm
    _ = (lDetMass s N z)⁻¹ * lDetMass s N z := by rw [tsum_mul_left,lDetMass]
    _ = 1 := inv_mul_cancel₀ hA.ne'

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_character_pair {d : ℕ} (k : lFrequency d) (θ : lTorus d) :
    mFourier (-k) θ*mFourier k θ=1 := by
  rw [← mFourier_add,neg_add_cancel,mFourier_zero,ContinuousMap.one_apply]

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_witness_error_value {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) :
    lRule N z θ (lSeries (lDetWitness s N z θ)) -
        (∫ x : lTorus d,lSeries (lDetWitness s N z θ) x ∂lMeasure d) =
      (Real.sqrt (lDetMass s N z) : ℂ) := by
  let A := lDetMass s N z
  have hA : 0 < A := l_det_mass_pos hd hs hN z
  have hsq : (Real.sqrt A)^2=A := Real.sq_sqrt hA.le
  have hn := (Real.sqrt_pos.2 hA).ne'
  rw [l_error_series hN hs z θ (l_witness_summable hd hs hN z θ)]
  calc
    _ = ∑' k : ↥(lDualNonzero N z),(((Real.sqrt A)⁻¹*(lWeight s k)⁻¹ : ℝ) : ℂ) := by
      apply tsum_congr
      intro k
      rw [lDetWitness,if_pos k.property,mul_assoc,l_det_character_pair,mul_one]
    _ = Complex.ofReal (∑' k : ↥(lDualNonzero N z),(Real.sqrt A)⁻¹*(lWeight s k)⁻¹) :=
      (Complex.ofReal_tsum _).symm
    _ = Complex.ofReal ((Real.sqrt A)⁻¹*A) := by rw [tsum_mul_left]; rfl
    _ = _ := by
      congr 1
      calc
        _ = (Real.sqrt A)⁻¹*(Real.sqrt A)^2 := congrArg (fun r : ℝ => (Real.sqrt A)⁻¹*r) hsq.symm
        _ = (Real.sqrt A)⁻¹*Real.sqrt A*Real.sqrt A := by ring
        _ = _ := by rw [inv_mul_cancel₀ hn,one_mul]

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_dual_nonzero_neg {d : ℕ} (N : ℕ) (z k : lFrequency d) :
    (-k)∈lDualNonzero N z ↔ k∈lDualNonzero N z := by
  change ((-k)∈lDual N z ∧ -k≠0) ↔ (k∈lDual N z ∧ k≠0)
  rw [l_dual_neg,neg_ne_zero]

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_witness_conj_symm {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (θ : lTorus d)
    (k : lFrequency d) : lDetWitness s N z θ (-k)=conj (lDetWitness s N z θ k) := by
  by_cases hk : k∈lDualNonzero N z
  · have hn := (l_det_dual_nonzero_neg N z k).mpr hk
    simp only [lDetWitness,if_pos hn,if_pos hk,l_weight_even s k,map_mul,Complex.conj_ofReal,← mFourier_neg,neg_neg]
  · have hn : (-k)∉lDualNonzero N z := fun h => hk ((l_det_dual_nonzero_neg N z k).mp h)
    simp only [lDetWitness,if_neg hk,if_neg hn,map_zero]

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_real_series_of_symm {d : ℕ} {c : lFrequency d → ℂ} (hc : Summable (fun k => ‖c k‖))
    (h : ∀ k,c (-k)=conj (c k)) (x : lTorus d) : (lSeries c x).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  have H := (l_series_pointwise hc x).tsum_eq
  rw [← H,Complex.conj_tsum]
  calc
    _ = ∑' k,c (-k)*mFourier (-k) x := by
      apply tsum_congr
      intro k
      rw [map_mul,h,mFourier_neg]
    _ = _ := (Equiv.neg (lFrequency d)).tsum_eq (fun k => c k*mFourier k x)

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_witness_real {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ x : lTorus d) :
    (lSeries (lDetWitness s N z θ) x).im=0 :=
  l_real_series_of_symm (l_absolute_coeff hs (l_witness_summable hd hs hN z θ)).1 (l_witness_conj_symm s N z θ) x

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_witness_in_real_error_set {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) :
    Real.sqrt (lDetMass s N z)∈lDetRealErrors s N z θ := by
  let c := lDetWitness s N z θ
  let f := lSeries c
  have hc := l_witness_summable hd hs hN z θ
  have hf : mFourierCoeff f = c := funext (l_series_fourier hs hc)
  refine ⟨f,l_det_witness_real hd hs hN z θ,?_,?_,?_⟩
  · rw [hf]
    exact hc
  · rw [hf,l_witness_normSq hd hs hN z θ]
  · change Real.sqrt (lDetMass s N z) = ‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖
    unfold f c
    rw [l_witness_error_value hd hs hN z θ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_real_errors_subset {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (θ : lTorus d) :
    lDetRealErrors s N z θ ⊆ lDetErrors s N z θ := by
  rintro r ⟨f,_,hc,hunit,he⟩
  exact ⟨f,hc,hunit,he⟩

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_exact_greatest {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) :
    IsGreatest (lDetErrors s N z θ) (Real.sqrt (lDetMass s N z)) ∧
    IsGreatest (lDetRealErrors s N z θ) (Real.sqrt (lDetMass s N z)) := by
  have hreal := l_det_witness_in_real_error_set hd hs hN z θ
  have hsub := l_real_errors_subset s N z θ
  have H : ∀ r∈lDetErrors s N z θ,r ≤ Real.sqrt (lDetMass s N z) := by
    rintro r ⟨f,hc,hunit,rfl⟩
    exact l_det_error_upper hs hN z θ f hc hunit
  exact ⟨⟨hsub hreal,H⟩,⟨hreal,fun r hr => H r (hsub hr)⟩⟩

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_exact_square {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ : lTorus d) :
    lEDet s N z θ=Real.sqrt (lDetMass s N z) ∧
    lEDet s N z θ ^ 2 = ∑' k : ↥(lDualNonzero N z),(lWeight s k)⁻¹ ∧
    sSup (lDetRealErrors s N z θ)=lEDet s N z θ := by
  obtain ⟨H,Hr⟩ := l_det_exact_greatest hd hs hN z θ
  have h : lEDet s N z θ=Real.sqrt (lDetMass s N z) := H.csSup_eq
  refine ⟨h,?_,Hr.csSup_eq.trans h.symm⟩
  rw [h,Real.sq_sqrt (l_det_mass_pos hd hs hN z).le,lDetMass]

/-- Math Workspace anchor: h-d802cb43816b1468 -/
theorem l_det_shift_independent {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (θ θ' : lTorus d) :
    lEDet s N z θ=lEDet s N z θ' :=
  (l_det_exact_square hd hs hN z θ).1.trans (l_det_exact_square hd hs hN z θ').1.symm

end
end MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
