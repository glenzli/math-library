import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section

/-- Math Workspace anchor: h-94c254a78f172a63 -/
abbrev lFrequency (d : ℕ) := Fin d → ℤ
/-- Math Workspace anchor: h-94c254a78f172a63 -/
abbrev lTorus (d : ℕ) := UnitAddTorus (Fin d)
/-- Math Workspace anchor: h-94c254a78f172a63 -/
abbrev lLp (d : ℕ) := lp (fun _ : lFrequency d => ℂ) 2

/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lFactor (s : ℝ) (k : ℤ) : ℝ := (max 1 |(k : ℝ)|)^(2*s)
/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lFactorInv (s : ℝ) (k : ℤ) : ℝ := (lFactor s k)⁻¹
/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lWeight {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) : ℝ := ∏ i, lFactor (s i) (k i)
/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lNormSq {d : ℕ} (s : Fin d → ℝ) (c : lFrequency d → ℂ) : ℝ := ∑' k, lWeight s k * ‖c k‖^2

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factor_pos (s : ℝ) (k : ℤ) : 0 < lFactor s k :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factor_nonneg (s : ℝ) (k : ℤ) : 0 ≤ lFactor s k := (l_factor_pos s k).le

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factor_ge_one {s : ℝ} (hs : 0 ≤ s) (k : ℤ) : 1 ≤ lFactor s k :=
  Real.one_le_rpow (le_max_left _ _) (by positivity)

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_weight_pos {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) : 0 < lWeight s k :=
  Finset.prod_pos (fun i _ => l_factor_pos (s i) (k i))

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_weight_ge_one {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) (k : lFrequency d) : 1 ≤ lWeight s k :=
  Finset.one_le_prod (fun i _ => l_factor_ge_one (hs i) (k i))

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_weight_zero {d : ℕ} (s : Fin d → ℝ) : lWeight s 0 = 1 := by simp [lWeight,lFactor]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_weight_even {d : ℕ} (s : Fin d → ℝ) : Function.Even (lWeight s) := by
  intro k
  simp only [lWeight,lFactor,Pi.neg_apply,Int.cast_neg,abs_neg]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
abbrev lMeasure (d : ℕ) : Measure (lTorus d) :=
  Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_normalized_volume (d : ℕ) : lMeasure d Set.univ = 1 := by
  rw [lMeasure,Measure.pi_univ]
  simp

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factorInv_even (s : ℝ) : Function.Even (lFactorInv s) := by
  intro k
  simp [lFactorInv,lFactor,Int.cast_neg,abs_neg]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factorInv_zero (s : ℝ) : lFactorInv s 0=1 := by simp [lFactorInv,lFactor]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factorInv_nonzero (s : ℝ) {k : ℤ} (hk : k≠0) : lFactorInv s k=|(k : ℝ)|^(-(2*s)) := by
  have hab : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [lFactorInv,lFactor,max_eq_right hab,Real.rpow_neg (abs_nonneg _)]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factorInv_summable {s : ℝ} (hs : 1/2 < s) : Summable (lFactorInv s) := by
  have h := Real.summable_abs_int_rpow (b := 2*s) (by linarith)
  have H : Summable (fun n : ℤ => |(n : ℝ)|^(-(2*s)) + (if n=0 then (1 : ℝ) else 0)) :=
    h.add ((hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  apply H.congr
  intro n
  by_cases hn : n=0
  · subst n
    simp [l_factorInv_zero,Real.zero_rpow (by linarith : -(2*s)≠0)]
  · rw [if_neg hn,add_zero,l_factorInv_nonzero s hn]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_factorInv_tsum {s : ℝ} (hs : 1/2 < s) :
    (∑' k : ℤ,lFactorInv s k)=1+2*(riemannZeta ((2*s : ℝ) : ℂ)).re := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (l_factorInv_even s) (l_factorInv_summable hs),l_factorInv_zero]
  have h : (∑' k : ℕ+,lFactorInv s (k : ℕ)) = (riemannZeta ((2*s : ℝ) : ℂ)).re := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => lFactorInv s (n : ℤ))]
    have H : ((∑' n : ℕ,lFactorInv s ((n+1 : ℕ) : ℤ)) : ℝ) = (riemannZeta ((2*s : ℝ) : ℂ)).re := by
      have eq : Complex.ofReal (∑' n : ℕ,lFactorInv s ((n+1 : ℕ) : ℤ)) = riemannZeta ((2*s : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum,zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using (show 1 < 2*s by linarith))]
        apply tsum_congr
        intro n
        have hn : (0 : ℝ) ≤ (n : ℝ)+1 := by positivity
        have h1 : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hcast : (((n+1 : ℕ) : ℤ) : ℝ) = (n : ℝ)+1 := by norm_num
        rw [lFactorInv,lFactor,hcast,abs_of_nonneg hn,max_eq_right h1,
          Complex.ofReal_inv,Complex.ofReal_cpow hn,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,one_div]
      simpa only [Complex.ofReal_re] using congrArg Complex.re eq
    exact H
  rw [h,two_nsmul]
  ring

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_inv_product {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) :
    (lWeight s k)⁻¹=∏ i,lFactorInv (s i) (k i) := by
  rw [lWeight]
  exact (Finset.prod_inv_distrib _).symm

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_finite_product_sum (d : ℕ) (f : Fin d → ℤ → ℝ) (hn : ∀ i z,0 ≤ f i z) (hs : ∀ i,Summable (f i)) :
    Summable (fun k : lFrequency d => ∏ i,f i (k i)) ∧
      (∑' k : lFrequency d,∏ i,f i (k i))=∏ i,∑' z : ℤ,f i z := by
  induction d with
  | zero =>
    letI : Unique (lFrequency 0) := ⟨⟨fun i => Fin.elim0 i⟩,fun k => funext fun i => Fin.elim0 i⟩
    letI : Fintype (lFrequency 0) := Fintype.ofSubsingleton default
    constructor
    · exact summable_of_hasFiniteSupport (Set.toFinite _)
    · simp [tsum_fintype]
  | succ d ih =>
    let g : Fin d → ℤ → ℝ := fun i => f i.succ
    obtain ⟨hg,he⟩ := ih g (fun i z => hn i.succ z) (fun i => hs i.succ)
    let e : ℤ × lFrequency d ≃ lFrequency (d+1) := Fin.consEquiv (fun _ => ℤ)
    let G : lFrequency (d+1) → ℝ := fun k => ∏ i,f i (k i)
    have hsplit (p : ℤ × lFrequency d) : G (e p) = f 0 p.1 * ∏ i,g i (p.2 i) := by
      unfold G e g
      rw [Fin.prod_univ_succ]
      simp
    have hgn : 0 ≤ (fun k : lFrequency d => ∏ i,g i (k i)) := fun k =>
      Finset.prod_nonneg (fun i _ => hn i.succ (k i))
    have hp : Summable (fun p : ℤ × lFrequency d => f 0 p.1 * ∏ i,g i (p.2 i)) :=
      Summable.mul_of_nonneg (f := f 0) (g := fun k : lFrequency d => ∏ i,g i (k i)) (hs 0) hg (hn 0) hgn
    have hG : Summable G := e.summable_iff.mp (hp.congr (fun p => (hsplit p).symm))
    refine ⟨hG,?_⟩
    change (∑' k,G k)=_
    calc
      _ = ∑' p : ℤ × lFrequency d,G (e p) := (e.tsum_eq G).symm
      _ = ∑' p : ℤ × lFrequency d,f 0 p.1 * ∏ i,g i (p.2 i) := tsum_congr hsplit
      _ = (∑' z : ℤ,f 0 z)*(∑' k : lFrequency d,∏ i,g i (k i)) := ((hs 0).tsum_mul_tsum hg hp).symm
      _ = _ := by rw [he,Fin.prod_univ_succ]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_inv_weight_sum {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i,1/2 < s i) :
    Summable (fun k : lFrequency d => (lWeight s k)⁻¹) ∧
      (∑' k : lFrequency d,(lWeight s k)⁻¹) = ∏ i,(1+2*(riemannZeta ((2*s i : ℝ) : ℂ)).re) := by
  obtain ⟨h,H⟩ := l_finite_product_sum d (fun i => lFactorInv (s i))
    (fun i k => inv_nonneg.mpr (l_factor_nonneg _ _)) (fun i => l_factorInv_summable (hs i))
  simp_rw [l_inv_product]
  exact ⟨h,H.trans (Finset.prod_congr rfl (fun i _ => l_factorInv_tsum (hs i)))⟩

/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lScaleCoeff {d : ℕ} (s : Fin d → ℝ) (c : lFrequency d → ℂ) (k : lFrequency d) : ℂ :=
  (Real.sqrt (lWeight s k) : ℂ)*c k

/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lUnscaleCoeff {d : ℕ} (s : Fin d → ℝ) (a : lLp d) (k : lFrequency d) : ℂ :=
  a k/(Real.sqrt (lWeight s k) : ℂ)

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_scale_sq {d : ℕ} (s : Fin d → ℝ) (c : lFrequency d → ℂ) (k : lFrequency d) :
    ‖lScaleCoeff s c k‖^2 = lWeight s k * ‖c k‖^2 := by
  rw [lScaleCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (l_weight_pos s k).le]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_unscale_scale {d : ℕ} (s : Fin d → ℝ) (a : lLp d) (k : lFrequency d) :
    lScaleCoeff s (lUnscaleCoeff s a) k = a k := by
  have h : (Real.sqrt (lWeight s k) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (l_weight_pos s k)).ne'
  unfold lScaleCoeff lUnscaleCoeff
  field_simp [h]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_weighted_summable {d : ℕ} (s : Fin d → ℝ) (a : lLp d) :
    Summable (fun k => lWeight s k*‖lUnscaleCoeff s a k‖^2) := by
  have h := (lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  exact h.congr (fun k => by rw [← l_scale_sq,l_unscale_scale])

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_weighted_norm {d : ℕ} (s : Fin d → ℝ) (a : lLp d) :
    ‖a‖^2=lNormSq s (lUnscaleCoeff s a) := by
  have H := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at H
  exact H.trans (tsum_congr (fun k => by rw [← l_scale_sq,l_unscale_scale]))

/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lToHilbert {d : ℕ} (s : Fin d → ℝ) (c : lFrequency d → ℂ)
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) : lLp d :=
  ⟨lScaleCoeff s c,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,l_scale_sq] using hc)⟩

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_hilbert_inverse {d : ℕ} (s : Fin d → ℝ) (c : lFrequency d → ℂ)
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) : lUnscaleCoeff s (lToHilbert s c hc)=c := by
  funext k
  change (Real.sqrt (lWeight s k) : ℂ)*c k/(Real.sqrt (lWeight s k) : ℂ)=c k
  have h : (Real.sqrt (lWeight s k) : ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (l_weight_pos s k)).ne'
  field_simp [h]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_toHilbert_norm {d : ℕ} (s : Fin d → ℝ) (c : lFrequency d → ℂ)
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) : ‖lToHilbert s c hc‖^2=lNormSq s c := by
  rw [l_weighted_norm s,l_hilbert_inverse]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_hilbert_bijective {d : ℕ} (s : Fin d → ℝ) :
    Function.Bijective (fun a : lLp d => (⟨lUnscaleCoeff s a,l_weighted_summable s a⟩ :
      {c : lFrequency d → ℂ // Summable (fun k => lWeight s k * ‖c k‖^2)})) := by
  constructor
  · intro a b h
    apply lp.ext
    funext k
    have H := congrArg (fun c : {c : lFrequency d → ℂ // Summable (fun k => lWeight s k * ‖c k‖^2)} => lScaleCoeff s c.1 k) h
    exact (l_unscale_scale s a k).symm.trans (H.trans (l_unscale_scale s b k))
  · rintro ⟨c,hc⟩
    exact ⟨lToHilbert s c hc,Subtype.ext (l_hilbert_inverse s c hc)⟩

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_weight_cauchy_term {d : ℕ} (s : Fin d → ℝ) (c : lFrequency d → ℂ) (k : lFrequency d) :
    Real.sqrt (lWeight s k*‖c k‖^2)*Real.sqrt ((lWeight s k)⁻¹)=‖c k‖ := by
  rw [← Real.sqrt_mul (mul_nonneg (l_weight_pos s k).le (sq_nonneg ‖c k‖))]
  have h := (l_weight_pos s k).ne'
  rw [show lWeight s k*‖c k‖^2*(lWeight s k)⁻¹=‖c k‖^2 by field_simp [h],Real.sqrt_sq (norm_nonneg _)]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_absolute_coeff {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) :
    Summable (fun k => ‖c k‖) ∧
      (∑' k,‖c k‖) ≤ Real.sqrt (lNormSq s c)*Real.sqrt (∑' k,(lWeight s k)⁻¹) := by
  have hi := (l_inv_weight_sum s hs).1
  have hbound (S : Finset (lFrequency d)) : ∑ k ∈ S, ‖c k‖ ≤ Real.sqrt (lNormSq s c)*Real.sqrt (∑' k,(lWeight s k)⁻¹) := by
    calc
      _ = ∑ k ∈ S, Real.sqrt (lWeight s k*‖c k‖^2)*Real.sqrt ((lWeight s k)⁻¹) :=
        Finset.sum_congr rfl (fun k _ => (l_weight_cauchy_term s c k).symm)
      _ ≤ Real.sqrt (∑ k ∈ S,lWeight s k*‖c k‖^2)*Real.sqrt (∑ k ∈ S,(lWeight s k)⁻¹) :=
        Real.sum_sqrt_mul_sqrt_le S (fun k => mul_nonneg (l_weight_pos s k).le (sq_nonneg ‖c k‖)) (fun k => inv_nonneg.mpr (l_weight_pos s k).le)
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (hc.sum_le_tsum S (fun k _ => mul_nonneg (l_weight_pos s k).le (sq_nonneg ‖c k‖))))
        (Real.sqrt_le_sqrt (hi.sum_le_tsum S (fun k _ => inv_nonneg.mpr (l_weight_pos s k).le))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have H := summable_of_sum_le (fun k => norm_nonneg (c k)) hbound
  exact ⟨H,H.tsum_le_of_sum_le hbound⟩

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_unweighted_square {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,0 ≤ s i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) : Summable (fun k => ‖c k‖^2) := by
  apply hc.of_nonneg_of_le (fun k => sq_nonneg _) _
  intro k
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (l_weight_ge_one hs k) (sq_nonneg ‖c k‖)

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_mode_exp {d : ℕ} (k : lFrequency d) (x : Fin d → ℝ) :
    mFourier k (fun i => (x i : UnitAddCircle)) =
      Complex.exp ((2 : ℂ)*(Real.pi : ℂ)*Complex.I*(∑ i, (k i : ℂ)*(x i : ℂ))) := by
  change (∏ i, fourier (k i) (x i : UnitAddCircle)) = _
  calc
    _ = ∏ i,Complex.exp ((2 : ℂ)*(Real.pi : ℂ)*Complex.I*((k i : ℂ)*(x i : ℂ))) := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Complex.ofReal_one,div_one,mul_assoc] using (fourier_coe_apply (T := 1) (n := k i) (x := x i))
    _ = _ := by rw [← Complex.exp_sum,Finset.mul_sum]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
def lSeries {d : ℕ} (c : lFrequency d → ℂ) : C(lTorus d,ℂ) :=
  ∑' k,c k • mFourier k

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_series_absolute {d : ℕ} {c : lFrequency d → ℂ} (hc : Summable (fun k => ‖c k‖)) :
    Summable (fun k => ‖c k • mFourier k‖) := by simpa only [norm_smul,mFourier_norm,mul_one] using hc

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_series_hasSum {d : ℕ} {c : lFrequency d → ℂ} (hc : Summable (fun k => ‖c k‖)) :
    HasSum (fun k => c k • mFourier k) (lSeries c) :=
  (l_series_absolute hc).of_norm.hasSum

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_series_pointwise {d : ℕ} {c : lFrequency d → ℂ} (hc : Summable (fun k => ‖c k‖)) (x : lTorus d) :
    HasSum (fun k => c k*mFourier k x) (lSeries c x) := by
  simpa only [map_smul,smul_eq_mul] using (ContinuousMap.evalCLM ℂ x).hasSum (l_series_hasSum hc)

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_series_fourier {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) (k : lFrequency d) :
    mFourierCoeff (lSeries c) k=c k := by
  have hsq : Summable (fun k => ‖c k‖^2) := l_unweighted_square (s := s) (fun i => by linarith [hs i]) hc
  let y : lLp d := ⟨c,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hsq)⟩
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  let F : Lp ℂ 2 (lMeasure d) := ContinuousMap.toLp 2 (lMeasure d) ℂ (lSeries c)
  let B := mFourierBasis (d := Fin d)
  have h1 : HasSum (fun i => c i • mFourierLp 2 i) F := by
    simpa only [map_smul] using
      (ContinuousMap.toLp 2 (lMeasure d) ℂ).hasSum (l_series_hasSum (l_absolute_coeff hs hc).1)
  have h2 : HasSum (fun i => c i • mFourierLp 2 i) (B.repr.symm y) := by
    simpa only [B,coe_mFourierBasis] using B.hasSum_repr_symm y
  have hF : F=B.repr.symm y := h1.unique h2
  rw [← mFourierCoeff_toLp,← mFourierBasis_repr]
  change B.repr F k=c k
  rw [hF,B.repr.apply_symm_apply]

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_series_unique {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) (f : C(lTorus d,ℂ)) (hf : ∀ k,mFourierCoeff f k=c k) :
    f=lSeries c := by
  have ha : Summable c := (l_absolute_coeff hs hc).1.of_norm
  have hf' : Summable (mFourierCoeff f) := ha.congr (fun k => (hf k).symm)
  have H := hasSum_mFourier_series_of_summable hf'
  simp_rw [hf] at H
  exact H.unique (l_series_hasSum (l_absolute_coeff hs hc).1)

/-- Math Workspace anchor: h-94c254a78f172a63 -/
theorem l_integral_coeff_zero {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) :
    (∫ x : lTorus d,lSeries c x ∂lMeasure d)=c 0 := by
  simpa only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul] using l_series_fourier hs hc 0

end
end MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
