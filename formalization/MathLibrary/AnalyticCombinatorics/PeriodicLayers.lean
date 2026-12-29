import MathLibrary.AnalyticCombinatorics.DominantLayers
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section
open scoped Topology BigOperators
open Filter Asymptotics Polynomial
namespace MathLibrary.AnalyticCombinatorics

private theorem inverse_nat_tendsto_zero :
    Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero]
    using (Complex.continuous_ofReal.continuousAt.tendsto.comp h)

private theorem bigO_inverse_tendsto_zero (f : ℕ → ℂ)
    (hf : f =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹)) : Tendsto f atTop (𝓝 0) :=
  (isLittleO_one_iff ℂ).mp (hf.trans_isLittleO ((isLittleO_one_iff ℂ).mpr inverse_nat_tendsto_zero))

def unitPhaseCesaroMean (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N:ℂ)⁻¹ * ∑ n ∈ Finset.range N, f n

private theorem complexMean_zero {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (unitPhaseCesaroMean f) atTop (𝓝 0) := by
  apply hf.cesaro_smul.congr'
  exact Eventually.of_forall fun n => by
    dsimp [unitPhaseCesaroMean]
    change (↑((n:ℝ)⁻¹):ℂ) * (∑ i ∈ Finset.range n, f i) = _
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]

private theorem unit_geom_mean_bound (u : ℂ) (hu : ‖u‖=1) (hu1 : u ≠ 1) (N : ℕ) :
    ‖unitPhaseCesaroMean (fun n => u^n) N‖ ≤ (2/‖u-1‖)*‖(N:ℂ)⁻¹‖ := by
  have h : ‖u^N-1‖ ≤ 2 := by
    calc
      ‖u^N-1‖ ≤ ‖u^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow,hu]; norm_num
  rw [unitPhaseCesaroMean,geom_sum_eq hu1,norm_mul,norm_div,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)

private theorem unit_geom_mean_zero (u : ℂ) (hu : ‖u‖=1) (hu1 : u ≠ 1) :
    Tendsto (unitPhaseCesaroMean (fun n => u^n)) atTop (𝓝 0) := by
  apply bigO_inverse_tendsto_zero
  exact IsBigO.of_bound (2/‖u-1‖) (Eventually.of_forall (unit_geom_mean_bound u hu hu1))

private theorem unit_twist_tendsto_zero (f : ℕ → ℂ) (hf : Tendsto f atTop (𝓝 0))
    (u : ℂ) (hu : ‖u‖=1) : Tendsto (fun n => f n*u^n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hf ε hε
  refine ⟨N,fun n hn => ?_⟩
  simpa [dist_zero_right, norm_mul, norm_pow,hu] using hN n hn

private theorem complexMean_const_mul (c : ℂ) (f : ℕ → ℂ) (N : ℕ) :
    unitPhaseCesaroMean (fun n => c*f n) N = c*unitPhaseCesaroMean f N := by
  simp only [unitPhaseCesaroMean, ← Finset.mul_sum]
  ring

private theorem complexMean_finset_sum {ι : Type*} (S : Finset ι)
    (f : ι → ℕ → ℂ) (N : ℕ) :
    unitPhaseCesaroMean (fun n => ∑ a ∈ S, f a n) N = ∑ a ∈ S, unitPhaseCesaroMean (f a) N := by
  simp only [unitPhaseCesaroMean,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem unit_mean_one : Tendsto (unitPhaseCesaroMean (fun _ => (1:ℂ))) atTop (𝓝 1) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp [unitPhaseCesaroMean,h]

/-- Cesaro extraction of a single unit frequency from an actual finite
sum; all distinct frequencies vanish in the mean.
Math Workspace anchor: h-df3872272ff219d4 -/
theorem finite_unit_frequency_extraction {ι : Type*} (S : Finset ι) (u c : ι → ℂ)
    (hu : ∀ a ∈ S, ‖u a‖=1)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, u a=u b → a=b)
    (σ : ι) (hσ : σ ∈ S) :
    Tendsto (fun N => unitPhaseCesaroMean (fun n => (∑ a ∈ S, c a*u a^n)*(u σ)⁻¹^n) N)
      atTop (𝓝 (c σ)) := by
  classical
  have hσne : u σ ≠ 0 := by
    intro he
    have h := hu σ hσ
    simp [he] at h
  have hf : ∀ a ∈ S, Tendsto (fun N => c a*unitPhaseCesaroMean (fun n => (u a*(u σ)⁻¹)^n) N) atTop
      (𝓝 (if a=σ then c a else 0)) := by
    intro a ha
    by_cases he : a=σ
    · subst a
      simpa [hσne] using unit_mean_one.const_mul (c σ)
    · have hn : ‖u a*(u σ)⁻¹‖ = 1 := by simp [norm_inv,hu a ha,hu σ hσ]
      have hne : u a*(u σ)⁻¹ ≠ 1 := by
        intro h
        apply he
        apply hinj a ha σ hσ
        field_simp at h
        simpa using h
      simpa [he] using (unit_geom_mean_zero (u a*(u σ)⁻¹) hn hne).const_mul (c a)
  have ht := tendsto_finset_sum S hf
  rw [Finset.sum_eq_single σ (fun a _ ha => if_neg ha) (fun h => (h hσ).elim)] at ht
  rw [if_pos rfl] at ht
  apply ht.congr'
  exact Eventually.of_forall fun N => by
    dsimp only
    simp_rw [← complexMean_const_mul]
    rw [← complexMean_finset_sum]
    congr 1
    funext n
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [mul_pow]
    ring

/-- A finite sum of distinct unit phases cannot tend to zero unless
every one of its coefficients is zero.
Math Workspace anchor: h-df3872272ff219d4 -/
theorem finite_unit_frequency_vanishing {ι : Type*} (S : Finset ι) (u c : ι → ℂ)
    (hu : ∀ a ∈ S, ‖u a‖=1)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, u a=u b → a=b)
    (h : Tendsto (fun n : ℕ => ∑ a ∈ S, c a*u a^n) atTop (𝓝 0)) :
    ∀ σ ∈ S, c σ=0 := by
  intro σ hσ
  have htw := unit_twist_tendsto_zero _ h (u σ)⁻¹ (by simp [norm_inv,hu σ hσ])
  exact tendsto_nhds_unique (finite_unit_frequency_extraction S u c hu hinj σ hσ)
    (complexMean_zero htw)

def HasResidueLimits (s : ℕ → ℂ) (p : ℕ) : Prop :=
    ∀ r : ℕ, r < p → ∃ L : ℂ, Tendsto (fun j : ℕ => s (p*j+r)) atTop (𝓝 L)

private theorem residue_period_shift_zero (s : ℕ → ℂ) (p : ℕ) (hp : 0 < p)
    (hs : HasResidueLimits s p) :
    Tendsto (fun n => s (n+p)-s n) atTop (𝓝 0) := by
  classical
  have hh : ∀ r : Fin p, Tendsto (fun j : ℕ => s (p*j+r.val+p)-s (p*j+r.val)) atTop (𝓝 0) := by
    intro r
    obtain ⟨L,hL⟩ := hs r.val r.isLt
    have hshift := hL.comp (tendsto_add_atTop_nat 1)
    have hsub := hshift.sub hL
    rw [sub_self] at hsub
    apply hsub.congr'
    exact Eventually.of_forall fun j => by
      dsimp [Function.comp_def]
      congr 2
      ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail (r : Fin p) : ∃ N : ℕ, ∀ j ≥ N,
      dist (s (p*j+r.val+p)-s (p*j+r.val)) 0 < ε := (Metric.tendsto_atTop.mp (hh r)) ε hε
  choose N hN using htail
  let B : ℕ := Finset.univ.sup N
  refine ⟨B*p,fun n hn => ?_⟩
  let r : Fin p := ⟨n%p,Nat.mod_lt _ hp⟩
  have hB : B ≤ n/p := (Nat.le_div_iff_mul_le hp).mpr hn
  have hNr : N r ≤ B := Finset.le_sup (Finset.mem_univ r)
  have H := hN r (n/p) (hNr.trans hB)
  simpa [r,Nat.div_add_mod] using H

private theorem progress_atTop (p r : ℕ) (hp : 0 < p) :
    Tendsto (fun j : ℕ => p*j+r) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  exact (Nat.le_mul_of_pos_left n hp).trans (Nat.le_add_right _ _)

def phaseSum {ι : Type*} (S : Finset ι) (u c : ι → ℂ) (n : ℕ) : ℂ :=
    ∑ a ∈ S, c a*u a^n

/-- Exact arithmetic progression criterion for a finite sum of distinct
unit phases plus a genuinely vanishing additive error.
Math Workspace anchor: h-df3872272ff219d4 -/
theorem finite_phase_residue_limits_iff {ι : Type*} (S : Finset ι) (u c : ι → ℂ)
    (s : ℕ → ℂ) (p : ℕ) (hp : 0 < p)
    (hu : ∀ a ∈ S, ‖u a‖=1)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, u a=u b → a=b)
    (hc : ∀ a ∈ S, c a ≠ 0)
    (herr : Tendsto (fun n => s n-phaseSum S u c n) atTop (𝓝 0)) :
    HasResidueLimits s p ↔ ∀ a ∈ S, u a^p = 1 := by
  constructor
  · intro h
    have hsd := residue_period_shift_zero s p hp h
    have he' := herr.comp (tendsto_add_atTop_nat p)
    have hed := he'.sub herr
    rw [sub_self] at hed
    have hdd := hsd.sub hed
    rw [sub_self] at hdd
    have hd : Tendsto (fun n => ∑ a ∈ S, (c a*(u a^p-1))*u a^n) atTop (𝓝 0) := by
      apply hdd.congr'
      exact Eventually.of_forall fun n => by
        dsimp [Function.comp_def,phaseSum]
        have he : s (n+p)-s n-(s (n+p)-∑ a ∈ S,c a*u a^(n+p)-(s n-∑ a ∈ S,c a*u a^n)) =
            (∑ a ∈ S,c a*u a^(n+p))-(∑ a ∈ S,c a*u a^n) := by ring
        rw [he,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        rw [pow_add]
        ring
    have hz := finite_unit_frequency_vanishing S u (fun a => c a*(u a^p-1)) hu hinj hd
    intro a ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hz a ha)).resolve_left (hc a ha))
  · intro h r hr
    have hh : ∀ j : ℕ, phaseSum S u c (p*j+r)=phaseSum S u c r := by
      intro j
      apply Finset.sum_congr rfl
      intro a ha
      rw [pow_add,pow_mul,h a ha,one_pow,one_mul]
    refine ⟨phaseSum S u c r,?_⟩
    have he := herr.comp (progress_atTop p r hp)
    have ht := he.add (tendsto_const_nhds (x:=phaseSum S u c r))
    rw [zero_add] at ht
    apply ht.congr'
    exact Eventually.of_forall fun j => by
      dsimp [Function.comp_def]
      rw [hh]
      ring

def leadingPhase (R : ℝ) (a : ℂ) : ℂ := (R:ℂ)/a

def leadingWeight (Q : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (d : ℕ) (a : ℂ) : ℂ :=
  if h : d < poleMultiplicity Q a then A a ⟨d,h⟩/(d.factorial:ℂ) else 0

/-- The angular head of 5.3 is exactly the finite sum of unit phases
and nonzero factorial-scaled coefficients used by exercise 5.5.
Math Workspace anchor: h-df3872272ff219d4 -/
theorem angularHead_actual_phase_sum (Q : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (R : ℝ) (d : ℕ) (θ : ℂ → ℝ) (hR : 0 < R)
    (hθ : ∀ a ∈ highestRing Q R d, a = (R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I)) (n : ℕ) :
    angularHead Q A R d θ n = phaseSum (highestRing Q R d) (leadingPhase R) (leadingWeight Q A d) n := by
  classical
  apply Finset.sum_congr rfl
  intro a ha
  have hd : d < poleMultiplicity Q a := by have := (Finset.mem_filter.mp ha).2; omega
  have hphase : leadingPhase R a = Complex.exp (-((θ a:ℂ)*Complex.I)) := by
    calc
      leadingPhase R a = (R:ℂ)/((R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I)) :=
        congrArg (fun b : ℂ => (R:ℂ)/b) (hθ a ha)
      _ = _ := by
        rw [Complex.exp_neg]
        have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
        field_simp
  simp only [leadingWeight,dif_pos hd,hphase,← Complex.exp_nat_mul]
  congr 2
  ring

/-- Actual rational Taylor coefficients have residue-class limits
exactly when all highest-order dominant poles have the stated pth-root condition.
Math Workspace anchor: h-df3872272ff219d4 -/
theorem rational_layer_residue_limits (Q H : ℂ[X])
    (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ) (R : ℝ) (d p : ℕ) (hp : 0 < p)
    (hl : IsDominantLayer Q R d)
    (htop : ∀ a ∈ highestRing Q R d, ∀ j : Fin (poleMultiplicity Q a), j.val=d → A a j ≠ 0) :
    HasResidueLimits (fun n => (R:ℂ)^n*layerCoefficient Q H A n/(n:ℂ)^d) p ↔
      ∀ a ∈ highestRing Q R d, (a/(R:ℂ))^p=1 := by
  classical
  obtain ⟨θ,hθ⟩ := actual_dominant_angles_exist Q R d
  have hR := hl.1
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hu : ∀ a ∈ highestRing Q R d, ‖leadingPhase R a‖=1 := by
    intro a ha
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    simp [leadingPhase,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hR.ne']
  have hinj : ∀ a ∈ highestRing Q R d, ∀ b ∈ highestRing Q R d,
      leadingPhase R a=leadingPhase R b → a=b := by
    intro a ha b hb he
    apply inv_injective
    apply mul_left_cancel₀ hR'
    simpa [leadingPhase,div_eq_mul_inv] using he
  have hc : ∀ a ∈ highestRing Q R d, leadingWeight Q A d a ≠ 0 := by
    intro a ha
    have h : d < poleMultiplicity Q a := by have := (Finset.mem_filter.mp ha).2; omega
    simp only [leadingWeight,dif_pos h]
    exact div_ne_zero (htop a ha ⟨d,h⟩ rfl) (by exact_mod_cast d.factorial_ne_zero)
  have he : Tendsto (fun n => (R:ℂ)^n*layerCoefficient Q H A n/(n:ℂ)^d-
      phaseSum (highestRing Q R d) (leadingPhase R) (leadingWeight Q A d) n) atTop (𝓝 0) := by
    apply bigO_inverse_tendsto_zero
    apply (dominant_layer_normalized_error Q H A R d hl).congr'
    · exact Eventually.of_forall fun n => by
        dsimp only
        rw [angularHead_eq Q A R d θ hl hθ,angularHead_actual_phase_sum Q A R d θ hR hθ]
    · exact Eventually.of_forall fun _ => rfl
  rw [finite_phase_residue_limits_iff _ _ _ _ p hp hu hinj hc he]
  constructor <;> intro H' a ha
  · have h := H' a ha
    rw [leadingPhase,← inv_div,inv_pow,inv_eq_one] at h
    exact h
  · have h := H' a ha
    rw [leadingPhase,← inv_div,inv_pow,inv_eq_one]
    exact h

private theorem real_polynomial_conj_eval (P : ℝ[X]) (z : ℂ) :
    starRingEnd ℂ ((P.map Complex.ofRealHom).eval (starRingEnd ℂ z)) =
      (P.map Complex.ofRealHom).eval z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | monomial n x => simp [Polynomial.map_monomial,Polynomial.eval_monomial,map_mul,map_pow]

private theorem real_rational_conj_eval (P Q : ℝ[X]) (z : ℂ) :
    starRingEnd ℂ (rationalFunction (P.map Complex.ofRealHom) (Q.map Complex.ofRealHom) (starRingEnd ℂ z)) =
      rationalFunction (P.map Complex.ofRealHom) (Q.map Complex.ofRealHom) z := by
  simp only [rationalFunction,map_div₀,real_polynomial_conj_eval]

private theorem actual_real_coefficients (P Q : ℝ[X]) (a : ℕ → ℂ)
    (hs : HasFPowerSeriesAt (rationalFunction (P.map Complex.ofRealHom) (Q.map Complex.ofRealHom))
      (FormalMultilinearSeries.ofScalars ℂ a) 0) :
    ∀ n, (a n).im = 0 := by
  obtain ⟨r,hball⟩ := hs
  have hconj : HasFPowerSeriesOnBall (rationalFunction (P.map Complex.ofRealHom) (Q.map Complex.ofRealHom))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => starRingEnd ℂ (a n))) 0 r := by
    refine ⟨hball.r_le.trans (FormalMultilinearSeries.radius_le_of_le (fun n => by
      simp)),hball.r_pos,?_⟩
    intro y hy
    have hy' : starRingEnd ℂ y ∈ Metric.eball (0:ℂ) r := by
      simpa [Metric.mem_eball,edist_dist,dist_zero_right,Complex.norm_conj] using hy
    have hh := Complex.hasSum_conj'.mpr (hball.hasSum hy')
    simpa [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,map_mul,map_pow,
      real_rational_conj_eval] using hh
  have he := hball.hasFPowerSeriesAt.eq_formalMultilinearSeries hconj.hasFPowerSeriesAt
  have he' := (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mp he
  intro n
  have hn := congrFun he' n
  exact Complex.conj_eq_iff_im.mp hn.symm

private theorem real_residue_limits_equiv (s : ℕ → ℂ) (p : ℕ)
    (hs : ∀ n, (s n).im=0) :
    HasResidueLimits s p ↔
      ∀ r : ℕ, r<p → ∃ L : ℝ, Tendsto (fun j : ℕ => (s (p*j+r)).re) atTop (𝓝 L) := by
  constructor
  · intro h r hr
    obtain ⟨L,hL⟩ := h r hr
    exact ⟨L.re,Complex.continuous_re.continuousAt.tendsto.comp hL⟩
  · intro h r hr
    obtain ⟨L,hL⟩ := h r hr
    refine ⟨(L:ℂ),?_⟩
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hL).congr'
    exact Eventually.of_forall fun j => by
      dsimp [Function.comp_def]
      simpa [hs (p*j+r)] using Complex.re_add_im (s (p*j+r))

/-- Exercise 5.5 on the real-coefficient reduced quotient itself,
with genuine real coefficients and finite real limits.
Math Workspace anchor: h-df3872272ff219d4 -/
theorem exercise55_real_rational (P Q : ℝ[X]) (hQ0 : Q.eval 0 ≠ 0)
    (hcop : IsCoprime P Q) (hQnc : Q.degree ≠ 0) :
    ∃ H A R d,
      IsDominantLayer (Q.map Complex.ofRealHom) R d ∧
      HasFPowerSeriesAt (rationalFunction (P.map Complex.ofRealHom) (Q.map Complex.ofRealHom))
        (FormalMultilinearSeries.ofScalars ℂ (layerCoefficient (Q.map Complex.ofRealHom) H A)) 0 ∧
      (∀ n, (layerCoefficient (Q.map Complex.ofRealHom) H A n).im=0) ∧
      ∀ p : ℕ, 0<p →
        ((∀ r : ℕ, r<p → ∃ L : ℝ, Tendsto (fun j : ℕ =>
          (((R:ℂ)^(p*j+r) * layerCoefficient (Q.map Complex.ofRealHom) H A (p*j+r))/
            ((p*j+r:ℕ):ℂ)^d).re) atTop (𝓝 L)) ↔
          ∀ a ∈ highestRing (Q.map Complex.ofRealHom) R d, (a/(R:ℂ))^p=1) := by
  have hQ0' : (Q.map Complex.ofRealHom).eval 0 ≠ 0 := by simpa using hQ0
  have hcop' := (isCoprime_iff_no_common_complex_root _ _).mp (hcop.map (Polynomial.mapRingHom Complex.ofRealHom))
  have hQnc' : (Q.map Complex.ofRealHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]; exact hQnc
  obtain ⟨H,A,R,d,hl,_,hs,htop,_⟩ := rational_dominant_layer_5_3 _ _ hQ0' hcop' hQnc'
  have hre := actual_real_coefficients P Q _ hs
  refine ⟨H,A,R,d,hl,hs,hre,?_⟩
  intro p hp
  let s := fun n : ℕ => (R:ℂ)^n*layerCoefficient (Q.map Complex.ofRealHom) H A n/(n:ℂ)^d
  have hreal : ∀ n, (s n).im=0 := by
    intro n
    have ha : ((layerCoefficient (Q.map Complex.ofRealHom) H A n).re:ℂ) =
        layerCoefficient (Q.map Complex.ofRealHom) H A n := by
      simpa [hre n] using Complex.re_add_im (layerCoefficient (Q.map Complex.ofRealHom) H A n)
    dsimp [s]
    rw [← ha,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_natCast,
      ← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_im]
  exact (real_residue_limits_equiv s p hreal).symm.trans
    (rational_layer_residue_limits (Q.map Complex.ofRealHom) H A R d p hp hl htop)

def ex52Linear : ℂ[X] := 1-C 2*X
def ex52Quadratic : ℂ[X] := 1+C 4*X^2
def ex52P : ℂ[X] := ex52Linear+ex52Quadratic^2
def ex52Q : ℂ[X] := ex52Linear*ex52Quadratic^2
def ex52Pos : ℂ := 1/2
def ex52Upper : ℂ := Complex.I/2
def ex52Lower : ℂ := -Complex.I/2

private theorem ex52_distinct : ex52Pos ≠ ex52Upper ∧ ex52Pos ≠ ex52Lower ∧ ex52Upper ≠ ex52Lower := by
  constructor
  · intro h
    have he := congrArg Complex.re h
    norm_num [ex52Pos,ex52Upper,Complex.div_re] at he
  · constructor
    · intro h
      have he := congrArg Complex.re h
      norm_num [ex52Pos,ex52Lower,Complex.div_re] at he
    · intro h
      have he := congrArg Complex.im h
      norm_num [ex52Upper,ex52Lower,Complex.div_im] at he

private theorem ex52_linear_fact : ex52Linear = C (-2)*(X-C ex52Pos) := by
  apply Polynomial.funext
  intro z
  simp [ex52Linear,ex52Pos]
  ring

private theorem ex52_quad_fact : ex52Quadratic = C 4*((X-C ex52Upper)*(X-C ex52Lower)) := by
  apply Polynomial.funext
  intro z
  simp [ex52Quadratic,ex52Upper,ex52Lower]
  linear_combination Complex.I_sq

private theorem ex52Q0 : ex52Q.eval 0 ≠ 0 := by norm_num [ex52Q,ex52Linear,ex52Quadratic]

private theorem ex52Qne : ex52Q ≠ 0 := by
  intro he
  exact ex52Q0 (by simp [he])

private theorem ex52_roots_exact :
    ex52Q.roots = {ex52Pos} + 2 • ({ex52Upper} + {ex52Lower} : Multiset ℂ) := by
  rw [ex52Q,roots_mul (by exact ex52Qne),roots_pow,ex52_linear_fact,ex52_quad_fact,
    roots_C_mul _ (by norm_num),roots_C_mul _ (by norm_num),roots_X_sub_C,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,roots_X_sub_C]

/-- Actual reduced denominator roots and multiplicities.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_roots :
    poleSet ex52Q={ex52Pos,ex52Upper,ex52Lower} ∧
      poleMultiplicity ex52Q ex52Pos=1 ∧
      poleMultiplicity ex52Q ex52Upper=2 ∧
      poleMultiplicity ex52Q ex52Lower=2 := by
  classical
  obtain ⟨hab,hac,hbc⟩ := ex52_distinct
  rw [poleSet,ex52_roots_exact]
  refine ⟨?_,?_,?_,?_⟩
  · ext a
    simp
  all_goals rw [poleMultiplicity,← Polynomial.count_roots,ex52_roots_exact]
  · simp [hab,hac]
  · simp [hbc,Ne.symm hab]
  · simp [Ne.symm hac,Ne.symm hbc]

private theorem ex52_eval_quad_pos : ex52Quadratic.eval ex52Pos=2 := by
  norm_num [ex52Quadratic,ex52Pos]

private theorem ex52_eval_quad_upper : ex52Quadratic.eval ex52Upper=0 := by
  norm_num [ex52Quadratic,ex52Upper,div_pow,Complex.I_sq]

private theorem ex52_eval_quad_lower : ex52Quadratic.eval ex52Lower=0 := by
  norm_num [ex52Quadratic,ex52Lower,div_pow,Complex.I_sq]

private theorem ex52_eval_linear_pos : ex52Linear.eval ex52Pos=0 := by
  norm_num [ex52Linear,ex52Pos]

private theorem ex52_eval_linear_upper : ex52Linear.eval ex52Upper=1-Complex.I := by
  simp [ex52Linear,ex52Upper]; ring
private theorem ex52_eval_linear_lower : ex52Linear.eval ex52Lower=1+Complex.I := by
  simp [ex52Linear,ex52Lower]; ring

private theorem ex52_num_ne_at_poles : ∀ a ∈ poleSet ex52Q, ex52P.eval a ≠ 0 := by
  classical
  intro a ha
  rw [exercise52_roots.1] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · norm_num [ex52P,ex52_eval_linear_pos,ex52_eval_quad_pos]
  · simp [ex52P,ex52_eval_quad_upper,ex52_eval_linear_upper]; norm_num [Complex.ext_iff]
  · simp [ex52P,ex52_eval_quad_lower,ex52_eval_linear_lower]; norm_num [Complex.ext_iff]

private theorem ex52_coprime : ∀ a : ℂ, ex52P.eval a ≠ 0 ∨ ex52Q.eval a ≠ 0 := by
  intro a
  by_cases he : ex52Q.eval a=0
  · exact Or.inl (ex52_num_ne_at_poles a
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ex52Qne).mpr he)))
  · exact Or.inr he

private theorem ex52_degree_nc : ex52Q.degree ≠ 0 := by
  exact (degree_pos_of_root ex52Qne (by simp [IsRoot,ex52Q,ex52_eval_linear_pos] : ex52Q.IsRoot ex52Pos)).ne'

private theorem ex52_radius_norms :
    ‖ex52Pos‖=1/2 ∧ ‖ex52Upper‖=1/2 ∧ ‖ex52Lower‖=1/2 := by
  norm_num [ex52Pos,ex52Upper,ex52Lower,norm_div,Complex.norm_I,norm_neg]

/-- Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_dominant_ring :
    IsDominantLayer ex52Q (1/2) 1 ∧
      highestRing ex52Q (1/2) 1 = {ex52Upper,ex52Lower} := by
  classical
  rw [highestRing,primaryRing,exercise52_roots.1]
  obtain ⟨hab,hac,hbc⟩ := ex52_distinct
  have hfilter : ({ex52Pos,ex52Upper,ex52Lower} : Finset ℂ).filter (fun a => ‖a‖=1/2) =
      {ex52Pos,ex52Upper,ex52Lower} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl|rfl|rfl) <;> simp [ex52_radius_norms]
  rw [hfilter]
  have hs : ({ex52Pos,ex52Upper,ex52Lower} : Finset ℂ).filter (fun a => poleMultiplicity ex52Q a=1+1) =
      {ex52Upper,ex52Lower} := by
    ext a
    by_cases h : a=ex52Pos
    · subst a
      simp [exercise52_roots.2.1,hab,hac]
    · by_cases h' : a=ex52Upper
      · subst a
        simp [exercise52_roots.2.2.1]
      · by_cases h'' : a=ex52Lower
        · subst a
          simp [exercise52_roots.2.2.2]
        · simp [h,h',h'']
  refine ⟨?_,hs⟩
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro a ha
    rw [exercise52_roots.1] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [ex52_radius_norms]
  · intro a ha
    rw [primaryRing,exercise52_roots.1,hfilter] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [exercise52_roots]
  · rw [highestRing,primaryRing,exercise52_roots.1,hfilter,hs]
    simp

def ex52A (a : ℂ) (_ : Fin (poleMultiplicity ex52Q a)) : ℂ :=
  if a=ex52Pos then 1 else 1/4

private theorem fin_sum_one_of_eq (m : ℕ) (hm : m=1) (f : ℕ → ℂ) :
    (∑ j : Fin m, f j.val) = f 0 := by subst m; simp
private theorem fin_sum_two_of_eq (m : ℕ) (hm : m=2) (f : ℕ → ℂ) :
    (∑ j : Fin m, f j.val) = f 0+f 1 := by subst m; simp [Fin.sum_univ_two]

private theorem ex52_inverse_pos : ex52Pos⁻¹=2 := by norm_num [ex52Pos]
private theorem ex52_inverse_upper : ex52Upper⁻¹= -2*Complex.I := by
  have h : ex52Upper*(-2*Complex.I)=1 := by
    unfold ex52Upper
    linear_combination -Complex.I_sq
  exact (inv_eq_of_mul_eq_one_right h)
private theorem ex52_inverse_lower : ex52Lower⁻¹=2*Complex.I := by
  have h : ex52Lower*(2*Complex.I)=1 := by
    unfold ex52Lower
    linear_combination -Complex.I_sq
  exact (inv_eq_of_mul_eq_one_right h)

private theorem ex52_eval_quad_prod (z : ℂ) :
    ex52Quadratic.eval z = (1+2*Complex.I*z)*(1-2*Complex.I*z) := by
  simp [ex52Quadratic]
  linear_combination 4*z^2*Complex.I_sq

private theorem ex52_pfd_pair (u : ℂ) (h₁ : 1+u ≠ 0) (h₂ : 1-u ≠ 0) :
    1/((1+u)*(1-u))^2 =
      (1/4:ℂ)/(1+u)+(1/4:ℂ)/(1+u)^2+
        ((1/4:ℂ)/(1-u)+(1/4:ℂ)/(1-u)^2) := by
  field_simp
  ring

/-- The exercise is exactly the quotient specified by the two summands,
and its sole simple-pole contribution and both double-pole principal
parts are the explicit normalized partial fractions.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_rational_decomposition (z : ℂ) (hz : ex52Q.eval z ≠ 0) :
    rationalFunction ex52P ex52Q z =
      1/(1+4*z^2)^2+1/(1-2*z) ∧
    rationalFunction ex52P ex52Q z =
      (0:ℂ[X]).eval z + ∑ a ∈ poleSet ex52Q, ∑ j : Fin (poleMultiplicity ex52Q a),
        ex52A a j/(1-z/a)^(j.val+1) := by
  classical
  obtain ⟨hab,hac,hbc⟩ := ex52_distinct
  have hlin : ex52Linear.eval z ≠ 0 := by
    intro he; apply hz; simp [ex52Q,he]
  have hquad : ex52Quadratic.eval z ≠ 0 := by
    intro he; apply hz; simp [ex52Q,he]
  have h1 : 1-2*z ≠ 0 := by simpa [ex52Linear] using hlin
  have h2 : (1+4*z^2) ≠ 0 := by simpa [ex52Quadratic] using hquad
  have hplus : 1+2*Complex.I*z ≠ 0 := by
    intro he; apply hquad; rw [ex52_eval_quad_prod,he,zero_mul]
  have hminus : 1-2*Complex.I*z ≠ 0 := by
    intro he; apply hquad; rw [ex52_eval_quad_prod,he,mul_zero]
  have hf : rationalFunction ex52P ex52Q z = 1/(1+4*z^2)^2+1/(1-2*z) := by
    simp only [rationalFunction,ex52P,ex52Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      ex52Linear,ex52Quadratic,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_X]
    have hprod (l q : ℂ) (hl : l ≠ 0) (hq : q ≠ 0) :
        (l+q^2)/(l*q^2)=1/q^2+1/l := by
      field_simp
    exact hprod _ _ h1 h2
  refine ⟨hf,?_⟩
  rw [exercise52_roots.1,Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  simp only [ex52A,if_true,if_neg (Ne.symm hab),if_neg (Ne.symm hac)]
  rw [fin_sum_one_of_eq _ exercise52_roots.2.1 (fun k => (1:ℂ)/(1-z/ex52Pos)^(k+1)),
    fin_sum_two_of_eq _ exercise52_roots.2.2.1 (fun k => (1/4:ℂ)/(1-z/ex52Upper)^(k+1)),
    fin_sum_two_of_eq _ exercise52_roots.2.2.2 (fun k => (1/4:ℂ)/(1-z/ex52Lower)^(k+1))]
  rw [hf]
  have hquad' : 1+4*z^2=(1+2*Complex.I*z)*(1-2*Complex.I*z) := by
    simpa [ex52Quadratic] using ex52_eval_quad_prod z
  rw [hquad']
  have hu := ex52_pfd_pair (2*Complex.I*z) hplus hminus
  rw [hu]
  simp only [Polynomial.eval_zero,Nat.zero_add,pow_one,Nat.reduceAdd,div_eq_mul_inv,
    ex52_inverse_pos,ex52_inverse_upper,ex52_inverse_lower]
  have he : 1-z*(-2*Complex.I)=1+2*Complex.I*z := by ring
  have he' : 1-z*(2*Complex.I)=1-2*Complex.I*z := by ring
  have he'' : 1-z*2=1-2*z := by ring
  rw [he,he',he'']
  ring

def ex52coeff (n : ℕ) : ℂ :=
  (2:ℂ)^n + (((n:ℂ)+2)/4)*((2*Complex.I)^n+(-2*Complex.I)^n)

private theorem ex52_coeff_from_pfd (n : ℕ) :
    layerCoefficient ex52Q 0 ex52A n = ex52coeff n := by
  classical
  obtain ⟨hab,hac,hbc⟩ := ex52_distinct
  rw [layerCoefficient,exercise52_roots.1,Finset.sum_insert (by simp [hab,hac]),
    Finset.sum_insert (by simp [hbc]),Finset.sum_singleton]
  simp only [ex52A,if_true,if_neg (Ne.symm hab),if_neg (Ne.symm hac)]
  rw [fin_sum_one_of_eq _ exercise52_roots.2.1 (fun k => poleCoeffTerm ex52Pos 1 k n),
    fin_sum_two_of_eq _ exercise52_roots.2.2.1 (fun k => poleCoeffTerm ex52Upper (1/4) k n),
    fin_sum_two_of_eq _ exercise52_roots.2.2.2 (fun k => poleCoeffTerm ex52Lower (1/4) k n)]
  simp only [poleCoeffTerm,Polynomial.coeff_zero,zero_add,Nat.add_zero,Nat.choose_zero_right,
    Nat.choose_one_right,Nat.cast_one,Nat.cast_add,mul_one,one_mul,
    ex52_inverse_pos,ex52_inverse_upper,ex52_inverse_lower,ex52coeff]
  ring

/-- Actual Taylor expansion, by uniqueness of normalized partial fractions
of the exact original quotient.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_true_series :
    HasFPowerSeriesAt (rationalFunction ex52P ex52Q) (FormalMultilinearSeries.ofScalars ℂ ex52coeff) 0 := by
  obtain ⟨_,H,A,_,hs,_,hunq⟩ := rational_partial_fraction_unique_5_2
    ex52P ex52Q ex52Q0 ex52_coprime ex52_degree_nc
  obtain ⟨hH,hA⟩ := hunq 0 ex52A fun z hz => (exercise52_rational_decomposition z hz).2
  subst H
  convert hs using 1
  apply (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mpr
  funext n
  rw [← ex52_coeff_from_pfd,layerCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [hA a ha]
  rfl

/-- Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_even_odd_exact (j : ℕ) :
    ex52coeff (2*j)=(2:ℂ)^(2*j)*(1+((j:ℂ)+1)*(-1:ℂ)^j) ∧
    ex52coeff (2*j+1)=(2:ℂ)^(2*j+1) := by
  have hu : (2*Complex.I)^2=(-4:ℂ) := by linear_combination 4*Complex.I_sq
  have hl : (-2*Complex.I)^2=(-4:ℂ) := by linear_combination 4*Complex.I_sq
  constructor
  · rw [ex52coeff,pow_mul (2*Complex.I),pow_mul (-2*Complex.I),hu,hl,pow_mul (2:ℂ)]
    push_cast
    have he : (-4:ℂ)^j = (4:ℂ)^j*(-1:ℂ)^j := by rw [← mul_pow]; norm_num
    rw [he]
    ring
  · rw [ex52coeff,pow_succ (2*Complex.I),pow_succ (-2*Complex.I),
      pow_mul (2*Complex.I),pow_mul (-2*Complex.I),hu,hl]
    ring

/-- The series belongs to the actual function written in the question.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_given_function_series :
    HasFPowerSeriesAt (fun z : ℂ => 1/(1+4*z^2)^2+1/(1-2*z))
      (FormalMultilinearSeries.ofScalars ℂ ex52coeff) 0 := by
  apply exercise52_true_series.congr
  filter_upwards [ex52Q.continuousAt.eventually_ne ex52Q0] with z hz
  exact (exercise52_rational_decomposition z hz).1

/-- Both genuine punctured highest-order Laurent limits are exactly 1/4.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_top_limits :
    Tendsto (fun z : ℂ => (1-z/ex52Upper)^2*rationalFunction ex52P ex52Q z)
      (𝓝[≠] ex52Upper) (𝓝 (1/4:ℂ)) ∧
    Tendsto (fun z : ℂ => (1-z/ex52Lower)^2*rationalFunction ex52P ex52Q z)
      (𝓝[≠] ex52Lower) (𝓝 (1/4:ℂ)) := by
  obtain ⟨_,H,A,_,_,htop,huniq⟩ := rational_partial_fraction_unique_5_2
    ex52P ex52Q ex52Q0 ex52_coprime ex52_degree_nc
  obtain ⟨_,hA⟩ := huniq 0 ex52A fun z hz => (exercise52_rational_decomposition z hz).2
  have ht (a : ℂ) (ha : a ∈ poleSet ex52Q) (ham : poleMultiplicity ex52Q a = 2) (hne : a ≠ ex52Pos) :
      Tendsto (fun z : ℂ => (1-z/a)^2*rationalFunction ex52P ex52Q z)
        (𝓝[≠] a) (𝓝 (1/4:ℂ)) := by
    have h := (htop a ha).2
    rw [hA a ha] at h
    simpa [ex52A,ham,hne] using h
  refine ⟨ht _ (by simp [exercise52_roots.1]) exercise52_roots.2.2.1 (Ne.symm ex52_distinct.1),
    ht _ (by simp [exercise52_roots.1]) exercise52_roots.2.2.2 (Ne.symm ex52_distinct.2.1)⟩

/-- Actual leading head of theorem 5.3, computed at the real radius 1/2
and highest order two, with the two exact phase factors.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_head_exact (n : ℕ) :
    layerHead ex52Q ex52A (1/2) 1 n =
      (1/4:ℂ)*Complex.exp (-(n:ℂ)*(Real.pi:ℂ)/2*Complex.I) +
      (1/4:ℂ)*Complex.exp ((n:ℂ)*(Real.pi:ℂ)/2*Complex.I) ∧
    layerHead ex52Q ex52A (1/2) 1 n = (1/2:ℂ)*(Real.cos ((n:ℝ)*Real.pi/2):ℝ) := by
  obtain ⟨θ,hθ⟩ := actual_dominant_angles_exist ex52Q (1/2) 1
  rw [angularHead_eq ex52Q ex52A (1/2) 1 θ exercise52_dominant_ring.1 hθ,
    angularHead_actual_phase_sum ex52Q ex52A (1/2) 1 θ (by norm_num) hθ,
    exercise52_dominant_ring.2,phaseSum,Finset.sum_insert (by simp [ex52_distinct.2.2]),
    Finset.sum_singleton]
  have hU : leadingPhase (1/2) ex52Upper = -Complex.I := by
    rw [leadingPhase,div_eq_mul_inv,ex52_inverse_upper]; push_cast; ring
  have hL : leadingPhase (1/2) ex52Lower = Complex.I := by
    rw [leadingPhase,div_eq_mul_inv,ex52_inverse_lower]; push_cast; ring
  have wU : leadingWeight ex52Q ex52A 1 ex52Upper = 1/4 := by
    have h : 1 < poleMultiplicity ex52Q ex52Upper := by rw [exercise52_roots.2.2.1]; omega
    simp [leadingWeight,h,ex52A,Ne.symm ex52_distinct.1]
  have wL : leadingWeight ex52Q ex52A 1 ex52Lower = 1/4 := by
    have h : 1 < poleMultiplicity ex52Q ex52Lower := by rw [exercise52_roots.2.2.2]; omega
    simp [leadingWeight,h,ex52A,Ne.symm ex52_distinct.2.1]
  rw [hU,hL,wU,wL]
  have hpos : Complex.exp ((n:ℂ)*(Real.pi:ℂ)/2*Complex.I) = Complex.I^n := by
    calc
      _ = Complex.exp ((n:ℂ)*((Real.pi:ℂ)/2*Complex.I)) := by congr 1; ring
      _ = _ := by rw [Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I]
  have hneg : Complex.exp (-(n:ℂ)*(Real.pi:ℂ)/2*Complex.I) = (-Complex.I)^n := by
    rw [← Complex.inv_I,inv_pow,← hpos,← Complex.exp_neg]
    congr 1
    ring
  refine ⟨by rw [hneg,hpos],?_⟩
  rw [Complex.ofReal_cos,Complex.cos]
  push_cast
  rw [hpos]
  have he : Complex.exp (-((n:ℂ)*(Real.pi:ℂ)/2)*Complex.I) = (-Complex.I)^n := by
    convert hneg using 1; ring
  rw [he]
  ring

/-- On odd indices the actual top layer vanishes, but the simple-pole
term alone gives the entire, nonzero coefficient at scale 2^n.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_odd_cancellation (j : ℕ) :
    layerHead ex52Q ex52A (1/2) 1 (2*j+1)=0 ∧
      ex52coeff (2*j+1)=(2:ℂ)^(2*j+1) ∧ ex52coeff (2*j+1) ≠ 0 := by
  have h := (exercise52_even_odd_exact j).2
  refine ⟨?_,h,by rw [h]; exact pow_ne_zero _ (by norm_num)⟩
  rw [(exercise52_head_exact _).2]
  have he : ((2*j+1:ℕ):ℝ)*Real.pi/2 = (j:ℝ)*Real.pi+Real.pi/2 := by
    push_cast; ring
  rw [he,Real.cos_add,Real.cos_pi_div_two,Real.sin_nat_mul_pi]
  simp

/-- The actual common numerator/denominator have no common root;
there is no spurious pole from an uncancelled factor.
Math Workspace anchor: h-a4fb018b66f2bb00 -/
theorem exercise52_reduced :
    ex52Q.eval 0 ≠ 0 ∧ (∀ a : ℂ, ex52P.eval a ≠ 0 ∨ ex52Q.eval a ≠ 0) ∧
      ex52Q.degree ≠ 0 := ⟨ex52Q0,ex52_coprime,ex52_degree_nc⟩

end MathLibrary.AnalyticCombinatorics
