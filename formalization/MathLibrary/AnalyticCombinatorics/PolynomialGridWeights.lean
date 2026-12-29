import MathLibrary.AnalyticCombinatorics.UnicyclicHalfNormal
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory Set
open scoped Classical Topology ENNReal Asymptotics
noncomputable section

/-- Evaluate the true grid index at the right endpoint of its cell. Math Workspace anchor: h-5637913634bde99e -/
theorem polyGridIndex_at_scaled (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    unicyclicGridIndex n (unicyclicScaledLength n k)=k := by
  apply (unicyclicGridIndex_cell n k hn hk _).mp
  refine ⟨?_,le_rfl⟩
  unfold unicyclicScaledLength
  exact div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.2 (by positivity))

/-- Math Workspace anchor: h-5637913634bde99e -/
theorem polyGridIndex_tendsto_top (x : ℝ) (hx : 0<x) :
    Tendsto (fun n=>unicyclicGridIndex n x) atTop atTop := by
  exact tendsto_nat_ceil_atTop.comp (unicyclicSqrt_tendsto.const_mul_atTop hx)

/-- Math Workspace anchor: h-5637913634bde99e -/
theorem polyGridIndex_eventual_valid (x : ℝ) (hx : 0<x) :
    ∀ᶠ n in atTop,4≤unicyclicGridIndex n x ∧ unicyclicGridIndex n x≤n := by
  filter_upwards [(polyGridIndex_tendsto_top x hx).eventually_ge_atTop 4,
    unicyclicGridIndex_valid x hx] with n h4 hn
  exact ⟨h4,hn.2⟩

/-- The exact cell sum uses R(k) when k≥4, with the actual mesh and weight,
not a continuous interpolation of the integer sequence. Math Workspace anchor: h-5637913634bde99e -/
def polyGridFactor (R : ℕ→ℝ) (r : ℝ) (f : ℝ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 4≤unicyclicGridIndex n x then R (unicyclicGridIndex n x)*x^r*f x else 0

/-- Math Workspace anchor: h-5637913634bde99e -/
theorem polyGridDensity_integral (R : ℕ→ℝ) (r : ℝ) (f : ℝ→ℝ) (n : ℕ) :
    (∫ x in Ioi (0:ℝ),unicyclicGridDensity (polyGridFactor R r f n) n x)=
      (∑ k∈Finset.Icc 4 n,R k*(unicyclicScaledLength n k)^r*
        f (unicyclicScaledLength n k)*realUnicyclicWeight n k)/Real.sqrt (n:ℝ) := by
  rw [unicyclicGridDensity_integral]
  by_cases hn : 3≤n
  · congr 1
    have hsub : Finset.Icc 4 n⊆Finset.Icc 3 n := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        (Finset.mem_Icc.mp hk).2⟩
    rw [←sum_subset hsub (fun k hk hout=>?_)]
    · apply sum_congr rfl
      intro k hk
      rw [polyGridFactor,polyGridIndex_at_scaled n k (by omega) (by
        have := (Finset.mem_Icc.mp hk).1; omega),if_pos (Finset.mem_Icc.mp hk).1]
    · have hk3 : 3≤k := (Finset.mem_Icc.mp hk).1
      have hkn : k≤n := (Finset.mem_Icc.mp hk).2
      have hn4 : ¬4≤k := fun h=>hout (Finset.mem_Icc.mpr ⟨h,hkn⟩)
      simp [polyGridFactor,polyGridIndex_at_scaled n k (by omega) (by omega),hn4]
  · simp [Finset.Icc_eq_empty (show ¬3≤n by omega),Finset.Icc_eq_empty (show ¬4≤n by omega)]

/-- Math Workspace anchor: h-5637913634bde99e -/
theorem polyGridDensity_limit (R : ℕ→ℝ) (r c : ℝ) (f : ℝ→ℝ)
    (hr : 0<r) (hR : Tendsto R atTop (𝓝 c)) (hR0 : ∀ k,0≤R k)
    (hfBound : ∀ x,|f x|≤1)
    (hf : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => f (unicyclicScaledLength n (unicyclicGridIndex n x))) atTop (𝓝 (f x))) :
    Tendsto (fun n => (∑ k∈Finset.Icc 4 n,R k*(unicyclicScaledLength n k)^r*
      f (unicyclicScaledLength n k)*realUnicyclicWeight n k)/Real.sqrt (n:ℝ)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ),c*x^r*f x*Real.exp (-x^2/2))) := by
  obtain ⟨B,hB⟩ := hR.bddAbove_range
  let C := max B 1
  have hC : 0≤C := (show (0:ℝ)≤1 by norm_num).trans (le_max_right _ _)
  have hRC (k : ℕ) : R k≤C := (hB (mem_range_self k)).trans (le_max_left _ _)
  let bound := fun x : ℝ => (C*(2:ℝ)^r)*(x^r*Real.exp (-x^2/4))
  have hb0 : Integrable (fun x:ℝ => x^r*Real.exp (-x^2/4)) (volume.restrict (Ioi 0)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=r) (b:=1/4)
      (by linarith : -1<r) (by norm_num) (by norm_num)
    have he : (fun x:ℝ => x^r*Real.exp (-(1/4)*x^(2:ℝ)))=
        (fun x : ℝ => x^r*Real.exp (-x^2/4)) := by
      funext x
      rw [Real.rpow_two]
      congr 2
      ring
    simpa only [he] using h
  have hb : Integrable bound (volume.restrict (Ioi 0)) := hb0.const_mul _
  have hbnonneg (x : ℝ) (hx : 0<x) : 0≤bound x := by
    dsimp [bound]
    positivity
  simp_rw [←polyGridDensity_integral]
  apply tendsto_integral_of_dominated_convergence bound
  · exact fun n => (unicyclicGridDensity_measurable _ n).aestronglyMeasurable
  · exact hb
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx0 : 0<x := hx
    by_cases hn : 0<n
    · rw [unicyclicGridDensity_eval _ n hn]
      split_ifs with hk
      · let k := unicyclicGridIndex n x
        have hcell : x∈unicyclicGridCell n k :=
          (unicyclicGridIndex_cell n k hn (by omega) x).2 rfl
        have hS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
        have hgrid : unicyclicScaledLength n k≤2*x := by
          have h1 : ((k:ℝ)-1)/Real.sqrt (n:ℝ)<x := hcell.1
          have h2 := (div_lt_iff₀ hS).mp h1
          have hkR : (3:ℝ)≤k := by exact_mod_cast hk.1
          unfold unicyclicScaledLength
          apply (div_le_iff₀ hS).2
          nlinarith
        have hnonneg : 0≤unicyclicScaledLength n k := by unfold unicyclicScaledLength; positivity
        have hg := unicyclicWeight_global_gaussian n k hk.1 hk.2
        have hkg : realUnicyclicWeight n k≤Real.exp (-x^2/4) := by
          apply hg.2.trans
          apply Real.exp_le_exp.mpr
          have hposgrid : x≤unicyclicScaledLength n k := hcell.2
          have hp := pow_le_pow_left₀ hx0.le hposgrid 2
          rw [unicyclicScaledLength,div_pow,Real.sq_sqrt (by positivity)] at hp
          rw [show -((k:ℝ)^2/(4*(n:ℝ)))= -((k:ℝ)^2/(n:ℝ))/4 by ring]
          exact div_le_div_of_nonneg_right (neg_le_neg hp) (by norm_num)
        change ‖polyGridFactor R r f n (unicyclicScaledLength n k)*realUnicyclicWeight n k‖≤bound x
        rw [polyGridFactor,polyGridIndex_at_scaled n k hn (by omega)]
        split_ifs with hk4
        · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (hR0 _),
            abs_of_nonneg (Real.rpow_nonneg hnonneg _),abs_of_nonneg hg.1.le]
          have hA : R k*(unicyclicScaledLength n k)^r≤C*(2*x)^r :=
            mul_le_mul (hRC _) (Real.rpow_le_rpow hnonneg hgrid hr.le)
              (Real.rpow_nonneg hnonneg _) hC
          have hB' : R k*(unicyclicScaledLength n k)^r*|f (unicyclicScaledLength n k)|≤C*(2*x)^r := by
            calc
              _ ≤ (R k*(unicyclicScaledLength n k)^r)*1 :=
                mul_le_mul_of_nonneg_left (hfBound _) (mul_nonneg (hR0 _) (Real.rpow_nonneg hnonneg _))
              _ ≤ _ := by simpa only [mul_one] using hA
          calc
            _ ≤ C*(2*x)^r*Real.exp (-x^2/4) :=
              mul_le_mul hB' hkg hg.1.le (by positivity)
            _ = bound x := by rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hx0.le]; dsimp [bound]; ring
        · simpa using hbnonneg x hx0
      · simpa using hbnonneg x hx0
    · have he : Finset.Icc 3 n=∅ := Finset.Icc_eq_empty (by omega)
      simpa [unicyclicGridDensity,he] using hbnonneg x hx0
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,hf] with x hx hfx
    have hx0 : 0<x := hx
    have hk := polyGridIndex_eventual_valid x hx0
    have ht := unicyclicGridIndex_scaled_limit x hx0.le
    have hrc := hR.comp (polyGridIndex_tendsto_top x hx0)
    have hrpow := (Real.continuousAt_rpow_const x r (Or.inr hr.le)).tendsto.comp ht
    have hw := unicyclicWeight_tendsto_scaled (fun n=>unicyclicGridIndex n x) x hx0.le
      (hk.mono fun _ h=>le_trans (by decide : 3≤4) h.1) ht
    apply (((hrc.mul hrpow).mul hfx).mul hw).congr'
    filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with n hk hn
    rw [unicyclicGridDensity_eval _ n (by omega),if_pos (show
      3≤unicyclicGridIndex n x ∧ unicyclicGridIndex n x≤n from ⟨by omega,hk.2⟩),
      polyGridFactor,polyGridIndex_at_scaled n _ (by omega) (by omega),if_pos hk.1]
    rfl

/-- The Riemann-cell normalization is exactly the power of n in (19.2).
All powers are real, so no integral-exponent restriction is introduced. Math Workspace anchor: h-5637913634bde99e -/
theorem polyGridNormalization (a : ℕ→ℝ) (s h : ℝ) (f : ℝ→ℝ) (n : ℕ) (hn : 4≤n) :
    (∑ k∈Finset.Icc 4 n,(a k/(k:ℝ)^s)*(unicyclicScaledLength n k)^(s+h)*
      f (unicyclicScaledLength n k)*realUnicyclicWeight n k)/Real.sqrt (n:ℝ)=
      (n:ℝ)^(-(s+1)/2)*(∑ k∈Finset.Icc 4 n,a k*realUnicyclicWeight n k*
        (unicyclicScaledLength n k)^h*f (unicyclicScaledLength n k)) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hsR : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnR
  have hh : (Real.sqrt (n:ℝ))^s*Real.sqrt (n:ℝ)=(n:ℝ)^((s+1)/2) := by
    calc
      _ = (Real.sqrt (n:ℝ))^s*(Real.sqrt (n:ℝ))^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [←Real.rpow_add hsR,
          Real.sqrt_eq_rpow,←Real.rpow_mul hnR.le]
        congr 1
        ring
  rw [Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkR : 0<(k:ℝ) := by exact_mod_cast (show 0<k from (by have := (Finset.mem_Icc.mp hk).1; omega))
  have hpgrid : 0<unicyclicScaledLength n k := by unfold unicyclicScaledLength; positivity
  have hps : (unicyclicScaledLength n k)^s=(k:ℝ)^s/(Real.sqrt (n:ℝ))^s := by
    rw [unicyclicScaledLength,Real.div_rpow hkR.le hsR.le]
  rw [Real.rpow_add hpgrid,hps,show -(s+1)/2= -((s+1)/2) by ring,Real.rpow_neg hnR.le,←hh]
  field_simp [(Real.rpow_pos_of_pos hkR s).ne',(Real.rpow_pos_of_pos hsR s).ne',hsR.ne']

/-- Math Workspace anchor: h-5637913634bde99e -/
theorem polynomialWeight_general_limit (a : ℕ→ℝ) (s h c : ℝ) (f : ℝ→ℝ)
    (hs : 0<s) (hh : 0≤h) (_hc : 0<c)
    (ha : ∀ k,0≤a k) (hasym : Tendsto (fun k : ℕ=>a k/(k:ℝ)^s) atTop (𝓝 c))
    (hfBound : ∀ x,|f x|≤1)
    (hf : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n=>f (unicyclicScaledLength n (unicyclicGridIndex n x))) atTop (𝓝 (f x))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(-(s+1)/2)*(∑ k∈Finset.Icc 4 n,
      a k*realUnicyclicWeight n k*(unicyclicScaledLength n k)^h*
        f (unicyclicScaledLength n k))) atTop
      (𝓝 (c*(∫ x in Ioi (0:ℝ),x^(s+h)*f x*Real.exp (-x^2/2)))) := by
  have hlim := polyGridDensity_limit (fun k=>a k/(k:ℝ)^s) (s+h) c f (by linarith) hasym
    (fun k=>div_nonneg (ha k) (Real.rpow_nonneg (by positivity) _)) hfBound hf
  have he : (∫ x in Ioi (0:ℝ),c*x^(s+h)*f x*Real.exp (-x^2/2))=
      c*(∫ x in Ioi (0:ℝ),x^(s+h)*f x*Real.exp (-x^2/2)) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by ring)
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  exact polyGridNormalization a s h f n hn

/-- The original asymptotic-equivalence hypothesis is exactly the ratio
limit used in the dominated-convergence argument, for positive c. Math Workspace anchor: h-5637913634bde99e -/
theorem polynomialWeight_ratio_iff (a : ℕ→ℝ) (s c : ℝ) (hc : 0<c) :
    (a ~[atTop] (fun k : ℕ=>c*(k:ℝ)^s)) ↔
      Tendsto (fun k : ℕ=>a k/(k:ℝ)^s) atTop (𝓝 c) := by
  have hnz : ∀ᶠ k : ℕ in atTop,c*(k:ℝ)^s≠0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have hkR : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    exact mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hkR s).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
  constructor
  · intro h
    have hh := h.const_mul c
    simp only [mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    change c*(a k/(c*(k:ℝ)^s))=a k/(k:ℝ)^s
    have hkR : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    field_simp [hc.ne',(Real.rpow_pos_of_pos hkR s).ne']
  · intro h
    have hh := h.div_const c
    rw [div_self hc.ne'] at hh
    apply hh.congr'
    exact Filter.Eventually.of_forall (fun k=>by simp [div_div, mul_comm])

/-- The full weighted limit, including all fixed nonnegative real moments. Math Workspace anchor: h-5637913634bde99e -/
theorem polynomialWeight_moment_limit (a : ℕ→ℝ) (s h c : ℝ)
    (hs : 0<s) (hh : 0≤h) (hc : 0<c) (ha : ∀ k,0≤a k)
    (hasym : Tendsto (fun k : ℕ=>a k/(k:ℝ)^s) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(-(s+1)/2)*(∑ k∈Finset.Icc 4 n,
      a k*realUnicyclicWeight n k*(unicyclicScaledLength n k)^h)) atTop
      (𝓝 (c*(∫ x in Ioi (0:ℝ),x^(s+h)*Real.exp (-x^2/2)))) := by
  simpa only [mul_one] using polynomialWeight_general_limit a s h c (fun _=>1)
    hs hh hc ha hasym (fun _=>by norm_num) (Filter.Eventually.of_forall fun _=>tendsto_const_nhds)

/-- Math Workspace anchor: h-5637913634bde99e -/
theorem polynomialWeight_sum_limit (a : ℕ→ℝ) (s c : ℝ)
    (hs : 0<s) (hc : 0<c) (ha : ∀ k,0≤a k)
    (hasym : Tendsto (fun k : ℕ=>a k/(k:ℝ)^s) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(-(s+1)/2)*(∑ k∈Finset.Icc 4 n,
      a k*realUnicyclicWeight n k)) atTop
      (𝓝 (c*(∫ x in Ioi (0:ℝ),x^s*Real.exp (-x^2/2)))) := by
  simpa only [Real.rpow_zero,mul_one,add_zero] using
    polynomialWeight_moment_limit a s 0 c hs (by norm_num) hc ha hasym

/-- The true truncated mesh uses k≤y√n (not an exact cutoff in the
cell coordinate); the boundary point is measure zero. Math Workspace anchor: h-5637913634bde99e -/
theorem polynomialWeight_truncated_limit (a : ℕ→ℝ) (s h c y : ℝ)
    (hs : 0<s) (hh : 0≤h) (hc : 0<c) (ha : ∀ k,0≤a k) (hy : 0≤y)
    (hasym : Tendsto (fun k : ℕ=>a k/(k:ℝ)^s) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(-(s+1)/2)*(∑ k∈(Finset.Icc 4 n).filter
      (fun k : ℕ=>(k:ℝ)≤y*Real.sqrt (n:ℝ)),
      a k*realUnicyclicWeight n k*(unicyclicScaledLength n k)^h)) atTop
      (𝓝 (c*(∫ x in (0:ℝ)..y,x^(s+h)*Real.exp (-x^2/2)))) := by
  let f := fun x : ℝ=>if x≤y then (1:ℝ) else 0
  have hfBound : ∀ x,|f x|≤1 := by intro x; unfold f; split_ifs <;> norm_num
  have hf : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n=>f (unicyclicScaledLength n (unicyclicGridIndex n x))) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,
      (volume.restrict (Ioi (0:ℝ))).ae_ne y] with x hx hne
    have hx0 : 0<x := hx
    have ht := unicyclicGridIndex_scaled_limit x hx0.le
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have he := ht.eventually (gt_mem_nhds hlt)
      rw [show f x=1 by simp [f,hlt.le]]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      exact (if_pos hn.le).symm
    · have he := ht.eventually (lt_mem_nhds hgt)
      rw [show f x=0 by simp [f,hgt.not_ge]]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      exact (if_neg hn.not_ge).symm
  have h0 := polynomialWeight_general_limit a s h c f hs hh hc ha hasym hfBound hf
  have hIntegral : (∫ x in Ioi (0:ℝ),x^(s+h)*f x*Real.exp (-x^2/2))=
      ∫ x in (0:ℝ)..y,x^(s+h)*Real.exp (-x^2/2) := by
    rw [intervalIntegral.integral_of_le hy]
    have he : (fun x : ℝ=>x^(s+h)*f x*Real.exp (-x^2/2))=
        (Iic y).indicator (fun x=>x^(s+h)*Real.exp (-x^2/2)) := by
      funext x
      by_cases hxy : x≤y
      · simp [f,hxy]
      · simp [f,hxy]
    rw [he,setIntegral_indicator measurableSet_Iic,Set.Ioi_inter_Iic]
  rw [hIntegral] at h0
  apply h0.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  congr 1
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro k hk
  have hnS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
  have he : unicyclicScaledLength n k≤y ↔ (k:ℝ)≤y*Real.sqrt (n:ℝ) := by
    unfold unicyclicScaledLength
    exact div_le_iff₀ hnS
  simp only [f,he]
  split_ifs <;> simp

end
end MathLibrary.AnalyticCombinatorics
