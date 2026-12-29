import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace MathLibrary.AnalyticCombinatorics
open Filter Asymptotics Finset
open scoped Topology BigOperators
noncomputable section

/-- Real Cauchy convolution, with the full antidiagonal. Math Workspace anchor: h-480fda4cc7ebaa57 -/
def powerTailConvolution (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal n, u ij.1 * v ij.2

/-- The true k-fold convolution, the zeroth convolution is the delta at zero. Math Workspace anchor: h-480fda4cc7ebaa57 -/
def powerTailConvPow (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n => if n=0 then 1 else 0
  | k+1 => powerTailConvolution (powerTailConvPow u k) u

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvolution_range (u v : ℕ → ℝ) (n : ℕ) :
    powerTailConvolution u v n = ∑ j ∈ Finset.range (n+1), u j * v (n-j) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u i * v j) n

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvPow_one (u : ℕ → ℝ) : powerTailConvPow u 1 = u := by
  ext n
  simp only [powerTailConvPow, powerTailConvolution_range, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hbn
    simp [hbn]
  · simp

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvolution_nonneg {u v : ℕ → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ powerTailConvolution u v := by
  intro n
  exact Finset.sum_nonneg (fun p _ => mul_nonneg (hu p.1) (hv p.2))

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvolution_mono_left {u v w : ℕ → ℝ} (h : u ≤ v) (hw : 0 ≤ w) :
    powerTailConvolution u w ≤ powerTailConvolution v w := by
  intro n
  exact Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (h p.1) (hw p.2))

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvolution_scale_left (a : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    powerTailConvolution (fun n => a * u n) v n = a * powerTailConvolution u v n := by
  simp only [powerTailConvolution, Finset.mul_sum, mul_assoc]

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvPow_nonneg (u : ℕ → ℝ) (hu : 0 ≤ u) (k : ℕ) : 0 ≤ powerTailConvPow u k := by
  induction k with
  | zero => intro n; simp only [powerTailConvPow]; split <;> norm_num
  | succ k ih => exact powerTailConvolution_nonneg ih hu

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvPow_zero (u : ℕ → ℝ) (h0 : u 0 = 0) (k : ℕ) :
    powerTailConvPow u (k+1) 0 = 0 := by
  simp [powerTailConvPow, powerTailConvolution_range, h0]

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvPow_summable (u : ℕ → ℝ) (hu : 0 ≤ u) (hs : Summable u) (k : ℕ) :
    Summable (powerTailConvPow u k) := by
  induction k with
  | zero =>
      simp only [powerTailConvPow]
      exact summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp_all)
  | succ k ih =>
      exact summable_sum_mul_antidiagonal_of_summable_mul
        (ih.mul_of_nonneg hs (powerTailConvPow_nonneg u hu k) hu)

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTailConvPow_mass (u : ℕ → ℝ) (hu : 0 ≤ u) (hs : Summable u) (k : ℕ) :
    (∑' n, powerTailConvPow u k n) = (∑' n, u n)^k := by
  induction k with
  | zero =>
      simp only [powerTailConvPow, pow_zero]
      rw [tsum_eq_sum (s := {0}) (by intro n hn; simp_all)]
      simp
  | succ k ih =>
      have hv := powerTailConvPow_summable u hu hs k
      change (∑' n, powerTailConvolution (powerTailConvPow u k) u n) = _
      unfold powerTailConvolution
      rw [← hv.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs
        (hv.mul_of_nonneg hs (powerTailConvPow_nonneg u hu k) hu), ih, pow_succ]

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_nonneg {u : ℕ → ℝ} (h0 : u 0=0) (hp : ∀ n, 0<n → 0<u n) :
    0 ≤ u := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · exact (hp n hn).le

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_ratio_limit {u : ℕ → ℝ} {c γ : ℝ} (hc : 0<c)
    (h : u ~[atTop] (fun n : ℕ => c * (n:ℝ)^(-γ))) :
    Tendsto (fun n : ℕ => u n / (c * (n:ℝ)^(-γ))) atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one ?_).mp h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact ne_of_gt (mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_ratio_bounded {u : ℕ → ℝ} {c γ : ℝ} (hc : 0<c)
    (hp : ∀ n, 0<n → 0<u n)
    (h : u ~[atTop] (fun n : ℕ => c * (n:ℝ)^(-γ))) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ n : ℕ, 0<n →
      a ≤ u n / (c * (n:ℝ)^(-γ)) ∧ u n / (c * (n:ℝ)^(-γ)) ≤ b := by
  let r := fun n : ℕ => u n / (c * (n:ℝ)^(-γ))
  have hlim : Tendsto r atTop (𝓝 1) := powerTail_ratio_limit hc h
  have hpos (n : ℕ) (hn : 0<n) : 0<r n := by
    exact div_pos (hp n hn) (mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
  have hev : ∀ᶠ n in atTop, 1/2 < r n ∧ r n < 2 :=
    ((tendsto_const_nhds (x := (1/2:ℝ))).eventually_lt hlim (by norm_num)).and
      (hlim.eventually_lt (tendsto_const_nhds (x := (2:ℝ))) (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  let s : Finset ℕ := (Finset.range (N+2)).filter (0<·)
  have h1 : 1 ∈ s := by simp [s]
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s r ⟨1,h1⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s r ⟨1,h1⟩
  have hi0 : 0 < i := (Finset.mem_filter.mp hi).2
  have hj0 : 0 < j := (Finset.mem_filter.mp hj).2
  refine ⟨min (1/2) (r i), max 2 (r j), lt_min (by norm_num) (hpos i hi0),
    lt_max_of_lt_left (by norm_num), ?_⟩
  intro n hn
  by_cases hbig : N ≤ n
  · exact ⟨(min_le_left ..).trans (hN n hbig).1.le,
      (hN n hbig).2.le.trans (le_max_left ..)⟩
  · have hns : n ∈ s := by simp [s,hn,show n<N+2 by omega]
    exact ⟨(min_le_right ..).trans (hmin n hns), (hmax n hns).trans (le_max_right ..)⟩

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_summable {u : ℕ → ℝ} {c γ : ℝ} (hc : 0<c) (hγ : 1<γ)
    (h0 : u 0=0) (hp : ∀ n, 0<n → 0<u n)
    (h : u ~[atTop] (fun n : ℕ => c * (n:ℝ)^(-γ))) : Summable u := by
  obtain ⟨a,b,_,hb,hab⟩ := powerTail_ratio_bounded hc hp h
  have hpSeries : Summable (fun n : ℕ => (n:ℝ)^(-γ)) := Real.summable_nat_rpow.mpr (by linarith)
  refine ((hpSeries.mul_left (b*c))).of_nonneg_of_le (powerTail_nonneg h0 hp) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0]; exact mul_nonneg (mul_nonneg hb.le hc.le) (Real.rpow_nonneg (by positivity) _)
  · have hden : 0 < c * (n:ℝ)^(-γ) := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    have hh := (div_le_iff₀ hden).mp (hab n hn).2
    simpa only [mul_assoc] using hh

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_half_ratio {u : ℕ → ℝ} {c γ : ℝ} (hc : 0<c) (hγ : 1<γ)
    (hp : ∀ n, 0<n → 0<u n)
    (h : u ~[atTop] (fun n : ℕ => c * (n:ℝ)^(-γ))) :
    ∃ M : ℝ, 0<M ∧ ∀ n j : ℕ, 0<n → n≤2*j → j≤n → u j ≤ M*u n := by
  obtain ⟨a,b,ha,hb,hab⟩ := powerTail_ratio_bounded hc hp h
  refine ⟨b/a * (1/2:ℝ)^(-γ), mul_pos (div_pos hb ha) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro n j hn hhalf hjn
  have hj : 0 < j := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hjR : 0<(j:ℝ) := by exact_mod_cast hj
  have dp (k : ℕ) (hk : 0<k) : 0 < c * (k:ℝ)^(-γ) := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have upper := (div_le_iff₀ (dp j hj)).mp (hab j hj).2
  have lower := (le_div_iff₀ (dp n hn)).mp (hab n hn).1
  have rh : (1/2:ℝ) ≤ (j:ℝ)/(n:ℝ) := by
    apply (le_div_iff₀ hnR).2
    have hh : (n:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast hhalf
    linarith
  have hr := Real.rpow_le_rpow_of_nonpos (show 0<(1/2:ℝ) by norm_num) rh (show -γ≤0 by linarith)
  rw [Real.div_rpow hjR.le hnR.le] at hr
  have hpow := (div_le_iff₀ (Real.rpow_pos_of_pos hnR (-γ))).mp hr
  calc
    u j ≤ b * (c * (j:ℝ)^(-γ)) := upper
    _ ≤ b * (c * ((1/2:ℝ)^(-γ) * (n:ℝ)^(-γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hc.le) hb.le
    _ = b/a * (1/2:ℝ)^(-γ) * (a * (c * (n:ℝ)^(-γ))) := by
      field_simp
    _ ≤ b/a * (1/2:ℝ)^(-γ) * u n :=
      mul_le_mul_of_nonneg_left lower (mul_nonneg (div_nonneg hb.le ha.le) (Real.rpow_nonneg (by norm_num) _))

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_shift_atTop (j : ℕ) : Tendsto (fun n : ℕ => n-j) atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro b
  exact ⟨b+j, fun n hn => by omega⟩

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_shift_ratio {u : ℕ → ℝ} {c γ : ℝ} (hc : 0<c)
    (h : u ~[atTop] (fun n : ℕ => c * (n:ℝ)^(-γ))) (j : ℕ) :
    Tendsto (fun n => u (n-j) / u n) atTop (𝓝 1) := by
  let f := fun n : ℕ => c * (n:ℝ)^(-γ)
  have hq : Tendsto (fun n => u n / f n) atTop (𝓝 1) := powerTail_ratio_limit hc h
  have hshift := hq.comp (powerTail_shift_atTop j)
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiv := hcast.const_div_atTop (j:ℝ)
  have hsub : Tendsto (fun n : ℕ => ((n-j:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => (1:ℝ)-(j:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hdiv
    apply hh.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [Nat.cast_sub hn.le]
    have hh0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hpow : Tendsto (fun n : ℕ => (((n-j:ℕ):ℝ)/(n:ℝ))^(-γ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using (Real.continuousAt_rpow_const 1 (-γ) (Or.inl one_ne_zero)).tendsto.comp hsub
  have hcdiv : Tendsto (fun n : ℕ => (u (n-j) / f (n-j)) / (u n / f n) *
      (((n-j:ℕ):ℝ)/(n:ℝ))^(-γ)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, Pi.div_apply, div_one, one_mul] using (hshift.div hq one_ne_zero).mul hpow
  apply hcdiv.congr' 
  filter_upwards [eventually_gt_atTop j] with n hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs0 : 0<((n-j:ℕ):ℝ) := by exact_mod_cast (show 0<n-j by omega)
  simp only [f, Real.div_rpow hs0.le hn0.le]
  have h1 := (Real.rpow_pos_of_pos hn0 (-γ)).ne'
  have h2 := (Real.rpow_pos_of_pos hs0 (-γ)).ne'
  by_cases hu : u n = 0
  · simp [hu]
  · field_simp [hc.ne', h1, h2, hu]


/-- Split the normalized convolution at its midpoint, retaining the midpoint exactly once. Math Workspace anchor: h-480fda4cc7ebaa57 -/
def powerTailHalfLeft (u v : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if 2*j≤n then v j * (u (n-j) / u n) else 0

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
def powerTailHalfRight (u v : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if 2*j<n then u j * (v (n-j) / u n) else 0

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_halfLeft_support (u v : ℕ → ℝ) (n : ℕ) :
    (∑' j, powerTailHalfLeft u v n j) =
      ∑ j ∈ Finset.range (n+1), powerTailHalfLeft u v n j := by
  apply tsum_eq_sum
  intro j hj
  have hj' : ¬ 2*j≤n := by simp only [Finset.mem_range, not_lt] at hj; omega
  simp [powerTailHalfLeft, hj']

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_halfRight_support (u v : ℕ → ℝ) (n : ℕ) :
    (∑' j, powerTailHalfRight u v n j) =
      ∑ j ∈ Finset.range (n+1), powerTailHalfRight u v n j := by
  apply tsum_eq_sum
  intro j hj
  have hj' : ¬ 2*j<n := by simp only [Finset.mem_range, not_lt] at hj; omega
  simp [powerTailHalfRight, hj']

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_half_split (u v : ℕ → ℝ) (n : ℕ) :
    powerTailConvolution v u n / u n =
      (∑' j, powerTailHalfLeft u v n j) + ∑' j, powerTailHalfRight u v n j := by
  rw [powerTailConvolution_range, div_eq_mul_inv, Finset.sum_mul, powerTail_halfLeft_support, powerTail_halfRight_support]
  simp_rw [← div_eq_mul_inv]
  rw [← Finset.sum_range_reflect (powerTailHalfRight u v n)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := by have := Finset.mem_range.mp hj; omega
  have hsub : n-(n-j)=j := by omega
  have hsub' : n+1-1-j=n-j := by omega
  rw [hsub']
  unfold powerTailHalfLeft powerTailHalfRight
  by_cases hh : 2*j≤n
  · have hh' : ¬ 2*(n-j)<n := by omega
    simp only [if_pos hh, if_neg hh', add_zero, mul_div_assoc]
  · have hh' : 2*(n-j)<n := by omega
    simp only [if_neg hh, if_pos hh', hsub, zero_add, mul_div_assoc]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (u (n-j)) (v j)]

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_halfLeft_nonneg {u v : ℕ → ℝ} (hu : 0≤u) (hv : 0≤v) (n j : ℕ) :
    0 ≤ powerTailHalfLeft u v n j := by
  unfold powerTailHalfLeft
  split
  · exact mul_nonneg (hv j) (div_nonneg (hu (n-j)) (hu n))
  · exact le_rfl

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_halfRight_nonneg {u v : ℕ → ℝ} (hu : 0≤u) (hv : 0≤v) (n j : ℕ) :
    0 ≤ powerTailHalfRight u v n j := by
  unfold powerTailHalfRight
  split
  · exact mul_nonneg (hu j) (div_nonneg (hv (n-j)) (hu n))
  · exact le_rfl

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_halfLeft_bound {u v : ℕ → ℝ} {M : ℝ} (hM : 0≤M)
    (hp : ∀ n, 0<n → 0<u n) (hv : 0≤v)
    (hhalf : ∀ n j : ℕ, 0<n → n≤2*j → j≤n → u j ≤ M*u n)
    {n : ℕ} (hn : 0<n) (j : ℕ) :
    powerTailHalfLeft u v n j ≤ M * v j := by
  unfold powerTailHalfLeft
  split
  · rename_i hh
    have hh' : n≤2*(n-j) := by omega
    have hb := (div_le_iff₀ (hp n hn)).mpr (hhalf n (n-j) hn hh' (Nat.sub_le ..))
    rw [mul_comm M (v j)]
    exact mul_le_mul_of_nonneg_left hb (hv j)
  · exact mul_nonneg hM (hv j)

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_halfRight_bound {u v : ℕ → ℝ} {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hp : ∀ n, 0<n → 0<u n) (hu : 0≤u)
    (hhalf : ∀ n j : ℕ, 0<n → n≤2*j → j≤n → u j ≤ M*u n)
    (hvb : ∀ n, 0<n → v n ≤ B*u n)
    {n : ℕ} (hn : 0<n) (j : ℕ) :
    powerTailHalfRight u v n j ≤ (B*M) * u j := by
  unfold powerTailHalfRight
  split
  · rename_i hh
    have hh' : n≤2*(n-j) := by omega
    have hpos : 0<n-j := by omega
    have hb : v (n-j) ≤ (B*M)*u n := by
      calc
        v (n-j) ≤ B*u (n-j) := hvb _ hpos
        _ ≤ B*(M*u n) := mul_le_mul_of_nonneg_left (hhalf n (n-j) hn hh' (Nat.sub_le ..)) hB
        _ = _ := by ring
    have hr := (div_le_iff₀ (hp n hn)).2 hb
    rw [mul_comm (B*M) (u j)]
    exact mul_le_mul_of_nonneg_left hr (hu j)
  · exact mul_nonneg (mul_nonneg hB hM) (hu j)

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_double_bound {u : ℕ → ℝ} {M : ℝ} (hM : 0≤M)
    (h0 : u 0=0) (hp : ∀ n, 0<n → 0<u n) (hs : Summable u)
    (hhalf : ∀ n j : ℕ, 0<n → n≤2*j → j≤n → u j ≤ M*u n)
    (n : ℕ) (hn : 0<n) :
    powerTailConvolution u u n ≤ (2*M*(∑' j, u j))*u n := by
  let μ := ∑' j, u j
  have hu := powerTail_nonneg h0 hp
  have hbL := powerTail_halfLeft_bound hM hp hu hhalf hn
  have hbR : ∀ j, powerTailHalfRight u u n j ≤ M*u j := by
    intro j
    simpa only [one_mul] using powerTail_halfRight_bound (B := 1) hM zero_le_one hp hu hhalf
      (fun n _ => by simp) hn j
  have hsum (f : ℕ → ℝ) (hf : ∀ j, 0≤f j) (hb : ∀ j, f j≤M*u j) :
      (∑' j, f j) ≤ M*μ := by
    have hh : Summable (fun j => M*u j) := hs.mul_left M
    have hfs := hh.of_nonneg_of_le hf hb
    rw [← tsum_mul_left]
    exact hfs.tsum_le_tsum hb hh
  have hL := hsum _ (powerTail_halfLeft_nonneg hu hu n) hbL
  have hR := hsum _ (powerTail_halfRight_nonneg hu hu n) hbR
  apply (div_le_iff₀ (hp n hn)).1
  rw [powerTail_half_split]
  dsimp [μ] at hL hR
  linarith

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_convolution_limit {u v : ℕ → ℝ} {M B A : ℝ}
    (hM : 0≤M) (hB : 0≤B) (hu : 0≤u) (hv : 0≤v)
    (hp : ∀ n, 0<n → 0<u n) (hsu : Summable u) (hsv : Summable v)
    (hhalf : ∀ n j : ℕ, 0<n → n≤2*j → j≤n → u j ≤ M*u n)
    (hvb : ∀ n, 0<n → v n ≤ B*u n)
    (hshift : ∀ j : ℕ, Tendsto (fun n => u (n-j)/u n) atTop (𝓝 1))
    (hvlim : Tendsto (fun n => v n/u n) atTop (𝓝 A)) :
    Tendsto (fun n => powerTailConvolution v u n/u n) atTop
      (𝓝 ((∑' j, v j)+A*(∑' j, u j))) := by
  have hL : Tendsto (fun n => ∑' j, powerTailHalfLeft u v n j) atTop (𝓝 (∑' j, v j)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun j => M*v j) (hsv.mul_left M)
    · intro j
      have hp₁ := (hshift j).const_mul (v j)
      apply (by simpa only [mul_one] using hp₁ : Tendsto _ atTop (𝓝 (v j))).congr'
      filter_upwards [eventually_ge_atTop (2*j)] with n hn
      simp [powerTailHalfLeft, hn]
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      intro j
      rw [Real.norm_of_nonneg (powerTail_halfLeft_nonneg hu hv n j)]
      exact powerTail_halfLeft_bound hM hp hv hhalf hn j
  have hR : Tendsto (fun n => ∑' j, powerTailHalfRight u v n j) atTop (𝓝 (∑' j, A*u j)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun j => (B*M)*u j) (hsu.mul_left _)
    · intro j
      have hvl := hvlim.comp (powerTail_shift_atTop j)
      have hp₁ : Tendsto (fun n : ℕ => u j * (v (n-j)/u (n-j) * (u (n-j)/u n))) atTop
          (𝓝 (A*u j)) := by
        simpa only [Function.comp_apply, mul_one, mul_comm (u j) A] using ((hvl.mul (hshift j)).const_mul (u j))
      apply hp₁.congr'
      filter_upwards [eventually_gt_atTop (2*j)] with n hn
      have hpos : 0<n-j := by omega
      simp only [powerTailHalfRight, if_pos hn]
      have hne := (hp (n-j) hpos).ne'
      by_cases hn0 : u n=0
      · simp [hn0]
      · congr 1
        field_simp
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      intro j
      rw [Real.norm_of_nonneg (powerTail_halfRight_nonneg hu hv n j)]
      exact powerTail_halfRight_bound hM hB hp hu hhalf hvb hn j
  rw [tsum_mul_left] at hR
  exact (hL.add hR).congr (fun n => (powerTail_half_split u v n).symm)

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_uniform_pow {u : ℕ → ℝ} {M C : ℝ} (hM : 0≤M) (hC : 0≤C) (hC' : 2*M*(∑' j, u j)≤C)
    (h0 : u 0=0) (hp : ∀ n, 0<n → 0<u n) (hs : Summable u)
    (hhalf : ∀ n j : ℕ, 0<n → n≤2*j → j≤n → u j ≤ M*u n)
    (k n : ℕ) : powerTailConvPow u (k+1) n ≤ C^k*u n := by
  induction k generalizing n with
  | zero => rw [Nat.zero_add, powerTailConvPow_one, pow_zero, one_mul]
  | succ k ih =>
      by_cases hn : n=0
      · simp [hn, h0, powerTailConvPow_zero]
      · have hu := powerTail_nonneg h0 hp
        have hm := powerTailConvolution_mono_left ih hu n
        change powerTailConvolution (powerTailConvPow u (k+1)) u n ≤ _
        rw [powerTailConvolution_scale_left] at hm
        calc
          _ ≤ C^k * powerTailConvolution u u n := hm
          _ ≤ C^k * ((2*M*(∑' j, u j))*u n) := mul_le_mul_of_nonneg_left
            (powerTail_double_bound hM h0 hp hs hhalf n (Nat.pos_of_ne_zero hn)) (pow_nonneg hC _)
          _ ≤ C^k * (C*u n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' (hu n)) (pow_nonneg hC _)
          _ = _ := by rw [pow_succ, mul_assoc]

/-- Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_fixed_pow_limit {u : ℕ → ℝ} {M C : ℝ} (hM : 0≤M) (hC : 0≤C) (hC' : 2*M*(∑' j, u j)≤C)
    (h0 : u 0=0) (hp : ∀ n, 0<n → 0<u n) (hs : Summable u)
    (hhalf : ∀ n j : ℕ, 0<n → n≤2*j → j≤n → u j ≤ M*u n)
    (hshift : ∀ j : ℕ, Tendsto (fun n => u (n-j)/u n) atTop (𝓝 1))
    (k : ℕ) :
    Tendsto (fun n => powerTailConvPow u (k+1) n/u n) atTop
      (𝓝 ((k+1:ℕ)*(∑' j, u j)^k)) := by
  let μ := ∑' j, u j
  have hu := powerTail_nonneg h0 hp
  induction k with
  | zero =>
      rw [Nat.zero_add, powerTailConvPow_one]
      simp only [Nat.cast_one, pow_zero, mul_one]
      apply (tendsto_const_nhds (x := (1:ℝ))).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (div_self (hp n hn).ne').symm
  | succ k ih =>
      let v := powerTailConvPow u (k+1)
      have hv := powerTailConvPow_nonneg u hu (k+1)
      have hsv := powerTailConvPow_summable u hu hs (k+1)
      have hbound := fun n (_ : 0<n) => powerTail_uniform_pow hM hC hC' h0 hp hs hhalf k n
      have ht := powerTail_convolution_limit hM (pow_nonneg hC k) hu hv hp hs hsv hhalf hbound hshift ih
      change Tendsto (fun n => powerTailConvolution v u n/u n) atTop _
      rw [powerTailConvPow_mass u hu hs (k+1)] at ht
      convert ht using 2
      norm_num [pow_succ, Nat.cast_succ]
      ring

/-- Lemma 14.1: an arbitrary positive summable power-tail sequence satisfies both the
uniform exponential convolution bound and the actual fixed-k equivalent. Math Workspace anchor: h-480fda4cc7ebaa57 -/
theorem powerTail_convolution_lemma {u : ℕ → ℝ} {c γ : ℝ}
    (hc : 0<c) (hγ : 1<γ) (h0 : u 0=0) (hp : ∀ n, 0<n → 0<u n)
    (h : u ~[atTop] (fun n : ℕ => c * (n:ℝ)^(-γ))) :
    Summable u ∧ ∃ C : ℝ, 0<C ∧
      (∀ k n : ℕ, 1≤k → 1≤n → powerTailConvPow u k n ≤ C^(k-1)*u n) ∧
      (∀ k : ℕ, 1≤k → Tendsto (fun n => powerTailConvPow u k n/u n) atTop
        (𝓝 ((k:ℝ)*(∑' j, u j)^(k-1)))) := by
  have hs := powerTail_summable hc hγ h0 hp h
  have hu := powerTail_nonneg h0 hp
  obtain ⟨M,hM,hhalf⟩ := powerTail_half_ratio hc hγ hp h
  let μ := ∑' j, u j
  let C := max 1 (2*M*μ)
  have hC : 0<C := lt_max_of_lt_left zero_lt_one
  have hC' : 2*M*μ≤C := le_max_right .. 
  refine ⟨hs,C,hC,?_,?_⟩
  · intro k n hk hn
    obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1, by omega⟩
    simpa using powerTail_uniform_pow hM.le hC.le hC' h0 hp hs hhalf l n
  · intro k hk
    obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1, by omega⟩
    simpa using powerTail_fixed_pow_limit hM.le hC.le hC' h0 hp hs hhalf (powerTail_shift_ratio hc h) l

end
end MathLibrary.AnalyticCombinatorics
