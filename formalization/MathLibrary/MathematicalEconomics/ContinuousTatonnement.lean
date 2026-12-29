import MathLibrary.MathematicalEconomics.DiscreteTatonnement
import Mathlib.Analysis.Calculus.Deriv.Inverse

open Filter Set Topology

namespace MathLibrary.MathematicalEconomics

/-- Math Workspace anchor: h-14f92756261c3902 个人需求. -/
theorem trial_individual_demand (ω : Bundle) (α p : ℝ)
    (ha : 0<ω.1) (hb : 0<ω.2) (hα : 0<α) (hα' : α<1) (hp : 0<p) :
    demand (cobb_utility α (1-α)) (p,1) (spend (p,1) ω) =
      { (α*(p*ω.1+ω.2)/p,(1-α)*(p*ω.1+ω.2)) } ∧
    (∀ a>0, demand (cobb_utility α (1-α)) (a,0) (spend (a,0) ω) = ∅ ∧
      demand (cobb_utility α (1-α)) (0,a) (spend (0,a) ω) = ∅) := by
  refine ⟨normalized_demand p α ω hp ⟨ha.le,hb.le⟩ hα hα',?_⟩
  intro a h
  exact ⟨free_second_good_no_demand h hα (sub_pos.mpr hα') ω ha,
    free_first_good_no_demand h hα (sub_pos.mpr hα') ω hb⟩

noncomputable def adjustmentH (q x : ℝ) : ℝ := (x-q)*Real.exp (x/q)

theorem adjustmentH_derivative (q x : ℝ) (hq : 0<q) :
    HasDerivAt (adjustmentH q) ((x/q)*Real.exp (x/q)) x := by
  have hlin := (hasDerivAt_id x).sub_const q
  have hex := (Real.hasDerivAt_exp (x/q)).comp x ((hasDerivAt_id x).div_const q)
  have h := hlin.mul hex
  convert h using 1
  simp
  field_simp
  ring

theorem adjustmentH_continuous (q : ℝ) : Continuous (adjustmentH q) := by
  unfold adjustmentH
  fun_prop

theorem adjustmentH_mono (q : ℝ) (hq : 0<q) : StrictMonoOn (adjustmentH q) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (adjustmentH_continuous q).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(adjustmentH_derivative q x hq).deriv]
  exact mul_pos (div_pos hx hq) (Real.exp_pos _)

@[simp] theorem adjustmentH_zero (q : ℝ) : adjustmentH q 0 = -q := by simp [adjustmentH]
@[simp] theorem adjustmentH_equilibrium (q : ℝ) : adjustmentH q q = 0 := by simp [adjustmentH]

theorem adjustmentH_range (q : ℝ) (hq : 0<q) :
    adjustmentH q '' Ioi 0 = Ioi (-q) := by
  have hmono := adjustmentH_mono q hq
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change 0<x at hx
    have hy := hmono (show (0:ℝ)∈Ici 0 by simp) (show x∈Ici 0 from hx.le) hx
    simpa using hy
  · intro hy
    let z := q+max 0 y+1
    have hz : 0<z := by dsimp [z]; linarith [le_max_left (0:ℝ) y]
    have hx : 0≤z-q := by dsimp [z]; linarith [le_max_left (0:ℝ) y]
    have hE := Real.one_le_exp (div_nonneg hz.le hq.le)
    have hY : y ≤ adjustmentH q z := by
      unfold adjustmentH
      have hM := mul_le_mul_of_nonneg_left hE hx
      have hL : y≤z-q := by dsimp [z]; linarith [le_max_right (0:ℝ) y]
      linarith
    have hmem : y ∈ Icc (adjustmentH q 0) (adjustmentH q z) := by
      rw [adjustmentH_zero]
      exact ⟨hy.le,hY⟩
    obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc hz.le
      (adjustmentH_continuous q).continuousOn hmem
    have hx' : 0<x := by
      rcases hx.1.eq_or_lt with h|h
      · exfalso
        rw [←h,adjustmentH_zero] at hxy
        exact (ne_of_lt hy hxy)
      · exact h
    exact ⟨x,hx',hxy⟩

theorem adjustmentH_inverse_exists {q y : ℝ} (hq : 0<q) (hy : -q<y) :
    ∃ x, 0<x ∧ adjustmentH q x=y := by
  have h : y∈adjustmentH q '' Ioi 0 := (adjustmentH_range q hq).symm ▸ hy
  exact h

noncomputable def adjustment_inverse (q y : ℝ) : ℝ :=
  if h : 0<q ∧ -q<y then Classical.choose (adjustmentH_inverse_exists h.1 h.2) else 0

theorem adjustment_inverse_spec (q y : ℝ) (hq : 0<q) (hy : -q<y) :
    0<adjustment_inverse q y ∧ adjustmentH q (adjustment_inverse q y)=y := by
  unfold adjustment_inverse
  rw [dif_pos ⟨hq,hy⟩]
  exact Classical.choose_spec (adjustmentH_inverse_exists hq hy)

theorem inverse_adjustmentH (q x : ℝ) (hq : 0<q) (hx : 0<x) :
    adjustment_inverse q (adjustmentH q x)=x := by
  have hy : -q<adjustmentH q x := by
    have H := (adjustmentH_mono q hq) (show (0:ℝ)∈Ici 0 by simp)
      (show x∈Ici 0 from hx.le) hx
    simpa using H
  have ⟨ha,he⟩ := adjustment_inverse_spec q (adjustmentH q x) hq hy
  exact (adjustmentH_mono q hq).injOn ha.le hx.le he

theorem adjustment_inverse_continuousAt (q y : ℝ) (hq : 0<q) (hy : -q<y) :
    ContinuousAt (adjustment_inverse q) y := by
  have hmono : StrictMonoOn (adjustment_inverse q) (Ioi (-q)) := by
    intro a ha b hb hab
    have ⟨hA,hAe⟩ := adjustment_inverse_spec q a hq ha
    have ⟨hB,hBe⟩ := adjustment_inverse_spec q b hq hb
    by_contra! H
    have h := (adjustmentH_mono q hq).monotoneOn hB.le hA.le H
    rw [hBe,hAe] at h
    exact hab.not_ge h
  have hsub : Ioi (0:ℝ) ⊆ adjustment_inverse q '' Ioi (-q) := by
    intro x hx
    have hY : adjustmentH q x ∈ Ioi (-q) := by
      rw [← adjustmentH_range q hq]
      exact ⟨x,hx,rfl⟩
    exact ⟨adjustmentH q x,hY,inverse_adjustmentH q x hq hx⟩
  exact hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hy)
    (mem_of_superset (Ioi_mem_nhds (adjustment_inverse_spec q y hq hy).1) hsub)

theorem adjustment_inverse_derivative (q y : ℝ) (hq : 0<q) (hy : -q<y) :
    HasDerivAt (adjustment_inverse q)
      ((adjustment_inverse q y/q*Real.exp (adjustment_inverse q y/q))⁻¹) y := by
  have hx := (adjustment_inverse_spec q y hq hy).1
  have hd := adjustmentH_derivative q (adjustment_inverse q y) hq
  refine HasDerivAt.of_local_left_inverse (adjustment_inverse_continuousAt q y hq hy)
    hd (mul_pos (div_pos hx hq) (Real.exp_pos _)).ne' ?_
  filter_upwards [Ioi_mem_nhds hy] with v hv
  exact (adjustment_inverse_spec q v hq hv).2

noncomputable def continuous_price (q c p₀ t : ℝ) : ℝ :=
  adjustment_inverse q (Real.exp (-c*t)*adjustmentH q p₀)

theorem flow_target_between (q c p₀ t : ℝ) (hq : 0<q) (hc : 0<c)
    (h₀ : 0<p₀) (ht : 0≤t) :
    let m := Real.exp (-c*t)*adjustmentH q p₀;
    -q<m ∧ min (adjustmentH q p₀) 0 ≤ m ∧ m ≤ max (adjustmentH q p₀) 0 := by
  dsimp only
  have hH : -q<adjustmentH q p₀ := by
    have h := (adjustmentH_mono q hq) (show (0:ℝ)∈Ici 0 by simp)
      (show p₀∈Ici 0 from h₀.le) h₀
    simpa using h
  have hE : Real.exp (-c*t)≤1 := by
    rw [←Real.exp_zero,Real.exp_le_exp]
    nlinarith
  have hEp := Real.exp_pos (-c*t)
  rcases le_or_gt 0 (adjustmentH q p₀) with h|h
  · rw [min_eq_right h,max_eq_left h]
    have hL := mul_nonneg hEp.le h
    exact ⟨by linarith, hL, by nlinarith [mul_le_mul_of_nonneg_right hE h]⟩
  · rw [min_eq_left h.le,max_eq_right h.le]
    have hL := mul_le_mul_of_nonpos_right hE h.le
    have hU := mul_nonpos_of_nonneg_of_nonpos hEp.le h.le
    exact ⟨by linarith,by linarith,hU⟩

theorem continuous_price_spec (q c p₀ t : ℝ) (hq : 0<q) (hc : 0<c)
    (h₀ : 0<p₀) (ht : 0≤t) :
    0<continuous_price q c p₀ t ∧
    adjustmentH q (continuous_price q c p₀ t)=Real.exp (-c*t)*adjustmentH q p₀ ∧
    min p₀ q ≤ continuous_price q c p₀ t ∧ continuous_price q c p₀ t ≤ max p₀ q := by
  obtain ⟨hy,hL,hU⟩ := flow_target_between q c p₀ t hq hc h₀ ht
  obtain ⟨hp,hH⟩ := adjustment_inverse_spec q (Real.exp (-c*t)*adjustmentH q p₀) hq hy
  change 0<continuous_price q c p₀ t at hp
  change adjustmentH q (continuous_price q c p₀ t)=_ at hH
  have hmono := adjustmentH_mono q hq
  have hmem : continuous_price q c p₀ t ∈ Ici 0 := hp.le
  refine ⟨hp,hH,?_,?_⟩
  · rcases le_total p₀ q with h|h
    · rw [min_eq_left h]
      have H : adjustmentH q p₀≤0 := by
        simpa only [adjustmentH_equilibrium] using hmono.monotoneOn h₀.le hq.le h
      exact (hmono.le_iff_le h₀.le hmem).mp (by rw [hH]; simpa [min_eq_left H] using hL)
    · rw [min_eq_right h]
      have H : 0≤adjustmentH q p₀ := by
        simpa only [adjustmentH_equilibrium] using hmono.monotoneOn hq.le h₀.le h
      exact (hmono.le_iff_le hq.le hmem).mp (by rw [hH,adjustmentH_equilibrium]; simpa [min_eq_right H] using hL)
  · rcases le_total p₀ q with h|h
    · rw [max_eq_right h]
      apply (hmono.le_iff_le hmem hq.le).mp
      rw [hH,adjustmentH_equilibrium]
      have H : adjustmentH q p₀≤0 := by
        simpa only [adjustmentH_equilibrium] using hmono.monotoneOn h₀.le hq.le h
      simpa [max_eq_right H] using hU
    · rw [max_eq_left h]
      apply (hmono.le_iff_le hmem h₀.le).mp
      rw [hH]
      have H : 0≤adjustmentH q p₀ := by
        simpa only [adjustmentH_equilibrium] using hmono.monotoneOn hq.le h₀.le h
      simpa [max_eq_left H] using hU

theorem continuous_price_initial (q c p₀ : ℝ) (hq : 0<q) (h₀ : 0<p₀) :
    continuous_price q c p₀ 0 = p₀ := by
  simpa [continuous_price] using inverse_adjustmentH q p₀ hq h₀

theorem continuous_price_derivative (q c p₀ t : ℝ) (hq : 0<q)
    (hc : 0<c) (h₀ : 0<p₀) (ht : 0≤t) :
    HasDerivAt (continuous_price q c p₀)
      (-c*q*(continuous_price q c p₀ t-q)/continuous_price q c p₀ t) t := by
  have hy := (flow_target_between q c p₀ t hq hc h₀ ht).1
  have hg := adjustment_inverse_derivative q (Real.exp (-c*t)*adjustmentH q p₀) hq hy
  have hE := (Real.hasDerivAt_exp (-c*t)).comp t ((hasDerivAt_id t).const_mul (-c))
  have hpath := hg.comp t (hE.mul_const (adjustmentH q p₀))
  have ⟨hp,hH,_,_⟩ := continuous_price_spec q c p₀ t hq hc h₀ ht
  convert hpath using 1
  change _ = (continuous_price q c p₀ t/q*Real.exp (continuous_price q c p₀ t/q))⁻¹ *
    (Real.exp (-c*t)*(-c*1)*adjustmentH q p₀)
  rw [show Real.exp (-c*t)*(-c*1)*adjustmentH q p₀ =
    -c*(Real.exp (-c*t)*adjustmentH q p₀) by ring,←hH]
  unfold adjustmentH
  field_simp

def PositivePriceFlow (A B κ p₀ : ℝ) (p : ℝ → ℝ) : Prop :=
  p 0=p₀ ∧ ∀ t≥0, 0<p t ∧
    HasDerivWithinAt p (κ*(A/p t-B)) (Ici 0) t

theorem flow_original_derivative (A B κ p₀ : ℝ) (hA : 0<A) (hB : 0<B)
    (hκ : 0<κ) (h₀ : 0<p₀) :
    PositivePriceFlow A B κ p₀ (continuous_price (A/B) (κ*B/(A/B)) p₀) := by
  let q := A/B
  let c := κ*B/q
  have hq : 0<q := div_pos hA hB
  have hc : 0<c := div_pos (mul_pos hκ hB) hq
  refine ⟨continuous_price_initial q c p₀ hq h₀,?_⟩
  intro t ht
  have hp := (continuous_price_spec q c p₀ t hq hc h₀ ht).1
  refine ⟨hp, ?_⟩
  have hd := continuous_price_derivative q c p₀ t hq hc h₀ ht
  convert hd.hasDerivWithinAt using 1
  change κ*(A/continuous_price q c p₀ t-B) =
    -c*q*(continuous_price q c p₀ t-q)/continuous_price q c p₀ t
  have hqB : q*B=A := by dsimp [q]; field_simp
  have hcq : c*q=κ*B := by dsimp [c]; field_simp
  rw [show -c*q=-(c*q) by ring,hcq]
  field_simp
  rw [←hqB]
  ring

theorem flow_integrating_factor (A B κ p₀ : ℝ) (hA : 0<A) (hB : 0<B)
    (p : ℝ → ℝ) (hp : PositivePriceFlow A B κ p₀ p) :
    ∀ t≥0, adjustmentH (A/B) (p t)=
      Real.exp (-(κ*B/(A/B))*t)*adjustmentH (A/B) p₀ := by
  let q := A/B
  let c := κ*B/q
  have hq : 0<q := div_pos hA hB
  let f := fun t => Real.exp (c*t)*adjustmentH q (p t)
  have hf : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt f 0 (Ici 0) x := by
    intro x hx
    obtain ⟨hpos,hder⟩ := hp.2 x hx
    have hd := (adjustmentH_derivative q (p x) hq).comp_hasDerivWithinAt x hder
    have he := (Real.hasDerivAt_exp (c*x)).comp x ((hasDerivAt_id x).const_mul c)
    have hh := he.hasDerivWithinAt.mul hd
    convert hh using 1
    simp only [Function.comp_apply]
    unfold adjustmentH
    have hqB : q*B=A := by dsimp [q]; field_simp
    have hcq : c*q=κ*B := by dsimp [c]; field_simp
    rw [← hqB]
    field_simp
    nlinarith [congrArg (fun z => z*(p x-q)*Real.exp (p x/q)*Real.exp (c*x)*p x) hcq]
  intro t ht
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=fun _=>0) (C:=0) hf (by simp) (convex_Ici _)
    (show (0:ℝ)∈Ici 0 by simp) (show t∈Ici 0 from ht)
  simp only [zero_mul, norm_le_zero_iff,sub_eq_zero] at H
  change Real.exp (c*t)*adjustmentH q (p t)=Real.exp (c*0)*adjustmentH q (p 0) at H
  rw [hp.1,mul_zero,Real.exp_zero,one_mul] at H
  change adjustmentH q (p t)=Real.exp (-c*t)*adjustmentH q p₀
  rw [neg_mul,Real.exp_neg,←H]
  field_simp

theorem continuous_flow_unique (A B κ p₀ : ℝ) (hA : 0<A) (hB : 0<B)
    (hκ : 0<κ) (h₀ : 0<p₀) (p : ℝ → ℝ) (hp : PositivePriceFlow A B κ p₀ p) :
    EqOn p (continuous_price (A/B) (κ*B/(A/B)) p₀) (Ici 0) := by
  intro t ht
  have h := flow_integrating_factor A B κ p₀ hA hB p hp t ht
  have ⟨hpos,hident,_,_⟩ := continuous_price_spec (A/B) (κ*B/(A/B)) p₀ t
    (div_pos hA hB) (div_pos (mul_pos hκ hB) (div_pos hA hB)) h₀ ht
  exact (adjustmentH_mono _ (div_pos hA hB)).injOn (hp.2 t ht).1.le hpos.le
    (h.trans hident.symm)

theorem continuous_price_error (q c p₀ t : ℝ) (hq : 0<q)
    (hc : 0<c) (h₀ : 0<p₀) (ht : 0≤t) :
    let p := continuous_price q c p₀ t;
    let m := min p₀ q;
    |p-q| = |p₀-q| *Real.exp ((p₀-p)/q-c*t) ∧
    |p-q| ≤ |p₀-q| *Real.exp ((p₀-m)/q-c*t) ∧
    |p-q| ≤ |p₀-q| ∧
    (|p₀-q| <q/2 → |p-q| ≤Real.exp (1/2)*|p₀-q| *Real.exp (-c*t)) := by
  dsimp only
  let p := continuous_price q c p₀ t
  obtain ⟨_,hH,hL,hU⟩ := continuous_price_spec q c p₀ t hq hc h₀ ht
  change adjustmentH q p= _ at hH
  have he : (p-q)*Real.exp (p/q)=Real.exp (-c*t)*((p₀-q)*Real.exp (p₀/q)) := hH
  have he' : |p-q| *Real.exp (p/q)=Real.exp (-c*t)*(|p₀-q| *Real.exp (p₀/q)) := by
    have H := congrArg abs he
    simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using H
  have hE : |p-q| = |p₀-q| *Real.exp ((p₀-p)/q-c*t) := by
    rw [show (p₀-p)/q-c*t=p₀/q-c*t-p/q by ring, Real.exp_sub,Real.exp_sub]
    rw [neg_mul,Real.exp_neg] at he'
    field_simp at he' ⊢
    nlinarith
  refine ⟨hE,?_,?_,?_⟩
  · rw [hE]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [Real.exp_le_exp]
    linarith [div_le_div_of_nonneg_right (show p₀-p≤p₀-min p₀ q by linarith) hq.le]
  · rcases le_total p₀ q with h|h
    · rw [min_eq_left h] at hL
      rw [max_eq_right h] at hU
      change |p-q| ≤|p₀-q|
      rw [abs_of_nonpos (sub_nonpos.mpr hU),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [min_eq_right h] at hL
      rw [max_eq_left h] at hU
      change |p-q| ≤|p₀-q|
      rw [abs_of_nonneg (sub_nonneg.mpr hL),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  · intro h
    have hM : (p₀-min p₀ q)/q ≤ 1/2 := by
      rcases le_total p₀ q with hh|hh
      · simp [min_eq_left hh]
      · rw [min_eq_right hh,div_le_iff₀ hq]
        rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
        linarith
    rw [hE]
    have h' := Real.exp_le_exp.mpr (show (p₀-p)/q-c*t≤1/2+(-c*t) by
      have H := div_le_div_of_nonneg_right (show p₀-p≤p₀-min p₀ q by linarith) hq.le
      linarith)
    rw [Real.exp_add] at h'
    nlinarith [mul_le_mul_of_nonneg_left h' (abs_nonneg (p₀-q))]

theorem continuous_price_limit (q c p₀ : ℝ) (hq : 0<q) (hc : 0<c) :
    Tendsto (continuous_price q c p₀) atTop (𝓝 q) := by
  have hE : Tendsto (fun t : ℝ => Real.exp (-c*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hT : Tendsto (fun t : ℝ => Real.exp (-c*t)*adjustmentH q p₀) atTop (𝓝 0) := by
    simpa using hE.mul_const (adjustmentH q p₀)
  have hI := (adjustment_inverse_continuousAt q 0 hq (by linarith)).tendsto.comp hT
  have hq' : adjustment_inverse q 0=q := by simpa using inverse_adjustmentH q q hq hq
  rw [hq'] at hI
  exact hI

/-- Math Workspace anchor: h-282ce2d95c15d992 连续试价的局部与全局收敛. -/
theorem continuous_tatonnement (A B κ p₀ : ℝ) (hA : 0<A) (hB : 0<B)
    (hκ : 0<κ) (h₀ : 0<p₀) :
    let q := A/B;
    let c := κ*B/q;
    ∃ p : ℝ → ℝ, PositivePriceFlow A B κ p₀ p ∧
      (∀ p' : ℝ→ℝ, PositivePriceFlow A B κ p₀ p' → EqOn p' p (Ici 0)) ∧
      Tendsto p atTop (𝓝 q) ∧
      ∀ t≥0, min p₀ q ≤ p t ∧ p t ≤ max p₀ q ∧
      adjustmentH q (p t)=Real.exp (-c*t)*adjustmentH q p₀ ∧
      |p t-q| =|p₀-q| *Real.exp ((p₀-p t)/q-c*t) ∧
      |p t-q| ≤|p₀-q| *Real.exp ((p₀-min p₀ q)/q-c*t) ∧
      |p t-q| ≤|p₀-q| ∧
      (|p₀-q| <q/2 → |p t-q| ≤Real.exp (1/2)*|p₀-q| *Real.exp (-c*t)) := by
  dsimp only
  let q := A/B
  let c := κ*B/q
  have hq : 0<q := div_pos hA hB
  have hc : 0<c := div_pos (mul_pos hκ hB) hq
  refine ⟨continuous_price q c p₀,flow_original_derivative _ _ _ _ hA hB hκ h₀,
    fun p' hp' => continuous_flow_unique _ _ _ _ hA hB hκ h₀ p' hp',
    continuous_price_limit q c p₀ hq hc,?_⟩
  intro t ht
  obtain ⟨_,hH,hL,hU⟩ := continuous_price_spec q c p₀ t hq hc h₀ ht
  exact ⟨hL,hU,hH,continuous_price_error q c p₀ t hq hc h₀ ht⟩

noncomputable def hitting_time_three : ℝ := (1+2*Real.log 2)/3

theorem hit_constants :
    numerator (2,2) (5,8) (1/3) (2/3)=6 ∧
    denominator (2,2) (5,8) (1/3) (2/3)=3 ∧
    0<hitting_time_three ∧
    Real.exp (-(3/2)*hitting_time_three)*adjustmentH 2 4=adjustmentH 2 3 := by
  refine ⟨by norm_num [numerator],by norm_num [denominator],?_,?_⟩
  · unfold hitting_time_three
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  · unfold hitting_time_three adjustmentH
    norm_num
    rw [show -((1+2*Real.log 2)/2) = -(Real.log 2)+(-1/2) by ring,
      Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
    ring_nf
    rw [← Real.exp_add]
    norm_num

/-- Math Workspace anchor: h-0b978e7732918fb8 等多久才能报到三. -/
theorem continuous_hitting_exercise :
    numerator (2,2) (5,8) (1/3) (2/3)=6 ∧
    denominator (2,2) (5,8) (1/3) (2/3)=3 ∧
    0<hitting_time_three ∧
    PositivePriceFlow 6 3 1 4 (continuous_price 2 (3/2) 4) ∧
    (∀ p, PositivePriceFlow 6 3 1 4 p →
      p hitting_time_three=3 ∧
      (∀ t≥0, p t=3 ↔ t=hitting_time_three) ∧
      (∀ t, 0≤t → t<hitting_time_three → 3<p t) ∧
      (∀ t≥0, 2<p t) ∧ Tendsto p atTop (𝓝 2)) := by
  obtain ⟨hA,hB,hT,hTeq⟩ := hit_constants
  have hflow : PositivePriceFlow 6 3 1 4 (continuous_price 2 (3/2) 4) := by
    convert flow_original_derivative 6 3 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1; norm_num
  refine ⟨hA,hB,hT,hflow,?_⟩
  intro p hp
  have hident : ∀ t≥0, adjustmentH 2 (p t)=Real.exp (-(3/2)*t)*adjustmentH 2 4 := by
    intro t ht
    have H := flow_integrating_factor 6 3 1 4 (by norm_num) (by norm_num) p hp t ht
    norm_num at H
    simpa only [neg_mul] using H
  have hm := adjustmentH_mono 2 (by norm_num)
  have hmpos : 0<adjustmentH 2 4 := by unfold adjustmentH; positivity
  have hstrict : StrictAnti (fun t : ℝ=>Real.exp (-(3/2)*t)*adjustmentH 2 4) := by
    intro a b hab
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) hmpos
  have heq : p hitting_time_three=3 := hm.injOn (hp.2 _ hT.le).1.le
    (show (3:ℝ)∈Ici 0 by norm_num) ((hident _ hT.le).trans hTeq)
  refine ⟨heq,?_,?_,?_,?_⟩
  · intro t ht
    constructor
    · intro he
      have H := hident t ht
      rw [he,←hTeq] at H
      exact hstrict.injective H.symm
    · intro h
      rw [h,heq]
  · intro t ht h
    have H := hstrict h
    dsimp only at H
    rw [hTeq,←hident t ht] at H
    exact (hm.lt_iff_lt (show (3:ℝ)∈Ici 0 by norm_num) (hp.2 t ht).1.le).mp H
  · intro t ht
    have H : 0<adjustmentH 2 (p t) := by rw [hident t ht]; positivity
    rw [←adjustmentH_equilibrium 2] at H
    exact (hm.lt_iff_lt (by norm_num) (hp.2 t ht).1.le).mp H
  · have H := continuous_flow_unique 6 3 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) p hp
    have he : continuous_price 2 (3/2) 4 =ᶠ[atTop] p := by
      filter_upwards [Ici_mem_atTop (0:ℝ)] with t ht
      have hh := H ht
      convert hh.symm using 1; norm_num
    exact Tendsto.congr' he (continuous_price_limit 2 (3/2) 4 (by norm_num) (by norm_num))

theorem trial_map_derivative (β r : ℝ) (hr : 0<r) :
    HasDerivAt (trial_map β) (1-β/r^2) r := by
  have hd := (hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id r) hr.ne'
  have H := (hasDerivAt_id r).add ((hd.sub_const 1).const_mul β)
  convert H using 1
  simp
  ring

theorem trial_error_factor (β r : ℝ) (hr : 0<r) :
    trial_map β r-1=(r-1)*(1-β/r) := by
  unfold trial_map
  field_simp
  ring

theorem local_contraction (β : ℝ) (hβ : 0<β) (hβ' : β<2) :
    ∃ δ ρ : ℝ, 0<δ ∧ δ<1 ∧ 0<ρ ∧ ρ<1 ∧
    ∀ r₀, |r₀-1| < δ → (∀ n, 0<trial_path β r₀ n ∧
      |trial_path β r₀ n-1| < δ ∧
      |trial_path β r₀ n-1| ≤ ρ^n*|r₀-1|) ∧
      Tendsto (trial_path β r₀) atTop (𝓝 1) := by
  let ρ : ℝ := (|1-β|+1)/2
  have ha : |1-β| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hρ : 0<ρ := by dsimp [ρ]; linarith [abs_nonneg (1-β)]
  have hρ' : ρ<1 := by dsimp [ρ]; linarith
  have hρc : |1-β| < ρ := by dsimp [ρ]; linarith
  have hcont : ContinuousAt (fun r : ℝ => |1-β/r|) 1 := by
    fun_prop (disch := norm_num)
  have he : ∀ᶠ r : ℝ in 𝓝 1, |1-β/r| < ρ :=
    hcont.eventually_lt continuousAt_const (by simpa using hρc)
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp he
  let δ := min d (1/2)
  have hδ : 0<δ := lt_min hd (by norm_num)
  have hδ' : δ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hstep : ∀ r, |r-1| < δ → |trial_map β r-1| ≤ ρ*|r-1| := by
    intro r hr
    have hr' : 0<r := by linarith [(abs_sub_lt_iff.mp hr).2]
    rw [trial_error_factor β r hr',abs_mul]
    have hrb : r∈Metric.ball (1:ℝ) d := by
      rw [Metric.mem_ball,Real.dist_eq]
      exact hr.trans_le (min_le_left _ _)
    have H := hsub hrb
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (show |1-β/r| ≤ ρ from H.le) (abs_nonneg (r-1))
  refine ⟨δ,ρ,hδ,hδ',hρ,hρ',?_⟩
  intro r₀ hr₀
  let u := trial_path β r₀
  have hbounds : ∀ n, 0<u n ∧ |u n-1| < δ ∧ |u n-1| ≤ ρ^n*|r₀-1| := by
    intro n
    induction n with
    | zero =>
      refine ⟨by change 0<r₀; linarith [(abs_sub_lt_iff.mp hr₀).2],hr₀,?_⟩
      simp [u,trial_path]
    | succ n ih =>
      have hs := hstep (u n) ih.2.1
      have hs' : |u (n+1)-1| < δ := by
        change |trial_map β (u n)-1| < δ
        exact hs.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hρ' hδ,
          mul_lt_mul_of_pos_left ih.2.1 hρ])
      refine ⟨by linarith [(abs_sub_lt_iff.mp hs').2],hs',?_⟩
      rw [pow_succ]
      calc
        _ ≤ ρ*|u n-1| := hs
        _ ≤ ρ*(ρ^n*|r₀-1|) := mul_le_mul_of_nonneg_left ih.2.2 hρ.le
        _ = _ := by ring
  refine ⟨hbounds,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  have ht : Tendsto (fun n : ℕ => ρ^n*|r₀-1|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').mul_const |r₀-1|
  exact squeeze_zero (fun n => abs_nonneg _) (fun n => (hbounds n).2.2) ht

theorem local_repulsion (β : ℝ) (hβ : 2<β) :
    ∃ δ ρ : ℝ, 0<δ ∧ δ<1 ∧ 1<ρ ∧
    ∀ r₀, |r₀-1| < δ → r₀≠1 →
      ∃ N : ℕ, 0<N ∧ δ≤|trial_path β r₀ N-1| ∧ 0<trial_path β r₀ N ∧
        (∀ n<N, 0<trial_path β r₀ n ∧ |trial_path β r₀ n-1| < δ) ∧
        (∀ n≤N, ρ^n*|r₀-1| ≤ |trial_path β r₀ n-1|) := by
  classical
  let ρ := β/2
  have hρ : 1<ρ := by dsimp [ρ]; linarith
  have hρc : ρ < |1-β| := by rw [abs_of_neg (by linarith)]; dsimp [ρ]; linarith
  have hC : ContinuousAt (fun r : ℝ => |1-β/r|) 1 := by fun_prop (disch := norm_num)
  have hF : ContinuousAt (trial_map β) 1 := by unfold trial_map; fun_prop (disch := norm_num)
  have h₁ : ∀ᶠ r : ℝ in 𝓝 1, ρ < |1-β/r| :=
    continuousAt_const.eventually_lt hC (by simpa using hρc)
  have h₂ : ∀ᶠ r : ℝ in 𝓝 1, 0<trial_map β r :=
    continuousAt_const.eventually_lt hF (by simp [trial_map])
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  let δ := min d (1/2)
  have hδ : 0<δ := lt_min hd (by norm_num)
  have hδ' : δ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hstep : ∀ r, |r-1| < δ → 0<r ∧ 0<trial_map β r ∧
      ρ*|r-1| ≤ |trial_map β r-1| := by
    intro r hr
    have hr' : 0<r := by linarith [(abs_sub_lt_iff.mp hr).2]
    have hrb : r∈Metric.ball (1:ℝ) d := by
      rw [Metric.mem_ball,Real.dist_eq]
      exact hr.trans_le (min_le_left _ _)
    have H : ρ < |1-β/r| ∧ 0<trial_map β r := hsub hrb
    refine ⟨hr',H.2,?_⟩
    rw [trial_error_factor β r hr',abs_mul]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left H.1.le (abs_nonneg (r-1))
  refine ⟨δ,ρ,hδ,hδ',hρ,?_⟩
  intro r₀ hr₀ hne
  let u := trial_path β r₀
  have hE : 0 < |r₀-1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hgrowth : ∀ n, (∀ k<n, |u k-1| < δ) → ρ^n*|r₀-1| ≤ |u n-1| := by
    intro n
    induction n with
    | zero => intro _; simp [u,trial_path]
    | succ n ih =>
      intro H
      have hn := hstep (u n) (H n (by omega))
      have hi := ih (by intro k hk; exact H k (by omega))
      rw [pow_succ]
      calc
        _ = ρ*(ρ^n*|r₀-1|) := by ring
        _ ≤ ρ*|u n-1| := mul_le_mul_of_nonneg_left hi (by linarith)
        _ ≤ |u (n+1)-1| := hn.2.2
  have hexit : ∃ n, δ≤|u n-1| := by
    by_contra! H
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (δ/|r₀-1|) hρ
    have he := (div_lt_iff₀ hE).mp hn
    exact (not_lt_of_ge ((hgrowth n (fun k _ => H k)).trans (H n).le)) he
  let N := Nat.find hexit
  have hN : 0<N := (Nat.find_pos hexit).mpr (by change ¬δ≤|r₀-1|; linarith)
  have hNexit := Nat.find_spec hexit
  have hpre : ∀ k<N, |u k-1| < δ := fun k hk => lt_of_not_ge (Nat.find_min hexit hk)
  have hNp : 0<u N := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hn]
    exact (hstep (u n) (hpre n (by omega))).2.1
  exact ⟨N,hN,hNexit,hNp,fun n hn => ⟨(hstep _ (hpre n hn)).1,hpre n hn⟩,
    fun n hn => hgrowth n (fun k hk => hpre k (by omega))⟩

/-- Math Workspace anchor: h-670a3db3839274d6 逐轮试价的局部判别. -/
theorem discrete_local_tatonnement (β : ℝ) (hβ : 0<β) :
    trial_map β 1=1 ∧ (∀ r>0, HasDerivAt (trial_map β) (1-β/r^2) r) ∧
    (β<2 → ∃ δ ρ : ℝ, 0<δ ∧ δ<1 ∧ 0<ρ ∧ ρ<1 ∧
      ∀ r₀, |r₀-1| < δ → (∀ n, 0<trial_path β r₀ n ∧ |trial_path β r₀ n-1| < δ ∧
      |trial_path β r₀ n-1| ≤ ρ^n*|r₀-1|) ∧ Tendsto (trial_path β r₀) atTop (𝓝 1)) ∧
    (2<β → ∃ δ ρ : ℝ, 0<δ ∧ δ<1 ∧ 1<ρ ∧ ∀ r₀, |r₀-1| < δ → r₀≠1 →
      ∃ N : ℕ, 0<N ∧ δ≤|trial_path β r₀ N-1| ∧ 0<trial_path β r₀ N ∧
        (∀ n<N, 0<trial_path β r₀ n ∧ |trial_path β r₀ n-1| < δ) ∧
        (∀ n≤N, ρ^n*|r₀-1| ≤ |trial_path β r₀ n-1|)) :=
  ⟨by simp [trial_map],trial_map_derivative β,local_contraction β hβ,local_repulsion β⟩

theorem critical_step_identity (r : ℝ) (hr : 0<r) :
    trial_map 2 r=((r-1)^2+1)/r ∧ 0<trial_map 2 r := by
  have H : trial_map 2 r=((r-1)^2+1)/r := by
    unfold trial_map
    field_simp
    ring
  exact ⟨H,by rw [H]; positivity⟩

noncomputable def critical_double (r : ℝ) : ℝ := trial_map 2 (trial_map 2 r)

theorem critical_two_steps (r : ℝ) (hr : 0<r) :
    critical_double r-r = -4*(r-1)^3/(r*((r-1)^2+1)) ∧
    critical_double r-1 =
      (r-1)*(1-4*(r-1)^2/(r*((r-1)^2+1))) := by
  have hD : 0<(r-1)^2+1 := by positivity
  have H : critical_double r-r = -4*(r-1)^3/(r*((r-1)^2+1)) := by
    unfold critical_double
    rw [(critical_step_identity r hr).1]
    unfold trial_map
    field_simp
    ring
  refine ⟨H,?_⟩
  rw [show critical_double r-1=(critical_double r-r)+(r-1) by ring,H]
  field_simp
  ring

theorem critical_factor (r : ℝ) (hr : |r-1| ≤ 1/4) :
    let k := 1-4*(r-1)^2/(r*((r-1)^2+1));
    0<r ∧ 2/3≤k ∧ k≤1 ∧ (r≠1 → k<1) := by
  dsimp only
  have hR := abs_le.mp hr
  have hrpos : 0<r := by linarith
  have hrlo : 3/4≤r := by linarith
  have hsq : 0≤(r-1)^2 := sq_nonneg _
  have hs : (r-1)^2≤1/16 := by
    nlinarith [mul_nonneg (show 0≤r-1+1/4 by linarith) (show 0≤1/4-(r-1) by linarith)]
  have hd : 3/4≤r*((r-1)^2+1) := by
    nlinarith [mul_nonneg hrpos.le hsq]
  have hdp : 0<r*((r-1)^2+1) := by linarith
  refine ⟨hrpos,?_,?_,?_⟩
  · have h : 4*(r-1)^2/(r*((r-1)^2+1))≤1/3 := by
      apply (div_le_iff₀ hdp).mpr
      linarith
    linarith
  · linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hsq) hdp.le]
  · intro hne
    have hS : 0<(r-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<4) hS) hdp]

theorem critical_double_interval (r : ℝ) (hr : |r-1| ≤ 1/4) :
    min r 1≤critical_double r ∧ critical_double r≤max r 1 ∧
    |critical_double r-1| ≤ 1/4 := by
  obtain ⟨hp,hL,hU,_⟩ := critical_factor r hr
  have H := (critical_two_steps r hp).2
  let k := 1-4*(r-1)^2/(r*((r-1)^2+1))
  change 2/3≤k at hL
  change k≤1 at hU
  change critical_double r-1=(r-1)*k at H
  have hK : 0≤k := by linarith
  rcases le_total r 1 with h|h
  · rw [min_eq_left h,max_eq_right h]
    have hA := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hK
    have hB := mul_nonneg (show 0≤1-r by linarith) (show 0≤1-k by linarith)
    refine ⟨by nlinarith,by linarith,?_⟩
    apply abs_le.mpr
    have hR := (abs_le.mp hr).1
    constructor <;> nlinarith
  · rw [min_eq_right h,max_eq_left h]
    have hA := mul_nonneg (sub_nonneg.mpr h) hK
    have hB := mul_nonneg (show 0≤r-1 by linarith) (show 0≤1-k by linarith)
    refine ⟨by linarith,by nlinarith,?_⟩
    apply abs_le.mpr
    have hR := (abs_le.mp hr).2
    constructor <;> nlinarith

theorem critical_fixed_point (r : ℝ) (hr : 0<r) (h : critical_double r=r) : r=1 := by
  have H := (critical_two_steps r hr).1
  rw [h,sub_self] at H
  have hD : 0<r*((r-1)^2+1) := by positivity
  have hnum := (div_eq_zero_iff.mp H.symm).resolve_right hD.ne'
  have hc := (mul_eq_zero.mp hnum).resolve_left (by norm_num : (-4:ℝ)≠0)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc)

theorem critical_double_continuous (r : ℝ) (hr : 0<r) : ContinuousAt critical_double r := by
  have h₁ : ContinuousAt (trial_map 2) r := by unfold trial_map; fun_prop (disch := exact hr.ne')
  have hp := (critical_step_identity r hr).2
  have h₂ : ContinuousAt (trial_map 2) (trial_map 2 r) := by
    unfold trial_map; fun_prop (disch := exact hp.ne')
  exact h₂.comp h₁

/-- Math Workspace anchor: h-0f98e74e39284683 导数等于负一. -/
theorem critical_step_exercise (r₀ : ℝ) (hr₀ : |r₀-1| ≤ 1/4) :
    (∀ n, 0<trial_path 2 r₀ n) ∧
    (∀ n, |trial_path 2 r₀ (2*n)-1| ≤ 1/4) ∧
    (r₀≤1 → Monotone (fun n => trial_path 2 r₀ (2*n))) ∧
    (1≤r₀ → Antitone (fun n => trial_path 2 r₀ (2*n))) ∧
    Tendsto (fun n => trial_path 2 r₀ (2*n)) atTop (𝓝 1) ∧
    Tendsto (fun n => trial_path 2 r₀ (2*n+1)) atTop (𝓝 1) ∧
    Tendsto (trial_path 2 r₀) atTop (𝓝 1) := by
  let u := trial_path 2 r₀
  let v := fun n => u (2*n)
  have hpos : ∀ n, 0<u n := by
    intro n
    induction n with
    | zero => exact (critical_factor r₀ hr₀).1
    | succ n ih => exact (critical_step_identity (u n) ih).2
  have hstep : ∀ n, v (n+1)=critical_double (v n) := by
    intro n
    change u (2*(n+1))=trial_map 2 (trial_map 2 (u (2*n)))
    rw [show 2*(n+1)=2*n+1+1 by omega]
    rfl
  have hv : ∀ n, |v n-1| ≤ 1/4 := by
    intro n
    induction n with
    | zero => exact hr₀
    | succ n ih => rw [hstep]; exact (critical_double_interval _ ih).2.2
  have h₁ : r₀≤1 → ∀ n, r₀≤v n ∧ v n≤1 := by
    intro h n
    induction n with
    | zero => exact ⟨le_rfl,h⟩
    | succ n ih =>
      rw [hstep]
      obtain ⟨hL,hU,_⟩ := critical_double_interval _ (hv n)
      rw [min_eq_left ih.2] at hL
      rw [max_eq_right ih.2] at hU
      exact ⟨ih.1.trans hL,hU⟩
  have h₂ : 1≤r₀ → ∀ n, 1≤v n ∧ v n≤r₀ := by
    intro h n
    induction n with
    | zero => exact ⟨h,le_rfl⟩
    | succ n ih =>
      rw [hstep]
      obtain ⟨hL,hU,_⟩ := critical_double_interval _ (hv n)
      rw [min_eq_right ih.1] at hL
      rw [max_eq_left ih.1] at hU
      exact ⟨hL,hU.trans ih.2⟩
  have hm₁ : r₀≤1 → Monotone v := by
    intro h
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep]
    simpa only [min_eq_left (h₁ h n).2] using (critical_double_interval _ (hv n)).1
  have hm₂ : 1≤r₀ → Antitone v := by
    intro h
    apply antitone_nat_of_succ_le
    intro n
    rw [hstep]
    simpa only [max_eq_left (h₂ h n).1] using (critical_double_interval _ (hv n)).2.1
  have hlim : ∃ L : ℝ, Tendsto v atTop (𝓝 L) := by
    rcases le_total r₀ 1 with h|h
    · exact ⟨_,tendsto_atTop_ciSup (hm₁ h) ⟨1,by rintro _ ⟨n,rfl⟩; exact (h₁ h n).2⟩⟩
    · exact ⟨_,tendsto_atTop_ciInf (hm₂ h) ⟨1,by rintro _ ⟨n,rfl⟩; exact (h₂ h n).1⟩⟩
  obtain ⟨L,hL⟩ := hlim
  have hLpos : 0<L := by
    have H : (3/4:ℝ)≤L := le_of_tendsto_of_tendsto tendsto_const_nhds hL
      (Eventually.of_forall (fun n => by linarith [(abs_le.mp (hv n)).1]))
    linarith
  have ht₁ := (tendsto_add_atTop_iff_nat 1).mpr hL
  have ht₂ : Tendsto (fun n => v (n+1)) atTop (𝓝 (critical_double L)) := by
    simpa only [hstep] using (critical_double_continuous L hLpos).tendsto.comp hL
  have HL : L=1 := critical_fixed_point L hLpos (tendsto_nhds_unique ht₂ ht₁)
  rw [HL] at hL
  have hC : ContinuousAt (trial_map 2) 1 := by unfold trial_map; fun_prop (disch := norm_num)
  have htodd : Tendsto (fun n => u (2*n+1)) atTop (𝓝 1) := by
    have H := hC.tendsto.comp hL
    simpa [trial_map] using H
  refine ⟨hpos,hv,hm₁,hm₂,hL,htodd,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := Metric.tendsto_atTop.mp hL ε hε
  obtain ⟨b,hb⟩ := Metric.tendsto_atTop.mp htodd ε hε
  refine ⟨2*max a b,?_⟩
  intro n hn
  have hav : a≤n/2 := by omega
  have hbv : b≤n/2 := by omega
  have hmod := Nat.div_add_mod n 2
  have hmodlt := Nat.mod_lt n (by norm_num : 0<2)
  by_cases h : n%2=0
  · have h' : n=2*(n/2) := by omega
    rw [h']
    exact ha _ hav
  · have h' : n=2*(n/2)+1 := by omega
    rw [h']
    exact hb _ hbv

theorem adjustmentH_endpoint_limits (q : ℝ) (hq : 0<q) :
    Tendsto (adjustmentH q) (𝓝[>] (0:ℝ)) (𝓝 (-q)) ∧
    Tendsto (adjustmentH q) atTop atTop := by
  constructor
  · simpa only [adjustmentH_zero] using
      ((adjustmentH_continuous q).continuousAt.continuousWithinAt :
        ContinuousWithinAt (adjustmentH q) (Ioi 0) 0).tendsto
  · have ht : Tendsto (fun x : ℝ => x-q) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-q) tendsto_id
    apply tendsto_atTop_mono' _ _ ht
    filter_upwards [Ici_mem_atTop q] with x hx
    have hX : 0≤x := hq.le.trans hx
    have hD : 0≤x-q := sub_nonneg.mpr hx
    have H := mul_le_mul_of_nonneg_left (Real.one_le_exp (div_nonneg hX hq.le)) hD
    simpa [adjustmentH] using H

theorem actual_price_path_normalized (A B κ h p₀ : ℝ)
    (hA : 0<A) (hB : 0<B) :
    let q := A/B;
    let β := h*κ*B/q;
    let p : ℕ→ℝ := fun n => q*trial_path β (p₀/q) n;
    p 0=p₀ ∧
    (∀ n, (0<p n ↔ 0<trial_path β (p₀/q) n) ∧
      |p n-q| = q*|trial_path β (p₀/q) n-1|) ∧
    (∀ n, 0<p n → p (n+1)=price_step A B κ h (p n)) := by
  dsimp only
  let q := A/B
  let β := h*κ*B/q
  let u := trial_path β (p₀/q)
  have hq : 0<q := div_pos hA hB
  refine ⟨?_,?_,?_⟩
  · change q*(p₀/q)=p₀
    field_simp
  · intro n
    change (0<q*u n ↔ 0<u n) ∧ |q*u n-q| = q*|u n-1|
    refine ⟨mul_pos_iff_of_pos_left hq,?_⟩
    rw [show q*u n-q=q*(u n-1) by ring,abs_mul,abs_of_pos hq]
  · intro n hn
    change 0<q*u n at hn
    change q*trial_map β (u n)=price_step A B κ h (q*u n)
    have H := price_normalization (κ:=κ) (h:=h) (p:=q*u n) hA hB hn
    change price_step A B κ h (q*u n)/q=trial_map β (q*u n/q) at H
    rw [show q*u n/q=u n by field_simp] at H
    have he := (div_eq_iff hq.ne').mp H
    exact (mul_comm q (trial_map β (u n))).trans he.symm

end MathLibrary.MathematicalEconomics
