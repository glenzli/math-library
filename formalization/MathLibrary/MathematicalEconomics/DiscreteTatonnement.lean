import MathLibrary.MathematicalEconomics.ParetoExchange

open Filter Set Topology

namespace MathLibrary.MathematicalEconomics

noncomputable def tea_excess (ω₁ ω₂ : Bundle) (α₁ α₂ p : ℝ) : ℝ :=
  (excess (consumption p ω₁ α₁) (consumption p ω₂ α₂) ω₁ ω₂).1

noncomputable def cloth_excess (ω₁ ω₂ : Bundle) (α₁ α₂ p : ℝ) : ℝ :=
  (excess (consumption p ω₁ α₁) (consumption p ω₂ α₂) ω₁ ω₂).2

theorem tatonnement_formulas (ω₁ ω₂ : Bundle) (α₁ α₂ p : ℝ) (hp : 0<p) :
    tea_excess ω₁ ω₂ α₁ α₂ p =
      numerator ω₁ ω₂ α₁ α₂ / p - denominator ω₁ ω₂ α₁ α₂ ∧
    cloth_excess ω₁ ω₂ α₁ α₂ p =
      denominator ω₁ ω₂ α₁ α₂ * p - numerator ω₁ ω₂ α₁ α₂ ∧
    cloth_excess ω₁ ω₂ α₁ α₂ p = -p * tea_excess ω₁ ω₂ α₁ α₂ p := by
  have h₁ := excess_first_formula p α₁ α₂ ω₁ ω₂ hp
  have h₂ : cloth_excess ω₁ ω₂ α₁ α₂ p =
      denominator ω₁ ω₂ α₁ α₂ * p - numerator ω₁ ω₂ α₁ α₂ := by
    simp [cloth_excess, excess, consumption, numerator, denominator]
    ring
  refine ⟨h₁,h₂,?_⟩
  rw [h₂, show tea_excess ω₁ ω₂ α₁ α₂ p = _ from h₁]
  field_simp
  ring

theorem tatonnement_derivatives (ω₁ ω₂ : Bundle) (α₁ α₂ p : ℝ) (hp : 0<p) :
    HasDerivAt (tea_excess ω₁ ω₂ α₁ α₂)
      (-numerator ω₁ ω₂ α₁ α₂ / p^2) p ∧
    HasDerivAt (cloth_excess ω₁ ω₂ α₁ α₂) (denominator ω₁ ω₂ α₁ α₂) p := by
  let A := numerator ω₁ ω₂ α₁ α₂
  let B := denominator ω₁ ω₂ α₁ α₂
  have hA : HasDerivAt (fun x : ℝ => A/x-B) (-A/p^2) p := by
    convert ((hasDerivAt_const p A).div (hasDerivAt_id p) hp.ne').sub_const B using 1
    simp
  have hB : HasDerivAt (fun x : ℝ => B*x-A) B p := by
    simpa using ((hasDerivAt_id p).const_mul B).sub_const A
  exact ⟨hA.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact (tatonnement_formulas ω₁ ω₂ α₁ α₂ q hq).1),
    hB.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact (tatonnement_formulas ω₁ ω₂ α₁ α₂ q hq).2.1)⟩

/-- Math Workspace anchor: h-b12d12a1adc654c6 超额需求的方向. -/
theorem tatonnement_market_directions
    (ω₁ ω₂ : Bundle) (α₁ α₂ : ℝ)
    (h₁ : 0<ω₁.1) (h₂ : 0<ω₁.2) (h₃ : 0<ω₂.1) (h₄ : 0<ω₂.2)
    (ha₁ : 0<α₁) (hb₁ : α₁<1) (ha₂ : 0<α₂) (hb₂ : α₂<1) :
    0<numerator ω₁ ω₂ α₁ α₂ ∧ 0<denominator ω₁ ω₂ α₁ α₂ ∧
    (∀ p>0, (demand (cobb_utility α₁ (1-α₁)) (p,1) (spend (p,1) ω₁) =
        {consumption p ω₁ α₁}) ∧
      (demand (cobb_utility α₂ (1-α₂)) (p,1) (spend (p,1) ω₂) =
        {consumption p ω₂ α₂}) ∧
      tea_excess ω₁ ω₂ α₁ α₂ p =
        numerator ω₁ ω₂ α₁ α₂/p - denominator ω₁ ω₂ α₁ α₂ ∧
      cloth_excess ω₁ ω₂ α₁ α₂ p =
        denominator ω₁ ω₂ α₁ α₂*p - numerator ω₁ ω₂ α₁ α₂ ∧
      cloth_excess ω₁ ω₂ α₁ α₂ p = -p * tea_excess ω₁ ω₂ α₁ α₂ p) ∧
    StrictAntiOn (tea_excess ω₁ ω₂ α₁ α₂) (Ioi 0) ∧
    StrictMonoOn (cloth_excess ω₁ ω₂ α₁ α₂) (Ioi 0) ∧
    (∀ p>0, HasDerivAt (tea_excess ω₁ ω₂ α₁ α₂)
      (-numerator ω₁ ω₂ α₁ α₂/p^2) p ∧
      HasDerivAt (cloth_excess ω₁ ω₂ α₁ α₂) (denominator ω₁ ω₂ α₁ α₂) p) ∧
    (let q := equilibrium_ratio ω₁ ω₂ α₁ α₂;
      0<q ∧ ∀ p x₁ x₂, CobbEquilibrium ω₁ ω₂ α₁ α₂ (p,1) x₁ x₂ ↔
        p=q ∧ x₁=consumption q ω₁ α₁ ∧ x₂=consumption q ω₂ α₂) := by
  have hω₁ : Nonnegative ω₁ := ⟨h₁.le,h₂.le⟩
  have hω₂ : Nonnegative ω₂ := ⟨h₃.le,h₄.le⟩
  have hW₁ : 0<ω₁.1+ω₂.1 := add_pos h₁ h₃
  have hW₂ : 0<ω₁.2+ω₂.2 := add_pos h₂ h₄
  have ⟨hA,hB,hq⟩ := ratio_pos _ _ _ _ hω₁ hω₂ hW₁ hW₂ ha₁ hb₁ ha₂ hb₂
  refine ⟨hA,hB,?_,?_,?_,tatonnement_derivatives ω₁ ω₂ α₁ α₂,?_⟩
  · intro p hp
    exact ⟨normalized_demand _ _ _ hp hω₁ ha₁ hb₁,
      normalized_demand _ _ _ hp hω₂ ha₂ hb₂, tatonnement_formulas _ _ _ _ _ hp⟩
  · intro p hp r hr hpr
    rw [(tatonnement_formulas _ _ _ _ r hr).1, (tatonnement_formulas _ _ _ _ p hp).1]
    exact sub_lt_sub_right ((div_lt_div_iff_of_pos_left hA hr hp).mpr hpr) _
  · intro p hp r hr hpr
    rw [(tatonnement_formulas _ _ _ _ r hr).2.1, (tatonnement_formulas _ _ _ _ p hp).2.1]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hpr hB) _
  · refine ⟨hq, fun p x₁ x₂ => ?_⟩
    rw [aggregate_equilibrium_iff _ _ _ _ hω₁ hω₂ hW₁ hW₂ ha₁ hb₁ ha₂ hb₂]
    constructor
    · rintro ⟨⟨t,ht,ht'⟩,hX,hY⟩
      have he : t=1 := by simpa [scale_price] using (congrArg Prod.snd ht').symm
      subst t
      exact ⟨by simpa [scale_price] using congrArg Prod.fst ht',hX,hY⟩
    · rintro ⟨rfl,hX,hY⟩
      exact ⟨⟨1,zero_lt_one,by simp [scale_price]⟩,hX,hY⟩

noncomputable def trial_map (β r : ℝ) : ℝ := r+β*(1/r-1)

noncomputable def price_step (A B κ h p : ℝ) : ℝ := p+h*κ*(A/p-B)

noncomputable def trial_path (β r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | n+1 => trial_map β (trial_path β r₀ n)

theorem price_normalization {A B κ h p : ℝ} (hA : 0<A) (hB : 0<B) (hp : 0<p) :
    price_step A B κ h p / (A/B) =
      trial_map (h*κ*B/(A/B)) (p/(A/B)) := by
  unfold price_step trial_map
  field_simp

theorem trial_square_identity (β r : ℝ) (hβ : 0<β) (hr : 0<r) :
    trial_map β r =
      (Real.sqrt r-Real.sqrt β/Real.sqrt r)^2+2*Real.sqrt β-β := by
  have hR := Real.sq_sqrt hr.le
  have hB := Real.sq_sqrt hβ.le
  have hp := Real.sqrt_pos.mpr hr
  unfold trial_map
  generalize hR' : Real.sqrt r = R at *
  generalize hB' : Real.sqrt β = B at *
  subst r
  subst β
  field_simp
  ring

theorem trial_minimum (β : ℝ) (hβ : 0<β) :
    trial_map β (Real.sqrt β)=2*Real.sqrt β-β ∧
    ∀ r>0, 2*Real.sqrt β-β ≤ trial_map β r := by
  have hsq := Real.sq_sqrt hβ.le
  have hpos := Real.sqrt_pos.mpr hβ
  constructor
  · unfold trial_map
    field_simp
    nlinarith
  · intro r hr
    rw [trial_square_identity β r hβ hr]
    nlinarith [sq_nonneg (Real.sqrt r-Real.sqrt β/Real.sqrt r)]

/-- Math Workspace anchor: h-f3a636d975b6a0b8 保住正价的边界. -/
theorem all_positive_steps_iff (β : ℝ) (hβ : 0<β) :
    ((∀ r>0, 0<trial_map β r) ↔ β<4) ∧
    trial_map 4 2 = 0 ∧
    (4<β → trial_map β (Real.sqrt β)<0) := by
  have ⟨heq,hmin⟩ := trial_minimum β hβ
  have hp := Real.sqrt_pos.mpr hβ
  have hs := Real.sq_sqrt hβ.le
  have hiff : 0<2*Real.sqrt β-β ↔ β<4 := by
    constructor
    · intro H
      have hL : Real.sqrt β < 2 := by
        by_contra! h
        nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]
      nlinarith [sq_nonneg (2-Real.sqrt β)]
    · intro H
      have hL : Real.sqrt β < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
      nlinarith [mul_pos hp (sub_pos.mpr hL)]
  refine ⟨⟨fun h => hiff.mp (heq ▸ h _ hp), fun h r hr => (hiff.mpr h).trans_le (hmin r hr)⟩,
    by norm_num [trial_map], ?_⟩
  intro h
  rw [heq]
  have hL : 2<Real.sqrt β := by
    by_contra! h'
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h')]
  nlinarith [mul_pos hp (sub_pos.mpr hL)]

theorem beta_one_identities (r : ℝ) (hr : 0<r) :
    trial_map 1 r-1=(r-1)^2/r ∧ trial_map 1 r-r=(1-r)/r := by
  constructor <;> unfold trial_map <;> field_simp <;> ring

theorem beta_one_convergence (r₀ : ℝ) (h₀ : 0<r₀) :
    (∀ n, 0<trial_path 1 r₀ n) ∧
    (∀ n, 1≤trial_path 1 r₀ (n+1)) ∧
    Antitone (fun n => trial_path 1 r₀ (n+1)) ∧
    Tendsto (trial_path 1 r₀) atTop (𝓝 1) := by
  let u := trial_path 1 r₀
  have hge : ∀ n, 1≤u (n+1) := by
    intro n
    induction n with
    | zero =>
      have H := (beta_one_identities r₀ h₀).1
      change 1≤trial_map 1 r₀
      linarith [div_nonneg (sq_nonneg (r₀-1)) h₀.le]
    | succ n ih =>
      have hp : 0<u (n+1) := by linarith
      have H := (beta_one_identities (u (n+1)) hp).1
      change 1≤trial_map 1 (u (n+1))
      linarith [div_nonneg (sq_nonneg (u (n+1)-1)) hp.le]
  have hpos : ∀ n, 0<u n := by
    intro n
    cases n with
    | zero => exact h₀
    | succ n => exact zero_lt_one.trans_le (hge n)
  let v := fun n => u (n+1)
  have hv : Antitone v := antitone_nat_of_succ_le (fun n => by
    change trial_map 1 (u (n+1)) ≤ u (n+1)
    have H := (beta_one_identities (u (n+1)) (hpos _)).2
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hge n)) (hpos (n+1)).le])
  have hb : BddBelow (range v) := ⟨1, by rintro _ ⟨n,rfl⟩; exact hge n⟩
  let L : ℝ := ⨅ n, v n
  have hL : 1≤L := le_ciInf hge
  have hLpos : 0<L := zero_lt_one.trans_le hL
  have ht : Tendsto v atTop (𝓝 L) := tendsto_atTop_ciInf hv hb
  have hF : ContinuousAt (trial_map 1) L := by
    unfold trial_map
    fun_prop (disch := exact hLpos.ne')
  have ht' : Tendsto (fun n => v (n+1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 ht
  have ht'' : Tendsto (fun n => v (n+1)) atTop (𝓝 (trial_map 1 L)) := hF.tendsto.comp ht
  have heq := tendsto_nhds_unique ht'' ht'
  have H := (beta_one_identities L hLpos).2
  rw [heq,sub_self] at H
  have hzero : 1-L=0 := (div_eq_zero_iff.mp H.symm).resolve_right hLpos.ne'
  have HL : L=1 := by linarith
  rw [HL] at ht
  exact ⟨hpos,hge,hv,(tendsto_add_atTop_iff_nat 1).1 ht⟩

/-- Math Workspace anchor: h-4318b1463fe13d15 这个步长从哪边起步都可以. -/
theorem global_discrete_exercise :
    numerator (2,3) (4,10) (1/2) (1/4) = 4 ∧
    denominator (2,3) (4,10) (1/2) (1/4) = 4 ∧
    equilibrium_ratio (2,3) (4,10) (1/2) (1/4) = 1 ∧
    price_step 4 4 1 (1/4) 2 = 3/2 ∧
    price_step 4 4 1 (1/4) (3/2) = 7/6 ∧
    ∀ (p₀ : ℝ), 0<p₀ → ∃ p : ℕ → ℝ,
      p 0 = p₀ ∧ (∀ n, 0<p n) ∧
      (∀ n, p (n+1)=price_step 4 4 1 (1/4) (p n)) ∧
      (∀ n, 1≤p (n+1)) ∧ Antitone (fun n => p (n+1)) ∧ Tendsto p atTop (𝓝 1) := by
  refine ⟨by norm_num [numerator],by norm_num [denominator],
    by norm_num [equilibrium_ratio,numerator,denominator],by norm_num [price_step],
    by norm_num [price_step], ?_⟩
  intro p₀ hp₀
  have ⟨hp,hge,hmono,ht⟩ := beta_one_convergence p₀ hp₀
  refine ⟨trial_path 1 p₀,rfl,hp,?_,hge,hmono,ht⟩
  intro n
  change trial_map 1 (trial_path 1 p₀ n)=price_step 4 4 1 (1/4) (trial_path 1 p₀ n)
  have H := price_normalization (A:=4) (B:=4) (κ:=1) (h:=1/4) (p:=trial_path 1 p₀ n)
    (by norm_num) (by norm_num) (hp n)
  simpa using H.symm

def goods_transfer_first (ω : Bundle) (s : ℝ) : Bundle := (ω.1+s,ω.2)
def goods_transfer_second (ω : Bundle) (s : ℝ) : Bundle := (ω.1-s,ω.2)

/-- Math Workspace anchor: h-e66fe34872ff855f 总量不变，价格会变吗. -/
theorem goods_transfer_exercise (ω₁ ω₂ : Bundle) (α₁ α₂ s : ℝ)
    (h₁ : 0<ω₁.1) (h₂ : 0<ω₁.2) (h₃ : 0<ω₂.1) (h₄ : 0<ω₂.2)
    (ha₁ : 0<α₁) (hb₁ : α₁<1) (ha₂ : 0<α₂) (hb₂ : α₂<1)
    (hs : 0<s) (hs₂ : s<ω₂.1) :
    let w₁ := goods_transfer_first ω₁ s
    let w₂ := goods_transfer_second ω₂ s
    let q := equilibrium_ratio ω₁ ω₂ α₁ α₂
    let q' := equilibrium_ratio w₁ w₂ α₁ α₂
    Nonnegative w₁ ∧ Nonnegative w₂ ∧ Clears w₁ w₂ ω₁ ω₂ ∧
    numerator w₁ w₂ α₁ α₂ = numerator ω₁ ω₂ α₁ α₂ ∧
    denominator w₁ w₂ α₁ α₂ = denominator ω₁ ω₂ α₁ α₂-(α₁-α₂)*s ∧
    0<denominator w₁ w₂ α₁ α₂ ∧
    (q<q' ↔ α₂<α₁) ∧ (q=q' ↔ α₁=α₂) ∧ (q'<q ↔ α₁<α₂) ∧
    ∀ p>0,
      spend (p,1) w₁-spend (p,1) ω₁=p*s ∧
      spend (p,1) w₂-spend (p,1) ω₂= -p*s ∧
      (consumption p w₁ α₁).1-(consumption p ω₁ α₁).1=α₁*s ∧
      (consumption p w₂ α₂).1-(consumption p ω₂ α₂).1= -α₂*s ∧
      tea_excess w₁ w₂ α₁ α₂ p-tea_excess ω₁ ω₂ α₁ α₂ p=(α₁-α₂)*s := by
  dsimp only
  let w₁ := goods_transfer_first ω₁ s
  let w₂ := goods_transfer_second ω₂ s
  have hw₁ : Nonnegative w₁ := ⟨by dsimp [w₁,goods_transfer_first]; linarith,h₂.le⟩
  have hw₂ : Nonnegative w₂ := ⟨by dsimp [w₂,goods_transfer_second]; linarith,h₄.le⟩
  have hc : Clears w₁ w₂ ω₁ ω₂ := by
    simp [w₁,w₂,goods_transfer_first,goods_transfer_second,Clears]
  have hN : numerator w₁ w₂ α₁ α₂ = numerator ω₁ ω₂ α₁ α₂ := rfl
  have hD : denominator w₁ w₂ α₁ α₂ = denominator ω₁ ω₂ α₁ α₂-(α₁-α₂)*s := by
    simp [w₁,w₂,goods_transfer_first,goods_transfer_second,denominator]
    ring
  have ⟨hA,hB,_⟩ := ratio_pos ω₁ ω₂ α₁ α₂ ⟨h₁.le,h₂.le⟩ ⟨h₃.le,h₄.le⟩
    (add_pos h₁ h₃) (add_pos h₂ h₄) ha₁ hb₁ ha₂ hb₂
  have ⟨_,hB',_⟩ := ratio_pos w₁ w₂ α₁ α₂ hw₁ hw₂
    (hc.1 ▸ add_pos h₁ h₃) (hc.2 ▸ add_pos h₂ h₄) ha₁ hb₁ ha₂ hb₂
  refine ⟨hw₁,hw₂,hc,hN,hD,hB',?_,?_,?_,?_⟩
  · change numerator ω₁ ω₂ α₁ α₂/denominator ω₁ ω₂ α₁ α₂ <
      numerator w₁ w₂ α₁ α₂/denominator w₁ w₂ α₁ α₂ ↔ _
    rw [hN,div_lt_div_iff_of_pos_left hA hB hB',hD]
    constructor <;> intro h
    · by_contra! H; nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) hs.le]
    · nlinarith [mul_pos (sub_pos.mpr h) hs]
  · change numerator ω₁ ω₂ α₁ α₂/denominator ω₁ ω₂ α₁ α₂ =
      numerator w₁ w₂ α₁ α₂/denominator w₁ w₂ α₁ α₂ ↔ _
    rw [hN,div_eq_div_iff hB.ne' hB'.ne']
    constructor
    · intro h
      have h' := mul_left_cancel₀ hA.ne' h
      rw [hD] at h'
      have hh : (α₁-α₂)*s=0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hs.ne')
    · intro h
      rw [hD,h,sub_self,zero_mul,sub_zero]
  · change numerator w₁ w₂ α₁ α₂/denominator w₁ w₂ α₁ α₂ <
      numerator ω₁ ω₂ α₁ α₂/denominator ω₁ ω₂ α₁ α₂ ↔ _
    rw [hN,div_lt_div_iff_of_pos_left hA hB' hB,hD]
    constructor <;> intro h
    · by_contra! H; nlinarith [mul_nonneg (sub_nonneg.mpr H) hs.le]
    · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) hs]
  · intro p hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [spend,goods_transfer_first]; ring
    · simp [spend,goods_transfer_second]; ring
    · simp [consumption,goods_transfer_first]; field_simp; ring
    · simp [consumption,goods_transfer_second]; field_simp; ring
    · change tea_excess w₁ w₂ α₁ α₂ p-tea_excess ω₁ ω₂ α₁ α₂ p=_
      rw [(tatonnement_formulas _ _ _ _ p hp).1, (tatonnement_formulas _ _ _ _ p hp).1,hN,hD]
      ring

noncomputable def lower_cycle_root (β : ℝ) : ℝ := (β-Real.sqrt (β*(β-2)))/2
noncomputable def upper_cycle_root (β : ℝ) : ℝ := (β+Real.sqrt (β*(β-2)))/2

def PositiveTwoCycle (β r s : ℝ) : Prop :=
  0<r ∧ 0<s ∧ r≠s ∧ s=trial_map β r ∧ r=trial_map β s

theorem two_cycle_symmetric (β r s : ℝ) (hβ : 0<β) :
    PositiveTwoCycle β r s ↔ 0<r ∧ 0<s ∧ r≠s ∧ r+s=β ∧ r*s=β/2 := by
  constructor
  · rintro ⟨hr,hs,hne,h₁,h₂⟩
    have E₁ : (s-r)*r=β*(1-r) := by
      unfold trial_map at h₁
      have H := congrArg (fun t => (t-r)*r) h₁
      dsimp at H
      field_simp at H
      nlinarith
    have E₂ : (r-s)*s=β*(1-s) := by
      unfold trial_map at h₂
      have H := congrArg (fun t => (t-s)*s) h₂
      dsimp at H
      field_simp at H
      nlinarith
    have H : (r-s)*(2*r*s-β)=0 := by
      nlinarith [congrArg (fun x => x*s) E₁,congrArg (fun x => x*r) E₂]
    have hp : r*s=β/2 := by
      have K := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hne)
      linarith
    have hsum : r+s=β := by
      have K : β*(r+s-β)=0 := by
        nlinarith [congrArg (fun x => x*s) E₁,congrArg (fun x => x*r) E₂,
          congrArg (fun x => x*β) hp]
      exact sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left hβ.ne')
    exact ⟨hr,hs,hne,hsum,hp⟩
  · rintro ⟨hr,hs,hne,hS,hP⟩
    refine ⟨hr,hs,hne,?_,?_⟩
    · unfold trial_map
      field_simp
      nlinarith [congrArg (fun x => x*r) hS]
    · unfold trial_map
      field_simp
      nlinarith [congrArg (fun x => x*s) hS]

theorem cycle_roots_properties (β : ℝ) (hβ : 2<β) :
    let a := lower_cycle_root β
    let b := upper_cycle_root β
    0<a ∧ a<b ∧ 0<b ∧ a+b=β ∧ a*b=β/2 := by
  let d := Real.sqrt (β*(β-2))
  have hp : 0<β := by linarith
  have hd : 0<d := Real.sqrt_pos.mpr (mul_pos hp (by linarith))
  have hd2 : d^2=β*(β-2) := Real.sq_sqrt (mul_nonneg hp.le (by linarith))
  have hlt : d<β := by
    by_contra! H
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0≤d+β by positivity)]
  dsimp [lower_cycle_root,upper_cycle_root]
  change 0<(β-d)/2 ∧ (β-d)/2<(β+d)/2 ∧ 0<(β+d)/2 ∧
    (β-d)/2+(β+d)/2=β ∧ (β-d)/2*((β+d)/2)=β/2
  exact ⟨by linarith,by linarith,by positivity,by ring,by nlinarith⟩

theorem cycle_roots_limit :
    Tendsto lower_cycle_root (𝓝[>] (2:ℝ)) (𝓝 1) ∧
    Tendsto upper_cycle_root (𝓝[>] (2:ℝ)) (𝓝 1) := by
  have h₁ : Continuous lower_cycle_root := by unfold lower_cycle_root; fun_prop
  have h₂ : Continuous upper_cycle_root := by unfold upper_cycle_root; fun_prop
  have H₁ : lower_cycle_root 2=1 := by norm_num [lower_cycle_root]
  have H₂ : upper_cycle_root 2=1 := by norm_num [upper_cycle_root]
  exact ⟨by simpa only [H₁] using (h₁.continuousAt.continuousWithinAt :
      ContinuousWithinAt lower_cycle_root (Ioi 2) 2).tendsto,
    by simpa only [H₂] using (h₂.continuousAt.continuousWithinAt :
      ContinuousWithinAt upper_cycle_root (Ioi 2) 2).tendsto⟩

/-- Math Workspace anchor: h-9934c29d75d25020 找出所有两轮往返的报价. -/
theorem positive_two_cycle_exercise (β : ℝ) (hβ : 0<β) :
    (∀ r s, PositiveTwoCycle β r s ↔ 2<β ∧
      ((r=lower_cycle_root β ∧ s=upper_cycle_root β) ∨
        (s=lower_cycle_root β ∧ r=upper_cycle_root β))) ∧
    ((∃ r s, PositiveTwoCycle β r s) ↔ 2<β) ∧
    Tendsto lower_cycle_root (𝓝[>] (2:ℝ)) (𝓝 1) ∧
    Tendsto upper_cycle_root (𝓝[>] (2:ℝ)) (𝓝 1) ∧
    ∀ q : ℝ, Tendsto (fun b => q*lower_cycle_root b) (𝓝[>] (2:ℝ)) (𝓝 q) ∧
      Tendsto (fun b => q*upper_cycle_root b) (𝓝[>] (2:ℝ)) (𝓝 q) := by
  have hclass : ∀ r s, PositiveTwoCycle β r s ↔ 2<β ∧
      ((r=lower_cycle_root β ∧ s=upper_cycle_root β) ∨
        (s=lower_cycle_root β ∧ r=upper_cycle_root β)) := by
    intro r s
    rw [two_cycle_symmetric β r s hβ]
    constructor
    · rintro ⟨hr,hs,hne,hS,hP⟩
      have H : (r-s)^2=β*(β-2) := by
        nlinarith [congrArg (fun x => x^2) hS]
      have hp : 0<(r-s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hb : 2<β := by
        by_contra! K
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ.le (show β-2≤0 by linarith)]
      have hroot := Real.sqrt_sq_eq_abs (r-s)
      rw [H] at hroot
      refine ⟨hb,?_⟩
      rcases lt_or_gt_of_ne hne with h | h
      · left
        rw [abs_of_neg (sub_neg.mpr h)] at hroot
        unfold lower_cycle_root upper_cycle_root
        constructor <;> linarith
      · right
        rw [abs_of_pos (sub_pos.mpr h)] at hroot
        unfold lower_cycle_root upper_cycle_root
        constructor <;> linarith
    · rintro ⟨hb,h⟩
      obtain ⟨ha,hab,hb',hsum,hprod⟩ := cycle_roots_properties β hb
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨ha,hb',ne_of_lt hab,hsum,hprod⟩
      · exact ⟨hb',ha,ne_of_gt hab,by rw [add_comm]; exact hsum,
          by rw [mul_comm]; exact hprod⟩
  obtain ⟨hL,hU⟩ := cycle_roots_limit
  refine ⟨hclass,⟨?_,?_⟩,hL,hU,?_⟩
  · rintro ⟨r,s,h⟩
    exact ((hclass r s).mp h).1
  · intro hb
    exact ⟨_,_,(hclass _ _).mpr ⟨hb,Or.inl ⟨rfl,rfl⟩⟩⟩
  · intro q
    exact ⟨by simpa using (tendsto_const_nhds (x:=q)).mul hL,
      by simpa using (tendsto_const_nhds (x:=q)).mul hU⟩

theorem boundary_one_step_unique_and_convergent (p : ℕ → ℝ)
    (h₀ : 0<p 0)
    (hrec : ∀ n, 0<p n → p (n+1)=price_step 4 4 1 (1/4) (p n)) :
    (∀ n, p n = trial_path 1 (p 0) n) ∧
    (∀ n, 0<p n) ∧
    Tendsto p atTop (𝓝 1) := by
  obtain ⟨hpos,_,_,hlim⟩ := beta_one_convergence (p 0) h₀
  have heq : ∀ n, p n=trial_path 1 (p 0) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hrec n (ih.symm ▸ hpos n),ih]
      change price_step 4 4 1 (1/4) (trial_path 1 (p 0) n)=trial_map 1 (trial_path 1 (p 0) n)
      simpa using price_normalization (A:=4) (B:=4) (κ:=1) (h:=1/4)
        (p:=trial_path 1 (p 0) n) (by norm_num) (by norm_num) (hpos n)
  have hp : p = trial_path 1 (p 0) := funext heq
  exact ⟨heq, fun n => (heq n).symm ▸ hpos n, hp.symm ▸ hlim⟩

theorem two_cycle_reciprocals (β r s : ℝ) (hβ : 0<β)
    (h : PositiveTwoCycle β r s) :
    1/r+1/s=2 ∧ r^2-β*r+β/2=0 ∧ s^2-β*s+β/2=0 := by
  obtain ⟨hr,hs,_,hS,hP⟩ := (two_cycle_symmetric β r s hβ).mp h
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith
  · nlinarith [congrArg (fun x => x*r) hS]
  · nlinarith [congrArg (fun x => x*s) hS]

end MathLibrary.MathematicalEconomics
