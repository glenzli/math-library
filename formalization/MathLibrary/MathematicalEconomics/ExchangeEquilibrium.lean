import MathLibrary.MathematicalEconomics.ConsumerDemand

namespace MathLibrary.MathematicalEconomics

def Clears (xA xB ωA ωB : Bundle) : Prop :=
  xA.1+xB.1=ωA.1+ωB.1 ∧ xA.2+xB.2=ωA.2+ωB.2

def ExchangeEquilibrium (uA uB : Bundle → ℝ) (ωA ωB p xA xB : Bundle) : Prop :=
  Nonnegative p ∧ p ≠ (0,0) ∧ Nonnegative ωA ∧ Nonnegative ωB ∧
  Clears xA xB ωA ωB ∧
  xA ∈ demand uA p (spend p ωA) ∧ xB ∈ demand uB p (spend p ωB)

def scale_price (t : ℝ) (p : Bundle) : Bundle := (t*p.1,t*p.2)

theorem spend_scale (t : ℝ) (p x : Bundle) :
    spend (scale_price t p) x = t*spend p x := by
  simp [scale_price, spend]
  ring

theorem budget_price_scale (t : ℝ) (ht : 0<t) (p ω : Bundle) :
    budget (scale_price t p) (spend (scale_price t p) ω) =
      budget p (spend p ω) := by
  ext x
  change (Nonnegative x ∧ spend (scale_price t p) x ≤ spend (scale_price t p) ω) ↔
    Nonnegative x ∧ spend p x ≤ spend p ω
  rw [spend_scale, spend_scale, mul_le_mul_iff_right₀ ht]

theorem demand_price_scale (u : Bundle → ℝ) (t : ℝ) (ht : 0<t) (p ω : Bundle) :
    demand u (scale_price t p) (spend (scale_price t p) ω) =
      demand u p (spend p ω) := by
  ext x
  change (_ ∧ ∀ y ∈ budget (scale_price t p) (spend (scale_price t p) ω), u y ≤ u x) ↔
    (_ ∧ ∀ y ∈ budget p (spend p ω), u y ≤ u x)
  rw [budget_price_scale t ht p ω]

theorem cobb_utility_pos_of_pos {α β : ℝ} {x : Bundle} (h₁ : 0<x.1) (h₂ : 0<x.2) :
    0 < cobb_utility α β x :=
  mul_pos (Real.rpow_pos_of_pos h₁ _) (Real.rpow_pos_of_pos h₂ _)

theorem positive_coordinates_of_positive_utility {α β : ℝ} {x : Bundle}
    (ha : 0<α) (hb : 0<β) (hx : Nonnegative x) (hu : 0<cobb_utility α β x) :
    0<x.1 ∧ 0<x.2 := by
  obtain ⟨h₁,h₂⟩ := hx
  constructor
  · rcases h₁.eq_or_lt with h | h
    · unfold cobb_utility at hu
      rw [←h, Real.zero_rpow ha.ne', zero_mul] at hu
      exact (lt_irrefl _ hu).elim
    · exact h
  · rcases h₂.eq_or_lt with h | h
    · unfold cobb_utility at hu
      rw [←h, Real.zero_rpow hb.ne', mul_zero] at hu
      exact (lt_irrefl _ hu).elim
    · exact h

theorem free_first_good_no_demand {t α β : ℝ} (_ht : 0<t) (ha : 0<α) (hb : 0<β)
    (ω : Bundle) (hω₂ : 0<ω.2) :
    demand (cobb_utility α β) (0,t) (spend (0,t) ω) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxbest⟩
  have hy : (1,ω.2) ∈ budget (0,t) (spend (0,t) ω) := by
    simp [budget, Nonnegative, spend, hω₂.le]
  have hpos : 0 < cobb_utility α β x :=
    (cobb_utility_pos_of_pos (x := (1,ω.2)) (by norm_num : (0:ℝ)<1) hω₂).trans_le (hxbest (1,ω.2) hy)
  have ⟨h₁,h₂⟩ := positive_coordinates_of_positive_utility ha hb hx.1 hpos
  have hy' : (x.1+1,x.2) ∈ budget (0,t) (spend (0,t) ω) := by
    exact ⟨⟨by dsimp; linarith, h₂.le⟩, by simpa [spend] using hx.2⟩
  have himp : cobb_utility α β x < cobb_utility α β (x.1+1,x.2) :=
    mul_lt_mul_of_pos_right (Real.rpow_lt_rpow h₁.le (by linarith) ha)
      (Real.rpow_pos_of_pos h₂ β)
  exact (not_lt_of_ge (hxbest _ hy')) himp

theorem free_second_good_no_demand {t α β : ℝ} (_ht : 0<t) (ha : 0<α) (hb : 0<β)
    (ω : Bundle) (hω₁ : 0<ω.1) :
    demand (cobb_utility α β) (t,0) (spend (t,0) ω) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxbest⟩
  have hy : (ω.1,1) ∈ budget (t,0) (spend (t,0) ω) := by
    simp [budget, Nonnegative, spend, hω₁.le]
  have hpos : 0 < cobb_utility α β x :=
    (cobb_utility_pos_of_pos (x := (ω.1,1)) hω₁ (by norm_num : (0:ℝ)<1)).trans_le (hxbest (ω.1,1) hy)
  have ⟨h₁,h₂⟩ := positive_coordinates_of_positive_utility ha hb hx.1 hpos
  have hy' : (x.1,x.2+1) ∈ budget (t,0) (spend (t,0) ω) := by
    exact ⟨⟨h₁.le, by dsimp; linarith⟩, by simpa [spend] using hx.2⟩
  have himp : cobb_utility α β x < cobb_utility α β (x.1,x.2+1) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h₂.le (by linarith) hb)
      (Real.rpow_pos_of_pos h₁ α)
  exact (not_lt_of_ge (hxbest _ hy')) himp

noncomputable def consumption (q : ℝ) (ω : Bundle) (α : ℝ) : Bundle :=
  (α*(q*ω.1+ω.2)/q, (1-α)*(q*ω.1+ω.2))

def numerator (ωA ωB : Bundle) (αA αB : ℝ) : ℝ := αA*ωA.2+αB*ωB.2

def denominator (ωA ωB : Bundle) (αA αB : ℝ) : ℝ := (1-αA)*ωA.1+(1-αB)*ωB.1

noncomputable def equilibrium_ratio (ωA ωB : Bundle) (αA αB : ℝ) : ℝ :=
  numerator ωA ωB αA αB / denominator ωA ωB αA αB

def CobbEquilibrium (ωA ωB : Bundle) (αA αB : ℝ) (p xA xB : Bundle) : Prop :=
  ExchangeEquilibrium (cobb_utility αA (1-αA)) (cobb_utility αB (1-αB)) ωA ωB p xA xB

theorem ratio_pos (ωA ωB : Bundle) (αA αB : ℝ)
    (hA : Nonnegative ωA) (hB : Nonnegative ωB)
    (hW₁ : 0<ωA.1+ωB.1) (hW₂ : 0<ωA.2+ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1) :
    0 < numerator ωA ωB αA αB ∧ 0 < denominator ωA ωB αA αB ∧
      0 < equilibrium_ratio ωA ωB αA αB := by
  have hN : 0 < numerator ωA ωB αA αB := by
    unfold numerator
    by_cases h : 0<ωA.2
    · exact add_pos_of_pos_of_nonneg (mul_pos haA h) (mul_nonneg haB.le hB.2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg haA.le hA.2)
        (mul_pos haB (by linarith))
  have hD : 0 < denominator ωA ωB αA αB := by
    unfold denominator
    by_cases h : 0<ωA.1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hbA) h)
        (mul_nonneg (sub_nonneg.mpr hbB.le) hB.1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hbA.le) hA.1)
        (mul_pos (sub_pos.mpr hbB) (by linarith))
  exact ⟨hN,hD,div_pos hN hD⟩

theorem normalized_demand (q α : ℝ) (ω : Bundle) (hq : 0<q)
    (hω : Nonnegative ω) (ha : 0<α) (hb : α<1) :
    demand (cobb_utility α (1-α)) (q,1) (spend (q,1) ω) =
      {consumption q ω α} := by
  have hm : 0 ≤ spend (q,1) ω := by
    exact add_nonneg (mul_nonneg hq.le hω.1) (mul_nonneg zero_le_one hω.2)
  rw [(cobb_consumer_demand (q,1) (spend (q,1) ω) α (1-α) hq
    zero_lt_one hm ha (sub_pos.mpr hb)).1]
  congr 1
  simp [cobb_bundle, consumption, spend, show α+(1-α)=1 by ring]
  ring

theorem general_price_demand (p ω : Bundle) (α : ℝ) (hp₁ : 0<p.1) (hp₂ : 0<p.2)
    (hω : Nonnegative ω) (ha : 0<α) (hb : α<1) :
    demand (cobb_utility α (1-α)) p (spend p ω) =
      {consumption (p.1/p.2) ω α} := by
  have hp : scale_price p.2 (p.1/p.2,1) = p := by
    apply Prod.ext
    · change p.2*(p.1/p.2)=p.1
      field_simp
    · simp [scale_price]
  conv_lhs => rw [← hp, demand_price_scale _ _ hp₂]
  exact normalized_demand _ _ _ (div_pos hp₁ hp₂) hω ha hb

theorem consumption_budget (q α : ℝ) (ω : Bundle) (hq : 0<q)
    (hω : Nonnegative ω) (ha : 0<α) (hb : α<1) :
    Nonnegative (consumption q ω α) ∧
      spend (q,1) (consumption q ω α)=spend (q,1) ω := by
  have hm : 0≤q*ω.1+ω.2 := add_nonneg (mul_nonneg hq.le hω.1) hω.2
  refine ⟨⟨div_nonneg (mul_nonneg ha.le hm) hq.le,
    mul_nonneg (sub_nonneg.mpr hb.le) hm⟩, ?_⟩
  simp [spend, consumption]
  field_simp
  ring

theorem no_free_price_in_equilibrium (ωA ωB : Bundle) (αA αB : ℝ)
    (p xA xB : Bundle) (hW₁ : 0<ωA.1+ωB.1) (hW₂ : 0<ωA.2+ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1)
    (h : CobbEquilibrium ωA ωB αA αB p xA xB) :
    0<p.1 ∧ 0<p.2 := by
  rcases p with ⟨p₁,p₂⟩
  rcases h with ⟨⟨hp₁,hp₂⟩,hp,hωA,hωB,hclear,hA,hB⟩
  change 0≤p₁ at hp₁
  change 0≤p₂ at hp₂
  rcases hp₁.eq_or_lt with h₁|h₁
  · have h₂ : 0<p₂ := by
      rcases hp₂.eq_or_lt with h₂|h₂
      · exact (hp (Prod.ext h₁.symm h₂.symm)).elim
      · exact h₂
    subst p₁
    by_cases H : 0<ωA.2
    · rw [free_first_good_no_demand h₂ haA (sub_pos.mpr hbA) _ H] at hA
      exact hA.elim
    · have H' : 0<ωB.2 := by linarith
      rw [free_first_good_no_demand h₂ haB (sub_pos.mpr hbB) _ H'] at hB
      exact hB.elim
  · rcases hp₂.eq_or_lt with h₂|h₂
    · subst p₂
      by_cases H : 0<ωA.1
      · rw [free_second_good_no_demand h₁ haA (sub_pos.mpr hbA) _ H] at hA
        exact hA.elim
      · have H' : 0<ωB.1 := by linarith
        rw [free_second_good_no_demand h₁ haB (sub_pos.mpr hbB) _ H'] at hB
        exact hB.elim
    · exact ⟨h₁,h₂⟩

theorem excess_first_formula (q αA αB : ℝ) (ωA ωB : Bundle) (hq : 0<q) :
    (excess (consumption q ωA αA) (consumption q ωB αB) ωA ωB).1 =
      numerator ωA ωB αA αB/q-denominator ωA ωB αA αB := by
  simp [excess,consumption,numerator,denominator]
  field_simp
  ring

theorem normalized_clears_iff (q αA αB : ℝ) (ωA ωB : Bundle)
    (hq : 0<q) (hωA : Nonnegative ωA) (hωB : Nonnegative ωB)
    (hW₁ : 0<ωA.1+ωB.1) (hW₂ : 0<ωA.2+ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1) :
    Clears (consumption q ωA αA) (consumption q ωB αB) ωA ωB ↔
      q = equilibrium_ratio ωA ωB αA αB := by
  have ⟨hN,hD,hQ⟩ := ratio_pos _ _ _ _ hωA hωB hW₁ hW₂ haA hbA haB hbB
  have ⟨hXA,hsA⟩ := consumption_budget q αA ωA hq hωA haA hbA
  have ⟨hXB,hsB⟩ := consumption_budget q αB ωB hq hωB haB hbB
  have he := two_goods_clearing q hq _ _ ωA ωB hXA hXB hωA hωB hsA hsB
  let z := excess (consumption q ωA αA) (consumption q ωB αB) ωA ωB
  have h₀ : z.1 = 0 ↔ Clears (consumption q ωA αA) (consumption q ωB αB) ωA ωB := by
    constructor
    · intro h
      have h' : z.2 = 0 := he.2.mp h
      refine ⟨?_,?_⟩
      · exact sub_eq_zero.mp h
      · exact sub_eq_zero.mp h'
    · intro h
      exact sub_eq_zero.mpr h.1
  rw [← h₀]
  change (excess (consumption q ωA αA) (consumption q ωB αB) ωA ωB).1 = 0 ↔ _
  rw [excess_first_formula _ _ _ _ _ hq, sub_eq_zero]
  change numerator ωA ωB αA αB/q=denominator ωA ωB αA αB ↔
    q=numerator ωA ωB αA αB/denominator ωA ωB αA αB
  rw [div_eq_iff hq.ne', eq_div_iff hD.ne']
  constructor <;> intro h <;> linarith [mul_comm q (denominator ωA ωB αA αB)]

/-- Generalized exchange equilibrium with strictly positive aggregate endowments.
The equivalence quantifies over actual independently optimizing consumers and all
nonnegative nonzero price vectors, rather than assuming a candidate is an equilibrium. -/
theorem aggregate_equilibrium_iff (ωA ωB : Bundle) (αA αB : ℝ)
    (hωA : Nonnegative ωA) (hωB : Nonnegative ωB)
    (hW₁ : 0<ωA.1+ωB.1) (hW₂ : 0<ωA.2+ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1)
    (p xA xB : Bundle) :
    CobbEquilibrium ωA ωB αA αB p xA xB ↔
      (∃ t>0, p=scale_price t (equilibrium_ratio ωA ωB αA αB,1)) ∧
      xA=consumption (equilibrium_ratio ωA ωB αA αB) ωA αA ∧
      xB=consumption (equilibrium_ratio ωA ωB αA αB) ωB αB := by
  let q := equilibrium_ratio ωA ωB αA αB
  have ⟨hN,hD,hq⟩ := ratio_pos _ _ _ _ hωA hωB hW₁ hW₂ haA hbA haB hbB
  constructor
  · intro h
    obtain ⟨hp₁,hp₂⟩ := no_free_price_in_equilibrium _ _ _ _ _ _ _
      hW₁ hW₂ haA hbA haB hbB h
    rcases h with ⟨hp,hpn,hwA,hwB,hclear,hA,hB⟩
    rw [general_price_demand p ωA αA hp₁ hp₂ hωA haA hbA, Set.mem_singleton_iff] at hA
    rw [general_price_demand p ωB αB hp₁ hp₂ hωB haB hbB, Set.mem_singleton_iff] at hB
    have hratio : p.1/p.2=q := (normalized_clears_iff _ _ _ _ _
      (div_pos hp₁ hp₂) hωA hωB hW₁ hW₂ haA hbA haB hbB).mp (by simpa [hA,hB] using hclear)
    rw [hratio] at hA hB
    refine ⟨⟨p.2,hp₂,?_⟩, hA,hB⟩
    apply Prod.ext
    · change p.1=p.2*q
      rw [←hratio]
      field_simp
    · simp [scale_price]
  · rintro ⟨⟨t,ht,rfl⟩,rfl,rfl⟩
    have hp₁ : 0<(scale_price t (q,1)).1 := mul_pos ht hq
    have hp₂ : 0<(scale_price t (q,1)).2 := by simpa [scale_price] using ht
    have he : Clears (consumption q ωA αA) (consumption q ωB αB) ωA ωB :=
      (normalized_clears_iff q _ _ _ _ hq hωA hωB hW₁ hW₂ haA hbA haB hbB).mpr rfl
    have hA : consumption q ωA αA ∈ demand (cobb_utility αA (1-αA)) (q,1) (spend (q,1) ωA) := by
      rw [normalized_demand _ _ _ hq hωA haA hbA]; simp [q]
    have hB : consumption q ωB αB ∈ demand (cobb_utility αB (1-αB)) (q,1) (spend (q,1) ωB) := by
      rw [normalized_demand _ _ _ hq hωB haB hbB]; simp [q]
    refine ⟨⟨hp₁.le,hp₂.le⟩, ?_,hωA,hωB,he,?_,?_⟩
    · intro h
      have := congrArg Prod.fst h
      linarith
    · rw [demand_price_scale _ t ht]; exact hA
    · rw [demand_price_scale _ t ht]; exact hB


/-- All of the existence, price-ray and unique-allocation assertions from the
textbook, as literal formulas about the optimization-defined equilibrium. -/
def EquilibriumConclusion (ωA ωB : Bundle) (αA αB : ℝ) : Prop :=
  let q := equilibrium_ratio ωA ωB αA αB
  0<numerator ωA ωB αA αB ∧ 0<denominator ωA ωB αA αB ∧ 0<q ∧
  (∃ p xA xB, CobbEquilibrium ωA ωB αA αB p xA xB) ∧
  (∀ p xA xB, CobbEquilibrium ωA ωB αA αB p xA xB ↔
    (∃ t>0, p=scale_price t (q,1)) ∧
    xA=consumption q ωA αA ∧ xB=consumption q ωB αB)

theorem aggregate_equilibrium_conclusion (ωA ωB : Bundle) (αA αB : ℝ)
    (hωA : Nonnegative ωA) (hωB : Nonnegative ωB)
    (hW₁ : 0<ωA.1+ωB.1) (hW₂ : 0<ωA.2+ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1) :
    EquilibriumConclusion ωA ωB αA αB := by
  have ⟨hN,hD,hq⟩ := ratio_pos _ _ _ _ hωA hωB hW₁ hW₂ haA hbA haB hbB
  have he := aggregate_equilibrium_iff ωA ωB αA αB hωA hωB hW₁ hW₂ haA hbA haB hbB
  refine ⟨hN,hD,hq,?_ ,he⟩
  let q := equilibrium_ratio ωA ωB αA αB
  refine ⟨scale_price 1 (q,1), consumption q ωA αA, consumption q ωB αB, ?_⟩
  exact (he _ _ _).mpr ⟨⟨1,zero_lt_one,rfl⟩,rfl,rfl⟩

theorem excess_price_signs (ωA ωB : Bundle) (αA αB : ℝ)
    (hωA : Nonnegative ωA) (hωB : Nonnegative ωB)
    (hW₁ : 0<ωA.1+ωB.1) (hW₂ : 0<ωA.2+ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1)
    (q : ℝ) (hq : 0<q) :
    let z := excess (consumption q ωA αA) (consumption q ωB αB) ωA ωB
    let qstar := equilibrium_ratio ωA ωB αA αB
    (q<qstar → 0<z.1 ∧ z.2<0) ∧ (qstar<q → z.1<0 ∧ 0<z.2) := by
  intro z qstar
  have ⟨hN,hD,hqstar⟩ := ratio_pos _ _ _ _ hωA hωB hW₁ hW₂ haA hbA haB hbB
  have ⟨hXA,hsA⟩ := consumption_budget q αA ωA hq hωA haA hbA
  have ⟨hXB,hsB⟩ := consumption_budget q αB ωB hq hωB haB hbB
  have he : q*z.1+z.2=0 := (two_goods_clearing q hq _ _ _ _ hXA hXB hωA hωB hsA hsB).1
  have hz := excess_first_formula q αA αB ωA ωB hq
  change z.1 = _ at hz
  constructor
  · intro h
    have hp : q*denominator ωA ωB αA αB < numerator ωA ωB αA αB :=
      (lt_div_iff₀ hD).mp h
    have hd : denominator ωA ωB αA αB < numerator ωA ωB αA αB/q :=
      (lt_div_iff₀ hq).mpr (by simpa [mul_comm] using hp)
    have h₁ : 0<z.1 := by linarith
    have h₂ := mul_pos hq h₁
    exact ⟨h₁,by linarith⟩
  · intro h
    have hp : numerator ωA ωB αA αB < q*denominator ωA ωB αA αB :=
      (div_lt_iff₀ hD).mp h
    have hd : numerator ωA ωB αA αB/q < denominator ωA ωB αA αB :=
      (div_lt_iff₀ hq).mpr (by simpa [mul_comm] using hp)
    have h₁ : z.1<0 := by linarith
    have h₂ := mul_neg_of_pos_of_neg hq h₁
    exact ⟨h₁,by linarith⟩

/-- Math Workspace anchor: h-865f9c6c435ab577 严格正禀赋的均衡比价及唯一配置。 -/
theorem positive_endowment_equilibrium (ωA ωB : Bundle) (αA αB : ℝ)
    (hA₁ : 0<ωA.1) (hA₂ : 0<ωA.2) (hB₁ : 0<ωB.1) (hB₂ : 0<ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1) :
    EquilibriumConclusion ωA ωB αA αB ∧
    ∀ q>0, let z := excess (consumption q ωA αA) (consumption q ωB αB) ωA ωB
      let qstar := equilibrium_ratio ωA ωB αA αB
      (q<qstar → 0<z.1 ∧ z.2<0) ∧ (qstar<q → z.1<0 ∧ 0<z.2) := by
  have hωA : Nonnegative ωA := ⟨hA₁.le,hA₂.le⟩
  have hωB : Nonnegative ωB := ⟨hB₁.le,hB₂.le⟩
  have hW₁ := add_pos hA₁ hB₁
  have hW₂ := add_pos hA₂ hB₂
  exact ⟨aggregate_equilibrium_conclusion _ _ _ _ hωA hωB hW₁ hW₂ haA hbA haB hbB,
    excess_price_signs _ _ _ _ hωA hωB hW₁ hW₂ haA hbA haB hbB⟩

/-- Math Workspace anchor: h-0d4235c311a4a0c6 非负个人禀赋与正总禀赋的均衡，含零收入与零价边界。 -/
theorem nonnegative_endowment_equilibrium_exercise (ωA ωB : Bundle) (αA αB : ℝ)
    (hωA : Nonnegative ωA) (hωB : Nonnegative ωB)
    (hW₁ : 0<ωA.1+ωB.1) (hW₂ : 0<ωA.2+ωB.2)
    (haA : 0<αA) (hbA : αA<1) (haB : 0<αB) (hbB : αB<1) :
    EquilibriumConclusion ωA ωB αA αB ∧
    (∀ (p : Bundle), 0<p.1 → 0<p.2 →
      (spend p ωA=0 → demand (cobb_utility αA (1-αA)) p (spend p ωA) = {(0,0)}) ∧
      (spend p ωB=0 → demand (cobb_utility αB (1-αB)) p (spend p ωB) = {(0,0)})) ∧
    (∀ p xA xB, CobbEquilibrium ωA ωB αA αB p xA xB → 0<p.1 ∧ 0<p.2) := by
  refine ⟨aggregate_equilibrium_conclusion _ _ _ _ hωA hωB hW₁ hW₂ haA hbA haB hbB,?_,?_⟩
  · intro p hp₁ hp₂
    exact ⟨fun h => by rw [h]; exact demand_zero _ _ hp₁ hp₂,
      fun h => by rw [h]; exact demand_zero _ _ hp₁ hp₂⟩
  · intro p xA xB h
    exact no_free_price_in_equilibrium _ _ _ _ _ _ _ hW₁ hW₂ haA hbA haB hbB h


theorem zero_income_free_first_budget (t : ℝ) (ht : 0<t) :
    budget (0,t) 0 = {x : Bundle | 0≤x.1 ∧ x.2=0} := by
  ext x
  constructor
  · rintro ⟨⟨hx₁,hx₂⟩,he⟩
    change (0:ℝ)*x.1+t*x.2≤0 at he
    have h₀ : t*x.2=0 := le_antisymm (by simpa using he) (mul_nonneg ht.le hx₂)
    exact ⟨hx₁,(mul_eq_zero.mp h₀).resolve_left ht.ne'⟩
  · rintro ⟨hx₁,hx₂⟩
    exact ⟨⟨hx₁,by rw [hx₂]⟩, by simp [spend,hx₂]⟩

theorem zero_income_free_first_demand (t α β : ℝ) (ht : 0<t) (hb : 0<β) :
    demand (cobb_utility α β) (0,t) 0 = {x : Bundle | 0≤x.1 ∧ x.2=0} := by
  ext x
  constructor
  · intro hx
    exact (zero_income_free_first_budget t ht) ▸ hx.1
  · intro hx
    have hxB : x ∈ budget (0,t) 0 := (zero_income_free_first_budget t ht).symm ▸ hx
    refine ⟨hxB,fun y hy => ?_⟩
    have hy' : 0≤y.1 ∧ y.2=0 := by
      change y ∈ {x : Bundle | 0≤x.1 ∧ x.2=0}
      rw [← zero_income_free_first_budget t ht]
      exact hy
    change 0≤x.1 ∧ x.2=0 at hx
    simp [cobb_utility,hx.2,hy'.2,Real.zero_rpow hb.ne']

theorem no_second_endowment_unbounded (t : ℝ) :
    ∀ C : ℝ, ∃ x ∈ budget (t,0) (spend (t,0) (1,0)),
      C < cobb_utility (1/2) (1/2) x := by
  intro C
  use (1,(|C|+1)^2)
  refine ⟨?_,?_⟩
  · exact ⟨⟨by norm_num, by exact sq_nonneg _⟩,
      by simp [spend]⟩
  · change C < (1:ℝ)^(1/2:ℝ) * ((|C|+1)^2)^(1/2:ℝ)
    rw [Real.one_rpow,one_mul,←Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]
    linarith [le_abs_self C]

/-- Math Workspace anchor: h-ad9701c61ac1f35d 没有第二种物品禀赋时全部均衡的精确刻画。 -/
theorem no_second_endowment_counterexample (p xA xB : Bundle) :
    CobbEquilibrium (1,0) (1,0) (1/2) (1/2) p xA xB ↔
      (∃ t>0, p=(0,t)) ∧ ∃ s : ℝ, 0≤s ∧ s≤2 ∧ xA=(s,0) ∧ xB=(2-s,0) := by
  rcases p with ⟨p₁,p₂⟩
  constructor
  · rintro ⟨⟨hp₁,hp₂⟩,hp,hA,hB,hclear,hdA,hdB⟩
    change 0≤p₁ at hp₁
    change 0≤p₂ at hp₂
    rcases hp₁.eq_or_lt with h₁|h₁
    · subst p₁
      have h₂ : 0<p₂ := by
        rcases hp₂.eq_or_lt with h|h
        · exact (hp (Prod.ext rfl h.symm)).elim
        · exact h
      have hz : spend (0,p₂) (1,0)=0 := by simp [spend]
      rw [hz,zero_income_free_first_demand _ _ _ h₂ (by norm_num)] at hdA hdB
      change 0≤xA.1 ∧ xA.2=0 at hdA
      change 0≤xB.1 ∧ xB.2=0 at hdB
      have hclear₁ : xA.1+xB.1=2 := by
        have hc := hclear.1
        norm_num at hc
        exact hc
      refine ⟨⟨p₂,h₂,rfl⟩,xA.1,hdA.1,by linarith [hdB.1],
        Prod.ext rfl hdA.2,Prod.ext (by dsimp; linarith) hdB.2⟩
    · rcases hp₂.eq_or_lt with h₂|h₂
      · subst p₂
        rw [free_second_good_no_demand h₁ (by norm_num) (by norm_num)
          (1,0) (by norm_num)] at hdA
        exact hdA.elim
      · have h₁' : (1:ℝ)/2<1 := by norm_num
        rw [general_price_demand _ (1,0) (1/2) h₁ h₂ (by norm_num [Nonnegative])
          (by norm_num) h₁',Set.mem_singleton_iff] at hdA hdB
        have hpos : 0<(consumption (p₁/p₂) (1,0) (1/2)).2 := by
          have hq := div_pos h₁ h₂
          simp [consumption]
          positivity
        have hc := hclear.2
        rw [hdA,hdB] at hc
        norm_num at hc
        linarith
  · rintro ⟨⟨t,ht,hp⟩,s,hs₀,hs₂,rfl,rfl⟩
    have hp₁ : p₁=0 := congrArg Prod.fst hp
    have hp₂ : p₂=t := congrArg Prod.snd hp
    subst p₁; subst p₂
    have hz : spend (0,t) (1,0)=0 := by simp [spend]
    refine ⟨⟨le_rfl,ht.le⟩, ?_, by norm_num [Nonnegative], by norm_num [Nonnegative],
       ?_,?_,?_⟩
    · intro h
      have := congrArg Prod.snd h
      exact ht.ne' this
    · norm_num [Clears]
    · rw [hz,zero_income_free_first_demand _ _ _ ht (by norm_num)]
      exact ⟨hs₀,rfl⟩
    · rw [hz,zero_income_free_first_demand _ _ _ ht (by norm_num)]
      exact ⟨sub_nonneg.mpr hs₂,rfl⟩

/-- Math Workspace anchor: h-824276e8eb5348a1 数值均衡、预算等式与价格缩放。 -/
theorem numerical_exchange_exercise :
    numerator (3,6) (8,2) (1/3) (1/2)=3 ∧ denominator (3,6) (8,2) (1/3) (1/2)=6 ∧
    equilibrium_ratio (3,6) (8,2) (1/3) (1/2) = 1/2 ∧
    (∀ p xA xB, CobbEquilibrium (3,6) (8,2) (1/3) (1/2) p xA xB ↔
      (∃ t>0,p=scale_price t (1/2,1)) ∧ xA=(5,5) ∧ xB=(6,3)) ∧
    spend (1/2,1) (3,6)=15/2 ∧ spend (1/2,1) (8,2)=6 ∧
    spend (1/2,1) (5,5)=15/2 ∧ spend (1/2,1) (6,3)=6 ∧
    (5:ℝ)+6=11 ∧ (5:ℝ)+3=8 ∧ Clears (5,5) (6,3) (3,6) (8,2) ∧
    spend (1,2) (3,6)=15 ∧ spend (1,2) (8,2)=12 ∧
    budget (1,2) (spend (1,2) (3,6)) = {x | Nonnegative x ∧ x.1+2*x.2≤15} ∧
    budget (1,2) (spend (1,2) (8,2)) = {x | Nonnegative x ∧ x.1+2*x.2≤12} ∧
    budget (1,2) (spend (1,2) (3,6))=budget (1/2,1) (spend (1/2,1) (3,6)) ∧
    budget (1,2) (spend (1,2) (8,2))=budget (1/2,1) (spend (1/2,1) (8,2)) ∧
    demand (cobb_utility (1/3) (1-1/3)) (1,2) 15={(5,5)} ∧
    demand (cobb_utility (1/2) (1-1/2)) (1,2) 12={(6,3)} := by
  have hq : equilibrium_ratio (3,6) (8,2) (1/3) (1/2)=1/2 := by
    norm_num [equilibrium_ratio,numerator,denominator]
  have hA : consumption (1/2) (3,6) (1/3)=(5,5) := by norm_num [consumption]
  have hB : consumption (1/2) (8,2) (1/2)=(6,3) := by norm_num [consumption]
  have hgen := (positive_endowment_equilibrium (3,6) (8,2) (1/3) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  have hiff : ∀ p xA xB, CobbEquilibrium (3,6) (8,2) (1/3) (1/2) p xA xB ↔
      (∃ t>0,p=scale_price t (1/2,1)) ∧ xA=(5,5) ∧ xB=(6,3) := by
    intro p xA xB
    have h := hgen.2.2.2.2 p xA xB
    change CobbEquilibrium (3,6) (8,2) (1/3) (1/2) p xA xB ↔
      (∃ t>0,p=scale_price t (equilibrium_ratio (3,6) (8,2) (1/3) (1/2),1)) ∧
      xA=consumption (equilibrium_ratio (3,6) (8,2) (1/3) (1/2)) (3,6) (1/3) ∧
      xB=consumption (equilibrium_ratio (3,6) (8,2) (1/3) (1/2)) (8,2) (1/2) at h
    rw [hq,hA,hB] at h
    exact h
  have hp : scale_price 2 (1/2,1)=(1,2) := by norm_num [scale_price]
  have hsA := budget_price_scale 2 (by norm_num) (1/2,1) (3,6)
  have hsB := budget_price_scale 2 (by norm_num) (1/2,1) (8,2)
  rw [hp] at hsA hsB
  have hdA := general_price_demand (1,2) (3,6) (1/3) (by norm_num) (by norm_num)
    (by norm_num [Nonnegative]) (by norm_num) (by norm_num)
  have hdB := general_price_demand (1,2) (8,2) (1/2) (by norm_num) (by norm_num)
    (by norm_num [Nonnegative]) (by norm_num) (by norm_num)
  refine ⟨by norm_num [numerator],by norm_num [denominator],hq,hiff,by norm_num [spend],by norm_num [spend],by norm_num [spend],
    by norm_num [spend],by norm_num,by norm_num, by norm_num [Clears],
    by norm_num [spend],by norm_num [spend],by ext x; norm_num [budget,spend],
    by ext x; norm_num [budget,spend], hsA,hsB,?_,?_⟩
  · change demand (cobb_utility (1/3) (1-1/3)) (1,2) (spend (1,2) (3,6)) =
      {consumption (1/2) (3,6) (1/3)} at hdA
    rw [hA,show spend (1,2) (3,6)=15 by norm_num [spend]] at hdA
    exact hdA
  · change demand (cobb_utility (1/2) (1-1/2)) (1,2) (spend (1,2) (8,2)) =
      {consumption (1/2) (8,2) (1/2)} at hdB
    rw [hB, show spend (1,2) (8,2)=12 by norm_num [spend]] at hdB
    exact hdB


/-- Math Workspace anchor: h-6e702c477f32b39a 预算可行与市场均衡不同；松预算的实际反例。 -/
theorem affordable_does_not_imply_equilibrium_exercise :
    let u := cobb_utility (1/2) (1/2)
    spend (1,1) (3,1)=4 ∧ spend (1,1) (1,3)=4 ∧
    (3,1) ∈ budget (1,1) 4 ∧ (1,3) ∈ budget (1,1) 4 ∧
    Clears (3,1) (1,3) (3,1) (1,3) ∧
    u (3,1)=Real.sqrt 3 ∧ u (1,3)=Real.sqrt 3 ∧ u (2,2)=2 ∧ Real.sqrt 3<2 ∧
    ¬ CobbEquilibrium (3,1) (1,3) (1/2) (1/2) (1,1) (3,1) (1,3) ∧
    demand u (1,1) 4={(2,2)} ∧
    (∀ xA xB, CobbEquilibrium (3,1) (1,3) (1/2) (1/2) (1,1) xA xB ↔
      xA=(2,2) ∧ xB=(2,2)) ∧
    (2,1) ∈ budget (1,1) 4 ∧ spend (1,1) (2,1)=3 ∧ 3<(4:ℝ) ∧
    (excess (2,1) (2,1) (3,1) (1,3)).1=0 ∧
    (excess (2,1) (2,1) (3,1) (1,3)).2<0 := by
  intro u
  have ha : (1:ℝ)-1/2=1/2 := by norm_num
  have hDA := general_price_demand (1,1) (3,1) (1/2) (by norm_num)
    (by norm_num) (by norm_num [Nonnegative]) (by norm_num) (by norm_num)
  have hd : demand u (1,1) 4={(2,2)} := by
    rw [ha, show spend (1,1) (3,1)=4 by norm_num [spend]] at hDA
    norm_num [consumption,spend] at hDA
    exact hDA
  have hiff : ∀ xA xB, CobbEquilibrium (3,1) (1,3) (1/2) (1/2) (1,1) xA xB ↔
      xA=(2,2) ∧ xB=(2,2) := by
    intro xA xB
    constructor
    · rintro ⟨_,_,_,_,_,hA,hB⟩
      rw [ha,show spend (1,1) (3,1)=4 by norm_num [spend],hd,Set.mem_singleton_iff] at hA
      rw [ha,show spend (1,1) (1,3)=4 by norm_num [spend],hd,Set.mem_singleton_iff] at hB
      exact ⟨hA,hB⟩
    · rintro ⟨rfl,rfl⟩
      refine ⟨by norm_num [Nonnegative], by norm_num, by norm_num [Nonnegative],
        by norm_num [Nonnegative], by norm_num [Clears], ?_, ?_⟩
      · rw [ha,show spend (1,1) (3,1)=4 by norm_num [spend],hd]; simp
      · rw [ha,show spend (1,1) (1,3)=4 by norm_num [spend],hd]; simp
  have hn : ¬ CobbEquilibrium (3,1) (1,3) (1/2) (1/2) (1,1) (3,1) (1,3) := by
    intro h
    have := congrArg Prod.fst ((hiff _ _).mp h).1
    norm_num at this
  have hU₁ : u (3,1)=Real.sqrt 3 := by
    change (3:ℝ)^(1/2:ℝ)*(1:ℝ)^(1/2:ℝ)=Real.sqrt 3
    rw [Real.one_rpow,mul_one,←Real.sqrt_eq_rpow]
  have hU₂ : u (1,3)=Real.sqrt 3 := by
    change (1:ℝ)^(1/2:ℝ)*(3:ℝ)^(1/2:ℝ)=Real.sqrt 3
    rw [Real.one_rpow,one_mul,←Real.sqrt_eq_rpow]
  have hU₃ : u (2,2)=2 := by
    change (2:ℝ)^(1/2:ℝ)*(2:ℝ)^(1/2:ℝ)=2
    rw [←Real.sqrt_eq_rpow, Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  have hs : Real.sqrt 3<2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  exact ⟨by norm_num [spend],by norm_num [spend],by norm_num [budget,Nonnegative,spend],
    by norm_num [budget,Nonnegative,spend],by norm_num [Clears],hU₁,hU₂,hU₃,hs,hn,hd,hiff,
    by norm_num [budget,Nonnegative,spend],by norm_num [spend], by norm_num,
    by norm_num [excess],by norm_num [excess]⟩

end MathLibrary.MathematicalEconomics
