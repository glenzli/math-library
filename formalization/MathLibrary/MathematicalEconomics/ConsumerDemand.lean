import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace MathLibrary.MathematicalEconomics

abbrev Bundle := ℝ × ℝ

def Nonnegative (x : Bundle) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

def spend (p x : Bundle) : ℝ := p.1 * x.1 + p.2 * x.2

def budget (p : Bundle) (m : ℝ) : Set Bundle :=
  {x | Nonnegative x ∧ spend p x ≤ m}

def budget_line (p : Bundle) (m : ℝ) : Set Bundle :=
  {x | Nonnegative x ∧ spend p x = m}

def demand (u : Bundle → ℝ) (p : Bundle) (m : ℝ) : Set Bundle :=
  {x | x ∈ budget p m ∧ ∀ y ∈ budget p m, u y ≤ u x}

def IsCorner (x : Bundle) : Prop := x.1 = 0 ∨ x.2 = 0

def linear_utility (a b : ℝ) (x : Bundle) : ℝ := a * x.1 + b * x.2

noncomputable def cobb_utility (α β : ℝ) (x : Bundle) : ℝ := x.1 ^ α * x.2 ^ β

noncomputable def cobb_bundle (p : Bundle) (m α β : ℝ) : Bundle :=
  (α / (α + β) * (m / p.1), β / (α + β) * (m / p.2))

theorem budget_zero (p : Bundle) (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) :
    budget p 0 = {(0, 0)} := by
  ext x
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, hx⟩
    change p.1 * x.1 + p.2 * x.2 ≤ 0 at hx
    have h₁ := mul_nonneg hp₁.le hx₁
    have h₂ := mul_nonneg hp₂.le hx₂
    have h₁' : p.1 * x.1 = 0 := by linarith
    have h₂' : p.2 * x.2 = 0 := by linarith
    exact Set.mem_singleton_iff.mpr
      (Prod.ext ((mul_eq_zero.mp h₁').resolve_left hp₁.ne')
        ((mul_eq_zero.mp h₂').resolve_left hp₂.ne'))
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    simp [budget, spend, Nonnegative]

theorem demand_zero (u : Bundle → ℝ) (p : Bundle) (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) :
    demand u p 0 = {(0, 0)} := by
  ext x
  simp [demand, budget_zero p hp₁ hp₂]
  intro h
  rw [h]

theorem demand_eq_at_bound {u : Bundle → ℝ} {p : Bundle} {m V : ℝ}
    (hupper : ∀ x ∈ budget p m, u x ≤ V)
    (hattain : ∃ x ∈ budget p m, u x = V) :
    demand u p m = {x ∈ budget p m | u x = V} := by
  obtain ⟨z, hz, hzu⟩ := hattain
  ext x
  constructor
  · rintro ⟨hx, hdom⟩
    exact ⟨hx, le_antisymm (hupper _ hx) (hzu ▸ hdom _ hz)⟩
  · rintro ⟨hx, hxu⟩
    exact ⟨hx, fun y hy => hxu ▸ hupper y hy⟩

/-- Math Workspace anchor: h-cea46a4d60a4524a 线性效用需求及其最大值。 -/
theorem linear_consumer_demand (p : Bundle) (m a b : ℝ)
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let r₁ := a / p.1
    let r₂ := b / p.2
    let R := max r₁ r₂
    (∀ x ∈ budget p m, linear_utility a b x ≤ R * m) ∧
    (∃ x ∈ budget p m, linear_utility a b x = R * m) ∧
    (m = 0 → demand (linear_utility a b) p m = {(0, 0)}) ∧
    (0 < m →
      (r₂ < r₁ → demand (linear_utility a b) p m = {(m / p.1, 0)}) ∧
      (r₁ < r₂ → demand (linear_utility a b) p m = {(0, m / p.2)}) ∧
      (r₁ = r₂ → 0 < r₁ → demand (linear_utility a b) p m = budget_line p m) ∧
      (r₁ = 0 → r₂ = 0 → demand (linear_utility a b) p m = budget p m)) := by
  intro r₁ r₂ R
  have hr₁ : r₁ * p.1 = a := div_mul_cancel₀ a hp₁.ne'
  have hr₂ : r₂ * p.2 = b := div_mul_cancel₀ b hp₂.ne'
  have hr₁0 : 0 ≤ r₁ := div_nonneg ha hp₁.le
  have hr₂0 : 0 ≤ r₂ := div_nonneg hb hp₂.le
  have hR₁ : r₁ ≤ R := le_max_left _ _
  have hR₂ : r₂ ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := hr₁0.trans hR₁
  have hp₁m : p.1 * (m / p.1) = m := by field_simp
  have hp₂m : p.2 * (m / p.2) = m := by field_simp
  have gap (x : Bundle) : R*m - linear_utility a b x =
      R*(m-spend p x) + (R-r₁)*(p.1*x.1) + (R-r₂)*(p.2*x.2) := by
    unfold linear_utility spend
    rw [← hr₁, ← hr₂]
    ring
  have upper (x : Bundle) (hx : x ∈ budget p m) : linear_utility a b x ≤ R*m := by
    obtain ⟨⟨hx₁, hx₂⟩, he⟩ := hx
    have h₁ := mul_nonneg hR0 (sub_nonneg.mpr he)
    have h₂ := mul_nonneg (sub_nonneg.mpr hR₁) (mul_nonneg hp₁.le hx₁)
    have h₃ := mul_nonneg (sub_nonneg.mpr hR₂) (mul_nonneg hp₂.le hx₂)
    linarith [gap x]
  have attain : ∃ x ∈ budget p m, linear_utility a b x = R*m := by
    by_cases h : r₂ ≤ r₁
    · use (m/p.1, 0)
      constructor
      · simp [budget, Nonnegative, spend, hp₁m, div_nonneg hm hp₁.le]
      · change a*(m/p.1)+b*0 = max r₁ r₂*m
        rw [max_eq_left h, ← hr₁, mul_assoc, hp₁m, mul_zero, add_zero]
    · use (0, m/p.2)
      constructor
      · simp [budget, Nonnegative, spend, hp₂m, div_nonneg hm hp₂.le]
      · change a*0+b*(m/p.2) = max r₁ r₂*m
        rw [max_eq_right (not_le.mp h).le, ← hr₂, mul_assoc, hp₂m, mul_zero, zero_add]
  refine ⟨upper, attain, fun h => by subst m; exact demand_zero _ p hp₁ hp₂, fun hm' => ?_⟩
  have hD := demand_eq_at_bound upper attain
  have optimal_gaps (x : Bundle) (hx : x ∈ budget p m)
      (hU : linear_utility a b x = R*m) :
      R*(m-spend p x) = 0 ∧ (R-r₁)*(p.1*x.1) = 0 ∧ (R-r₂)*(p.2*x.2) = 0 := by
    obtain ⟨⟨hx₁, hx₂⟩, he⟩ := hx
    have h₁ := mul_nonneg hR0 (sub_nonneg.mpr he)
    have h₂ := mul_nonneg (sub_nonneg.mpr hR₁) (mul_nonneg hp₁.le hx₁)
    have h₃ := mul_nonneg (sub_nonneg.mpr hR₂) (mul_nonneg hp₂.le hx₂)
    have h := gap x
    rw [hU, sub_self] at h
    exact ⟨by linarith, by linarith, by linarith⟩
  have spend_full {x : Bundle} (Rpos : 0 < R) (he : R*(m-spend p x) = 0) :
      spend p x = m := by
    have h := (mul_eq_zero.mp he).resolve_left Rpos.ne'
    linarith
  rw [hD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hR : R = r₁ := max_eq_left h.le
    have Rpos : 0 < R := hR ▸ (hr₂0.trans_lt h)
    ext x
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨h₁, _, h₃⟩ := optimal_gaps x hx he
      have hx₂ := (mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left
        (sub_ne_zero.mpr (hR ▸ h.ne')))).resolve_left hp₂.ne'
      have hv := spend_full Rpos h₁
      have hx₁ : x.1 = m / p.1 := by
        rw [eq_div_iff hp₁.ne']
        simpa [spend, hx₂, mul_comm] using hv
      exact Set.mem_singleton_iff.mpr (Prod.ext hx₁ hx₂)
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      refine ⟨by simp [budget, Nonnegative, spend, hp₁m, div_nonneg hm hp₁.le], ?_⟩
      change a*(m/p.1)+b*0=R*m
      rw [hR, ← hr₁, mul_assoc, hp₁m, mul_zero, add_zero]
  · intro h
    have hR : R = r₂ := max_eq_right h.le
    have Rpos : 0 < R := hR ▸ (hr₁0.trans_lt h)
    ext x
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨h₁, h₂, _⟩ := optimal_gaps x hx he
      have hx₁ := (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left
        (sub_ne_zero.mpr (hR ▸ h.ne')))).resolve_left hp₁.ne'
      have hv := spend_full Rpos h₁
      have hx₂ : x.2 = m / p.2 := by
        rw [eq_div_iff hp₂.ne']
        simpa [spend, hx₁, mul_comm] using hv
      exact Set.mem_singleton_iff.mpr (Prod.ext hx₁ hx₂)
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      refine ⟨by simp [budget, Nonnegative, spend, hp₂m, div_nonneg hm hp₂.le], ?_⟩
      change a*0+b*(m/p.2)=R*m
      rw [hR, ← hr₂, mul_assoc, hp₂m, mul_zero, zero_add]
  · intro he hr
    have hR : R = r₁ := max_eq_left he.ge
    have hR' : R = r₂ := hR.trans he
    have Rpos : 0 < R := hR ▸ hr
    ext x
    constructor
    · rintro ⟨hx, hu⟩
      exact ⟨hx.1, spend_full Rpos (optimal_gaps x hx hu).1⟩
    · rintro ⟨hx, hv⟩
      have h := gap x
      rw [hv, sub_self, mul_zero, show R-r₁=0 by linarith,
        show R-r₂=0 by linarith] at h
      exact ⟨⟨hx, hv.le⟩, by linarith⟩
  · intro h₁ h₂
    have hR : R = 0 := by change max r₁ r₂ = 0; simp [h₁, h₂]
    have ha' : a = 0 := by simpa [h₁] using hr₁.symm
    have hb' : b = 0 := by simpa [h₂] using hr₂.symm
    ext x
    simp [linear_utility, ha', hb', hR]

theorem cobb_bundle_pos {p : Bundle} {m α β : ℝ}
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) (hm : 0 < m) (ha : 0 < α) (hb : 0 < β) :
    0 < (cobb_bundle p m α β).1 ∧ 0 < (cobb_bundle p m α β).2 := by
  unfold cobb_bundle
  exact ⟨mul_pos (div_pos ha (add_pos ha hb)) (div_pos hm hp₁),
    mul_pos (div_pos hb (add_pos ha hb)) (div_pos hm hp₂)⟩

theorem cobb_bundle_cost {p : Bundle} {m α β : ℝ}
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) (ha : 0 < α) (hb : 0 < β) :
    p.1 * (cobb_bundle p m α β).1 = α/(α+β)*m ∧
    p.2 * (cobb_bundle p m α β).2 = β/(α+β)*m ∧
    spend p (cobb_bundle p m α β) = m := by
  unfold spend cobb_bundle
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hp₁.ne', hp₂.ne', (add_pos ha hb).ne']; try ring)

/-- Math Workspace anchor: h-d142f79502f5c2dd 正指数 Cobb–Douglas 需求。 -/
theorem cobb_consumer_demand (p : Bundle) (m α β : ℝ)
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) (hm : 0 ≤ m)
    (ha : 0 < α) (hb : 0 < β) :
    demand (cobb_utility α β) p m = {cobb_bundle p m α β} ∧
    (m = 0 → demand (cobb_utility α β) p m = {(0,0)}) ∧
    (0 < m → 0 < (cobb_bundle p m α β).1 ∧ 0 < (cobb_bundle p m α β).2 ∧
      spend p (cobb_bundle p m α β) = m ∧
      (p.1*(cobb_bundle p m α β).1)/m = α/(α+β) ∧
      (p.2*(cobb_bundle p m α β).2)/m = β/(α+β)) := by
  let z := cobb_bundle p m α β
  obtain ⟨hc₁, hc₂, hc⟩ := cobb_bundle_cost hp₁ hp₂ ha hb (m := m)
  refine ⟨?_, fun h => by subst m; exact demand_zero _ p hp₁ hp₂, ?_⟩
  · rcases hm.eq_or_lt with hzero | hm
    · subst m
      simp [cobb_bundle, demand_zero _ p hp₁ hp₂]
    have ⟨hz₁, hz₂⟩ := cobb_bundle_pos hp₁ hp₂ hm ha hb
    have hz : z ∈ budget p m := ⟨⟨hz₁.le, hz₂.le⟩, hc.le⟩
    have hzu : 0 < cobb_utility α β z :=
      mul_pos (Real.rpow_pos_of_pos hz₁ α) (Real.rpow_pos_of_pos hz₂ β)
    have strict {x : Bundle} (hx : x ∈ budget p m) (hne : x ≠ z) :
        cobb_utility α β x < cobb_utility α β z := by
      obtain ⟨⟨hx₁, hx₂⟩, hxb⟩ := hx
      rcases hx₁.eq_or_lt with H₁ | hx₁
      · unfold cobb_utility
        rw [← H₁, Real.zero_rpow ha.ne', zero_mul]
        exact hzu
      rcases hx₂.eq_or_lt with H₂ | hx₂
      · unfold cobb_utility
        rw [← H₂, Real.zero_rpow hb.ne', mul_zero]
        exact hzu
      let u := x.1/z.1
      let v := x.2/z.2
      have hu : 0 < u := div_pos hx₁ hz₁
      have hv : 0 < v := div_pos hx₂ hz₂
      have hu' : u * z.1 = x.1 := div_mul_cancel₀ x.1 hz₁.ne'
      have hv' : v * z.2 = x.2 := div_mul_cancel₀ x.2 hz₂.ne'
      change p.1*z.1 = α/(α+β)*m at hc₁
      change p.2*z.2 = β/(α+β)*m at hc₂
      have hc₁' : p.1*z.1*(α+β) = α*m := by
        calc
          p.1*z.1*(α+β) = α/(α+β)*m*(α+β) := by rw [hc₁]
          _ = α*m := by field_simp [(add_pos ha hb).ne']
      have hc₂' : p.2*z.2*(α+β) = β*m := by
        calc
          p.2*z.2*(α+β) = β/(α+β)*m*(α+β) := by rw [hc₂]
          _ = β*m := by field_simp [(add_pos ha hb).ne']
      have hb₀ : (α+β)*(spend p x-m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (add_pos ha hb).le (sub_nonpos.mpr hxb)
      have hb₁ : m * (α*(u-1)+β*(v-1)) = (α+β)*(spend p x-m) := by
        unfold spend
        rw [← hu', ← hv']
        linear_combination -u*hc₁' - v*hc₂'
      have hb₂ : α*(u-1)+β*(v-1) ≤ 0 := by
        by_contra! h
        have := mul_pos hm h
        linarith
      have htan₁ := Real.log_le_sub_one_of_pos hu
      have htan₂ := Real.log_le_sub_one_of_pos hv
      have hstrict : α*Real.log u + β*Real.log v < 0 := by
        by_cases h₁ : u = 1
        · have h₂ : v ≠ 1 := by
            intro h₂
            exact hne (Prod.ext (by simpa [h₁] using hu'.symm)
              (by simpa [h₂] using hv'.symm))
          have g₁ := mul_le_mul_of_nonneg_left htan₁ ha.le
          have g₂ := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hv h₂) hb
          linarith
        · have g₁ := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hu h₁) ha
          have g₂ := mul_le_mul_of_nonneg_left htan₂ hb.le
          linarith
      have hl1 : Real.log u = Real.log x.1 - Real.log z.1 :=
        Real.log_div hx₁.ne' hz₁.ne'
      have hl2 : Real.log v = Real.log x.2 - Real.log z.2 :=
        Real.log_div hx₂.ne' hz₂.ne'
      have hxu : 0 < cobb_utility α β x :=
        mul_pos (Real.rpow_pos_of_pos hx₁ α) (Real.rpow_pos_of_pos hx₂ β)
      apply (Real.log_lt_log_iff hxu hzu).mp
      unfold cobb_utility
      rw [Real.log_mul (Real.rpow_pos_of_pos hx₁ α).ne' (Real.rpow_pos_of_pos hx₂ β).ne',
        Real.log_mul (Real.rpow_pos_of_pos hz₁ α).ne' (Real.rpow_pos_of_pos hz₂ β).ne',
        Real.log_rpow hx₁, Real.log_rpow hx₂, Real.log_rpow hz₁, Real.log_rpow hz₂]
      rw [hl1, hl2] at hstrict
      linarith
    ext x
    constructor
    · rintro ⟨hx, hxop⟩
      rw [Set.mem_singleton_iff]
      by_contra h
      exact (not_lt_of_ge (hxop z hz)) (strict hx h)
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      refine ⟨hz, fun y hy => ?_⟩
      by_cases h : y = z
      · rw [h]
      · exact (strict hy h).le
  · intro hm'
    obtain ⟨h₁, h₂⟩ := cobb_bundle_pos hp₁ hp₂ hm' ha hb
    exact ⟨h₁, h₂, hc, by rw [hc₁, mul_div_cancel_right₀ _ hm'.ne'],
      by rw [hc₂, mul_div_cancel_right₀ _ hm'.ne']⟩


/-- The exact affine segment at the threshold, parameterized by the first good. -/
def threshold_segment : Set Bundle :=
  {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 4 ∧ x = (s, 10 - 5/2*s)}

theorem threshold_budget_line : budget_line (5,2) 20 = threshold_segment := by
  ext x
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, h⟩
    change 5*x.1 + 2*x.2 = 20 at h
    exact ⟨x.1, hx₁, by linarith, Prod.ext rfl (by linarith)⟩
  · rintro ⟨s, hs₀, hs₄, rfl⟩
    exact ⟨⟨hs₀, by dsimp; linarith⟩, by simp [spend]; ring⟩

/-- Math Workspace anchor: h-c849560f99d0cdea 线性效用的临界参数与角点。 -/
theorem linear_threshold_exercise (θ : ℝ) (hθ : 0 ≤ θ) :
    let D := demand (linear_utility θ 4) (5,2) 20
    (θ < 10 → D = {(0,10)} ∧ ∀ x ∈ D, IsCorner x) ∧
    (10 < θ → D = {(4,0)} ∧ ∀ x ∈ D, IsCorner x) ∧
    (θ = 10 → D = threshold_segment ∧
      ∀ x ∈ D, IsCorner x ↔ x = (0,10) ∨ x = (4,0)) ∧
    ((2,5) ∈ D ↔ θ = 10) := by
  intro D
  have h := (linear_consumer_demand (5,2) 20 θ 4 (by norm_num) (by norm_num)
    (by norm_num) hθ (by norm_num)).2.2.2 (by norm_num)
  have hl (hlt : θ < 10) : D = {(0,10)} := by
    have hp : θ/(5:ℝ) < 4/(2:ℝ) := by linarith
    simpa [D, show (20:ℝ)/2=10 by norm_num] using h.2.1 hp
  have hg (hgt : 10 < θ) : D = {(4,0)} := by
    have hp : 4/(2:ℝ) < θ/(5:ℝ) := by linarith
    simpa [D, show (20:ℝ)/5=4 by norm_num] using h.1 hp
  have he (hte : θ = 10) : D = threshold_segment := by
    rw [← threshold_budget_line]
    exact h.2.2.1 (by rw [hte]; norm_num) (by rw [hte]; norm_num)
  refine ⟨fun hlt => ⟨hl hlt, ?_⟩, fun hgt => ⟨hg hgt, ?_⟩,
    fun heq => ⟨he heq, ?_⟩, ?_⟩
  · rw [hl hlt]
    rintro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Or.inl rfl
  · rw [hg hgt]
    rintro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Or.inr rfl
  · rw [he heq]
    rintro x ⟨s, _, _, rfl⟩
    constructor
    · rintro (hzero | hzero)
      · change s = 0 at hzero
        left
        subst s
        norm_num
      · change 10 - 5/2*s = 0 at hzero
        right
        have hs : s = 4 := by linarith
        subst s
        norm_num
    · rintro (hP | hP)
      · rw [hP]
        exact Or.inl rfl
      · rw [hP]
        exact Or.inr rfl
  · constructor
    · intro hx
      rcases lt_trichotomy θ 10 with hlt | heq | hgt
      · rw [hl hlt, Set.mem_singleton_iff] at hx
        have hbad := congrArg Prod.fst hx
        norm_num at hbad
      · exact heq
      · rw [hg hgt, Set.mem_singleton_iff] at hx
        have hbad := congrArg Prod.fst hx
        norm_num at hbad
    · intro hEq
      rw [he hEq]
      exact ⟨2, by norm_num, by norm_num, by norm_num⟩

/-- Math Workspace anchor: h-e37d933b45ed0b59 第一种商品涨价后的最优束及效用。 -/
theorem cobb_price_change_exercise :
    let u : Bundle → ℝ := fun x => Real.sqrt x.1 * x.2
    demand u (3,2) 36 = {(4,12)} ∧ demand u (6,2) 36 = {(2,12)} ∧
    (∀ x ∈ budget (3,2) 36, u x ≤ 24) ∧ (∀ x ∈ budget (6,2) 36, u x ≤ 12*Real.sqrt 2) ∧
    u (4,12) = 24 ∧ u (2,12) = 12*Real.sqrt 2 ∧
    ((3:ℝ)*4=12 ∧ (6:ℝ)*2=12 ∧ (2:ℝ)*12=24 ∧ (12:ℝ)/36=1/3 ∧ (24:ℝ)/36=2/3) ∧
    spend (6,2) (4,12) = 48 ∧ (4,12) ∉ budget (6,2) 36 := by
  intro u
  have hu : u = cobb_utility (1/2) 1 := by
    funext x
    simp [u, cobb_utility, Real.sqrt_eq_rpow]
  have h₁ : demand u (3,2) 36 = {(4,12)} := by
    rw [hu, (cobb_consumer_demand (3,2) 36 (1/2) 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1]
    norm_num [cobb_bundle]
  have h₂ : demand u (6,2) 36 = {(2,12)} := by
    rw [hu, (cobb_consumer_demand (6,2) 36 (1/2) 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1]
    norm_num [cobb_bundle]
  have ho₁ : (4,12) ∈ demand u (3,2) 36 := by rw [h₁]; simp
  have ho₂ : (2,12) ∈ demand u (6,2) 36 := by rw [h₂]; simp
  have hv₁ : u (4,12) = 24 := by
    change Real.sqrt 4 * 12 = 24
    have h4 : Real.sqrt (4:ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [h4]
    norm_num
  have hv₂ : u (2,12) = 12 * Real.sqrt 2 := by change Real.sqrt 2 * 12 = _; ring
  have b₁ (x : Bundle) (hx : x ∈ budget (3,2) 36) : u x ≤ 24 := hv₁ ▸ ho₁.2 x hx
  have b₂ (x : Bundle) (hx : x ∈ budget (6,2) 36) : u x ≤ 12*Real.sqrt 2 :=
    hv₂ ▸ ho₂.2 x hx
  exact ⟨h₁, h₂, b₁, b₂, hv₁, hv₂, by norm_num, by norm_num [spend],
    by norm_num [budget, spend, Nonnegative]⟩

def excess (a b ωA ωB : Bundle) : Bundle :=
  (a.1+b.1-(ωA.1+ωB.1), a.2+b.2-(ωA.2+ωB.2))

/-- Math Workspace anchor: h-9bce70e79b262ae0 两个市场清算的价值恒等式。 -/
theorem two_goods_clearing (q : ℝ) (hq : 0 < q) (xA xB ωA ωB : Bundle)
    (_hxA : Nonnegative xA) (_hxB : Nonnegative xB)
    (_hωA : Nonnegative ωA) (_hωB : Nonnegative ωB)
    (hA : spend (q,1) xA = spend (q,1) ωA)
    (hB : spend (q,1) xB = spend (q,1) ωB) :
    let z := excess xA xB ωA ωB
    q*z.1+z.2=0 ∧ (z.1=0 ↔ z.2=0) := by
  intro z
  have hz : q*z.1+z.2=0 := by
    dsimp [z, excess]
    simp only [spend, one_mul] at hA hB
    linear_combination hA + hB
  refine ⟨hz, ?_⟩
  constructor
  · intro h
    simpa [h] using hz
  · intro h
    have h' : q*z.1=0 := by simpa [h] using hz
    exact (mul_eq_zero.mp h').resolve_left hq.ne'

end MathLibrary.MathematicalEconomics
