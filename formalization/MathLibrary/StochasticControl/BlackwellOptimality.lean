import MathLibrary.StochasticControl.BlackwellRational
import Mathlib.Topology.Algebra.Polynomial

/-! A single deterministic stationary table is discounted optimal near discount one. -/

open Polynomial
open scoped BigOperators Polynomial

namespace MathLibrary.StochasticControl.AverageCost

open Discounted

noncomputable section

private theorem polynomial_nonpos_stable (p : ℝ[X]) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ x y : ℝ, x ∈ Set.Ioo a 1 → y ∈ Set.Ioo a 1 →
      (p.eval x ≤ 0 ↔ p.eval y ≤ 0) := by
  classical
  by_cases hp : p = 0
  · refine ⟨0, le_rfl, zero_lt_one, fun _ _ _ _ => ?_⟩
    simp [hp]
  let roots := insert (0 : ℝ) (p.roots.toFinset.filter (· < 1))
  have hne : roots.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let a := roots.sup' hne id
  have hzero : 0 ≤ a := Finset.le_sup' (f := id) (Finset.mem_insert_self _ _)
  have ha : a < 1 := (Finset.sup'_lt_iff hne).mpr fun b hb => by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact zero_lt_one
    · exact (Finset.mem_filter.mp hb).2
  have hn (b : ℝ) (hb : b ∈ Set.Ioo a 1) : p.eval b ≠ 0 := by
    intro hr
    have hm : b ∈ roots := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hr), hb.2⟩)
    exact (not_le.mpr hb.1) (Finset.le_sup' (f := id) hm)
  have hpos (x y : ℝ) (hx : x ∈ Set.Ioo a 1) (hy : y ∈ Set.Ioo a 1)
      (hx₀ : p.eval x ≤ 0) : p.eval y ≤ 0 := by
    by_contra! hy₀
    have hz : (0 : ℝ) ∈ Set.uIcc (p.eval x) (p.eval y) := by
      rw [Set.uIcc_of_le (hx₀.trans hy₀.le)]
      exact ⟨hx₀, hy₀.le⟩
    obtain ⟨z, hzxy, hz₀⟩ := intermediate_value_uIcc p.continuousOn hz
    have hza : z ∈ Set.Ioo a 1 :=
      ⟨(lt_min hx.1 hy.1).trans_le hzxy.1, hzxy.2.trans_lt (max_lt hx.2 hy.2)⟩
    exact hn z hza hz₀
  exact ⟨a, hzero, ha, fun x y hx hy => ⟨hpos x y hx hy, hpos y x hy hx⟩⟩

private theorem div_le_div_iff_numerator_nonpos {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b ≤ c / d ↔ (a * d - c * b) * (b * d) ≤ 0 := by
  have hn := mul_ne_zero hb hd
  have he : a / b - c / d = ((a * d - c * b) * (b * d)) / ((b * d) ^ 2) := by
    field_simp
  rw [← sub_nonpos, he, div_le_iff₀ (sq_pos_of_ne_zero hn), zero_mul]

variable {S : Type*} [Fintype S] [Nonempty S]

private def tableRule (m : Stage S) (d : (x : S) → m.Action x)
    (x : S) : Distribution (m.Action x) :=
  Distribution.dirac (d x)

omit [Nonempty S] in
private theorem table_action_value (m : Stage S) (d : (x : S) → m.Action x)
    (β : ℝ) (f : S → ℝ) (x : S) :
    Discounted.stationary_operator m β d f x = Kernel.induced_cost m (tableRule m d) x +
      β * (Kernel.induced m (tableRule m d)).expect f x := by
  rw [Discounted.stationary_operator, Discounted.action_value_eq]
  unfold Kernel.induced_cost Kernel.expect Kernel.induced tableRule
  rw [mean_mix, Distribution.mean_dirac, Distribution.mean_dirac]

private theorem stationary_cost_eq_kernel_discount (m : Stage S) (d : (x : S) → m.Action x)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    (fun x : S => infinite_cost β (Strategy.stationary d : Strategy m x)) =
      discounted_cost (Kernel.induced m (tableRule m d)) (Kernel.induced_cost m (tableRule m d)) β := by
  apply eq_discounted_cost_of_equation _ _ hβ hβ₁
  intro x
  have he := congrFun (stationary_cost_fixed m hβ hβ₁ d) x
  rw [table_action_value] at he
  exact he

/-- Math Workspace anchor: h-2bc5b25d98cbdbf5

The actual discounted costs of each deterministic stationary table are rational. -/
theorem stationary_table_rational (m : Stage S) (d : (x : S) → m.Action x) (s : S) :
    ∃ p q : ℝ[X], ∀ β ∈ Set.Ioo (0 : ℝ) 1, q.eval β ≠ 0 ∧
      infinite_cost β (Strategy.stationary d : Strategy m s) = p.eval β / q.eval β := by
  classical
  obtain ⟨p, q, h⟩ := discounted_cost_rational (Kernel.induced m (tableRule m d))
    (Kernel.induced_cost m (tableRule m d)) s
  refine ⟨p, q, fun β hβ => ⟨(h β hβ).1, ?_⟩⟩
  exact (congrFun (stationary_cost_eq_kernel_discount m d hβ.1.le hβ.2) s).trans (h β hβ).2

/-- Math Workspace anchor: h-e760abd855589d24

A common lower cutoff fixes the coordinate-wise ordering of all stationary tables. -/
theorem stationary_comparisons_stable (m : Stage S) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      ∀ (d e : (x : S) → m.Action x) (s : S) (β γ : ℝ),
        β ∈ Set.Ioo a 1 → γ ∈ Set.Ioo a 1 →
        (infinite_cost β (Strategy.stationary d : Strategy m s) ≤
          infinite_cost β (Strategy.stationary e : Strategy m s) ↔
          infinite_cost γ (Strategy.stationary d : Strategy m s) ≤
          infinite_cost γ (Strategy.stationary e : Strategy m s)) := by
  classical
  let Policy := (x : S) → m.Action x
  let Pair := Policy × Policy × S
  have hcompare (i : Pair) :
      ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ β γ : ℝ, β ∈ Set.Ioo a 1 → γ ∈ Set.Ioo a 1 →
        (infinite_cost β (Strategy.stationary i.1 : Strategy m i.2.2) ≤
          infinite_cost β (Strategy.stationary i.2.1 : Strategy m i.2.2) ↔
          infinite_cost γ (Strategy.stationary i.1 : Strategy m i.2.2) ≤
          infinite_cost γ (Strategy.stationary i.2.1 : Strategy m i.2.2)) := by
    obtain ⟨p, q, hp⟩ := stationary_table_rational m i.1 i.2.2
    obtain ⟨u, v, hu⟩ := stationary_table_rational m i.2.1 i.2.2
    obtain ⟨a, ha₀, ha₁, hsign⟩ := polynomial_nonpos_stable ((p * v - u * q) * (q * v))
    refine ⟨a, ha₀, ha₁, fun β γ hβ hγ => ?_⟩
    have hβ' : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha₀.trans_lt hβ.1, hβ.2⟩
    have hγ' : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha₀.trans_lt hγ.1, hγ.2⟩
    rw [(hp β hβ').2, (hu β hβ').2, (hp γ hγ').2, (hu γ hγ').2,
      div_le_div_iff_numerator_nonpos (hp β hβ').1 (hu β hβ').1,
      div_le_div_iff_numerator_nonpos (hp γ hγ').1 (hu γ hγ').1]
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub] using hsign β γ hβ hγ
  choose cut hcut₀ hcut₁ hcut using hcompare
  have hne : (Finset.univ : Finset Pair).Nonempty := Finset.univ_nonempty
  let a := Finset.univ.sup' hne cut
  have ha (i : Pair) : cut i ≤ a := Finset.le_sup' cut (Finset.mem_univ i)
  refine ⟨a, (hcut₀ (Classical.arbitrary Pair)).trans (ha _),
    (Finset.sup'_lt_iff hne).mpr fun i _ => hcut₁ i, fun d e s β γ hβ hγ => ?_⟩
  exact hcut (d, e, s) β γ ⟨(ha _).trans_lt hβ.1, hβ.2⟩ ⟨(ha _).trans_lt hγ.1, hγ.2⟩

/-- Math Workspace anchor: h-e760abd855589d24

One deterministic stationary table is optimal against all history-dependent randomized policies near discount one. -/
theorem blackwell_optimality (m : Stage S) :
    ∃ (d : (x : S) → m.Action x) (a : ℝ), 0 ≤ a ∧ a < 1 ∧
      ∀ β ∈ Set.Ioo a 1, ∀ (s : S) (π : Strategy m s),
        infinite_cost β (Strategy.stationary d : Strategy m s) ≤ infinite_cost β π := by
  obtain ⟨a, ha₀, ha₁, hcompare⟩ := stationary_comparisons_stable m
  let γ := (a + 1) / 2
  have hγ : γ ∈ Set.Ioo a 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  have hγ₀ : 0 ≤ γ := ha₀.trans hγ.1.le
  obtain ⟨w, hw, _⟩ := bellman_fixed_point m hγ₀ hγ.2
  obtain ⟨⟨d, hd⟩, hopt, heq⟩ := stationary_optimality m hγ₀ hγ.2 hw
  refine ⟨d, a, ha₀, ha₁, fun β hβ s π => ?_⟩
  have hβ₀ : 0 ≤ β := ha₀.trans hβ.1.le
  obtain ⟨v, hv, _⟩ := bellman_fixed_point m hβ₀ hβ.2
  obtain ⟨⟨e, he⟩, hoptβ, heqβ⟩ := stationary_optimality m hβ₀ hβ.2 hv
  have hdle : infinite_cost γ (Strategy.stationary d : Strategy m s) ≤
      infinite_cost γ (Strategy.stationary e : Strategy m s) := by
    rw [heq d hd s]
    exact (hopt s).2 ⟨(Strategy.stationary e : Strategy m s), rfl⟩
  have hle := (hcompare d e s γ β hγ hβ).mp hdle
  rw [heqβ e he s] at hle
  exact hle.trans ((hoptβ s).2 ⟨π, rfl⟩)

end

end MathLibrary.StochasticControl.AverageCost
