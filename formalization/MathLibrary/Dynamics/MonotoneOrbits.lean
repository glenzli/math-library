import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Iterate
import Mathlib.Tactic

open Set Function Filter
open scoped Topology
namespace MathLibrary.Dynamics

/-- Math Workspace anchor: h-af885cae2d3222b0
The first conclusion of the monotone orbit exercise does not need continuity. -/
theorem monotone_periodic_fixed {X : Type*} [LinearOrder X] (f : X → X)
    (hf : Monotone f) (x : X) (hx : x ∈ periodicPts f) : f x = x := by
  obtain ⟨n, hn, hnx⟩ := hx
  change f^[n] x = x at hnx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti := hf.antitone_iterate_of_map_le hlt.le
    have hle : f^[n] x ≤ f x := by
      simpa only [iterate_one] using hanti (show 1 ≤ n by omega)
    rw [hnx] at hle
    exact (not_le_of_gt hlt) hle
  · have hmono := hf.monotone_iterate_of_le_map hgt.le
    have hle : f x ≤ f^[n] x := by
      simpa only [iterate_one] using hmono (show 1 ≤ n by omega)
    rw [hnx] at hle
    exact (not_le_of_gt hgt) hle

/-- Math Workspace anchor: h-af885cae2d3222b0
The second iterate of an antitone map is monotone. -/
theorem antitone_periodic_two {X : Type*} [LinearOrder X] (f : X → X)
    (hf : Antitone f) (x : X) (hx : x ∈ periodicPts f) :
    f^[2] x = x ∧ (minimalPeriod f x = 1 ∨ minimalPeriod f x = 2) := by
  have hg : Monotone f^[2] := by
    simpa only [iterate_succ, iterate_one] using hf.comp hf
  obtain ⟨n, hn, hnx⟩ := hx
  have h2n : IsPeriodicPt f (2*n) x :=
    hnx.trans_dvd ⟨2, by omega⟩
  have hxg : x ∈ periodicPts f^[2] := ⟨n, hn, by simpa only [IsPeriodicPt, IsFixedPt, iterate_mul] using h2n⟩
  have hfix : f^[2] x = x := monotone_periodic_fixed _ hg x hxg
  have hpos := hnx.minimalPeriod_pos hn
  have hd : minimalPeriod f x ∣ 2 := isPeriodicPt_iff_minimalPeriod_dvd.mp hfix
  have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd
  exact ⟨hfix, by omega⟩

/-- A monotone iterate in a closed real interval has a limit therein, because
the orbit is either monotone or antitone and bounded by the interval. -/
theorem monotone_interval_orbit_limit {a b : ℝ} (g : Icc a b → Icc a b)
    (hg : Monotone g) (x : Icc a b) :
    ∃ u : Icc a b, Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 u) := by
  let s := fun n : ℕ => (g^[n] x : ℝ)
  have hb : BddAbove (range s) := ⟨b, by rintro _ ⟨n, rfl⟩; exact (g^[n] x).property.2⟩
  have ha : BddBelow (range s) := ⟨a, by rintro _ ⟨n, rfl⟩; exact (g^[n] x).property.1⟩
  have hlim : ∃ u : ℝ, Tendsto s atTop (𝓝 u) := by
    rcases le_total x (g x) with h | h
    · exact ⟨_, tendsto_atTop_ciSup (fun _ _ hmn => hg.monotone_iterate_of_le_map h hmn) hb⟩
    · exact ⟨_, tendsto_atTop_ciInf (fun _ _ hmn => hg.antitone_iterate_of_map_le h hmn) ha⟩
  obtain ⟨u, hu⟩ := hlim
  have huI : u ∈ Icc a b := isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall fun n => (g^[n] x).property)
  exact ⟨⟨u, huI⟩, tendsto_subtype_rng.mpr hu⟩

/-- Math Workspace anchor: h-af885cae2d3222b0
The actual interval self-map has bounded monotone even subsequence, and its
odd subsequence limit follows by continuity. Both lie in the interval and
are exchanged. Distinct limits really have minimal period two. -/
theorem interval_antitone_limits {a b : ℝ} (_hab : a < b)
    (f : Icc a b → Icc a b) (hf : Continuous f) (hanti : Antitone f) (x : Icc a b) :
    ∃ u v : Icc a b,
      Tendsto (fun n : ℕ => (f^[2*n] x : ℝ)) atTop (𝓝 (u : ℝ)) ∧
      Tendsto (fun n : ℕ => (f^[2*n+1] x : ℝ)) atTop (𝓝 (v : ℝ)) ∧
      f u = v ∧ f v = u ∧
      (u ≠ v → minimalPeriod f u = 2 ∧ minimalPeriod f v = 2) := by
  let g := f^[2]
  have hgm : Monotone g := by simpa only [g, iterate_succ, iterate_one] using hanti.comp hanti
  obtain ⟨u, hu⟩ := monotone_interval_orbit_limit g hgm x
  let v := f u
  have hcontg : Continuous g := hf.iterate 2
  have hfix : g u = u := isFixedPt_of_tendsto_iterate hu hcontg.continuousAt
  have hodd : Tendsto (fun n : ℕ => f (g^[n] x)) atTop (𝓝 v) :=
    hf.continuousAt.tendsto.comp hu
  have hvu : f v = u := by simpa only [g, v, iterate_succ_apply', iterate_one] using hfix
  refine ⟨u, v, ?_, ?_, rfl, hvu, ?_⟩
  · simpa only [g, iterate_mul] using continuous_subtype_val.continuousAt.tendsto.comp hu
  · simpa only [g, ← iterate_mul, ← iterate_succ_apply', Nat.succ_eq_add_one] using
      continuous_subtype_val.continuousAt.tendsto.comp hodd
  · intro huv
    have hu2 : IsPeriodicPt f 2 u := by
      change f^[2] u = u
      simpa only [iterate_succ_apply', iterate_zero_apply] using hvu
    have hv2 : IsPeriodicPt f 2 v := by
      change f^[2] v = v
      simp only [iterate_succ_apply', iterate_zero_apply, hvu]
      rfl
    have hm (y : Icc a b) (hy : IsPeriodicPt f 2 y) (hne : f y ≠ y) :
        minimalPeriod f y = 2 := by
      have hp := hy.minimalPeriod_pos (by norm_num)
      have hd := hy.minimalPeriod_dvd
      have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd
      have hn1 : minimalPeriod f y ≠ 1 := by
        intro he
        apply hne
        simpa [he] using iterate_minimalPeriod (f := f) (x := y)
      omega
    exact ⟨hm u hu2 (fun h => huv h.symm), hm v hv2 (fun h => huv (hvu.symm.trans h))⟩

/-- Math Workspace anchor: h-a4eb348b5d472c82
The convergence assertion in the original exercise, on the actual subtype
domain with ambient-real convergence. -/
theorem real_domain_limit_fixed {I : Set ℝ} (f : I → I) (hf : Continuous f)
    (x L : I) (h : Tendsto (fun n : ℕ => (f^[n] x : ℝ)) atTop (𝓝 (L : ℝ))) :
    f L = L :=
  isFixedPt_of_tendsto_iterate (tendsto_subtype_rng.mpr h) hf.continuousAt

noncomputable def meanWithOne (x : ℝ) : ℝ := (1 + x) / 2

theorem meanWithOne_iterate (x : ℝ) (n : ℕ) :
    meanWithOne^[n] x = 1 - (1/2 : ℝ)^n * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, meanWithOne, pow_succ]; ring

theorem meanWithOne_limit (x : ℝ) : Tendsto (fun n : ℕ => meanWithOne^[n] x) atTop (𝓝 1) := by
  simp only [meanWithOne_iterate]
  have hpow : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub (hpow.mul_const (1-x))

noncomputable def meanOpen (x : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨meanWithOne x, by
    have hx := x.property
    constructor <;> dsimp [meanWithOne] <;> linarith [hx.1, hx.2]⟩

noncomputable def meanClosed (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨meanWithOne x, by
    have hx := x.property
    constructor <;> dsimp [meanWithOne] <;> linarith [hx.1, hx.2]⟩

/-- Math Workspace anchor: h-a4eb348b5d472c82
The two actual self-maps, both ambient orbit formulas and limits, and absence
versus uniqueness of a fixed point according to membership of the limit. -/
theorem affine_endpoint_exercise :
    Continuous meanOpen ∧ Continuous meanClosed ∧
    (∀ x : Ico (0 : ℝ) 1, (0.5 : ℝ) ≤ (meanOpen x : ℝ) ∧
      (∀ n : ℕ, (meanOpen^[n] x : ℝ) = 1-(1/2 : ℝ)^n*(1-x)) ∧
      Tendsto (fun n : ℕ => (meanOpen^[n] x : ℝ)) atTop (𝓝 1)) ∧
    (∀ x : Icc (0 : ℝ) 1, (0.5 : ℝ) ≤ (meanClosed x : ℝ) ∧
      (∀ n : ℕ, (meanClosed^[n] x : ℝ) = 1-(1/2 : ℝ)^n*(1-x)) ∧
      Tendsto (fun n : ℕ => (meanClosed^[n] x : ℝ)) atTop (𝓝 1)) ∧
    (∀ x : Ico (0 : ℝ) 1, meanOpen x ≠ x) ∧
    (∀ x : Icc (0 : ℝ) 1, meanClosed x = x ↔ (x : ℝ) = 1) := by
  have hc : Continuous meanWithOne := by unfold meanWithOne; fun_prop
  have ho : Semiconj (Subtype.val : Ico (0 : ℝ) 1 → ℝ) meanOpen meanWithOne := fun _ => rfl
  have hz : Semiconj (Subtype.val : Icc (0 : ℝ) 1 → ℝ) meanClosed meanWithOne := fun _ => rfl
  refine ⟨(hc.comp continuous_subtype_val).subtype_mk _,
    (hc.comp continuous_subtype_val).subtype_mk _, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · change (0.5 : ℝ) ≤ (1+(x : ℝ))/2
      linarith [x.property.1]
    · intro n
      exact (ho.iterate_right n x).trans (meanWithOne_iterate x n)
    · exact (meanWithOne_limit x).congr fun n => (ho.iterate_right n x).symm
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · change (0.5 : ℝ) ≤ (1+(x : ℝ))/2
      linarith [x.property.1]
    · intro n
      exact (hz.iterate_right n x).trans (meanWithOne_iterate x n)
    · exact (meanWithOne_limit x).congr fun n => (hz.iterate_right n x).symm
  · intro x h
    have he := congrArg Subtype.val h
    change (1+(x : ℝ))/2 = (x : ℝ) at he
    linarith [x.property.2]
  · intro x
    constructor
    · intro h
      have he := congrArg Subtype.val h
      change (1+(x : ℝ))/2 = (x : ℝ) at he
      linarith
    · intro h
      apply Subtype.ext
      change (1+(x : ℝ))/2 = (x : ℝ)
      linarith

/-- The actual rational self-map of [0,1]. -/
noncomputable def slowMap (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / (1 + x), by
    have hx := x.property
    have hp : 0 < 1 + (x : ℝ) := by linarith [hx.1]
    exact ⟨div_nonneg hx.1 hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩⟩

theorem slowMap_iterate (x : Icc (0 : ℝ) 1) (n : ℕ) :
    (slowMap^[n] x : ℝ) = (x : ℝ) / (1 + n*(x : ℝ)) := by
  have hx : 0 ≤ (x : ℝ) := x.property.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (slowMap^[n] x : ℝ) / (1 + (slowMap^[n] x : ℝ)) =
      (x : ℝ) / (1 + (↑(n+1) : ℝ) * (x : ℝ))
    rw [ih]
    push_cast
    have hd : 0 < 1 + (n : ℝ) * (x : ℝ) := by positivity
    have he : 0 < 1 + ((n : ℝ) + 1) * (x : ℝ) := by positivity
    have hf : 0 < 1 + (x : ℝ) / (1 + (n : ℝ) * (x : ℝ)) := by positivity
    field_simp [hd.ne', he.ne', hf.ne']
    <;> ring

theorem slowMap_limit (x : Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (slowMap^[n] x : ℝ)) atTop (𝓝 0) := by
  simp only [slowMap_iterate]
  rcases eq_or_lt_of_le x.property.1 with h | h
  · simpa [← h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have hden : Tendsto (fun n : ℕ => 1 + (n : ℝ) * (x : ℝ)) atTop atTop := by
      apply tendsto_atTop.2
      intro c
      obtain ⟨N, hN⟩ := exists_nat_ge ((c-1)/(x : ℝ))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hh := (div_le_iff₀ h).mp (hN.trans hcast)
      linarith
    exact hden.const_div_atTop (x : ℝ)

theorem slowMap_le_initial (x : Icc (0 : ℝ) 1) (n : ℕ) :
    |(slowMap^[n] x : ℝ)| ≤ (x : ℝ) := by
  rw [slowMap_iterate]
  have hx : 0 ≤ (x : ℝ) := x.property.1
  have hd : 0 < 1 + (n : ℝ) * (x : ℝ) := by positivity
  rw [abs_of_nonneg (div_nonneg hx hd.le)]
  exact (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sq_nonneg (x : ℝ))])

/-- Math Workspace anchor: h-b06f8214ae091a68
The interval rational rule is globally attracting, locally stable, and has no
uniform local one-step factor less than one, even with an arbitrarily small
relative closed neighborhood. -/
theorem slow_attraction_not_contraction :
    Continuous slowMap ∧
    slowMap (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ ∧
    (∀ x : Icc (0 : ℝ) 1, ∀ n : ℕ, (slowMap^[n] x : ℝ) = (x : ℝ)/(1+n*(x : ℝ))) ∧
    (∀ x : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => (slowMap^[n] x : ℝ)) atTop (𝓝 0)) ∧
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : Icc (0 : ℝ) 1, |(x : ℝ)| < δ →
      ∀ n : ℕ, |(slowMap^[n] x : ℝ)| < ε) ∧
    (∀ U : Set (Icc (0 : ℝ) 1), IsClosed U →
      (∃ r > (0 : ℝ), ∀ x : Icc (0 : ℝ) 1, |(x : ℝ)| < r → x ∈ U) →
      ¬ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ U, |(slowMap x : ℝ)| ≤ q * |(x : ℝ)|) := by
  have hc : Continuous (fun x : Icc (0 : ℝ) 1 => (x : ℝ)/(1+(x : ℝ))) :=
    continuous_subtype_val.div (continuous_const.add continuous_subtype_val) (fun x => by
      have hx := x.property.1
      linarith)
  refine ⟨hc.subtype_mk _, Subtype.ext (by norm_num [slowMap]), slowMap_iterate,
    slowMap_limit, ?_, ?_⟩
  · intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro x hx n
    rw [abs_of_nonneg x.property.1] at hx
    exact (slowMap_le_initial x n).trans_lt hx
  · intro U _ hnear
    obtain ⟨r, hr, hnear⟩ := hnear
    rintro ⟨q, hq₀, hq₁, hq⟩
    let t := min (r/2) ((1-q)/2)
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
    have htq : t ≤ (1-q)/2 := min_le_right _ _
    have ht1 : t ≤ 1 := by linarith
    let z : Icc (0 : ℝ) 1 := ⟨t, ht.le, ht1⟩
    have hzU : z ∈ U := hnear z (by change |t| < r; rwa [abs_of_pos ht])
    have hbound := hq z hzU
    change |t/(1+t)| ≤ q*|t| at hbound
    rw [abs_of_nonneg (div_nonneg ht.le (by linarith)), abs_of_pos ht] at hbound
    have hle : t ≤ q*t*(1+t) := (div_le_iff₀ (by linarith)).mp hbound
    have hqt : q*t ≤ t := mul_le_of_le_one_left ht.le hq₁.le
    have hlt : q*(1+t) < 1 := by nlinarith
    have hcontra := mul_lt_mul_of_pos_right hlt ht
    nlinarith

end MathLibrary.Dynamics
