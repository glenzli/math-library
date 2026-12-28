import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.WLOG

open Set Filter Topology

namespace MathLibrary.Topology.ExactMidpointGeodesic

variable {X : Type*} [MetricSpace X]

/-- Actual recursive left-endpoint approximants from successive midpoint subdivision.
All levels use one fixed choice of midpoint for each ordered pair. -/
private noncomputable def approx (M : X → X → X) :
    ℕ → X → X → ℝ → X
  | 0, x, _, _ => x
  | n+1, x, y, t =>
    if t ≤ 1/2 then approx M n x (M x y) (2*t)
    else approx M n (M x y) y (2*t-1)

private theorem approx_ends (M : X → X → X)
    (hM : ∀ x y, dist x (M x y) = dist x y / 2 ∧ dist (M x y) y = dist x y / 2)
    (n : ℕ) (x y : X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist x (approx M n x y t) ≤ dist x y * t ∧
    dist (approx M n x y t) y ≤ dist x y * (1-t) + dist x y * (1/2:ℝ)^n := by
  induction n generalizing x y t with
  | zero =>
    change dist x x ≤ _ ∧ dist x y ≤ _
    rw [dist_self, pow_zero, mul_one]
    constructor
    · positivity
    · have := mul_nonneg (dist_nonneg (x:=x) (y:=y)) (sub_nonneg.mpr ht1)
      linarith
  | succ n ih =>
    obtain ⟨hl,hr⟩ := hM x y
    rw [approx, pow_succ]
    split
    next h =>
      obtain ⟨a,b⟩ := ih x (M x y) (2*t) (by linarith) (by linarith)
      rw [hl] at a b
      constructor
      · linarith
      · have ht := dist_triangle (approx M n x (M x y) (2*t)) (M x y) y
        rw [hr] at ht
        nlinarith only [b,ht]
    next h =>
      obtain ⟨a,b⟩ := ih (M x y) y (2*t-1) (by linarith) (by linarith)
      rw [hr] at a b
      constructor
      · have ht := dist_triangle x (M x y) (approx M n (M x y) y (2*t-1))
        rw [hl] at ht
        nlinarith only [a,ht]
      · nlinarith only [b]

private theorem approx_dist_le (M : X → X → X)
    (hM : ∀ x y, dist x (M x y) = dist x y / 2 ∧ dist (M x y) y = dist x y / 2)
    (n : ℕ) (x y : X) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    dist (approx M n x y s) (approx M n x y t) ≤
      dist x y * (t-s) + dist x y * (1/2:ℝ)^n := by
  induction n generalizing x y s t with
  | zero =>
    change dist x x ≤ _
    rw [dist_self]
    exact add_nonneg (mul_nonneg dist_nonneg (sub_nonneg.mpr hst)) (by positivity)
  | succ n ih =>
    obtain ⟨hl,hr⟩ := hM x y
    simp only [approx, pow_succ]
    by_cases hs' : s ≤ 1/2
    · rw [if_pos hs']
      by_cases ht' : t ≤ 1/2
      · rw [if_pos ht']
        have h := ih x (M x y) (2*s) (2*t) (by linarith) (by linarith) (by linarith)
        rw [hl] at h
        nlinarith only [h]
      · rw [if_neg ht']
        have h₁ := (approx_ends M hM n x (M x y) (2*s) (by linarith) (by linarith)).2
        have h₂ := (approx_ends M hM n (M x y) y (2*t-1) (by linarith) (by linarith)).1
        have h₃ := dist_triangle (approx M n x (M x y) (2*s)) (M x y)
          (approx M n (M x y) y (2*t-1))
        rw [hl] at h₁
        rw [hr] at h₂
        nlinarith only [h₁,h₂,h₃]
    · rw [if_neg hs', if_neg (by linarith : ¬ t ≤ 1/2)]
      have h := ih (M x y) y (2*s-1) (2*t-1) (by linarith) (by linarith) (by linarith)
      rw [hr] at h
      nlinarith only [h]

private theorem approx_tail (M : X → X → X)
    (hM : ∀ x y, dist x (M x y) = dist x y / 2 ∧ dist (M x y) y = dist x y / 2)
    (n k : ℕ) (x y : X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (approx M n x y t) (approx M (n+k) x y t) ≤ dist x y * (1/2:ℝ)^n := by
  induction n generalizing x y t with
  | zero =>
    simp only [approx, Nat.zero_add, pow_zero, mul_one]
    have h := (approx_ends M hM k x y t ht0 ht1).1
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 dist_nonneg)
  | succ n ih =>
    obtain ⟨hl,hr⟩ := hM x y
    simp only [Nat.succ_add, approx, pow_succ]
    split
    next h =>
      have hh := ih x (M x y) (2*t) (by linarith) (by linarith)
      rw [hl] at hh
      nlinarith only [hh]
    next h =>
      have hh := ih (M x y) y (2*t-1) (by linarith) (by linarith)
      rw [hr] at hh
      nlinarith only [hh]

private theorem error_tendsto (D : ℝ) :
    Tendsto (fun n : ℕ => D * (1/2:ℝ)^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : (1/2:ℝ) < 1)).const_mul D

private theorem approx_cauchy (M : X → X → X)
    (hM : ∀ x y, dist x (M x y) = dist x y / 2 ∧ dist (M x y) y = dist x y / 2)
    (x y : X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CauchySeq (fun n => approx M n x y t) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((error_tendsto (dist x y)).eventually_lt_const hε)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [dist_comm]
  exact (approx_tail M hM N k x y t ht0 ht1).trans_lt (hN N le_rfl)

private abbrev U := Icc (0:ℝ) 1
private def u0 : U := ⟨0,le_rfl,zero_le_one⟩
private def u1 : U := ⟨1,zero_le_one,le_rfl⟩

/-- Math Workspace anchor: h-92f8956b3331a8b2
In a complete metric space admitting exact midpoints, each pair admits a true
distance-scaled parametrization of the unit interval. -/
theorem normalized_geodesic [CompleteSpace X]
    (hM : ∀ x y : X, ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2)
    (x y : X) :
    ∃ α : U → X, α u0 = x ∧ α u1 = y ∧
      ∀ s t, dist (α s) (α t) = dist x y * dist s t := by
  classical
  choose M hM using hM
  choose α hα using fun t : U =>
    cauchySeq_tendsto_of_complete (approx_cauchy M hM x y t t.property.1 t.property.2)
  have hleft (t : U) : dist x (α t) ≤ dist x y * (t:ℝ) := by
    exact le_of_tendsto' (tendsto_const_nhds.dist (hα t))
      (fun n => (approx_ends M hM n x y t t.property.1 t.property.2).1)
  have hright (t : U) : dist (α t) y ≤ dist x y * (1-(t:ℝ)) := by
    have hlim : Tendsto (fun n : ℕ => dist x y * (1-(t:ℝ)) +
        dist x y * (1/2:ℝ)^n) atTop (𝓝 (dist x y * (1-(t:ℝ)))) := by
      simpa only [add_zero] using tendsto_const_nhds.add (error_tendsto (dist x y))
    exact le_of_tendsto_of_tendsto' ((hα t).dist tendsto_const_nhds) hlim
      (fun n => (approx_ends M hM n x y t t.property.1 t.property.2).2)
  have h0 : α u0 = x := by
    have h := hleft u0
    change dist x (α u0) ≤ dist x y * 0 at h
    rw [mul_zero] at h
    exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm
  have h1 : α u1 = y := by
    have h := hright u1
    change dist (α u1) y ≤ dist x y * (1-1) at h
    rw [sub_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  refine ⟨α,h0,h1,?_⟩
  intro s t
  wlog hst : (s:ℝ) ≤ (t:ℝ) generalizing s t
  · rw [dist_comm (α s) (α t), dist_comm s t]
    exact this t s (le_of_not_ge hst)
  have hlim : Tendsto (fun n : ℕ => dist x y * ((t:ℝ)-(s:ℝ)) +
      dist x y * (1/2:ℝ)^n) atTop (𝓝 (dist x y * ((t:ℝ)-(s:ℝ)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add (error_tendsto (dist x y))
  have hu := le_of_tendsto_of_tendsto' ((hα s).dist (hα t)) hlim
    (fun n => approx_dist_le M hM n x y s t s.property.1 hst t.property.2)
  have hl := hleft s
  have hr := hright t
  have htri : dist x y ≤ dist x (α s) + (dist (α s) (α t) + dist (α t) y) :=
    (dist_triangle x (α s) y).trans (add_le_add_right (dist_triangle (α s) (α t) y) _)
  change dist (α s) (α t) = dist x y * dist (s:ℝ) (t:ℝ)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]
  exact le_antisymm hu (by nlinarith only [hl,hr,htri])

/-- Math Workspace anchor: h-92f8956b3331a8b2
Completeness and exact midpoint existence imply an actual isometric interval
parametrization with both prescribed endpoints, including zero distance. -/
theorem exists_geodesic [CompleteSpace X]
    (hM : ∀ x y : X, ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2)
    (x y : X) :
    ∃ α : Icc 0 (dist x y) → X,
      α ⟨0,le_rfl,dist_nonneg⟩ = x ∧ α ⟨dist x y,dist_nonneg,le_rfl⟩ = y ∧
      ∀ p q, dist (α p) (α q) = dist (p:ℝ) (q:ℝ) := by
  let D := dist x y
  by_cases hz : D = 0
  · have hxy : x = y := dist_eq_zero.mp hz
    refine ⟨fun _ => x, rfl, hxy, ?_⟩
    intro p q
    have hz' : dist x y = 0 := hz
    have hp : (p:ℝ) = 0 := le_antisymm (by simpa only [hz'] using p.property.2) p.property.1
    have hq : (q:ℝ) = 0 := le_antisymm (by simpa only [hz'] using q.property.2) q.property.1
    simp [hp,hq]
  · have hD : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
    obtain ⟨f,hf0,hf1,hf⟩ := normalized_geodesic hM x y
    let h (t : Icc 0 D) : U :=
      ⟨(t:ℝ)/D, div_nonneg t.property.1 hD.le, (div_le_one hD).mpr t.property.2⟩
    refine ⟨f ∘ h, ?_, ?_, ?_⟩
    · have he : h ⟨0,le_rfl,hD.le⟩ = u0 := by apply Subtype.ext; simp [h,u0]
      exact (congrArg f he).trans hf0
    · have he : h ⟨D,hD.le,le_rfl⟩ = u1 := by apply Subtype.ext; simp [h,u1,hz]
      exact (congrArg f he).trans hf1
    · intro p q
      have he := hf (h p) (h q)
      change dist (f (h p)) (f (h q)) = D * dist ((p:ℝ)/D) ((q:ℝ)/D) at he
      change dist (f (h p)) (f (h q)) = dist (p:ℝ) (q:ℝ)
      rw [he, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hD]
      field_simp

end MathLibrary.Topology.ExactMidpointGeodesic
