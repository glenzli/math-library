-- Riesz strict distance and actual infinite unit-sphere separation.
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The textbook strict distance conclusion follows by applying the existing
Mathlib Riesz lemma at an intermediate threshold, not reproving Riesz. -/
theorem riesz_strict_infDist (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hp : M ≠ ⊤) (α : ℝ) (_hα : 0<α) (hα1 : α<1) :
    ∃ x : E, ‖x‖=1 ∧ α<Metric.infDist x (M:Set E) := by
  have hn : ∃ x:E,x∉M := by
    by_contra! h
    exact hp (Submodule.eq_top_iff'.mpr h)
  let r := (α+1)/2
  have hr : r<1 := by dsimp [r]; linarith
  have har : α<r := by dsimp [r]; linarith
  obtain ⟨x,_,hx,hfar⟩ := riesz_lemma_of_lt_one hM hn hr
  have hm : (M:Set E).Nonempty := ⟨0,M.zero_mem⟩
  have hd : r≤Metric.infDist x (M:Set E) :=
    (Metric.le_infDist hm).mpr fun y hy => by rw [dist_eq_norm]; exact hfar y hy
  exact ⟨x,hx,har.trans_le hd⟩

/-- A finite set in an infinite-dimensional normed space cannot exhaust
its closed linear span. The selected unit vector is strictly separated. -/
theorem riesz_finite_set_next (hE : ¬ FiniteDimensional 𝕜 E) (s : Finset E) :
    ∃ x : E, ‖x‖=1 ∧ ∀ y∈s, (1/2:ℝ)<‖x-y‖ := by
  let M := Submodule.span 𝕜 (s : Set E)
  have hfg : M.FG := ⟨s,rfl⟩
  haveI : FiniteDimensional 𝕜 M := .of_fg hfg
  have hp : M≠⊤ := by
    intro h
    rw [h] at hfg
    exact hE (.of_fg_top hfg)
  obtain ⟨x,hx,hd⟩ := riesz_strict_infDist M (Submodule.closed_of_finiteDimensional M)
    hp (1/2) (by norm_num) (by norm_num)
  refine ⟨x,hx,fun y hy => ?_⟩
  have hmy : y∈M := Submodule.subset_span hy
  exact hd.trans_le (by simpa only [dist_eq_norm] using
    (Metric.infDist_le_dist_of_mem (x:=x) (show y∈(M:Set E) from hmy)))

/-- A unit-sphere sequence with genuine strict separation in the actual space.
The construction only chooses each new point outside the span of the finitely
many previously selected points. -/
theorem riesz_infinite_unit_separated (hE : ¬ FiniteDimensional 𝕜 E) :
    ∃ x : ℕ→E, (∀ n, ‖x n‖=1) ∧
      (∀ n m, n≠m → (1/2:ℝ)<‖x n-x m‖) := by
  classical
  let next : Finset E → E := fun s => Classical.choose (riesz_finite_set_next hE s)
  have hnext (s : Finset E) : ‖next s‖=1 ∧ ∀ y∈s, (1/2:ℝ)<‖next s-y‖ :=
    Classical.choose_spec (riesz_finite_set_next hE s)
  let S : ℕ → Finset E := Nat.rec ∅ (fun _ s => insert (next s) s)
  let x : ℕ→E := fun n => next (S n)
  have hs (n : ℕ) : S (n+1)=insert (x n) (S n) := rfl
  have hin (n m : ℕ) (h : n<m) : x n∈ S m := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [hs m]
      by_cases he : n=m
      · subst m; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih (by omega))
  refine ⟨x,fun n => (hnext (S n)).1,fun n m hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h|h
  · rw [norm_sub_rev]
    exact (hnext (S m)).2 _ (hin n m h)
  · exact (hnext (S n)).2 _ (hin m n h)

/-- Original lemma 14.1, both strict distance statement and its infinite-
dimensional consequence; the latter excludes any Cauchy subsequence. -/
theorem riesz_separation_source :
    (∀ (M : Submodule 𝕜 E), IsClosed (M:Set E) → M≠⊤ →
      ∀ α:ℝ, 0<α → α<1 → ∃ x:E, ‖x‖=1 ∧ α<Metric.infDist x (M:Set E)) ∧
    (¬ FiniteDimensional 𝕜 E → ∃ x:ℕ→E, (∀ n, ‖x n‖=1) ∧
      (∀ n m, n≠m → (1/2:ℝ)<‖x n-x m‖) ∧
      ∀ φ:ℕ→ℕ, StrictMono φ → ¬ CauchySeq (x ∘ φ)) := by
  refine ⟨riesz_strict_infDist,fun hE => ?_⟩
  obtain ⟨x,hx,hsep⟩ := riesz_infinite_unit_separated hE
  refine ⟨x,hx,hsep,fun φ hφ hc => ?_⟩
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N,hN⟩ := hc (1/2) (by norm_num)
  have hlt : ‖x (φ (N+1))-x (φ N)‖ < (1/2:ℝ) := by
    simpa [Function.comp_def,dist_eq_norm] using hN (N+1) (by omega)
  have hne : φ (N+1)≠φ N := hφ.injective.ne (by omega)
  exact (not_lt_of_ge hlt.le) (hsep _ _ hne)
end MathLibrary.FunctionalAnalysis
