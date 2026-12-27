import MathLibrary.Logic.CommonKnowledge

/-!
# Iteration of the knowledge fixed-point operator

Starting with all worlds, one step checks the event and each subsequent step
adds one to the path length being checked. For the full event, fixed points
are exactly unions of reachability components on a reflexive symmetric frame.
-/

set_option autoImplicit false

namespace MathLibrary.Logic

open Relation
open Function

universe u
variable {World : Type u} {r : World → World → Prop}

/-- Math Workspace anchor: h-a12c2d60857f0f9b (Monotonicity of the knowledge operators). -/
theorem knowledge_mono : Monotone (knowledge r) := by
  intro X Y subset w h z edge
  exact subset (h z edge)

/-- Math Workspace anchor: h-a12c2d60857f0f9b (Monotonicity of the knowledge operators). -/
theorem knowledge_step_mono (event : Set World) : Monotone (knowledgeStep r event) := by
  intro X Y subset w h
  exact ⟨h.1, knowledge_mono subset h.2⟩

/-- Math Workspace anchor: h-710643c37994c8e1 (The empty fixed point).
The self-loop at a world prevents knowledge of the empty event there. -/
theorem knowledge_step_empty (reflexive : Reflexive r) (event : Set World) :
    knowledgeStep r event ∅ = ∅ := by
  ext w
  exact ⟨fun h => h.2 w (reflexive w), fun h => h.elim⟩

theorem knowledge_step_from_univ (event : Set World) :
    knowledgeStep r event Set.univ = event := by
  ext w
  exact ⟨And.left, fun h => ⟨h, fun z _ => Set.mem_univ z⟩⟩

/-- Math Workspace anchor: h-b47df3e809c2ccf4 (Finite approximants from the full frame).
After k+1 steps, every path of length at most k has its endpoint in the event. -/
theorem knowledge_step_iterate_iff (event : Set World) (k : ℕ) (start : World) :
    start ∈ (knowledgeStep r event)^[k + 1] Set.univ ↔
      ∀ n ≤ k, ∀ z, ExactPath r n start z → z ∈ event := by
  induction k generalizing start with
  | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply, knowledge_step_from_univ]
      constructor
      · intro h n small z path
        have zero : n = 0 := Nat.eq_zero_of_le_zero small
        subst n
        cases path
        exact h
      · intro h
        exact h 0 (Nat.le_refl 0) start (.nil start)
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · intro h n small z path
        cases n with
        | zero =>
            cases path
            exact h.1
        | succ n =>
            cases path with
            | cons edge tail => exact (ih _).mp (h.2 _ edge) n (Nat.le_of_succ_le_succ small) z tail
      · intro h
        refine ⟨h 0 (Nat.zero_le _) start (.nil start), ?_⟩
        intro next edge
        apply (ih next).mpr
        intro n small z tail
        exact h (n + 1) (Nat.succ_le_succ small) z (.cons edge tail)

/-- Math Workspace anchor: h-b47df3e809c2ccf4 (Finite approximants from the full frame).
At or above the finite cardinal bound, the approximants equal the common knowledge event. -/
theorem knowledge_step_iterate_eq_common [Fintype World]
    (symmetric : Symmetric r) (event : Set World) {N : ℕ}
    (positive : 0 < N) (bound : Fintype.card World ≤ N) :
    (knowledgeStep r event)^[N] Set.univ = commonKnowledge r event := by
  ext start
  have endpoint := knowledge_step_iterate_iff (r := r) event (N - 1) start
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt positive)] at endpoint
  constructor
  · intro h z reach
    obtain ⟨n, short, path⟩ := exists_short_path symmetric bound reach
    exact endpoint.mp h n short z path
  · intro common
    apply endpoint.mpr
    intro n _ z path
    exact common z (reachable_iff_exists_exact_path.mpr ⟨n, path⟩)

theorem knowledge_step_univ_fixed_iff_closed (reflexive : Reflexive r)
    (candidate : Set World) :
    knowledgeStep r Set.univ candidate = candidate ↔
      ∀ x ∈ candidate, ∀ y, ReflTransGen r x y → y ∈ candidate := by
  constructor
  · intro fixed x hx y path
    have next {a b : World} (ha : a ∈ candidate) (step : r a b) : b ∈ candidate := by
      have h : a ∈ knowledgeStep r Set.univ candidate := by rwa [fixed]
      exact h.2 b step
    induction path with
    | refl => exact hx
    | tail _ step ih => exact next ih step
  · intro closed
    ext x
    exact ⟨fun h => h.2 x (reflexive x),
      fun h => ⟨Set.mem_univ x, fun y step => closed x h y (.single step)⟩⟩

/-- Math Workspace anchor: h-7f201b77d269fc83 (Fixed points as component unions).
Represent a union by choosing a set of reachability-component representatives. -/
theorem knowledge_step_univ_fixed_iff_union (reflexive : Reflexive r)
    (candidate : Set World) :
    knowledgeStep r Set.univ candidate = candidate ↔
      ∃ reps : Set World, candidate = {z | ∃ x ∈ reps, ReflTransGen r x z} := by
  rw [knowledge_step_univ_fixed_iff_closed reflexive]
  constructor
  · intro closed
    refine ⟨candidate, ?_⟩
    ext z
    exact ⟨fun h => ⟨z, h, .refl⟩, fun ⟨x, hx, path⟩ => closed x hx z path⟩
  · rintro ⟨reps, rfl⟩ x ⟨a, ha, first⟩ y second
    exact ⟨a, ha, first.trans second⟩

end MathLibrary.Logic
