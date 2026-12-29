import MathLibrary.NetworkFlow.ResidualCostOptimality
import Mathlib.Data.ENat.Lattice

/-! # Distance monotonicity under shortest residual augmentation -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

open Quiver

variable {V E : Type*} (G : Network V E)

/-- Usable labelled residual arrows for a network whose lower bounds are zero. -/
abbrev CapacityResidualArrow (cap f : E → ℝ) (v w : V) :=
  @Quiver.Hom V (G.cost_residual_quiver (fun _ => 0) cap f) v w

/-- Residual paths retaining the identities and orientations of all original arcs. -/
abbrev CapacityResidualPath (cap f : E → ℝ) (s t : V) :=
  G.CostResidualPath (fun _ => 0) cap f s t

/-- The distance counts edges and takes value infinity when the residual path set is empty.

Math Workspace anchor: h-979a6c7f20d93e53 -/
noncomputable def residual_distance (cap f : E → ℝ) (s t : V) : ℕ∞ :=
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  sInf {n : ℕ∞ | ∃ p : G.CapacityResidualPath cap f s t, n = p.length}

theorem residual_distance_le_length {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    G.residual_distance cap f s t ≤ p.length :=
  sInf_le ⟨p, rfl⟩

/-- A witness path and a lower bound on every path length determine the residual distance. -/
theorem residual_distance_eq_of_length_minimal {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t)
    (minimal : letI := G.cost_residual_quiver (fun _ => 0) cap f
      ∀ q : G.CapacityResidualPath cap f s t, p.length ≤ q.length) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    G.residual_distance cap f s t = p.length := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  refine le_antisymm (G.residual_distance_le_length p) ?_
  apply le_sInf
  rintro n ⟨q, rfl⟩
  exact_mod_cast minimal q

/-- A shortest augmenting path is simple and has the least length among simple residual paths.

Math Workspace anchor: h-979a6c7f20d93e53 -/
def IsShortestAugmentingPath {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) : Prop :=
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  p.vertices.Nodup ∧
    ∀ q : G.CapacityResidualPath cap f s t, q.vertices.Nodup → p.length ≤ q.length

private theorem unit_cost_eq_length {A : Type*} [Quiver A] {v w : A} (p : Path v w) :
    p.addWeight (fun {_ _} _ => (1 : ℝ)) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- Minimizing length among simple paths also minimizes it among walks.

Math Workspace anchor: h-979a6c7f20d93e53 -/
theorem shortest_augmenting_path_le_length {cap f : E → ℝ} {s t : V}
    {p : G.CapacityResidualPath cap f s t} (shortest : G.IsShortestAugmentingPath p)
    (q : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    p.length ≤ q.length := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  have no_negative : NoNegativeCycles (V := V) (fun {_ _} _ => (1 : ℝ)) := by
    intro v r _
    rw [unit_cost_eq_length]
    exact_mod_cast Nat.zero_le r.length
  obtain ⟨r, simple, cost_bound⟩ := exists_simple_path_le_weight no_negative q
  rw [unit_cost_eq_length, unit_cost_eq_length] at cost_bound
  exact (shortest.2 r simple).trans (by exact_mod_cast cost_bound)

/-- An occurrence includes the exact residual label and the paths before and after that edge. -/
private def UsesResidualLabel {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) (label : E ⊕ E) : Prop :=
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  ∃ (v w : V) (initial : Path s v) (arc : v ⟶ w) (rest : Path w t),
    arc.val = label ∧ p = (initial.cons arc).comp rest

private theorem uses_last {cap f : E → ℝ} {s v w : V}
    (p : G.CapacityResidualPath cap f s v) (a : G.CapacityResidualArrow cap f v w) :
    G.UsesResidualLabel
      (@Path.cons V (G.cost_residual_quiver (fun _ => 0) cap f) s v w p a) a.val := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  exact ⟨v, w, p, a, Path.nil, rfl, by simp⟩

private theorem uses_after_append {cap f : E → ℝ} {s v w : V}
    {p : G.CapacityResidualPath cap f s v} {label : E ⊕ E}
    (used : G.UsesResidualLabel p label) (a : G.CapacityResidualArrow cap f v w) :
    G.UsesResidualLabel
      (@Path.cons V (G.cost_residual_quiver (fun _ => 0) cap f) s v w p a) label := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  obtain ⟨u, x, initial, arc, rest, same, rfl⟩ := used
  exact ⟨u, x, initial, arc, rest.cons a, same, by simp⟩

variable [DecidableEq E]

private theorem used_labels_of_adjustment_sign {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) (e : E) :
    (0 < G.residual_path_adjustment p e → G.UsesResidualLabel p (.inl e)) ∧
      (G.residual_path_adjustment p e < 0 → G.UsesResidualLabel p (.inr e)) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => simp [residual_path_adjustment]
  | cons p a ih =>
      rw [G.residual_path_adjustment_cons]
      constructor
      · intro positive
        by_cases last : a.val = .inl e
        · exact last ▸ G.uses_last p a
        · have nonpositive : residual_unit_adjustment a.val e ≤ 0 := by
            cases h : a.val with
            | inl edge =>
                have different : edge ≠ e := by simpa [h] using last
                simp [residual_unit_adjustment, different.symm]
            | inr edge =>
                by_cases same : e = edge <;> norm_num [h, residual_unit_adjustment, same]
          exact G.uses_after_append (ih.1 (by linarith)) a
      · intro negative
        by_cases last : a.val = .inr e
        · exact last ▸ G.uses_last p a
        · have nonnegative : 0 ≤ residual_unit_adjustment a.val e := by
            cases h : a.val with
            | inl edge =>
                by_cases same : e = edge <;> norm_num [h, residual_unit_adjustment, same]
            | inr edge =>
                have different : edge ≠ e := by simpa [h] using last
                simp [residual_unit_adjustment, different.symm]
          exact G.uses_after_append (ih.2 (by linarith)) a

/-- The actual signed advance of each original arc along the chosen residual path.

Math Workspace anchor: h-979a6c7f20d93e53 -/
def augmented_flow {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) (r : ℝ) (e : E) : ℝ :=
  f e + r * G.residual_path_adjustment p e

private theorem new_arrow_old_or_reverse_used {cap f : E → ℝ} {s t v w : V}
    (p : G.CapacityResidualPath cap f s t) {r : ℝ} (positive : 0 < r)
    (a : G.CapacityResidualArrow cap (G.augmented_flow p r) v w) :
    0 < cost_residual_capacity (fun _ => 0) cap f a.val ∨
      G.UsesResidualLabel p a.val.swap := by
  obtain ⟨label, active, _, _⟩ := a
  by_cases old : 0 < cost_residual_capacity (fun _ => 0) cap f label
  · exact Or.inl old
  · right
    cases label with
    | inl e =>
        change 0 < cap e - (f e + r * G.residual_path_adjustment p e) at active
        change ¬ 0 < cap e - f e at old
        apply (G.used_labels_of_adjustment_sign p e).2
        by_contra! nonnegative
        linarith [mul_nonneg positive.le nonnegative]
    | inr e =>
        change 0 < f e + r * G.residual_path_adjustment p e - 0 at active
        change ¬ 0 < f e - 0 at old
        apply (G.used_labels_of_adjustment_sign p e).1
        by_contra! nonpositive
        linarith [mul_nonpos_of_nonneg_of_nonpos positive.le nonpositive]

omit [DecidableEq E] in
private theorem endpoints_swapped (a : E ⊕ E) :
    G.cost_residual_network.tail a.swap = G.cost_residual_network.head a ∧
    G.cost_residual_network.head a.swap = G.cost_residual_network.tail a := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- Every new residual walk from the source admits an old residual walk of no greater length
when the original push uses a shortest augmenting path.

Math Workspace anchor: h-979a6c7f20d93e53 -/
theorem exists_old_path_le_length_of_shortest_augmentation {cap f : E → ℝ} {s t v : V}
    {p : G.CapacityResidualPath cap f s t} (shortest : G.IsShortestAugmentingPath p)
    {r : ℝ} (positive : 0 < r) (walk : G.CapacityResidualPath cap (G.augmented_flow p r) s v) :
    ∃ old : G.CapacityResidualPath cap f s v,
      @Path.length V (G.cost_residual_quiver (fun _ => 0) cap f) s v old ≤
      @Path.length V (G.cost_residual_quiver (fun _ => 0) cap (G.augmented_flow p r)) s v walk := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction walk with
  | nil => exact ⟨Path.nil, le_rfl⟩
  | @cons x y walk a ih =>
      obtain ⟨old, bound⟩ := ih
      rcases G.new_arrow_old_or_reverse_used p positive a with stays | reversed
      · let same : x ⟶ y := ⟨a.val, stays, a.property.2.1, a.property.2.2⟩
        exact ⟨old.cons same, Nat.succ_le_succ bound⟩
      · obtain ⟨u, w, initial, step, rest, step_label, path_split⟩ := reversed
        have from_eq : u = y := step.property.2.1.symm.trans <| calc
          G.cost_residual_network.tail step.val =
              G.cost_residual_network.tail a.val.swap := congrArg _ step_label
          _ = G.cost_residual_network.head a.val := (G.endpoints_swapped a.val).1
          _ = y := a.property.2.2
        have to_eq : w = x := step.property.2.2.symm.trans <| calc
          G.cost_residual_network.head step.val =
              G.cost_residual_network.head a.val.swap := congrArg _ step_label
          _ = G.cost_residual_network.tail a.val := (G.endpoints_swapped a.val).2
          _ = x := a.property.2.1
        subst u w
        have compare := G.shortest_augmenting_path_le_length shortest (old.comp rest)
        rw [path_split, Path.length_comp, Path.length_comp, Path.length_cons] at compare
        refine ⟨initial, ?_⟩
        rw [@Path.length_cons V (G.cost_residual_quiver (fun _ => 0) cap
          (G.augmented_flow p r)) s x y walk a]
        omega

/-- Shortest residual augmentation cannot decrease any distance from the source.

Math Workspace anchor: h-979a6c7f20d93e53 -/
theorem residual_distance_le_after_shortest_augmentation {cap f : E → ℝ} {s t v : V}
    {p : G.CapacityResidualPath cap f s t} (shortest : G.IsShortestAugmentingPath p)
    {r : ℝ} (positive : 0 < r) :
    G.residual_distance cap f s v ≤ G.residual_distance cap (G.augmented_flow p r) s v := by
  apply le_sInf
  intro d mem
  obtain ⟨walk, rfl⟩ := mem
  obtain ⟨old, length_bound⟩ :=
    G.exists_old_path_le_length_of_shortest_augmentation shortest positive walk
  exact (G.residual_distance_le_length old).trans (by exact_mod_cast length_bound)

end MathLibrary.NetworkFlow.Network
