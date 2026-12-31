import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-! # Height-two rooted probes for degree and neighbor-degree statistics -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph
open scoped BigOperators Polynomial

namespace MathLibrary.Combinatorics.HeightTwoProbe

/-- The nonroot vertices are the leaves of one-edge arms, the middles of
two-edge arms, and the tips of two-edge arms. -/
abbrev Branch (a b : ℕ) := Fin a ⊕ (Fin b ⊕ Fin b)

abbrev Vertex (a b : ℕ) := Option (Branch a b)

private def parent {a b : ℕ} : Branch a b → Vertex a b
  | .inl _ => none
  | .inr (.inl _) => none
  | .inr (.inr j) => some (.inr (.inl j))

private def level {a b : ℕ} : Vertex a b → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

private theorem parent_level_lt {a b : ℕ} (p : Branch a b) :
    level (parent p) < level (some p) := by
  rcases p with p | p
  · change 0 < 1
    decide
  · rcases p with p | p
    · change 0 < 1
      decide
    · change 1 < 2
      decide

private theorem parent_ne {a b : ℕ} (p : Branch a b) : parent p ≠ some p := by
  intro h
  exact (ne_of_lt (parent_level_lt p)) (congrArg level h)

private def parent_edge {a b : ℕ} (p : Branch a b) : Sym2 (Vertex a b) :=
  s(parent p, some p)

/-- The root `none` has `a` one-edge arms and `b` disjoint two-edge arms.

Math Workspace anchor: h-3d155d4e39266975 -/
def probe (a b : ℕ) : SimpleGraph (Vertex a b) :=
  SimpleGraph.fromEdgeSet (Set.range (@parent_edge a b))

private theorem parent_edge_injective (a b : ℕ) : Function.Injective (@parent_edge a b) := by
  intro p q h
  change s(parent p, some p) = s(parent q, some q) at h
  rcases (Sym2.mk_eq_mk_iff (p := (parent p, some p)) (q := (parent q, some q))).mp h with h | h
  · exact Option.some.inj (congrArg Prod.snd h)
  · have hp : level (parent p) = level (some q) := congrArg (level ∘ Prod.fst) h
    have hq : level (some p) = level (parent q) := congrArg (level ∘ Prod.snd) h
    have hp' := parent_level_lt p
    have hq' := parent_level_lt q
    omega

private theorem probe_edgeSet (a b : ℕ) : (probe a b).edgeSet = Set.range (@parent_edge a b) := by
  rw [probe, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ h
  exact parent_ne p (Sym2.mk_isDiag_iff.mp (Sym2.mem_diagSet.mp h))

private theorem parent_adj {a b : ℕ} (p : Branch a b) : (probe a b).Adj (parent p) (some p) :=
  (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨p, rfl⟩, parent_ne p⟩

private def root_walk {a b : ℕ} : (v : Vertex a b) → (probe a b).Walk none v
  | none => .nil
  | some (.inl i) => .cons (parent_adj (.inl i)) .nil
  | some (.inr (.inl j)) => .cons (parent_adj (.inr (.inl j))) .nil
  | some (.inr (.inr j)) =>
      .cons (parent_adj (.inr (.inl j))) (.cons (parent_adj (.inr (.inr j))) .nil)

/-- The probe is an actual finite tree with the stated root and arms.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem probe_is_tree (a b : ℕ) : (probe a b).IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro u v
    exact ⟨(root_walk u).reverse.append (root_walk v)⟩
  · rw [probe_edgeSet, Nat.card_coe_set_eq, Set.ncard_range_of_injective (parent_edge_injective a b)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]

/-- Every vertex has actual graph distance at most two from the root.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem probe_height_le_two (a b : ℕ) (v : Vertex a b) : (probe a b).dist none v ≤ 2 := by
  refine (dist_le (root_walk v)).trans ?_
  cases v with
  | none =>
      change 0 ≤ 2
      decide
  | some p =>
      rcases p with p | p
      · change 1 ≤ 2
        decide
      · rcases p with p | p
        · change 1 ≤ 2
          decide
        · change 2 ≤ 2
          decide

section Counts

variable {V : Type*} (G : SimpleGraph V)

/-- The number of actual graph homomorphisms sending the specified root to `v`.

Math Workspace anchor: h-3d155d4e39266975 -/
noncomputable def rooted_hom_count {U : Type*} (T : SimpleGraph U) (root : U) (v : V) : ℕ :=
  Nat.card {f : T →g G // f root = v}

/-- A two-edge arm chooses a neighbor of the root image and then a neighbor of
that chosen middle image. -/
abbrev TwoStep (v : V) := Σ w : G.neighborSet v, G.neighborSet w.val

private def hom_from_parent_map {a b : ℕ} (f : Vertex a b → V)
    (preserves : ∀ p, G.Adj (f (parent p)) (f (some p))) : probe a b →g G where
  toFun := f
  map_rel' := by
    intro u w h
    obtain ⟨p, he⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
    change s(parent p, some p) = s(u, w) at he
    rcases (Sym2.mk_eq_mk_iff (p := (parent p, some p)) (q := (u, w))).mp he with h | h
    · have hu : parent p = u := congrArg Prod.fst h
      have hw : some p = w := congrArg Prod.snd h
      simpa only [hu, hw] using preserves p
    · have hu : some p = u := congrArg Prod.snd h
      have hw : parent p = w := congrArg Prod.fst h
      simpa only [hu, hw] using (preserves p).symm

private def choices_map {a b : ℕ} {v : V}
    (data : (Fin a → G.neighborSet v) × (Fin b → TwoStep G v)) : Vertex a b → V
  | none => v
  | some (.inl i) => (data.1 i).val
  | some (.inr (.inl j)) => (data.2 j).1.val
  | some (.inr (.inr j)) => (data.2 j).2.val

/-- Homomorphisms with the root image fixed are equivalent to independent
choices of actual one-edge and two-edge arm homomorphisms.

Math Workspace anchor: h-3d155d4e39266975 -/
def probe_rooted_hom_equiv (a b : ℕ) (v : V) :
    {f : probe a b →g G // f none = v} ≃
      (Fin a → G.neighborSet v) × (Fin b → TwoStep G v) where
  toFun f := by
    have fromRoot {x : Vertex a b} (hx : (probe a b).Adj none x) : G.Adj v (f.val x) := by
      have image : G.Adj (f.val none) (f.val x) := f.val.map_adj hx
      rw [f.property] at image
      exact image
    exact ⟨fun i => ⟨f.val (some (.inl i)), fromRoot (parent_adj (.inl i))⟩,
      fun j =>
        ⟨⟨f.val (some (.inr (.inl j))), fromRoot (parent_adj (.inr (.inl j)))⟩,
          ⟨f.val (some (.inr (.inr j))), f.val.map_adj (parent_adj (.inr (.inr j)))⟩⟩⟩
  invFun data := ⟨hom_from_parent_map G (choices_map G data) (by
    rintro (i | j)
    · exact (data.1 i).property
    · rcases j with j | j
      · exact (data.2 j).1.property
      · exact (data.2 j).2.property), rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply RelHom.ext
    intro x
    cases x with
    | none => exact f.property.symm
    | some p =>
        rcases p with p | p
        · rfl
        · rcases p with p | p <;> rfl
  right_inv data := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      rfl
    · funext j
      have arm_eta (arm : TwoStep G v) :
          (⟨⟨arm.1.val, arm.1.property⟩, ⟨arm.2.val, arm.2.property⟩⟩ : TwoStep G v) = arm := by
        rcases arm with ⟨⟨w, hw⟩, ⟨x, hx⟩⟩
        rfl
      exact arm_eta (data.2 j)

variable [Fintype V] [DecidableRel G.Adj]

/-- The sum of the degrees of the actual neighbors of `v`. -/
def neighbor_degree_sum (v : V) : ℕ :=
  ∑ w ∈ G.neighborFinset v, G.degree w

private theorem two_step_card (v : V) : Fintype.card (TwoStep G v) = neighbor_degree_sum G v := by
  rw [Fintype.card_sigma]
  simp only [card_neighborSet_eq_degree, neighbor_degree_sum]
  exact (Finset.sum_subtype (p := (· ∈ G.neighborSet v)) (G.neighborFinset v)
    (fun w => G.mem_neighborFinset v w) (fun w => G.degree w)).symm

/-- Gluing the arms at their common root realizes the monomial in the two
local graph statistics.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem probe_rooted_count (a b : ℕ) (v : V) :
    rooted_hom_count G (probe a b) none v = G.degree v ^ a * neighbor_degree_sum G v ^ b := by
  unfold rooted_hom_count
  rw [Nat.card_congr (probe_rooted_hom_equiv G a b v), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_neighborSet_eq_degree,
    two_step_card]

/-- The one-edge arm and the two-edge arm give the two original statistics.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem singleton_arm_counts (v : V) :
    rooted_hom_count G (probe 1 0) none v = G.degree v ∧
      rooted_hom_count G (probe 0 1) none v = neighbor_degree_sum G v := by
  constructor
  · simp only [probe_rooted_count, pow_one, pow_zero, mul_one]
  · simp only [probe_rooted_count, pow_one, pow_zero, one_mul]

/-- Identifying the roots of the two arm families multiplies their count functions. -/
theorem probe_rooted_count_add (a b c d : ℕ) (v : V) :
    rooted_hom_count G (probe (a + c) (b + d)) none v =
      rooted_hom_count G (probe a b) none v * rooted_hom_count G (probe c d) none v := by
  simp only [probe_rooted_count, pow_add]
  ac_rfl

end Counts

section Interpolation

/-- Use the Lagrange polynomial on the actual degree values. An absent target
value uses the zero polynomial. -/
noncomputable def indicator_polynomial (values : Finset ℕ) (target : ℕ) : ℝ[X] :=
  if target ∈ values then Lagrange.basis values (fun x : ℕ => (x : ℝ)) target else 0

/-- The polynomial is zero when the requested value is absent.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem indicator_polynomial_of_absent (values : Finset ℕ) {target : ℕ} (h : target ∉ values) :
    indicator_polynomial values target = 0 :=
  if_neg h

/-- Each other attained value contributes its normalized linear factor.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem indicator_polynomial_eval_product (values : Finset ℕ) {target : ℕ}
    (h : target ∈ values) (x : ℝ) :
    (indicator_polynomial values target).eval x =
      ∏ i ∈ values.erase target, (x - (i : ℝ)) / ((target : ℝ) - (i : ℝ)) := by
  simp only [indicator_polynomial, if_pos h, Lagrange.basis, Lagrange.basisDivisor,
    Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, div_eq_mul_inv, mul_comm]

/-- On its attained values, the polynomial is the indicator of the requested value.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem indicator_polynomial_eval (values : Finset ℕ) (target x : ℕ) (hx : x ∈ values) :
    (indicator_polynomial values target).eval (x : ℝ) = if x = target then 1 else 0 := by
  by_cases ht : target ∈ values
  · rw [indicator_polynomial, if_pos ht]
    by_cases h : x = target
    · subst x
      rw [if_pos rfl]
      exact Lagrange.eval_basis_self (Nat.cast_injective (R := ℝ)).injOn ht
    · rw [if_neg h]
      exact Lagrange.eval_basis_of_ne (Ne.symm h) hx
  · have hne : x ≠ target := fun h => ht (h ▸ hx)
    simp only [indicator_polynomial_of_absent values ht, Polynomial.eval_zero, if_neg hne]

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The joint indicator is explicitly a finite real linear combination of the
rooted counts of the actual two levels of arms.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem joint_indicator_eq_probe_sum (d₀ e₀ : ℕ) :
    ∃ p q : ℝ[X], ∀ v : V,
      (if G.degree v = d₀ ∧ neighbor_degree_sum G v = e₀ then (1 : ℝ) else 0) =
        ∑ i ∈ p.support, ∑ j ∈ q.support,
          (p.coeff i * q.coeff j) * (rooted_hom_count G (probe i j) none v : ℝ) := by
  let degrees := (Finset.univ : Finset V).image (fun v => G.degree v)
  let neighborDegrees := (Finset.univ : Finset V).image (neighbor_degree_sum G)
  let p := indicator_polynomial degrees d₀
  let q := indicator_polynomial neighborDegrees e₀
  refine ⟨p, q, ?_⟩
  intro v
  have hd : p.eval (G.degree v : ℝ) = if G.degree v = d₀ then 1 else 0 :=
    indicator_polynomial_eval degrees d₀ (G.degree v)
      (Finset.mem_image_of_mem (fun w => G.degree w) (Finset.mem_univ v))
  have he : q.eval (neighbor_degree_sum G v : ℝ) = if neighbor_degree_sum G v = e₀ then 1 else 0 :=
    indicator_polynomial_eval neighborDegrees e₀ (neighbor_degree_sum G v)
      (Finset.mem_image_of_mem (neighbor_degree_sum G) (Finset.mem_univ v))
  calc
    _ = p.eval (G.degree v : ℝ) * q.eval (neighbor_degree_sum G v : ℝ) := by
      rw [hd, he]
      by_cases hx : G.degree v = d₀ <;> by_cases hy : neighbor_degree_sum G v = e₀ <;>
        simp [hx, hy]
    _ = (∑ i ∈ p.support, p.coeff i * (G.degree v : ℝ)^i) *
        (∑ j ∈ q.support, q.coeff j * (neighbor_degree_sum G v : ℝ)^j) := by
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [probe_rooted_count]
      simp only [Nat.cast_mul, Nat.cast_pow]
      ac_rfl

/-- Real-valued count functions of actual finite rooted trees whose vertices
are all at graph distance at most two from their root. -/
def height_two_tree_profiles : Set (V → ℝ) :=
  {F | ∃ (U : Type) (_ : Fintype U) (T : SimpleGraph U) (r : U),
    T.IsTree ∧ (∀ x, T.dist r x ≤ 2) ∧ F = fun v => (rooted_hom_count G T r v : ℝ)}

/-- The source exercise stated as membership in the real linear span of
height-at-most-two rooted tree homomorphism count functions.

Math Workspace anchor: h-3d155d4e39266975 -/
theorem joint_indicator_mem_height_two_span (d₀ e₀ : ℕ) :
    (fun v => if G.degree v = d₀ ∧ neighbor_degree_sum G v = e₀ then (1 : ℝ) else 0) ∈
      Submodule.span ℝ (height_two_tree_profiles G) := by
  obtain ⟨p, q, h⟩ := joint_indicator_eq_probe_sum G d₀ e₀
  have hexpand :
      (fun v => if G.degree v = d₀ ∧ neighbor_degree_sum G v = e₀ then (1 : ℝ) else 0) =
        ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i * q.coeff j) •
          (fun v => (rooted_hom_count G (probe i j) none v : ℝ)) := by
    funext v
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h v
  rw [hexpand]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  refine Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  exact ⟨Vertex i j, inferInstance, probe i j, none, probe_is_tree i j, probe_height_le_two i j, rfl⟩

end Interpolation

end MathLibrary.Combinatorics.HeightTwoProbe
