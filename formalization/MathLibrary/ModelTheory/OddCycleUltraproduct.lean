import MathLibrary.ModelTheory.GraphReachability
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# The ultraproduct of increasing odd cycles is bipartite

A walk in a cycle lifts to steps of size one in the integers. Each prescribed
odd closed-walk length eventually fails in the factors, so Łoś transfers the
whole family of exclusions one sentence at a time.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u

private theorem walk_cycle_displacement {n : ℕ} {a b : Fin (n+2)}
    (p : (SimpleGraph.cycleGraph (n+2)).Walk a b) :
    ∃ d : ℤ, d.natAbs ≤ p.length ∧ d % 2 = (p.length : ℤ) % 2 ∧
      (d : ZMod (n+2)) = ZMod.finEquiv (n+2) a - ZMod.finEquiv (n+2) b := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons u v w edge tail ih =>
    obtain ⟨d, bound, parity, value⟩ := ih
    have step : ∃ s : ℤ, s.natAbs = 1 ∧ s % 2 = 1 ∧
        (s : ZMod (n+2)) = ZMod.finEquiv (n+2) u - ZMod.finEquiv (n+2) v := by
      rcases SimpleGraph.cycleGraph_adj.mp edge with fwd | back
      · refine ⟨1, rfl, rfl, ?_⟩
        rw [← map_sub, fwd, Int.cast_one, map_one]
      · refine ⟨-1, rfl, rfl, ?_⟩
        rw [← neg_sub (ZMod.finEquiv (n+2) v) (ZMod.finEquiv (n+2) u)]
        rw [← map_sub, back, map_one, Int.cast_neg, Int.cast_one]
    obtain ⟨s, sizeStep, parityStep, valueStep⟩ := step
    refine ⟨s+d, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_cons]
      exact (Int.natAbs_add_le s d).trans (by omega)
    · rw [SimpleGraph.Walk.length_cons]
      omega
    · rw [Int.cast_add, valueStep, value, sub_add_sub_cancel]

private theorem no_short_odd_closed_walk {n : ℕ} {a : Fin (n+2)}
    (p : (SimpleGraph.cycleGraph (n+2)).Walk a a) (short : p.length < n+2) :
    ¬ Odd p.length := by
  intro odd
  obtain ⟨d, bound, parity, value⟩ := walk_cycle_displacement p
  rw [sub_self] at value
  have divides : (n+2 : ℤ) ∣ d := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd d (n+2)).mp value
  have nonzero : d.natAbs ≠ 0 := by
    obtain ⟨k, hk⟩ := odd
    intro zero
    have dz : d = 0 := by omega
    omega
  have absolute : n+2 ∣ d.natAbs := by
    have absolute := Int.natAbs_dvd_natAbs.mpr divides
    change (((n+2 : ℕ) : ℤ).natAbs) ∣ d.natAbs at absolute
    simpa only [Int.natAbs_natCast] using absolute
  exact (not_le_of_gt short) ((Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) absolute).trans bound)

private def closedWalkSentence (m : ℕ) : Language.graph.Sentence :=
  let point : Language.graph.Term (Empty ⊕ Fin 1) := Term.var (Sum.inr 0)
  (walkLengthFormula adj m point point).ex

private theorem realize_closedWalkSentence {V : Type} [Language.graph.Structure V]
    (G : SimpleGraph V) (agrees : ∀ x y, Structure.RelMap adj ![x,y] ↔ G.Adj x y) (m : ℕ) :
    V ⊨ closedWalkSentence m ↔ ∃ a : V, HasWalkOfLength G m a a := by
  simp only [closedWalkSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_walkLengthFormula G _ agrees, Term.realize_var, Sum.elim_inr, Fin.snoc_zero]

/-- A graph with no odd closed walk has a two-coloring by parity in each component. -/
theorem bipartite_of_no_odd_closed_walk {V : Type u} (G : SimpleGraph V)
    (noOdd : ∀ a : V, ∀ p : G.Walk a a, ¬ Odd p.length) : G.IsBipartite := by
  classical
  let root (component : G.ConnectedComponent) : V := component.out
  have root_component (component : G.ConnectedComponent) :
      G.connectedComponentMk (root component) = component := component.out_eq
  have reachable (x : V) : G.Reachable (root (G.connectedComponentMk x)) x :=
    SimpleGraph.ConnectedComponent.exact (root_component _)
  let route (x : V) : G.Walk (root (G.connectedComponentMk x)) x :=
    Classical.choice (reachable x)
  let color (x : V) : Fin 2 := ⟨(route x).length % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y edge equal
  have sameRoot : root (G.connectedComponentMk x) = root (G.connectedComponentMk y) :=
    congrArg root (SimpleGraph.ConnectedComponent.sound edge.reachable)
  let yRoute : G.Walk (root (G.connectedComponentMk x)) y := (route y).copy sameRoot.symm rfl
  let closed := ((route x).concat edge).append yRoute.reverse
  have length : closed.length = (route x).length + 1 + (route y).length := by
    simp [closed, yRoute]
  have sameParity : (route x).length % 2 = (route y).length % 2 := congrArg Fin.val equal
  exact noOdd _ closed (Nat.odd_iff.mpr (by omega))

private abbrev OddCycleCarrier (i : ℕ) := Fin (2*i+3)
private def oddCycleFactor (i : ℕ) : SimpleGraph (OddCycleCarrier i) :=
  SimpleGraph.cycleGraph (2*i+3)

private local instance oddCycleStructure (i : ℕ) : Language.graph.Structure (OddCycleCarrier i) :=
  (oddCycleFactor i).structure

private abbrev OddCycleProduct (U : Ultrafilter ℕ) := (U : Filter ℕ).Product OddCycleCarrier

private theorem oddCycleProduct_model (U : Ultrafilter ℕ) :
    OddCycleProduct U ⊨ Theory.simpleGraph := by
  constructor
  intro φ hφ
  exact (Ultraproduct.sentence_realize (M := OddCycleCarrier) (u := U) φ).mpr
    (Eventually.of_forall fun i => by
      haveI : OddCycleCarrier i ⊨ Theory.simpleGraph := Language.simpleGraph_model (oddCycleFactor i)
      exact Theory.realize_sentence_of_mem Theory.simpleGraph hφ)

/-- Math Workspace anchor: h-508d5d8294ba7670 (The odd factors).
Every factor is a nonbipartite simple cycle. -/
theorem odd_cycle_factors_not_bipartite (i : ℕ) : ¬ (oddCycleFactor i).IsBipartite := by
  intro bipartite
  have atMostTwo := bipartite.chromaticNumber_le
  have odd : Odd (2*i+3) := ⟨i+1, by omega⟩
  have needsThree := SimpleGraph.chromaticNumber_cycleGraph_of_odd _ (by omega) odd
  change (SimpleGraph.cycleGraph (2*i+3)).chromaticNumber ≤ 2 at atMostTwo
  rw [needsThree] at atMostTwo
  exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) atMostTwo

/-- Math Workspace anchor: h-508d5d8294ba7670 (The bipartite ultraproduct).
The simple graph interpreted by the ultraproduct of odd cycles is bipartite. -/
theorem odd_cycle_ultraproduct_bipartite {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    letI := oddCycleProduct_model U
    (simpleGraphOfStructure (OddCycleProduct U)).IsBipartite := by
  letI := oddCycleProduct_model U
  let G := simpleGraphOfStructure (OddCycleProduct U)
  apply bipartite_of_no_odd_closed_walk G
  intro a p odd
  have cofiniteTail : ∀ᶠ i : ℕ in U, p.length ≤ i := by
    apply hU
    rw [Nat.cofinite_eq_atTop]
    exact eventually_ge_atTop p.length
  have forbids : ∀ᶠ i : ℕ in U, OddCycleCarrier i ⊨ (closedWalkSentence p.length).not := by
    filter_upwards [cofiniteTail] with i late
    rw [Sentence.realize_not, realize_closedWalkSentence (oddCycleFactor i) (fun _ _ => Iff.rfl)]
    rintro ⟨x, walk, length⟩
    change (SimpleGraph.cycleGraph (2*i+1+2)).Walk x x at walk
    have short : walk.length < 2*i+1+2 := calc
      walk.length = p.length := length
      _ < 2*i+1+2 := by omega
    have walkOdd : Odd walk.length := length.symm ▸ odd
    exact no_short_odd_closed_walk walk short walkOdd
  have excludes := (Ultraproduct.sentence_realize (M := OddCycleCarrier) (u := U)
    (closedWalkSentence p.length).not).mpr forbids
  rw [Sentence.realize_not, realize_closedWalkSentence G (fun _ _ => Iff.rfl)] at excludes
  exact excludes ⟨a,p,rfl⟩

end MathLibrary.ModelTheory
