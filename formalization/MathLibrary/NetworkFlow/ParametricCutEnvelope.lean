import MathLibrary.NetworkFlow.TerminalParametricMinCuts
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-! # Affine cut lines and their finite lower envelope -/

set_option autoImplicit false
set_option warningAsError true

open Set

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- The slope is the sum of the slopes on the actual leaving arcs.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
def cutLineSlope (slope : E → ℝ) (S : Finset V) : ℝ := G.cut_capacity slope S

/-- The intercept is measured at parameter zero.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
def cutLineIntercept (base slope : E → ℝ) (origin : ℝ) (S : Finset V) : ℝ :=
  G.cut_capacity base S - origin * G.cutLineSlope slope S

/-- The affine continuation of the capacity of a fixed labelled cut.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
def cutLine (base slope : E → ℝ) (origin : ℝ) (S : Finset V) (x : ℝ) : ℝ :=
  G.cutLineIntercept base slope origin S + x * G.cutLineSlope slope S

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem cutLine_eq_capacity (base slope : E → ℝ) (origin : ℝ) (S : Finset V) (x : ℝ) :
    G.cutLine base slope origin S x = G.cut_capacity (parametricCapacity base slope origin x) S := by
  rw [G.cut_capacity_parametric_affine]
  unfold cutLine cutLineIntercept cutLineSlope
  ring

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem cutLine_continuous (base slope : E → ℝ) (origin : ℝ) (S : Finset V) :
    Continuous (G.cutLine base slope origin S) := by
  unfold cutLine
  fun_prop

/-- The unique crossing whenever the slopes differ.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
noncomputable def cutLineIntersection (base slope : E → ℝ) (origin : ℝ) (S U : Finset V) : ℝ :=
  (G.cutLineIntercept base slope origin U - G.cutLineIntercept base slope origin S) /
    (G.cutLineSlope slope S - G.cutLineSlope slope U)

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem cutLine_eq_iff_intersection {base slope : E → ℝ} {origin : ℝ} {S U : Finset V}
    (different : G.cutLineSlope slope S ≠ G.cutLineSlope slope U) (x : ℝ) :
    G.cutLine base slope origin S x = G.cutLine base slope origin U x ↔
      x = G.cutLineIntersection base slope origin S U := by
  rw [cutLineIntersection, eq_div_iff (sub_ne_zero.mpr different)]
  unfold cutLine
  constructor <;> intro h <;> linear_combination h

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem cutLine_eq_of_two_agreements {base slope : E → ℝ} {origin a b : ℝ} {S U : Finset V}
    (separate : a ≠ b)
    (ha : G.cutLine base slope origin S a = G.cutLine base slope origin U a)
    (hb : G.cutLine base slope origin S b = G.cutLine base slope origin U b) :
    G.cutLine base slope origin S = G.cutLine base slope origin U := by
  by_cases same : G.cutLineSlope slope S = G.cutLineSlope slope U
  · unfold cutLine at ha ⊢
    rw [same] at ha ⊢
    have h := add_right_cancel ha
    rw [h]
  · have h₁ := (G.cutLine_eq_iff_intersection same a).mp ha
    have h₂ := (G.cutLine_eq_iff_intersection same b).mp hb
    exact False.elim (separate (h₁.trans h₂.symm))

variable [Fintype V]

/-- The finite family of actual source sides that separate the terminals.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
def legalSourceSides (s t : V) : Finset (Finset V) :=
  Finset.univ.filter fun S => s ∈ S ∧ t ∉ S

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem mem_legalSourceSides {s t : V} {S : Finset V} :
    S ∈ legalSourceSides s t ↔ s ∈ S ∧ t ∉ S := by
  simp [legalSourceSides]

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem legalSourceSides_nonempty {s t : V} (distinct : s ≠ t) : (legalSourceSides s t).Nonempty :=
  ⟨{s}, mem_legalSourceSides.mpr ⟨by simp, by simpa using distinct.symm⟩⟩

/-- The pointwise minimum of all the actual cut lines.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
noncomputable def parametricMinimumValue {s t : V} (distinct : s ≠ t)
    (base slope : E → ℝ) (origin x : ℝ) : ℝ :=
  (legalSourceSides s t).inf' (legalSourceSides_nonempty distinct)
    (fun S => G.cutLine base slope origin S x)

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem parametricMinimumValue_le {s t : V} (distinct : s ≠ t)
    (base slope : E → ℝ) (origin x : ℝ) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.parametricMinimumValue distinct base slope origin x ≤ G.cutLine base slope origin S x :=
  Finset.inf'_le _ (mem_legalSourceSides.mpr ⟨hs, ht⟩)

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem minimum_cut_iff_line_attains {s t : V} (distinct : s ≠ t)
    (base slope : E → ℝ) (origin x : ℝ) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.IsMinimumCut s t (parametricCapacity base slope origin x) S ↔
      G.cutLine base slope origin S x = G.parametricMinimumValue distinct base slope origin x := by
  constructor
  · intro h
    apply le_antisymm _ (G.parametricMinimumValue_le distinct base slope origin x hs ht)
    apply Finset.le_inf'
    intro U hu
    obtain ⟨h₁, h₂⟩ := mem_legalSourceSides.mp hu
    simpa only [G.cutLine_eq_capacity] using h.2.2 U h₁ h₂
  · intro h
    refine ⟨hs, ht, fun U h₁ h₂ => ?_⟩
    rw [← G.cutLine_eq_capacity, ← G.cutLine_eq_capacity, h]
    exact G.parametricMinimumValue_le distinct base slope origin x h₁ h₂

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem parametricMinimumValue_continuous {s t : V} (distinct : s ≠ t)
    (base slope : E → ℝ) (origin : ℝ) :
    Continuous (G.parametricMinimumValue distinct base slope origin) := by
  unfold parametricMinimumValue
  exact Continuous.finset_inf'_apply (legalSourceSides_nonempty distinct)
    (fun S _ => G.cutLine_continuous base slope origin S)

/-- Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem parametricMinimumValue_concave {s t : V} (distinct : s ≠ t)
    (base slope : E → ℝ) (origin : ℝ) :
    ConcaveOn ℝ Set.univ (G.parametricMinimumValue distinct base slope origin) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ w z hw hz sumWeights
  simp only [smul_eq_mul]
  apply Finset.le_inf'
  intro S hS
  obtain ⟨hs, ht⟩ := mem_legalSourceSides.mp hS
  have boundA := G.parametricMinimumValue_le distinct base slope origin a hs ht
  have boundB := G.parametricMinimumValue_le distinct base slope origin b hs ht
  calc
    _ ≤ w * G.cutLine base slope origin S a + z * G.cutLine base slope origin S b :=
      add_le_add (mul_le_mul_of_nonneg_left boundA hw) (mul_le_mul_of_nonneg_left boundB hz)
    _ = G.cutLine base slope origin S (w * a + z * b) := by
      unfold cutLine
      linear_combination G.cutLineIntercept base slope origin S * sumWeights

/-- All finite candidate crossings between nonparallel lines of legal cuts.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
noncomputable def cutLineCrossings (s t : V) (base slope : E → ℝ) (origin : ℝ) : Finset ℝ := by
  classical
  exact ((legalSourceSides s t ×ˢ legalSourceSides s t).filter
    fun pair => G.cutLineSlope slope pair.1 ≠ G.cutLineSlope slope pair.2).image
      fun pair => G.cutLineIntersection base slope origin pair.1 pair.2

/-- On each interval free of the finitely many candidate crossings, a single
actual cut line gives the minimum everywhere.

Math Workspace anchor: h-a5575bd4b5d1c67c -/
theorem parametricMinimumValue_affine_away_from_crossings {s t : V} (distinct : s ≠ t)
    (base slope : E → ℝ) (origin : ℝ) {I : Set ℝ} (connected : I.OrdConnected)
    (nonempty : I.Nonempty)
    (avoids : ∀ x ∈ I, x ∉ G.cutLineCrossings s t base slope origin) :
    ∃ S ∈ legalSourceSides s t, Set.EqOn (G.parametricMinimumValue distinct base slope origin)
      (G.cutLine base slope origin S) I := by
  classical
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨S, hS, atA⟩ := Finset.exists_mem_eq_inf' (f := fun U => G.cutLine base slope origin U a)
    (legalSourceSides_nonempty distinct)
  refine ⟨S, hS, ?_⟩
  intro b hb
  obtain ⟨U, hU, atB⟩ := Finset.exists_mem_eq_inf' (f := fun W => G.cutLine base slope origin W b)
    (legalSourceSides_nonempty distinct)
  change G.parametricMinimumValue distinct base slope origin a = _ at atA
  change G.parametricMinimumValue distinct base slope origin b = _ at atB
  obtain ⟨hs, ht⟩ := mem_legalSourceSides.mp hS
  obtain ⟨hu, hv⟩ := mem_legalSourceSides.mp hU
  have atMost := G.parametricMinimumValue_le distinct base slope origin b hs ht
  by_contra different
  have betterAtB := lt_of_le_of_ne atMost different
  have diffA : G.cutLine base slope origin S a - G.cutLine base slope origin U a ≤ 0 :=
    sub_nonpos.mpr (atA ▸ G.parametricMinimumValue_le distinct base slope origin a hu hv)
  have diffB : 0 ≤ G.cutLine base slope origin S b - G.cutLine base slope origin U b :=
    sub_nonneg.mpr (atB ▸ betterAtB.le)
  have slopes : G.cutLineSlope slope S ≠ G.cutLineSlope slope U := by
    intro h
    rw [atB] at betterAtB
    unfold cutLine at diffA betterAtB
    rw [h] at diffA betterAtB
    linarith only [diffA, betterAtB]
  let f := fun x => G.cutLine base slope origin S x - G.cutLine base slope origin U x
  have cont : Continuous f := (G.cutLine_continuous base slope origin S).sub
    (G.cutLine_continuous base slope origin U)
  have hit : ∃ x ∈ I, f x = 0 := by
    rcases le_total a b with hab | hba
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab cont.continuousOn ⟨diffA, diffB⟩
      exact ⟨x, connected.out ha hb hx, hx0⟩
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hba cont.continuousOn ⟨diffA, diffB⟩
      exact ⟨x, connected.out hb ha hx, hx0⟩
  obtain ⟨x, hx, hx0⟩ := hit
  apply avoids x hx
  unfold cutLineCrossings
  refine Finset.mem_image.mpr ⟨(S, U), Finset.mem_filter.mpr ⟨?_, slopes⟩, ?_⟩
  · exact Finset.mem_product.mpr ⟨hS, hU⟩
  · exact ((G.cutLine_eq_iff_intersection slopes x).mp (sub_eq_zero.mp hx0)).symm

/-- The least source side, extracted from a maximum feasible flow in the actual network.

Math Workspace anchor: h-4e53f12e0dde5b6f -/
noncomputable def leastCutSide (s t : V) (cap : E → ℝ) (nonnegative : ∀ e, 0 ≤ cap e) : Finset V :=
  G.residual_source_set cap (Classical.choose (G.exists_maximum_flow s t cap nonnegative)) s

/-- Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem leastCutSide_spec {s t : V} (distinct : s ≠ t) (cap : E → ℝ) (nonnegative : ∀ e, 0 ≤ cap e) :
    IsLeast {S | G.IsMinimumCut s t cap S} (G.leastCutSide s t cap nonnegative) := by
  obtain ⟨minimal, _, allCuts⟩ := G.minimum_cut_source_extremes distinct
    (Classical.choose_spec (G.exists_maximum_flow s t cap nonnegative))
  exact ⟨minimal, fun _ h => (allCuts _ h).1⟩

end MathLibrary.NetworkFlow.Network

namespace MathLibrary.NetworkFlow

/-- An actual terminal-parametric capacity family on a closed interval.

Math Workspace anchor: h-4e53f12e0dde5b6f -/
structure TerminalParametricProblem {V E : Type*} (G : Network V E) [Fintype E] where
  source : V
  sink : V
  distinct : source ≠ sink
  origin : ℝ
  finish : ℝ
  ordered : origin ≤ finish
  base : E → ℝ
  slope : E → ℝ
  profile : G.TerminalSlopeProfile source sink slope
  nonnegative : ∀ x ∈ Set.Icc origin finish, ∀ e, 0 ≤ Network.parametricCapacity base slope origin x e

namespace TerminalParametricProblem

variable {V E : Type*} [Fintype E] [DecidableEq V] [Fintype V]
  {G : Network V E} (P : TerminalParametricProblem G)

/-- Math Workspace anchor: h-4e53f12e0dde5b6f -/
abbrev Params : Type := Set.Icc P.origin P.finish

/-- Query the actual least minimum-cut source side at a permitted parameter.

Math Workspace anchor: h-4e53f12e0dde5b6f -/
noncomputable def leastSide (x : P.Params) : Finset V :=
  G.leastCutSide P.source P.sink (Network.parametricCapacity P.base P.slope P.origin x)
    (P.nonnegative x x.property)

/-- Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem leastSide_spec (x : P.Params) :
    IsLeast {S | G.IsMinimumCut P.source P.sink (Network.parametricCapacity P.base P.slope P.origin x) S}
      (P.leastSide x) :=
  G.leastCutSide_spec P.distinct _ (P.nonnegative x x.property)

/-- Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem leastSide_mono : Monotone P.leastSide := by
  intro a b hab
  rcases lt_or_eq_of_le hab with earlier | equal
  · apply G.terminal_parametric_least_subset P.profile _ (origin := P.origin) earlier
      (P.leastSide_spec a) (P.leastSide_spec b).1
    simpa only [Network.parametricCapacity_at_origin] using
      P.nonnegative P.origin ⟨le_rfl, P.ordered⟩
  · exact equal ▸ le_rfl

/-- All distinct canonical source sides attained on the parameter interval.

Math Workspace anchor: h-4e53f12e0dde5b6f -/
noncomputable def leastSides : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S => ∃ x : P.Params, P.leastSide x = S

/-- Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem mem_leastSides {S : Finset V} : S ∈ P.leastSides ↔ ∃ x : P.Params, P.leastSide x = S := by
  classical
  simp [leastSides]

/-- Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem leastSides_card_le : P.leastSides.card ≤ Fintype.card V - 2 + 1 := by
  have sameSize : Set.InjOn (fun S : Finset V => S.card) (↑P.leastSides : Set (Finset V)) := by
    intro S hs U hu equal
    obtain ⟨x, rfl⟩ := P.mem_leastSides.mp hs
    obtain ⟨y, rfl⟩ := P.mem_leastSides.mp hu
    rcases le_total x y with hxy | hyx
    · exact Finset.eq_of_subset_of_card_le (P.leastSide_mono hxy) equal.ge
    · exact (Finset.eq_of_subset_of_card_le (P.leastSide_mono hyx) equal.le).symm
  have sizes : P.leastSides.image Finset.card ⊆ Finset.Icc 1 (Fintype.card V - 1) := by
    intro k hk
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨x, rfl⟩ := P.mem_leastSides.mp hS
    have minCut := (P.leastSide_spec x).1
    have left : 1 ≤ (P.leastSide x).card := Finset.card_pos.mpr ⟨P.source, minCut.1⟩
    have strict : P.leastSide x ⊂ (Finset.univ : Finset V) := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun equal => minCut.2.1 (equal ▸ Finset.mem_univ _)⟩
    have right := Finset.card_lt_card strict
    rw [Finset.card_univ] at right
    apply Finset.mem_Icc.mpr
    omega
  have total := Finset.card_le_card sizes
  rw [Finset.card_image_of_injOn sameSize, Nat.card_Icc] at total
  omega

/-- Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem leastSide_constant_between {a b x : P.Params} (left : a ≤ x) (right : x ≤ b)
    (equal : P.leastSide a = P.leastSide b) : P.leastSide x = P.leastSide a :=
  Finset.Subset.antisymm (equal ▸ P.leastSide_mono right) (P.leastSide_mono left)

/-- A value segment has positive length and is realized by an actual legal cut
throughout its closed interval.

Math Workspace anchor: h-4e53f12e0dde5b6f -/
structure ValuePiece where
  left : P.Params
  right : P.Params
  positive : left < right
  side : Finset V
  source_mem : P.source ∈ side
  sink_not_mem : P.sink ∉ side
  realizes : ∀ x : ℝ, x ∈ Set.Icc (left : ℝ) (right : ℝ) →
    G.cutLine P.base P.slope P.origin side x =
      G.parametricMinimumValue P.distinct P.base P.slope P.origin x

/-- The canonical cut chosen at an interior midpoint realizes the same affine line.

Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem leastSide_midpoint_line (piece : P.ValuePiece) :
    let mid : P.Params := ⟨((piece.left : ℝ) + (piece.right : ℝ)) / 2,
      ⟨by linarith only [piece.left.property.1, piece.right.property.1],
        by linarith only [piece.left.property.2, piece.right.property.2]⟩⟩
    G.cutLine P.base P.slope P.origin (P.leastSide mid) = G.cutLine P.base P.slope P.origin piece.side := by
  intro mid
  let a : ℝ := piece.left
  let b : ℝ := piece.right
  let A := G.cutLine P.base P.slope P.origin (P.leastSide mid)
  let B := G.cutLine P.base P.slope P.origin piece.side
  have ab : a < b := piece.positive
  have hleft : B a ≤ A a := by
    change G.cutLine P.base P.slope P.origin piece.side a ≤ _
    rw [piece.realizes a ⟨le_rfl, ab.le⟩]
    exact G.parametricMinimumValue_le P.distinct P.base P.slope P.origin a
      (P.leastSide_spec mid).1.1 (P.leastSide_spec mid).1.2.1
  have hright : B b ≤ A b := by
    change G.cutLine P.base P.slope P.origin piece.side b ≤ _
    rw [piece.realizes b ⟨ab.le, le_rfl⟩]
    exact G.parametricMinimumValue_le P.distinct P.base P.slope P.origin b
      (P.leastSide_spec mid).1.1 (P.leastSide_spec mid).1.2.1
  have midVal : (mid : ℝ) = (a + b) / 2 := rfl
  have middle : A mid = B mid := by
    have optimal := (G.minimum_cut_iff_line_attains P.distinct P.base P.slope P.origin mid
      (P.leastSide_spec mid).1.1 (P.leastSide_spec mid).1.2.1).mp (P.leastSide_spec mid).1
    refine optimal.trans (piece.realizes mid ?_).symm
    rw [midVal]
    constructor <;> linarith only [ab]
  have affineGap : 2 * (A mid - B mid) = (A a - B a) + (A b - B b) := by
    change 2 * (A (mid : ℝ) - B (mid : ℝ)) = _
    rw [midVal]
    dsimp only [A, B, Network.cutLine]
    ring
  exact G.cutLine_eq_of_two_agreements ab.ne
    (show A a = B a by linarith only [hleft, hright, middle, affineGap])
    (show A b = B b by linarith only [hleft, hright, middle, affineGap])

/-- Any ordered collection of positive-length pieces with distinct adjacent
affine lines has the asserted bound after merging adjacent identical lines.

Math Workspace anchor: h-4e53f12e0dde5b6f -/
theorem merged_valuePiece_count_le {n : ℕ} (piece : Fin n → P.ValuePiece)
    (ordered : ∀ i j : Fin n, i < j → (piece i).right ≤ (piece j).left)
    (merged : ∀ i j : Fin n, j.val = i.val + 1 →
      G.cutLine P.base P.slope P.origin (piece i).side ≠
        G.cutLine P.base P.slope P.origin (piece j).side) :
    n ≤ Fintype.card V - 2 + 1 := by
  let mid (i : Fin n) : P.Params := ⟨((piece i).left.val + (piece i).right.val) / 2,
    ⟨by linarith only [(piece i).left.property.1, (piece i).right.property.1],
      by linarith only [(piece i).left.property.2, (piece i).right.property.2]⟩⟩
  have strictly : StrictMono mid := by
    intro i j hij
    have gap : ((piece i).right : ℝ) ≤ (piece j).left := ordered i j hij
    have positiveI : (piece i).left.val < (piece i).right.val := (piece i).positive
    have positiveJ : (piece j).left.val < (piece j).right.val := (piece j).positive
    change ((piece i).left.val + (piece i).right.val) / 2 <
      ((piece j).left.val + (piece j).right.val) / 2
    linarith only [gap, positiveI, positiveJ]
  have line (i : Fin n) : G.cutLine P.base P.slope P.origin (P.leastSide (mid i)) =
      G.cutLine P.base P.slope P.origin (piece i).side := P.leastSide_midpoint_line (piece i)
  have noRepeat : ∀ i j : Fin n, i < j → P.leastSide (mid i) ≠ P.leastSide (mid j) := by
    intro i j hij same
    let next : Fin n := ⟨i.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt⟩
    have step : i < next := Nat.lt_succ_self _
    have below : next ≤ j := Nat.succ_le_of_lt hij
    have noChange := P.leastSide_constant_between (strictly.monotone step.le)
      (strictly.monotone below) same
    apply merged i next rfl
    rw [← line i, ← line next, noChange]
  have injective : Function.Injective (fun i => P.leastSide (mid i)) := by
    intro i j same
    exact le_antisymm (le_of_not_gt (fun h => noRepeat j i h same.symm))
      (le_of_not_gt (fun h => noRepeat i j h same))
  have all : Finset.univ.image (fun i => P.leastSide (mid i)) ⊆ P.leastSides := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact P.mem_leastSides.mpr ⟨mid i, rfl⟩
  have counts := Finset.card_le_card all
  rw [Finset.card_image_of_injOn injective.injOn, Finset.card_univ, Fintype.card_fin] at counts
  exact counts.trans P.leastSides_card_le

end TerminalParametricProblem
end MathLibrary.NetworkFlow
